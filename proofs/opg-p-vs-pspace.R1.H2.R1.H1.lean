import OMAReductions.R_opg_p_vs_pspace_R1_H2_R1

-- Credit: @longvvy

/-!
Read pairs of bits from the high end. Each digit extends the square root
by one bit, determined by a trial subtraction. The same subtraction circuit
splits the final square shell into the two components of Nat.unpair.
During parsing, temporarily transfer assignment bits to the scratch stack
while consuming each unary index, then restore them in reverse order.
-/

open Turing Computability

namespace ShellEval

abbrev Bits := List Bool
abbrev Col := Bool × Bool
abbrev Row := Bool × Bool × Bool

inductive K | io | digits | work | aux
  deriving DecidableEq

instance : Fintype K := ⟨{.io,.digits,.work,.aux}, by intro k; cases k <;> simp⟩

abbrev G : K → Type
  | .io => Bool
  | .digits | .work => Col
  | .aux => Row

instance (k : K) : Fintype (G k) := by cases k <;> simp [G] <;> infer_instance
instance (k : K) : DecidableEq (G k) := by cases k <;> simp [G] <;> infer_instance

inductive PC
  | pack | digit | sub (last borrow : Bool)
  | up (borrow carry : Bool) | fixLow (borrow : Bool)
  | splitOut (borrow seen : Bool)
  | sign (i : Fin 3) (sat ok : Bool)
  | seek (i : Fin 3) (sat ok pol : Bool)
  | back (i : Fin 3) (sat ok : Bool)
  | clearB (ok : Bool) | clearA (ok : Bool)
  deriving Fintype

abbrev Reg := ∀ k, Option (G k)
abbrev St := ∀ k, List (G k)
abbrev Ins := TM2.Stmt G PC Reg
abbrev Cfg := TM2.Cfg G PC Reg
def zero : Reg := fun _ => none

def tapes (x : Bits) (d a : List Col) (b : List Row) : St
  | .io => x
  | .digits => d
  | .work => a
  | .aux => b

def cfg (l : PC) (x : Bits) (d a : List Col) (b : List Row) : Cfg :=
  ⟨some l, zero, tapes x d a b⟩

def done (v : Bool) : Cfg := ⟨none, zero, tapes [v] [] [] []⟩

-- Compile a case distinction on a popped symbol to a finite branch tree.
def dispatch (k : K) (f : Option (G k) → Ins) : List (Option (G k)) → Ins
  | [] => .halt
  | v :: vs => .branch (fun r => decide (r k = v)) (.load (fun _ => zero) (f v))
      (dispatch k f vs)

noncomputable def read (k : K) (f : Option (G k) → Ins) : Ins :=
  .pop k (fun r v => Function.update r k v) (dispatch k f Finset.univ.toList)

lemma dispatch_spec (k : K) (f : Option (G k) → Ins) (r : Reg) (s : St)
    (vs : List (Option (G k))) (h : r k ∈ vs) :
    TM2.stepAux (dispatch k f vs) r s = TM2.stepAux (f (r k)) zero s := by
  induction vs with
  | nil => simp at h
  | cons v vs ih =>
    by_cases e : r k = v
    · simp [dispatch, e]
    · simp [dispatch, e, ih ((List.mem_cons.mp h).resolve_left e)]

@[simp] lemma read_spec (k : K) (f : Option (G k) → Ins) (r : Reg) (s : St) :
    TM2.stepAux (read k f) r s =
      TM2.stepAux (f (s k).head?) zero (Function.update s k (s k).tail) := by
  unfold read
  rw [TM2.stepAux, dispatch_spec _ _ _ _ _ (by simp), Function.update_self]

@[simp] lemma uI (x y : Bits) (d a : List Col) (b : List Row) :
    Function.update (tapes x d a b) K.io y = tapes y d a b := by
  funext k; cases k <;> rfl
@[simp] lemma uD (x : Bits) (d a y : List Col) (b : List Row) :
    Function.update (tapes x d a b) K.digits y = tapes x y a b := by
  funext k; cases k <;> rfl
@[simp] lemma uA (x : Bits) (d a y : List Col) (b : List Row) :
    Function.update (tapes x d a b) K.work y = tapes x d y b := by
  funext k; cases k <;> rfl
@[simp] lemma uB (x : Bits) (d a : List Col) (b y : List Row) :
    Function.update (tapes x d a b) K.aux y = tapes x d a y := by
  funext k; cases k <;> rfl

def go (l : PC) : Ins := .goto (fun _ => l)
def put (k : K) (v : G k) (q : Ins) : Ins := .push k (fun _ => v) q

def debt (c : Bool) (p : Col) := decide (p.2.toNat < p.1.toNat + c.toNat)
def row (c : Bool) (p : Col) : Row := (p.1, p.2, xor (xor p.1 p.2) c)
def remBit (c : Bool) (p : Row) := bif c then p.2.1 else p.2.2
def xBit (c : Bool) (p : Row) := bif c then p.2.1 else p.1
def rBit (c : Bool) (p : Row) := bif c then p.1 else p.2.2

def advance (i : Fin 3) (s o : Bool) : PC :=
  if i = 2 then .sign 0 false (o && s) else .sign (i+1) s o

noncomputable def prog : PC → Ins
  | .pack => read .io fun
    | none => go .digit
    | some l => read .io fun h => put .digits (l, h.getD false) (go .pack)
  | .digit => read .digits fun
    | none => go (.sub true false)
    | some p => put .work (false,p.2) <| put .work (true,p.1) (go (.sub false false))
  | .sub last c => read .work fun
    | none => go (bif last then .splitOut c false else .up c false)
    | some p => put .aux (row c p) (go (.sub last (debt c p)))
  | .up c t => read .aux fun
    | none => go (.fixLow c)
    | some p => put .work (t,remBit c p) (go (.up c p.1))
  | .fixLow c => read .work fun p =>
    put .work (!c,(p.getD (false,false)).2) (go .digit)
  | .splitOut c t => read .aux fun
    | none => go (.sign 0 false true)
    | some p =>
      let q := put .work (rBit c p,false) (go (.splitOut c (t || xBit c p)))
      bif t || xBit c p then put .io (xBit c p) q else q
  | .sign i s o => read .io fun
    | none => go (.clearB o)
    | some p => go (.seek i s o p)
  | .seek i s o p => read .io fun
    | none => go (.clearB o)
    | some v => read .work fun a =>
      let bit := (a.getD (false,false)).1
      let q := go (bif v then .seek i s o p else .back i (s || (bit == p)) o)
      match a with
      | none => q
      | some w => put .aux (w.1,w.2,false) q
  | .back i s o => read .aux fun
    | none => go (advance i s o)
    | some w => put .work (w.1,w.2.1) (go (.back i s o))
  | .clearB o => read .aux fun
    | none => go (.clearA o)
    | some _ => go (.clearB o)
  | .clearA o => read .work fun
    | none => put .io o .halt
    | some _ => go (.clearA o)

noncomputable def machine : FinTM2 where
  K := K
  k₀ := .io
  k₁ := .io
  Γ := G
  Λ := PC
  main := .pack
  σ := Reg
  initialState := zero
  m := prog

def Run (a b : Cfg) (t : ℕ) : Prop :=
  ∃ n ≤ t, (flip bind (TM2.step prog))^[n] (some a) = some b

lemma Run.idle (a : Cfg) : Run a a 0 := ⟨0, le_rfl, rfl⟩

lemma Run.one {a b : Cfg} (h : TM2.step prog a = some b) : Run a b 1 :=
  ⟨1, le_rfl, h⟩

lemma Run.thenRun {a b c : Cfg} {t u : ℕ} (h : Run a b t) (g : Run b c u) :
    Run a c (t+u) := by
  obtain ⟨i,hi,ei⟩ := h
  obtain ⟨j,hj,ej⟩ := g
  exact ⟨j+i, by omega, by rw [Function.iterate_add_apply, ei, ej]⟩

lemma Run.bound {a b : Cfg} {t u : ℕ} (h : Run a b t) (e : t ≤ u) : Run a b u := by
  obtain ⟨i,hi,ei⟩ := h
  exact ⟨i, hi.trans e, ei⟩

lemma start_digit (p : Col) (d a : List Col) :
    Run (cfg .digit [] (p::d) a [])
      (cfg (.sub false false) [] d ((true,p.1)::(false,p.2)::a) []) 1 := by
  apply Run.one
  simp [cfg, prog, go, put, tapes]


def value {α : Type} (f : α → Bool) : List α → ℕ
  | [] => 0
  | h::t => (f h).toNat + 2 * value f t

lemma bit_le (b : Bool) : b.toNat ≤ 1 := by cases b <;> decide

lemma value_encode (n : ℕ) : value id (encodeNat n) = n := by
  have hp (p : PosNum) : value id (encodePosNum p) = (p : ℕ) := by
    induction p with
    | one => rfl
    | bit0 p ih => simp [encodePosNum, value, ih, PosNum.cast_bit0, two_mul]
    | bit1 p ih => simp [encodePosNum, value, ih, PosNum.cast_bit1]; omega
  unfold encodeNat
  conv_rhs => rw [← Num.to_of_nat n]
  cases (n : Num) with
  | zero => rfl
  | pos p => exact hp p

lemma bit_at (x : Bits) (j : ℕ) :
    (value id x).testBit j = x[j]?.getD false := by
  induction x generalizing j with
  | nil => simp [value]
  | cons b t ih =>
    cases j with
    | zero =>
      rw [Nat.testBit_zero]
      cases b <;> simp [value, Nat.add_mod]
    | succ j =>
      rw [Nat.testBit_succ, value]
      have h : ((id b).toNat + 2 * value id t) / 2 = value id t := by
        have := bit_le b
        simp only [id_eq]
        omega
      rw [h, ih]; rfl

def digitVal (p : Col) := p.1.toNat + 2*p.2.toNat
def expand (n : ℕ) (p : Col) := 4*n + digitVal p

lemma pack_run (x : Bits) (d : List Col) :
    ∃ ds : List Col, ds.length ≤ x.length ∧ ds.foldl expand 0 = value id x ∧
      Run (cfg .pack x d [] []) (cfg .digit [] (ds ++ d) [] []) (x.length+1) := by
  match x with
  | [] =>
    refine ⟨[], le_rfl, rfl, Run.one ?_⟩
    simp [cfg, prog, go, tapes]
  | [l] =>
    refine ⟨[(l,false)], le_rfl, ?_, ?_⟩
    · simp [value, expand, digitVal]
    · have h : Run (cfg .pack [l] d [] []) (cfg .pack [] ((l,false)::d) [] []) 1 :=
        Run.one (by simp [cfg, prog, go, put, tapes])
      exact h.thenRun (Run.one (by simp [cfg, prog, go, tapes]))
  | l::h::xs =>
    obtain ⟨ds,hl,he,hr⟩ := pack_run xs ((l,h)::d)
    refine ⟨ds ++ [(l,h)], by simp; omega, ?_, ?_⟩
    · simp [List.foldl_append, he, expand, digitVal, value]; omega
    · have t : Run (cfg .pack (l::h::xs) d [] []) (cfg .pack xs ((l,h)::d) [] []) 1 :=
        Run.one (by simp [cfg, prog, go, put, tapes])
      simp only [List.append_assoc, List.cons_append, List.nil_append]
      exact (t.thenRun hr).bound (by simp; omega)

lemma column_eq (p : Col) (c : Bool) :
    p.2.toNat + 2*(debt c p).toNat =
      p.1.toNat + c.toNat + (row c p).2.2.toNat := by
  obtain ⟨a,b⟩ := p
  cases a <;> cases b <;> cases c <;> decide

def afterSub (last c : Bool) : PC := bif last then .splitOut c false else .up c false

lemma trial (a : List Col) (d : List Col) (b : List Row) (last carry : Bool) :
    ∃ (c : Bool) (l : List Row),
      l.length = a.length ∧ value Prod.fst l = value Prod.fst a ∧
      value (remBit true) l = value Prod.snd a ∧
      (c = true ↔ value Prod.snd a < value Prod.fst a + carry.toNat) ∧
      (c = false → value (remBit false) l + value Prod.fst a + carry.toNat =
        value Prod.snd a) ∧
      Run (cfg (.sub last carry) [] d a b)
        (cfg (afterSub last c) [] d [] (l.reverse ++ b)) (a.length+1) := by
  induction a generalizing b carry with
  | nil =>
    refine ⟨carry, [], rfl, rfl, rfl, ?_, ?_, Run.one ?_⟩
    · cases carry <;> decide
    · intro h; rw [h]; rfl
    · simp [cfg, prog, go, tapes, afterSub]
  | cons p a ih =>
    obtain ⟨c,l,hl,h1,h2,hc,he,hr⟩ := ih (row carry p::b) (debt carry p)
    have step : Run (cfg (.sub last carry) [] d (p::a) b)
        (cfg (.sub last (debt carry p)) [] d a (row carry p::b)) 1 :=
      Run.one (by simp [cfg, prog, put, go, tapes])
    have hcol := column_eq p carry
    have hbit := bit_le (row carry p).2.2
    refine ⟨c,row carry p::l, by simp [hl], ?_, ?_, ?_, ?_, ?_⟩
    · rw [value, value, h1]; rfl
    · rw [value, value, h2]; rfl
    · rw [hc, value, value]; omega
    · intro h
      have := he h
      rw [value, value, value]
      change (row carry p).2.2.toNat + 2 * _ + (p.1.toNat + 2 * _) + _ = _
      omega
    · simp only [List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append]
      exact (step.thenRun hr).bound (by simp; omega)


lemma rebuild (l b : List Row) (d : List Col) (c : Bool) :
    ∃ (t : Bool) (a : List Col), a.length = l.length ∧
      t.toNat + 2 * value Prod.fst a = value Prod.fst l ∧
      value Prod.snd a = value (remBit c) l ∧
      Run (cfg (.up c false) [] d [] (l.reverse ++ b))
        (cfg (.up c t) [] d a b) l.length := by
  induction l generalizing b with
  | nil => exact ⟨false, [], rfl, rfl, rfl, Run.idle _⟩
  | cons p l ih =>
    obtain ⟨t,a,hl,h1,h2,hr⟩ := ih (p::b)
    refine ⟨p.1,(t,remBit c p)::a, by simp [hl], ?_, ?_, ?_⟩
    · rw [value, value]; simp only [h1]
    · rw [value, value, h2]
    · simp only [List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append]
      exact hr.thenRun (Run.one (by simp [cfg, prog, go, put, tapes]))

def Inv (z : ℕ) (a : List Col) : Prop :=
  z = value Prod.fst a * value Prod.fst a + value Prod.snd a ∧
  value Prod.snd a ≤ value Prod.fst a + value Prod.fst a

lemma extend_inv (z : ℕ) (a : List Col) (h : Inv z a) (p : Col) (d : List Col) :
    ∃ w : List Col, w.length = a.length + 2 ∧ Inv (expand z p) w ∧
      Run (cfg .digit [] (p::d) a []) (cfg .digit [] d w []) (2*a.length+8) := by
  let u := (true,p.1)::(false,p.2)::a
  obtain ⟨c,l,hl,hs,hm,hc,he,hr⟩ := trial u d [] false false
  obtain ⟨t,w,hw,ht,hv,hup⟩ := rebuild l [] d c
  simp only [u, List.length_cons, value, Bool.toNat_true, Bool.toNat_false] at hl hs hm hc he hr
  cases w with
  | nil => simp at hw; omega
  | cons q w =>
    let v := (!c,q.2)::w
    have hf : Run (cfg (.up c t) [] d (q::w) []) (cfg .digit [] d v []) 2 := by
      have s : Run (cfg (.up c t) [] d (q::w) []) (cfg (.fixLow c) [] d (q::w) []) 1 :=
        Run.one (by simp [cfg, prog, go, tapes])
      exact s.thenRun (Run.one (by simp [cfg, prog, go, put, tapes, v]))
    refine ⟨v, hw.trans hl, ?_, ?_⟩
    · have hq := bit_le q.1
      have hb := bit_le t
      rw [value] at ht hv
      have hd : digitVal p ≤ 3 := by
        unfold digitVal
        have := bit_le p.1
        have := bit_le p.2
        omega
      have hv1 : value Prod.fst v = 2 * value Prod.fst a + (!c).toNat := by
        simp only [v, value]; omega
      have hv2 : value Prod.snd v = value (remBit c) l := hv
      obtain ⟨hz,hbound⟩ := h
      unfold Inv expand
      rw [hv1, hv2, hz]
      cases c
      · have hdiff := he rfl
        simp only [Bool.false_eq_true, false_iff, not_lt] at hc
        simp only [Bool.not_false, Bool.toNat_true]
        constructor
        · nlinarith [show digitVal p = p.1.toNat + 2*p.2.toNat from rfl]
        · unfold digitVal at hd; omega
      · have hlt := hc.mp rfl
        simp only [Bool.not_true, Bool.toNat_false]
        constructor
        · unfold digitVal; nlinarith
        · omega
    · exact (((start_digit p d a).thenRun hr).thenRun hup |>.thenRun hf).bound (by omega)

lemma digits_run (d a : List Col) (z : ℕ) (h : Inv z a) :
    ∃ w : List Col, w.length = a.length + 2*d.length ∧ Inv (d.foldl expand z) w ∧
      Run (cfg .digit [] d a []) (cfg .digit [] [] w [])
        (d.length * (2*(a.length + 2*d.length)+8)) := by
  induction d generalizing a z with
  | nil => exact ⟨a, by simp, h, (Run.idle _).bound (Nat.zero_le _)⟩
  | cons p d ih =>
    obtain ⟨w,hw,hi,hr⟩ := extend_inv z a h p d
    obtain ⟨v,hv,hf,ht⟩ := ih w _ hi
    refine ⟨v, by simp only [List.length_cons]; omega, hf, (hr.thenRun ht).bound ?_⟩
    rw [List.length_cons, hw, Nat.succ_mul]
    nlinarith


def prepend (v : Bool) (x : Bits) : Bits :=
  bif (!x.isEmpty || v) then v :: x else []

def Canon (x : Bits) := x = [] ∨ ∃ p : PosNum, x = encodePosNum p

lemma canon_prepend (v : Bool) {x : Bits} (h : Canon x) : Canon (prepend v x) := by
  rcases h with rfl | ⟨p,rfl⟩
  · cases v
    · exact Or.inl rfl
    · exact Or.inr ⟨.one,rfl⟩
  · have e : (encodePosNum p).isEmpty = false := by simp [encodePosNum_nonempty]
    unfold prepend
    rw [e]
    cases v
    · exact Or.inr ⟨.bit0 p,rfl⟩
    · exact Or.inr ⟨.bit1 p,rfl⟩

lemma canonical {x : Bits} (h : Canon x) : encodeNat (value id x) = x := by
  rcases h with rfl | ⟨p,rfl⟩
  · rfl
  · have e : encodeNat (p : ℕ) = encodePosNum p := by
      unfold encodeNat
      rw [PosNum.of_to_nat]; rfl
    rw [← e, value_encode]

def cols (r : Bits) : List Col := r.map fun b => (b,false)

lemma unpack (l b : List Row) (c : Bool) :
    ∃ x r : Bits, Canon x ∧ x.length ≤ l.length ∧ r.length = l.length ∧
      value id x = value (xBit c) l ∧ value id r = value (rBit c) l ∧
      Run (cfg (.splitOut c false) [] [] [] (l.reverse ++ b))
        (cfg (.splitOut c (!x.isEmpty)) x [] (cols r) b) l.length := by
  induction l generalizing b with
  | nil => exact ⟨[],[],Or.inl rfl,le_rfl,rfl,rfl,rfl,Run.idle _⟩
  | cons p l ih =>
    obtain ⟨x,r,hx,hl,hr,h1,h2,ht⟩ := ih (p::b)
    refine ⟨prepend (xBit c p) x, rBit c p::r, canon_prepend _ hx, ?_,
      by simp [hr], ?_, ?_, ?_⟩
    · unfold prepend
      cases (!x.isEmpty || xBit c p) <;> simp [hl]
    · rw [value, ← h1]
      cases x <;> cases xBit c p <;> rfl
    · rw [value, value, h2]; rfl
    · simp only [List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append]
      apply ht.thenRun
      apply Run.one
      cases x <;> cases e : xBit c p <;> simp [cfg, prog, go, put, tapes, cols, prepend, e]


lemma shell_run (z : ℕ) (a : List Col) (h : Inv z a) :
    ∃ r : Bits, r.length = a.length ∧ (encodeNat (Nat.unpair z).1).length ≤ a.length ∧
      value id r = (Nat.unpair z).2 ∧
      Run (cfg .digit [] [] a [])
        (cfg (.sign 0 false true) (encodeNat (Nat.unpair z).1) [] (cols r) [])
        (2*a.length+3) := by
  have step : Run (cfg .digit [] [] a []) (cfg (.sub true false) [] [] a []) 1 :=
    Run.one (by simp [cfg, prog, go, tapes])
  obtain ⟨c,l,hl,hs,hm,hc,he,hr⟩ := trial a [] [] true false
  obtain ⟨x,r,hx,hlx,hlr,h1,h2,ht⟩ := unpack l [] c
  have hpair : Nat.unpair z = (value id x, value id r) := by
    have hz := h.1
    have hsqrt : z.sqrt = value Prod.fst a := by rw [hz, Nat.sqrt_add_eq _ h.2]
    unfold Nat.unpair
    rw [hsqrt, hz]
    simp only [Nat.add_sub_cancel_left]
    simp only [Bool.toNat_false, Nat.add_zero] at hc he
    cases c
    · rw [if_neg (fun hlt => Bool.false_ne_true (hc.mpr hlt)), h1, h2]
      change (_, _) = (value Prod.fst l, value (remBit false) l)
      rw [hs, ← he rfl, Nat.add_sub_cancel]
    · rw [if_pos (hc.mp rfl), h1, h2]
      change (_, _) = (value (remBit true) l, value Prod.fst l)
      rw [hm, hs]
  rw [hpair]
  simp only [canonical hx]
  have finish : Run (cfg (.splitOut c (!x.isEmpty)) x [] (cols r) [])
      (cfg (.sign 0 false true) x [] (cols r) []) 1 :=
    Run.one (by simp [cfg, prog, go, tapes])
  exact ⟨r,hlr.trans hl,hlx.trans hl.le,rfl,
    (((step.thenRun hr).thenRun ht).thenRun finish).bound (by omega)⟩


-- Literal lookup temporarily moves the low bits of the assignment to aux.
def stash (r : Bits) : List Row := r.map fun b => (b,false,false)

lemma clear_run (a : List Col) (b : List Row) (o : Bool) :
    Run (cfg (.clearB o) [] [] a b) (done o) (a.length+b.length+2) := by
  have h : Run (cfg (.clearA o) [] [] a []) (done o) (a.length+1) := by
    induction a with
    | nil => exact Run.one (by simp [cfg, done, prog, put, tapes])
    | cons p a ih =>
      have s : Run (cfg (.clearA o) [] [] (p::a) []) (cfg (.clearA o) [] [] a []) 1 :=
        Run.one (by simp [cfg, prog, go, tapes])
      exact (s.thenRun ih).bound (by simp; omega)
  induction b with
  | nil =>
    have s : Run (cfg (.clearB o) [] [] a []) (cfg (.clearA o) [] [] a []) 1 :=
      Run.one (by simp [cfg, prog, go, tapes])
    exact (s.thenRun h).bound (by simp; omega)
  | cons p b ih =>
    have s : Run (cfg (.clearB o) [] [] a (p::b)) (cfg (.clearB o) [] [] a b) 1 :=
      Run.one (by simp [cfg, prog, go, tapes])
    exact (s.thenRun ih).bound (by simp; omega)

lemma back_run (i : Fin 3) (s o : Bool) (x r b : Bits) :
    Run (cfg (.back i s o) x [] (cols r) (stash b))
      (cfg (advance i s o) x [] (cols (b.reverse ++ r)) []) (b.length+1) := by
  induction b generalizing r with
  | nil => exact Run.one (by simp [cfg, prog, go, tapes, stash])
  | cons p b ih =>
    have step : Run (cfg (.back i s o) x [] (cols r) (stash (p::b)))
        (cfg (.back i s o) x [] (cols (p::r)) (stash b)) 1 :=
      Run.one (by simp [cfg, prog, go, put, tapes, cols, stash])
    simp only [List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append]
    exact (step.thenRun (ih (p::r))).bound (by simp; omega)

def unary : Bits → Option (ℕ × Bits) :=
  List.rec none (fun b rest more =>
    bif b then more.map (fun p => (p.1 + 1, p.2)) else some (0, rest))

def lit : Bits → Option ((Bool × ℕ) × Bits) := fun bs =>
  match bs with | [] => none | p :: rest => (unary rest).map (fun a => ((p, a.1), a.2))


def target (i : Fin 3) (s o p : Bool) (r b : Bits) : Option (ℕ × Bits) → Cfg
  | none => done o
  | some (j,x) => cfg (advance i (s || (r[j]?.getD false == p)) o)
      x [] (cols (b.reverse ++ r)) []

lemma unary_zero (x : Bits) : unary (false::x) = some (0,x) := rfl
lemma unary_succ (x : Bits) :
    unary (true::x) = (unary x).map (fun p => (p.1+1,p.2)) := rfl

lemma seek_run (i : Fin 3) (s o p : Bool) (x r b : Bits) :
    Run (cfg (.seek i s o p) x [] (cols r) (stash b))
      (target i s o p r b (unary x)) (x.length + r.length + b.length + 3) := by
  induction x generalizing r b with
  | nil =>
    have h : Run (cfg (.seek i s o p) [] [] (cols r) (stash b))
        (cfg (.clearB o) [] [] (cols r) (stash b)) 1 :=
      Run.one (by simp [cfg, prog, go, tapes])
    exact (h.thenRun (clear_run _ _ o)).bound (by simp [cols, stash]; omega)
  | cons v x ih =>
    cases v
    · rw [unary_zero]
      cases r with
      | nil =>
        have step : Run (cfg (.seek i s o p) (false::x) [] (cols []) (stash b))
            (cfg (.back i (s || (false == p)) o) x [] (cols []) (stash b)) 1 :=
          Run.one (by simp [cfg, prog, go, tapes, cols])
        exact (step.thenRun (back_run _ _ _ x [] b)).bound (by simp; omega)
      | cons t r =>
        have step : Run (cfg (.seek i s o p) (false::x) [] (cols (t::r)) (stash b))
            (cfg (.back i (s || (t == p)) o) x [] (cols r) (stash (t::b))) 1 :=
          Run.one (by simp [cfg, prog, go, put, tapes, cols, stash])
        have g := step.thenRun (back_run _ _ _ x r (t::b))
        simp only [List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append] at g
        exact g.bound (by simp; omega)
    · rw [unary_succ]
      cases r with
      | nil =>
        have step : Run (cfg (.seek i s o p) (true::x) [] (cols []) (stash b))
            (cfg (.seek i s o p) x [] (cols []) (stash b)) 1 :=
          Run.one (by simp [cfg, prog, go, tapes, cols])
        have g := step.thenRun (ih [] b)
        cases e : unary x with
        | none => rw [e] at g; exact g.bound (by simp; omega)
        | some a =>
          obtain ⟨j,y⟩ := a
          rw [e] at g
          simp only [Option.map_some, target, List.getElem?_nil] at g ⊢
          exact g.bound (by simp; omega)
      | cons t r =>
        have step : Run (cfg (.seek i s o p) (true::x) [] (cols (t::r)) (stash b))
            (cfg (.seek i s o p) x [] (cols r) (stash (t::b))) 1 :=
          Run.one (by simp [cfg, prog, go, put, tapes, cols, stash])
        have g := step.thenRun (ih r (t::b))
        cases e : unary x with
        | none => rw [e] at g; exact g.bound (by simp; omega)
        | some a =>
          obtain ⟨j,y⟩ := a
          rw [e] at g
          simp only [Option.map_some, target, List.getElem?_cons_succ, List.reverse_cons,
            List.append_assoc, List.cons_append, List.nil_append] at g ⊢
          exact g.bound (by simp; omega)


lemma unary_short (x : Bits) (j : ℕ) (y : Bits) (h : unary x = some (j,y)) :
    y.length < x.length := by
  induction x generalizing j with
  | nil => change none = some _ at h; contradiction
  | cons b x ih =>
    cases b
    · rw [unary_zero] at h
      cases h; simp
    · rw [unary_succ] at h
      cases e : unary x with
      | none => rw [e] at h; contradiction
      | some a =>
        obtain ⟨k,z⟩ := a
        rw [e, Option.map_some] at h
        cases h
        exact Nat.lt_succ_of_lt (ih k e)

abbrev Lit := Bool × ℕ
abbrev Clause := Lit × Lit × Lit
def hit (r : Bits) (p : Lit) := (value id r).testBit p.2 == p.1
def start (i : Fin 3) (s o : Bool) (x r : Bits) :=
  cfg (.sign i s o) x [] (cols r) []

def nextLit (i : Fin 3) (s o : Bool) (r : Bits) : Option (Lit × Bits) → Cfg
  | none => done o
  | some (p,x) => cfg (advance i (s || hit r p) o) x [] (cols r) []

lemma literal_run (i : Fin 3) (s o : Bool) (x r : Bits) :
    Run (start i s o x r) (nextLit i s o r (lit x)) (x.length + r.length + 4) := by
  cases x with
  | nil =>
    have step : Run (start i s o [] r) (cfg (.clearB o) [] [] (cols r) []) 1 :=
      Run.one (by simp [start, cfg, prog, go, tapes])
    exact (step.thenRun (clear_run _ [] o)).bound (by simp [cols]; omega)
  | cons p x =>
    have step : Run (start i s o (p::x) r) (cfg (.seek i s o p) x [] (cols r) []) 1 :=
      Run.one (by simp [start, cfg, prog, go, tapes])
    have g := step.thenRun (seek_run i s o p x r [])
    have e : nextLit i s o r (lit (p::x)) = target i s o p r [] (unary x) := by
      simp only [lit]
      cases unary x with
      | none => rfl
      | some a =>
        obtain ⟨j,y⟩ := a
        simp [nextLit, hit, bit_at, target]
    rw [e]
    exact g.bound (by simp; omega)

lemma lit_short (x : Bits) (p : Lit) (y : Bits) (h : lit x = some (p,y)) :
    y.length < x.length := by
  cases x with
  | nil => contradiction
  | cons b x =>
    change (unary x).map (fun a => ((b,a.1),a.2)) = some (p,y) at h
    obtain ⟨⟨j,z⟩,e,g⟩ := Option.map_eq_some_iff.mp h
    cases g
    exact Nat.lt_succ_of_lt (unary_short x j z e)

def clause (bs : Bits) : Option (Clause × Bits) :=
  (lit bs).bind fun p₁ => (lit p₁.2).bind fun p₂ =>
    (lit p₂.2).map fun p₃ => ((p₁.1, p₂.1, p₃.1), p₃.2)

def formula : ℕ → Bits → List Clause :=
  Nat.rec (fun _ => []) (fun _ prev bs =>
    match clause bs with | none => [] | some (c, rest) => c :: prev rest)

def sat (r : Bits) (c : Clause) := hit r c.1 || hit r c.2.1 || hit r c.2.2


def following (o : Bool) (r : Bits) : Option (Clause × Bits) → Cfg
  | none => done o
  | some (c,x) => start 0 false (o && sat r c) x r

lemma clause_run (o : Bool) (x r : Bits) :
    Run (start 0 false o x r) (following o r (clause x)) (3*(x.length+r.length+4)) ∧
    ∀ c y, clause x = some (c,y) → y.length < x.length := by
  have a := literal_run 0 false o x r
  unfold clause
  cases e : lit x with
  | none =>
    rw [e] at a
    exact ⟨a.bound (by omega), by simp⟩
  | some l =>
    obtain ⟨p,y⟩ := l
    rw [e] at a
    have hy := lit_short _ _ _ e
    have b := a.thenRun (literal_run 1 (hit r p) o y r)
    simp only [Option.bind_some]
    cases f : lit y with
    | none =>
      rw [f] at b
      exact ⟨b.bound (by omega), by simp⟩
    | some l =>
      obtain ⟨q,z⟩ := l
      rw [f] at b
      have hz := lit_short _ _ _ f
      have d := b.thenRun (literal_run 2 (hit r p || hit r q) o z r)
      simp only [Option.bind_some]
      cases g : lit z with
      | none =>
        rw [g] at d
        exact ⟨d.bound (by omega), by simp⟩
      | some l =>
        obtain ⟨u,w⟩ := l
        rw [g] at d
        have hw := lit_short _ _ _ g
        refine ⟨d.bound (by omega), ?_⟩
        intro c y' h
        rw [Option.map_some] at h
        cases h
        exact hw.trans (hz.trans hy)

lemma formula_run (k : ℕ) (o : Bool) (x r : Bits) (h : x.length ≤ k) :
    Run (start 0 false o x r) (done (o && (formula k x).all (sat r)))
      ((k+1)*(3*(x.length+r.length+4))) := by
  induction k generalizing o x with
  | zero =>
    have e : x = [] := List.length_eq_zero_iff.mp (by omega)
    subst x
    have hr := (clause_run o [] r).1
    change Run _ (done (o && true)) _
    rw [Bool.and_true, zero_add, one_mul]
    exact hr
  | succ k ih =>
    obtain ⟨hr,hs⟩ := clause_run o x r
    have eq : formula (k+1) x = match clause x with
        | none => [] | some (c,y) => c :: formula k y := rfl
    rw [eq]
    cases e : clause x with
    | none =>
      rw [e] at hr
      change Run _ (done (o && true)) _
      rw [Bool.and_true]
      exact hr.bound (Nat.le_mul_of_pos_left _ (by omega))
    | some a =>
      obtain ⟨c,y⟩ := a
      rw [e] at hr
      have hy := hs _ _ e
      have step := hr.thenRun (ih (o && sat r c) y (by omega))
      change Run _ (done (o && (c :: formula k y).all (sat r))) _
      rw [List.all_cons, ← Bool.and_assoc]
      apply step.bound
      rw [Nat.succ_mul (k+1), Nat.add_comm (3*(x.length+r.length+4))]
      exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))) le_rfl


def evaluate (z : ℕ) :=
  let x := encodeNat (Nat.unpair z).1
  let r := (Nat.unpair z).2
  (formula x.length x).all fun c =>
    (r.testBit c.1.2 == c.1.1) || (r.testBit c.2.1.2 == c.2.1.1) ||
    (r.testBit c.2.2.2 == c.2.2.1)

lemma total_time (n d a x r : ℕ) (hd : d ≤ n) (ha : a = 2*d) (hx : x ≤ a)
    (hr : r = a) :
    n+1 + d*(2*(0+2*d)+8) + (2*a+3) + (x+1)*(3*(x+r+4)) ≤ 32*(n+1)^2 := by
  have ha' : a ≤ 2*n := by omega
  have hx' : x ≤ 2*n := by omega
  have hr' : r ≤ 2*n := by omega
  calc
    _ ≤ n+1 + n*(2*(0+2*n)+8) + (2*(2*n)+3) + (2*n+1)*(3*(2*n+2*n+4)) := by gcongr
    _ ≤ _ := by nlinarith

lemma full_run (z : ℕ) :
    Run (cfg .pack (encodeNat z) [] [] []) (done (evaluate z))
      (32*((encodeNat z).length+1)^2) := by
  obtain ⟨d,hd,he,hpack⟩ := pack_run (encodeNat z) []
  rw [List.append_nil] at hpack
  rw [value_encode] at he
  obtain ⟨a,ha,hi,hroot⟩ := digits_run d [] 0 ⟨rfl, le_rfl⟩
  rw [he] at hi
  simp only [List.length_nil, zero_add] at ha
  obtain ⟨r,hr,hx,hv,hsplit⟩ := shell_run z a hi
  let x := encodeNat (Nat.unpair z).1
  have hparse := formula_run x.length true x r le_rfl
  rw [Bool.true_and] at hparse
  have eq : (formula x.length x).all (sat r) = evaluate z := by
    unfold sat hit
    rw [hv]
    rfl
  rw [eq] at hparse
  exact (((hpack.thenRun hroot).thenRun hsplit).thenRun hparse).bound
    (total_time _ _ _ _ _ hd ha hx hr)

lemma initial (x : Bits) : initList machine x = cfg .pack x [] [] [] := by
  simp only [initList, cfg]
  congr 1
  funext k
  change K at k
  cases k <;> rfl

lemma final_cfg (o : Bool) : haltList machine [o] = done o := by
  simp only [haltList, done]
  congr 1
  funext k
  change K at k
  cases k <;> rfl

end ShellEval

open ShellEval in
theorem OMA.solution : OMA.R_opg_p_vs_pspace_R1_H2_R1.H1 := by
  change OMA.S_opg_p_vs_pspace.InP evaluate
  refine ⟨{
    tm := machine
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := 32 * (Polynomial.X + 1)^2
    outputsFun := fun z => ?_ }⟩
  change TM2OutputsInTime machine (List.map id (encodeNat z))
    (some [evaluate z]) ((32 * (Polynomial.X + 1)^2 : Polynomial ℕ).eval (encodeNat z).length)
  erw [List.map_id]
  simp only [Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_pow,
    Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
  apply Classical.choice
  obtain ⟨n,hn,h⟩ := full_run z
  unfold TM2OutputsInTime
  rw [Option.map_some, initial, final_cfg]
  exact ⟨⟨⟨n,h⟩,hn⟩⟩
