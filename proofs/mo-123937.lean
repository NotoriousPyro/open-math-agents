import OMAStatements.S_mo_123937

/-!
# One context-free language outside both finite closure classes

Credit: @FahadSirafy
Problem: https://mathoverflow.net/questions/123937

Use a binary alphabet, with one letter as separator. A word is a concatenation
of blocks of three terminated runs. In each block the middle length equals
at least one neighboring length. This is a context-free language.

This construction is related to the classical iterated ambiguity example
(see M. Harrison, Introduction to Formal Language Theory, section 7.3)
and the bounded-language criterion of Ginsburg and Ullian. We prove all
properties required here, including the finite-intersection obstruction.

For a fixed number of separators we derive a bounded-language decomposition
directly from unique leftmost derivations. The run vectors form a finite
disjoint union of linear sets with periods supported on at most two
coordinates. A return in a parse tree can grow only the two end runs,
and unambiguity forces the return contexts at a fixed key to commute.

For intersections, a single block suffices. The two equality planes force
every member of a putative finite family to contain a common point outside
both planes. For unions of n languages, n blocks suffice. We exhibit n+1
incompatible equality patterns, then pump their matched pairs to a common
diagonal point. All counts, including empty families, are handled below.
-/

namespace CF

abbrev V := ℕ → ℕ

def Short (d : ℕ) (x : V) : Prop := ∀ i, d ≤ i → x i = 0

def Sparse (p : V) : Prop := ∃ i j : ℕ, ∀ a, a ≠ i → a ≠ j → p a = 0

structure Cell where
  base : V
  periods : Finset V

def Cell.Has (C : Cell) (x : V) : Prop :=
  ∃ c : V → ℕ, x = C.base + ∑ p ∈ C.periods, c p • p

def Covered (d : ℕ) (S : Set V) : Prop :=
  ∃ cs : Finset Cell,
    (∀ C ∈ cs, Short d C.base ∧ ∀ p ∈ C.periods, Short d p ∧ Sparse p) ∧
    (∀ C ∈ cs, ∀ D ∈ cs, ∀ x, C.Has x → D.Has x → C = D) ∧
    (∀ x, x ∈ S ↔ ∃ C ∈ cs, C.Has x)

def Good (k : ℕ) (x : V) : Prop :=
  ∀ i : ℕ, i < k → x (3*i) = x (3*i+1) ∨ x (3*i+1) = x (3*i+2)

end CF

namespace CF

/-- Three unary lengths per block, each followed by a separator. -/
def sample (bs : List (ℕ × ℕ × ℕ)) : List Bool :=
  bs.flatMap fun b => List.replicate b.1 false ++ [true] ++
    List.replicate b.2.1 false ++ [true] ++ List.replicate b.2.2 false ++ [true]

end CF

namespace CF

/-- Counts of the false letters in each run between true separators, starting at index i. -/
def vec : ℕ → List Bool → V
  | _, [] => 0
  | i, false :: w => fun a => (if a = i then 1 else 0) + vec i w a
  | i, true :: w => vec (i+1) w

end CF

namespace CF

inductive Tree (g : ContextFreeGrammar Bool) where
  | nil
  | term (b : Bool) (t : Tree g)
  | node (r : ↥g.rules) (l rgt : Tree g)

variable {g : ContextFreeGrammar Bool}

def Tree.word : Tree g → List Bool
  | .nil => []
  | .term b t => b :: t.word
  | .node _ l rgt => l.word ++ rgt.word

inductive Parses (g : ContextFreeGrammar Bool) : List (Symbol Bool g.NT) → Tree g → Prop where
  | nil : Parses g [] .nil
  | term {s t} (b : Bool) : Parses g s t → Parses g (.terminal b :: s) (.term b t)
  | node {s l t} (r : ↥g.rules) : Parses g r.val.output l → Parses g s t →
      Parses g (.nonterminal r.val.input :: s) (.node r l t)

end CF

namespace CF

abbrev Key (g : ContextFreeGrammar Bool) := List (Symbol Bool g.NT) × ℕ

variable {g : ContextFreeGrammar Bool}

def Tree.src : Tree g → List (Symbol Bool g.NT)
  | .nil => []
  | .term b t => .terminal b :: t.src
  | .node r _ t => .nonterminal r.val.input :: t.src

def Tree.key (t : Tree g) : Key g := (t.src, t.word.count true)

def Tree.OK (A : Set (Key g)) : Tree g → Prop
  | .nil => (Tree.nil : Tree g).key ∈ A
  | .term b t => (Tree.term b t).key ∈ A ∧ t.OK A
  | .node r l t => (Tree.node r l t).key ∈ A ∧ l.src = r.val.output ∧ l.OK A ∧ t.OK A

def Tree.Body (A : Set (Key g)) : Tree g → Prop
  | .nil => True
  | .term _ t => t.OK A
  | .node r l t => l.src = r.val.output ∧ l.OK A ∧ t.OK A

theorem Tree.ok_iff (A : Set (Key g)) (t : Tree g) :
    t.OK A ↔ t.key ∈ A ∧ t.Body A := by cases t <;> simp [Tree.OK, Tree.Body]

def forest (A : Set (Key g)) (k : Key g) : Set (Tree g) :=
  {t | t.key = k ∧ t.OK A}

def roots (A : Set (Key g)) (k : Key g) : Set (Tree g) :=
  {t | t.key = k ∧ t.Body A}

def spec (i : ℕ) (S : Set (Tree g)) : Set V :=
  (fun t : Tree g => vec i t.word) '' S

def Unamb (S : Set (Tree g)) : Prop := Set.InjOn Tree.word S

end CF

namespace CF

inductive Ctx (g : ContextFreeGrammar Bool) where
  | hole
  | term (b : Bool) (c : Ctx g)
  | left (r : ↥g.rules) (c : Ctx g) (t : Tree g)
  | right (r : ↥g.rules) (t : Tree g) (c : Ctx g)

variable {g : ContextFreeGrammar Bool}

def Ctx.plug : Ctx g → Tree g → Tree g
  | .hole, t => t
  | .term b c, t => .term b (c.plug t)
  | .left r c s, t => .node r (c.plug t) s
  | .right r s c, t => .node r s (c.plug t)

def Ctx.comp : Ctx g → Ctx g → Ctx g
  | .hole, d => d
  | .term b c, d => .term b (c.comp d)
  | .left r c s, d => .left r (c.comp d) s
  | .right r s c, d => .right r s (c.comp d)

def Ctx.depth : Ctx g → ℕ
  | .hole => 0
  | .term _ c => c.depth + 1
  | .left _ c _ => c.depth + 1
  | .right _ _ c => c.depth + 1

end CF

namespace CF

theorem vec_append (i : ℕ) (u v : List Bool) :
    vec i (u ++ v) = vec i u + vec (i + u.count true) v := by
  induction u generalizing i with
  | nil => simp [vec]
  | cons b u ih =>
    cases b
    · funext a
      simp [vec, ih, add_assoc]
    · simp [vec, ih, add_comm, add_left_comm]

theorem vec_bounds (i : ℕ) (w : List Bool) (a : ℕ)
    (h : a < i ∨ i + w.count true < a) : vec i w a = 0 := by
  induction w generalizing i with
  | nil => simp [vec]
  | cons b w ih =>
    cases b
    · simp at h
      have hn : a ≠ i := by omega
      simp [vec, hn, ih i h]
    · simp at h
      exact ih (i + 1) (by omega)

theorem vec_inj {i : ℕ} {u v : List Bool} (h : u.count true = v.count true)
    (hv : vec i u = vec i v) : u = v := by
  induction u generalizing i v with
  | nil =>
    cases v with
    | nil => rfl
    | cons b v =>
      cases b
      · have hh := congrFun hv i
        simp [vec] at hh
        omega
      · simp at h
  | cons b u ih =>
    cases v with
    | nil =>
      cases b
      · have hh := congrFun hv i
        simp [vec] at hh
      · simp at h
    | cons c v =>
      cases b <;> cases c
      · have hh : vec i u = vec i v := by
          funext a
          exact Nat.add_left_cancel (congrFun hv a)
        exact congrArg (List.cons false) (ih (by simpa using h) hh)
      · have hh := congrFun hv i
        simp [vec, vec_bounds (i+1) v i (Or.inl (by omega))] at hh
      · have hh := congrFun hv i
        simp [vec, vec_bounds (i+1) u i (Or.inl (by omega))] at hh
        omega
      · exact congrArg (List.cons true) (ih (i := i+1) (by simpa using h) hv)

private theorem vec_run (i n : ℕ) (w : List Bool) (a : ℕ) :
    vec i (List.replicate n false ++ true :: w) a =
      if a = i then n else vec (i+1) w a := by
  induction n with
  | zero =>
    by_cases h : a = i
    · subst a
      simp [vec, vec_bounds (i+1) w i (Or.inl (by omega))]
    · simp [vec, h]
  | succ n ih =>
    simp only [List.replicate_succ, List.cons_append, vec, ih]
    split <;> simp [add_comm]

private theorem vec_shift (i : ℕ) (w : List Bool) (a : ℕ) :
    vec (i+1) w (a+1) = vec i w a := by
  induction w generalizing i with
  | nil => simp [vec]
  | cons b w ih =>
    cases b <;> simp [vec, ih]

theorem sample_vec (k : ℕ) (x : V) (hx : Short (3*k) x) :
    ∃ bs : List (ℕ × ℕ × ℕ), (sample bs).count true = 3*k ∧ vec 0 (sample bs) = x ∧
      ((∀ b ∈ bs, b.1 = b.2.1 ∨ b.2.1 = b.2.2) ↔ Good k x) := by
  induction k generalizing x with
  | zero =>
    refine ⟨[], by simp [sample], ?_, by simp [Good]⟩
    funext a
    simp [sample, vec, hx a (by simp)]
  | succ k ih =>
    let y : V := fun a => x (a + 3)
    obtain ⟨bs, hc, hv, hg⟩ := ih y (fun a ha => hx (a+3) (by omega))
    refine ⟨(x 0, x 1, x 2) :: bs, ?_, ?_, ?_⟩
    · simp [sample, List.count_replicate] at hc ⊢
      omega
    · funext a
      have hs : sample ((x 0, x 1, x 2) :: bs) =
          List.replicate (x 0) false ++ true ::
            (List.replicate (x 1) false ++ true ::
              (List.replicate (x 2) false ++ true :: sample bs)) := by
        simp [sample, List.append_assoc]
      rw [hs, vec_run, vec_run, vec_run]
      match a with
      | 0 | 1 | 2 => simp
      | a+3 =>
        simp only [Nat.succ_ne_zero, Nat.succ.injEq, if_false]
        rw [vec_shift, vec_shift, vec_shift, hv]
    · rw [List.forall_mem_cons, hg]
      constructor
      · rintro ⟨h, hy⟩ (_ | i) hi
        · exact h
        · have h' := hy i (by omega)
          simp only [y] at h'
          rw [show 3 * (i + 1) = 3 * i + 3 by omega]
          exact h'
      · intro h
        refine ⟨h 0 (by omega), ?_⟩
        intro i hi
        have h' := h (i+1) (by omega)
        rw [show 3 * (i + 1) = 3 * i + 3 by omega] at h'
        exact h'

end CF

namespace CF

variable {g : ContextFreeGrammar Bool}

theorem Ctx.plug_inj (C : Ctx g) : Function.Injective C.plug := by
  induction C with
  | hole => exact fun _ _ h => h
  | term b c ih =>
    intro u v h
    exact ih (Tree.term.inj h).2
  | left r c s ih =>
    intro u v h
    exact ih (Tree.node.inj h).2.1
  | right r s c ih =>
    intro u v h
    exact ih (Tree.node.inj h).2.2

theorem Ctx.plug_comp (C D : Ctx g) (t : Tree g) :
    (C.comp D).plug t = C.plug (D.plug t) := by
  induction C <;> simp_all only [Ctx.comp, Ctx.plug]

def Tree.nodeCount : Tree g → ℕ
  | .nil => 0
  | .term _ t => t.nodeCount + 1
  | .node _ l s => l.nodeCount + s.nodeCount + 1

theorem Ctx.count_plug (C : Ctx g) (t : Tree g) :
    (C.plug t).nodeCount = (C.plug .nil).nodeCount + t.nodeCount := by
  induction C <;> simp only [Ctx.plug, Tree.nodeCount] <;> omega

theorem depth_smaller (C : Ctx g) (t : Tree g) (hc : 0 < C.depth) :
    t.nodeCount < (C.plug t).nodeCount := by
  rw [Ctx.count_plug]
  cases C <;> simp only [Ctx.depth, Ctx.plug, Tree.nodeCount] at hc ⊢ <;> omega

-- If the path to the first hole diverges from the second path, its
-- inserted tree would have to fit inside a smaller fixed side branch.
private theorem ctx_prefix_of_count {C D : Ctx g} {u v : Tree g}
    (h : C.plug u = D.plug v) (hle : C.depth ≤ D.depth)
    (hs : (D.plug .nil).nodeCount ≤ u.nodeCount) : ∃ E, D = C.comp E := by
  induction C generalizing D with
  | hole => exact ⟨D, rfl⟩
  | term b c ih =>
    cases D <;> simp only [Ctx.depth, Ctx.plug, Tree.nodeCount] at h hle hs
    · omega
    · obtain ⟨rfl, h'⟩ := Tree.term.inj h
      obtain ⟨E, rfl⟩ := ih h' (by omega) (by omega)
      exact ⟨E, rfl⟩
    · contradiction
    · contradiction
  | left r c s ih =>
    cases D <;> simp only [Ctx.depth, Ctx.plug, Tree.nodeCount] at h hle hs
    · omega
    · contradiction
    · obtain ⟨rfl, h', rfl⟩ := Tree.node.inj h
      obtain ⟨E, rfl⟩ := ih h' (by omega) (by omega)
      exact ⟨E, rfl⟩
    · have he := congrArg Tree.nodeCount (Tree.node.inj h).2.1
      rw [Ctx.count_plug] at he
      omega
  | right r s c ih =>
    cases D <;> simp only [Ctx.depth, Ctx.plug, Tree.nodeCount] at h hle hs
    · omega
    · contradiction
    · have he := congrArg Tree.nodeCount (Tree.node.inj h).2.2
      rw [Ctx.count_plug] at he
      omega
    · obtain ⟨rfl, rfl, h'⟩ := Tree.node.inj h
      obtain ⟨E, rfl⟩ := ih h' (by omega) (by omega)
      exact ⟨E, rfl⟩

theorem ctx_nested {C D : Ctx g} {t : Tree g}
    (h : C.plug (D.plug t) = D.plug (C.plug t)) (hle : C.depth ≤ D.depth) :
    ∃ E, D = C.comp E :=
  ctx_prefix_of_count h hle (by rw [Ctx.count_plug D t]; omega)

end CF

namespace CF
open OMA.S_mo_123937
namespace Bridge

variable {g : ContextFreeGrammar Bool}

theorem split_parse {a b : List (Symbol Bool g.NT)} {t : Tree g}
    (h : Parses g (a ++ b) t) :
    ∃ u v, Parses g a u ∧ Parses g b v ∧ t.word = u.word ++ v.word := by
  induction a generalizing t with
  | nil => exact ⟨.nil, t, .nil, h, rfl⟩
  | cons x a ih =>
    change Parses g (x :: (a ++ b)) t at h
    cases h with
    | term y hy =>
      obtain ⟨u,v,hu,hv,hw⟩ := ih hy
      exact ⟨.term y u, v, .term y hu, hv, by simp only [Tree.word, hw, List.cons_append]⟩
    | node r hl hr =>
      obtain ⟨u,v,hu,hv,hw⟩ := ih hr
      exact ⟨.node r _ u, v, .node r hl hu, hv, by simp only [Tree.word, hw, List.append_assoc]⟩

theorem reverse_step {a b : List (Symbol Bool g.NT)}
    {r : ContextFreeRule Bool g.NT} (hr : r ∈ g.rules) (h : r.Rewrites a b)
    {t : Tree g} (ht : Parses g b t) : ∃ u, Parses g a u ∧ u.word = t.word := by
  induction h generalizing t with
  | head s =>
    obtain ⟨l,v,hl,hv,hw⟩ := split_parse ht
    exact ⟨.node ⟨r,hr⟩ l v, .node ⟨r,hr⟩ hl hv, hw.symm⟩
  | cons x h ih =>
    cases ht with
    | term y hy =>
      obtain ⟨u,hu,hw⟩ := ih hy
      exact ⟨.term y u, .term y hu, by simp only [Tree.word, hw]⟩
    | node s hl hv =>
      obtain ⟨u,hu,hw⟩ := ih hv
      exact ⟨.node s _ u, .node s hl hu, by simp only [Tree.word, hw]⟩

theorem parse_of_derives {s : List (Symbol Bool g.NT)} {w : List Bool}
    (h : g.Derives s (w.map Symbol.terminal)) : ∃ t, Parses g s t ∧ t.word = w := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl =>
    induction w with
    | nil => exact ⟨.nil, .nil, rfl⟩
    | cons b w ih =>
      obtain ⟨u,hu,hw⟩ := ih
      exact ⟨.term b u, .term b hu, by simp only [Tree.word, hw]⟩
  | head hs _ ih =>
    obtain ⟨r,hr,hs⟩ := hs
    obtain ⟨t,ht,hw⟩ := ih
    obtain ⟨u,hu,hu'⟩ := reverse_step hr hs ht
    exact ⟨u,hu,hu'.trans hw⟩

theorem derives_of_parse {s : List (Symbol Bool g.NT)} {t : Tree g}
    (h : Parses g s t) : g.Derives s (t.word.map Symbol.terminal) := by
  induction h with
  | nil => exact .refl _
  | term b _ ih => exact ih.append_left [.terminal b]
  | @node s l t r _ _ ihl iht =>
    rw [Tree.word, List.map_append]
    exact Relation.ReflTransGen.head (b := r.val.output ++ s)
      ⟨r.val, r.property, .head s⟩ ((ihl.append_right s).trans (iht.append_left _))

/-- The intermediate sentential forms after each step of a leftmost traversal,
with a terminal prefix and a pending continuation. -/
inductive Run (g : ContextFreeGrammar Bool) : List Bool → List (Symbol Bool g.NT) →
    List (Symbol Bool g.NT) → Tree g → List (List (Symbol Bool g.NT)) → Prop where
  | nil (p q) : Run g p q [] .nil []
  | term {p q s t d} (b : Bool) : Run g (p ++ [b]) q s t d →
      Run g p q (.terminal b :: s) (.term b t) d
  | node {p q s l t dl dr} (r : ↥g.rules) :
      Run g p (s ++ q) r.val.output l dl →
      Run g (p ++ l.word) q s t dr →
      Run g p q (.nonterminal r.val.input :: s) (.node r l t)
        ((p.map Symbol.terminal ++ r.val.output ++ (s ++ q)) :: (dl ++ dr))

theorem make_run {s : List (Symbol Bool g.NT)} {t : Tree g}
    (h : Parses g s t) (p : List Bool) (q : List (Symbol Bool g.NT)) :
    ∃ d, Run g p q s t d := by
  induction h generalizing p q with
  | nil => exact ⟨[], .nil p q⟩
  | term b _ ih =>
    obtain ⟨d,hd⟩ := ih (p ++ [b]) q
    exact ⟨d, .term b hd⟩
  | @node s l t r _ _ ihl ihr =>
    obtain ⟨dl,hl⟩ := ihl p (s ++ q)
    obtain ⟨dr,hr⟩ := ihr (p ++ l.word) q
    exact ⟨_, .node r hl hr⟩

/-- A chain with both endpoints specified. Its list records only the outputs. -/
inductive Segment (g : ContextFreeGrammar Bool) : List (Symbol Bool g.NT) →
    List (Symbol Bool g.NT) → List (List (Symbol Bool g.NT)) → Prop where
  | refl (s) : Segment g s s []
  | step {s t z d} : LeftmostRewrites g s t → Segment g t z d → Segment g s z (t :: d)

theorem join_segments {s t z d e} (h : Segment g s t d) (k : Segment g t z e) :
    Segment g s z (d ++ e) := by
  induction h with
  | refl => exact k
  | step h _ ih => exact .step h (ih k)

theorem segment_chain {s t d} (h : Segment g s t d) : DerivationChain g (s :: d) := by
  induction h with
  | refl => exact .single _
  | step h _ ih => exact .cons _ _ _ h ih

theorem segment_end {s t d} (h : Segment g s t d) : ∃ a, s :: d = a ++ [t] := by
  induction h with
  | refl => exact ⟨[], rfl⟩
  | step _ _ ih =>
    obtain ⟨a,ha⟩ := ih
    exact ⟨_ :: a, congrArg (List.cons _) ha⟩

theorem run_segment {p q s t d} (h : Run g p q s t d) :
    Segment g (p.map Symbol.terminal ++ s ++ q)
      ((p ++ t.word).map Symbol.terminal ++ q) d := by
  induction h with
  | nil => simp only [Tree.word, List.append_nil]; exact .refl _
  | term b _ ih =>
    simpa only [Tree.word, List.map_append, List.map_cons, List.map_nil,
      List.append_assoc, List.cons_append, List.nil_append] using ih
  | @node p q s l t dl dr r hl hr ihl ihr =>
    have hs := LeftmostRewrites.step r.val r.property p (s ++ q)
    have hs' : LeftmostRewrites g (p.map Symbol.terminal ++
        (Symbol.nonterminal r.val.input :: s) ++ q)
        (p.map Symbol.terminal ++ r.val.output ++ (s ++ q)) := by
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using hs
    apply Segment.step hs'
    rw [Tree.word, ← List.append_assoc p l.word t.word]
    rw [List.append_assoc] at ihr
    exact join_segments ihl ihr

theorem run_unique {p q s t d} (h : Run g p q s t d) {s' u e}
    (k : Run g p q s' u e) (hs : s = s') {x y} (he : d ++ x = e ++ y) :
    t = u ∧ x = y := by
  induction h generalizing s' u e x y with
  | nil =>
    cases k with
    | nil => exact ⟨rfl, he⟩
    | term | node => cases hs
  | term b _ ih =>
    cases k with
    | nil | node => cases hs
    | term c hc =>
      simp only [List.cons.injEq, Symbol.terminal.injEq] at hs
      obtain ⟨rfl,hs⟩ := hs
      obtain ⟨rfl,rfl⟩ := ih hc hs he
      exact ⟨rfl,rfl⟩
  | @node p q s l t dl dr r hl hr ihl ihr =>
    cases k with
    | nil | term => cases hs
    | @node _ _ s' l' t' dl' dr' r' hl' hr' =>
      simp only [List.cons.injEq, Symbol.nonterminal.injEq] at hs
      obtain ⟨hinput,rfl⟩ := hs
      simp only [List.cons_append, List.cons.injEq, List.append_assoc] at he
      have houtput := List.append_cancel_right (List.append_cancel_left he.1)
      have hrule : r = r' := by
        apply Subtype.ext
        exact ContextFreeRule.ext hinput houtput
      subst r'
      obtain ⟨rfl,he'⟩ := ihl hl' rfl he.2
      obtain ⟨rfl,rfl⟩ := ihr hr' rfl he'
      exact ⟨rfl,rfl⟩

theorem initial_derivation {t d} (h : Run g [] [] [.nonterminal g.initial] t d) :
    IsLeftmostDerivationOf g t.word ([Symbol.nonterminal g.initial] :: d) := by
  have he : Segment g [.nonterminal g.initial] (t.word.map Symbol.terminal) d := by
    simpa using run_segment h
  exact ⟨⟨d,rfl⟩, segment_end he, segment_chain he⟩

end Bridge

theorem lang_parse (g : ContextFreeGrammar Bool) (w : List Bool) :
    w ∈ g.language ↔ ∃ t, Parses g [.nonterminal g.initial] t ∧ t.word = w := by
  constructor
  · exact Bridge.parse_of_derives
  · rintro ⟨t,ht,rfl⟩
    exact Bridge.derives_of_parse ht

theorem parse_unique (g : ContextFreeGrammar Bool) (h : ¬ IsAmbiguous g)
    {t u : Tree g} (ht : Parses g [.nonterminal g.initial] t)
    (hu : Parses g [.nonterminal g.initial] u) (hw : t.word = u.word) : t = u := by
  obtain ⟨d,hd⟩ := Bridge.make_run ht [] []
  obtain ⟨e,he⟩ := Bridge.make_run hu [] []
  have hde : d = e := by
    by_contra hn
    apply h
    refine ⟨t.word, _, [Symbol.nonterminal g.initial] :: e, Bridge.initial_derivation hd, ?_, ?_⟩
    · rw [hw]
      exact Bridge.initial_derivation he
    · exact fun h' => hn (List.cons.inj h').2
  exact (Bridge.run_unique hd he rfl (x := []) (y := []) (by rw [hde])).1

end CF

namespace CF
namespace Bound

variable {g : ContextFreeGrammar Bool}

/-- A source list still to be processed is a suffix of the initial list or of
a rule output, even if the grammar uses an infinite nonterminal type. -/
def Sources (g : ContextFreeGrammar Bool) : Set (List (Symbol Bool g.NT)) :=
  insert [.nonterminal g.initial] (Set.range (fun r : ↥g.rules => r.val.output))

def Suffixes (g : ContextFreeGrammar Bool) : Set (List (Symbol Bool g.NT)) :=
  ⋃ a ∈ Sources g, {s | s ∈ a.tails}

theorem finite_suffixes (g : ContextFreeGrammar Bool) : (Suffixes g).Finite := by
  have h : (Sources g).Finite := (Set.finite_range _).insert _
  exact h.biUnion (fun a _ => a.tails.finite_toSet)

theorem full {a : List (Symbol Bool g.NT)} (h : a ∈ Sources g) :
    a ∈ Suffixes g :=
  Set.mem_iUnion₂.mpr ⟨a, h, (List.mem_tails _ _).mpr (List.suffix_refl _)⟩

theorem tail {x : Symbol Bool g.NT} {s : List (Symbol Bool g.NT)}
    (h : x :: s ∈ Suffixes g) : s ∈ Suffixes g := by
  obtain ⟨a,ha,hs⟩ := Set.mem_iUnion₂.mp h
  exact Set.mem_iUnion₂.mpr ⟨a,ha,(List.mem_tails _ _).mpr
    ((List.suffix_cons x s).trans ((List.mem_tails _ _).mp hs))⟩

theorem src_of_parse {s : List (Symbol Bool g.NT)} {t : Tree g}
    (h : Parses g s t) : t.src = s := by
  induction h with
  | nil => rfl
  | term _ _ ih => rw [Tree.src, ih]
  | node _ _ _ _ ih => rw [Tree.src, ih]

theorem parse_of_ok {t : Tree g} {A : Set (Key g)} (h : t.OK A) :
    Parses g t.src t := by
  induction t with
  | nil => exact .nil
  | term b t ih => exact .term b (ih h.2)
  | node r l t ihl ihr =>
    obtain ⟨_,hl,hl',hr⟩ := h
    exact .node r (hl ▸ ihl hl') (ihr hr)

theorem ok_of_parse {s : List (Symbol Bool g.NT)} {t : Tree g} {n : ℕ}
    (h : Parses g s t) (hs : s ∈ Suffixes g) (hn : t.word.count true ≤ n) :
    t.OK (Suffixes g ×ˢ Set.Iic n) := by
  induction h with
  | nil => exact ⟨hs,hn⟩
  | term b h ih =>
    refine ⟨⟨?_,hn⟩, ih (tail hs) (List.count_le_count_cons.trans hn)⟩
    simpa only [Tree.key, Tree.src, src_of_parse h] using hs
  | node r hl hr ihl ihr =>
    have hs' : r.val.output ∈ Suffixes g :=
      full (Set.mem_insert_of_mem _ ⟨r,rfl⟩)
    refine ⟨⟨?_,hn⟩, src_of_parse hl, ihl hs' ?_, ihr (tail hs) ?_⟩
    · simpa only [Tree.key, Tree.src, src_of_parse hr] using hs
    · rw [Tree.word, List.count_append] at hn
      exact (Nat.le_add_right _ _).trans hn
    · rw [Tree.word, List.count_append] at hn
      exact (Nat.le_add_left _ _).trans hn

end Bound

theorem bound_forest (g : ContextFreeGrammar Bool) (n : ℕ) :
    ∃ A : Set (Key g), A.Finite ∧
      forest A ([.nonterminal g.initial], n) =
        {t : Tree g | Parses g [.nonterminal g.initial] t ∧ t.word.count true = n} := by
  refine ⟨Bound.Suffixes g ×ˢ Set.Iic n,
    (Bound.finite_suffixes g).prod (Set.finite_Iic n), ?_⟩
  ext t
  constructor
  · rintro ⟨hk,hok⟩
    obtain ⟨hs,hn⟩ := Prod.mk.inj hk
    exact ⟨hs ▸ Bound.parse_of_ok hok,hn⟩
  · rintro ⟨ht,hn⟩
    exact ⟨Prod.ext (Bound.src_of_parse ht) hn,
      Bound.ok_of_parse ht (Bound.full (Set.mem_insert _ _)) hn.le⟩

end CF

namespace CF

theorem cover_empty (d : ℕ) : Covered d ∅ := by
  exact ⟨∅, by simp, by simp, by simp⟩

/-- Combine covers of finitely many mutually disjoint sets. -/
theorem cover_union {d : ℕ} {ι : Type} (I : Set ι) (hf : I.Finite) (S : ι → Set V)
    (hS : ∀ i ∈ I, Covered d (S i))
    (hd : ∀ i ∈ I, ∀ j ∈ I, ∀ v, v ∈ S i → v ∈ S j → i = j) :
    Covered d {v | ∃ i ∈ I, v ∈ S i} := by
  classical
  let := hf.fintype
  choose cs hc using fun i : I => hS i.val i.property
  refine ⟨Finset.univ.biUnion cs, ?_, ?_, ?_⟩
  · intro C hC
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hC
    exact (hc i).1 C hi
  · intro C hC D hD v hv hw
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hC
    obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hD
    have hij : i = j := Subtype.ext (hd i.val i.property j.val j.property v
      (((hc i).2.2 v).mpr ⟨C, hi, hv⟩) (((hc j).2.2 v).mpr ⟨D, hj, hw⟩))
    subst j
    exact (hc i).2.1 C hi D hj v hv hw
  · intro v
    constructor
    · rintro ⟨i, hi, hv⟩
      obtain ⟨C, hC, hCv⟩ := ((hc ⟨i, hi⟩).2.2 v).mp hv
      exact ⟨C, Finset.mem_biUnion.mpr ⟨⟨i, hi⟩, Finset.mem_univ _, hC⟩, hCv⟩
    · rintro ⟨C, hC, hCv⟩
      obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hC
      exact ⟨i.val, i.property, ((hc i).2.2 v).mpr ⟨C, hi, hCv⟩⟩

namespace Cut

open Classical in
noncomputable def trim (d : ℕ) (C : Cell) : Cell :=
  ⟨C.base, C.periods.filter (Short d)⟩

/-- On a coordinate face every discarded period must have zero coefficient. -/
theorem trim_iff (d : ℕ) (C : Cell) (x : V) :
    Short d x ∧ C.Has x ↔ Short d C.base ∧ (trim d C).Has x := by
  classical
  constructor
  · rintro ⟨hs, c, rfl⟩
    have hz (i : ℕ) (hi : d ≤ i) :
        C.base i + ∑ p ∈ C.periods, c p * p i = 0 := by
      simpa only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hs i hi
    refine ⟨fun i hi => (Nat.add_eq_zero_iff.mp (hz i hi)).1, c, ?_⟩
    apply congrArg (C.base + ·)
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro p hp hp'
    have hn : ¬ Short d p := fun h => hp' (Finset.mem_filter.mpr ⟨hp, h⟩)
    unfold Short at hn
    push Not at hn
    obtain ⟨i, hi, hpi⟩ := hn
    have hle : c p * p i ≤ ∑ q ∈ C.periods, c q * q i :=
      Finset.single_le_sum (f := fun q : V => c q * q i) (fun _ _ => Nat.zero_le _) hp
    have hmul : c p * p i = 0 := by have := hz i hi; omega
    exact ((mul_eq_zero.mp hmul).resolve_right hpi) ▸ zero_smul ℕ p
  · rintro ⟨hb, c, rfl⟩
    constructor
    · intro i hi
      rw [Pi.add_apply, show (trim d C).base i = 0 from hb i hi,
          zero_add, Finset.sum_apply]
      apply Finset.sum_eq_zero
      intro p hp
      have hs : Short d p := (Finset.mem_filter.mp hp).2
      simp [hs i hi]
    · refine ⟨fun p => if Short d p then c p else 0, ?_⟩
      simp [trim, Finset.sum_filter, ite_smul]

end Cut

theorem cover_cut {d : ℕ} {S : Set V} (hS : Covered (d+1) S) :
    Covered d {v | Short d v ∧ v ∈ S} := by
  classical
  obtain ⟨cs, hc, hd, hs⟩ := hS
  refine ⟨(cs.filter fun C => Short d C.base).image (Cut.trim d), ?_, ?_, ?_⟩
  · intro A hA
    obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨hC, hb⟩ := Finset.mem_filter.mp hC
    refine ⟨hb, ?_⟩
    intro p hp
    obtain ⟨hp, hsp⟩ := Finset.mem_filter.mp hp
    exact ⟨hsp, ((hc C hC).2 p hp).2⟩
  · intro A hA B hB x hx hy
    obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp hB
    obtain ⟨hC, hb⟩ := Finset.mem_filter.mp hC
    obtain ⟨hD, hb'⟩ := Finset.mem_filter.mp hD
    exact congrArg (Cut.trim d) (hd C hC D hD x
      ((Cut.trim_iff d C x).mpr ⟨hb, hx⟩).2 ((Cut.trim_iff d D x).mpr ⟨hb', hy⟩).2)
  · intro x
    constructor
    · rintro ⟨hx, hxs⟩
      obtain ⟨C, hC, hcx⟩ := (hs x).mp hxs
      obtain ⟨hb, h⟩ := (Cut.trim_iff d C x).mp ⟨hx, hcx⟩
      exact ⟨_, Finset.mem_image.mpr ⟨C, Finset.mem_filter.mpr ⟨hC, hb⟩, rfl⟩, h⟩
    · rintro ⟨A, hA, h⟩
      obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hA
      obtain ⟨hC, hb⟩ := Finset.mem_filter.mp hC
      obtain ⟨hx, hcx⟩ := (Cut.trim_iff d C x).mpr ⟨hb, h⟩
      exact ⟨hx, (hs x).mpr ⟨C, hC, hcx⟩⟩

end CF

namespace CF

namespace CellOps

open scoped Classical

noncomputable def combine (a b : Cell) : Cell :=
  ⟨a.base + b.base, a.periods ∪ b.periods⟩

noncomputable def weight (s : Finset V) (f : V → ℕ) (p : V) : ℕ :=
  if p ∈ s then f p else 0

lemma extend {s t : Finset V} (h : s ⊆ t) (f : V → ℕ) :
    ∑ p ∈ t, weight s f p • p = ∑ p ∈ s, f p • p := by
  have he : (∑ p ∈ t, weight s f p • p) = ∑ p ∈ s, weight s f p • p := by
    exact (Finset.sum_subset h (fun x _ hx => by simp [weight, hx])).symm
  rw [he]
  exact Finset.sum_congr rfl (fun p hp => by simp [weight, hp])

lemma together {a b : Cell} {x y : V} (hx : a.Has x) (hy : b.Has y) :
    (combine a b).Has (x+y) := by
  obtain ⟨f, rfl⟩ := hx
  obtain ⟨g, rfl⟩ := hy
  refine ⟨fun p => weight a.periods f p + weight b.periods g p, ?_⟩
  simp only [combine, add_smul, Finset.sum_add_distrib]
  rw [extend Finset.subset_union_left, extend Finset.subset_union_right]
  ac_rfl

lemma apart {a b : Cell} {v : V} (hv : (combine a b).Has v) :
    ∃ x y, a.Has x ∧ b.Has y ∧ v = x+y := by
  obtain ⟨f, rfl⟩ := hv
  let t := b.periods \ a.periods
  have ht : t ⊆ b.periods := Finset.sdiff_subset
  have he : a.periods ∪ b.periods = a.periods ∪ t := by
    ext p
    simp only [t, Finset.mem_union, Finset.mem_sdiff]
    tauto
  have hd : Disjoint a.periods t := by
    exact Finset.disjoint_left.mpr fun _ hp hq => (Finset.mem_sdiff.mp hq).2 hp
  refine ⟨_, _, ⟨f, rfl⟩, ⟨weight t f, rfl⟩, ?_⟩
  simp only [combine]
  rw [he, Finset.sum_union hd, extend ht]
  ac_rfl

lemma lone {d : ℕ} {c : Cell} (hb : Short d c.base)
    (hp : ∀ p ∈ c.periods, Short d p ∧ Sparse p) :
    Covered d {v | c.Has v} := by
  refine ⟨{c}, ?_, ?_, ?_⟩
  · simpa using And.intro hb hp
  · intro a ha b hb' x _ _
    exact (Finset.mem_singleton.mp ha).trans (Finset.mem_singleton.mp hb').symm
  · simp

end CellOps

theorem cover_add {d : ℕ} {S T : Set V} (hS : Covered d S) (hT : Covered d T)
    (hi : ∀ a ∈ S, ∀ b ∈ T, ∀ x ∈ S, ∀ y ∈ T, a+b=x+y → a=x ∧ b=y) :
    Covered d {v | ∃ a ∈ S, ∃ b ∈ T, v = a+b} := by
  classical
  obtain ⟨cs, hc, dc, ec⟩ := hS
  obtain ⟨ds, hd, dd, ed⟩ := hT
  refine ⟨(cs ×ˢ ds).image (fun p => CellOps.combine p.1 p.2), ?_, ?_, ?_⟩
  · intro c h
    obtain ⟨⟨a,b⟩, hab, rfl⟩ := Finset.mem_image.mp h
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
    constructor
    · intro i hi
      change a.base i + b.base i = 0
      rw [(hc a ha).1 i hi, (hd b hb).1 i hi, add_zero]
    · intro p hp
      rcases Finset.mem_union.mp hp with h' | h'
      · exact (hc a ha).2 p h'
      · exact (hd b hb).2 p h'
  · intro c h c' h' v hv hv'
    obtain ⟨⟨a,b⟩, hab, rfl⟩ := Finset.mem_image.mp h
    obtain ⟨⟨x,y⟩, hxy, rfl⟩ := Finset.mem_image.mp h'
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
    obtain ⟨hx, hy⟩ := Finset.mem_product.mp hxy
    obtain ⟨s,t,hs,ht,he⟩ := CellOps.apart hv
    obtain ⟨s',t',hs',ht',he'⟩ := CellOps.apart hv'
    obtain ⟨rfl, rfl⟩ := hi s ((ec _).mpr ⟨a,ha,hs⟩) t ((ed _).mpr ⟨b,hb,ht⟩)
      s' ((ec _).mpr ⟨x,hx,hs'⟩) t' ((ed _).mpr ⟨y,hy,ht'⟩) (he.symm.trans he')
    exact congrArg₂ CellOps.combine (dc a ha x hx s hs hs') (dd b hb y hy t ht ht')
  · intro v
    constructor
    · rintro ⟨s,hs,t,ht,rfl⟩
      obtain ⟨a,ha,hsa⟩ := (ec _).mp hs
      obtain ⟨b,hb,htb⟩ := (ed _).mp ht
      exact ⟨CellOps.combine a b, Finset.mem_image.mpr ⟨(a,b),
        Finset.mem_product.mpr ⟨ha,hb⟩, rfl⟩, CellOps.together hsa htb⟩
    · rintro ⟨c,h,hv⟩
      obtain ⟨⟨a,b⟩, hab, rfl⟩ := Finset.mem_image.mp h
      obtain ⟨ha,hb⟩ := Finset.mem_product.mp hab
      obtain ⟨s,t,hs,ht,he⟩ := CellOps.apart hv
      exact ⟨s, (ec _).mpr ⟨a,ha,hs⟩, t, (ed _).mpr ⟨b,hb,ht⟩, he⟩

theorem cover_loop {d : ℕ} {S : Set V} {p : V} (hS : Covered d S)
    (hp : Short d p) (hsp : Sparse p)
    (hi : ∀ a ∈ S, ∀ x ∈ S, ∀ m n : ℕ, a + m • p = x + n • p → a=x) :
    Covered d {v | ∃ a ∈ S, ∃ n : ℕ, v = a + n • p} := by
  classical
  let c : Cell := ⟨0, {p}⟩
  have hr : Covered d {v | c.Has v} :=
    CellOps.lone (fun _ _ => rfl) (by simpa [c] using And.intro hp hsp)
  have he : ∀ v, c.Has v ↔ ∃ m : ℕ, v = m • p := by
    intro v
    constructor
    · rintro ⟨f,rfl⟩
      exact ⟨f p, by simp [c]⟩
    · rintro ⟨m,rfl⟩
      exact ⟨fun _ => m, by simp [c]⟩
  have hm : ∀ a ∈ S, ∀ b ∈ {v | c.Has v}, ∀ x ∈ S,
      ∀ y ∈ {v | c.Has v}, a+b=x+y → a=x ∧ b=y := by
    intro a ha b hb x hx y hy h
    obtain ⟨m, rfl⟩ := (he b).mp hb
    obtain ⟨n, rfl⟩ := (he y).mp hy
    obtain rfl := hi a ha x hx m n h
    exact ⟨rfl, add_left_cancel h⟩
  have heq : {v | ∃ a ∈ S, ∃ n : ℕ, v = a + n • p} =
      {v | ∃ a ∈ S, ∃ b ∈ {u | c.Has u}, v = a+b} := by
    ext v
    constructor
    · rintro ⟨a,ha,n,rfl⟩
      exact ⟨a,ha,n • p,(he _).mpr ⟨n,rfl⟩,rfl⟩
    · rintro ⟨a,ha,b,hb,rfl⟩
      obtain ⟨n,rfl⟩ := (he b).mp hb
      exact ⟨a,ha,n,rfl⟩
  rw [heq]
  exact cover_add hS hr hm

theorem cover_single {d : ℕ} {x : V} (hx : Short d x) : Covered d {x} := by
  let c : Cell := ⟨x, ∅⟩
  have hc : Covered d {v | c.Has v} := CellOps.lone hx (by simp [c])
  have h : {v | c.Has v} = {x} := by
    ext v
    simp [Cell.Has, c]
  rw [← h]
  exact hc

end CF

namespace CF

variable {g : ContextFreeGrammar Bool}

private theorem branch_count {k : Key g} {t : Tree g} (h : t.key = k) :
    t.word.count true = k.2 := congrArg Prod.snd h

private theorem branch_terminal (A : Set (Key g))
    (s : List (Symbol Bool g.NT)) (b : Bool) (n i d : ℕ) (hd : i+n < d)
    (hu : Unamb (roots A (.terminal b :: s, n)))
    (ih : ∀ (l : Key g) (j : ℕ), j + l.2 < d → Unamb (forest A l) →
      Covered d (spec j (forest A l))) :
    Covered d (spec i (roots A (.terminal b :: s, n))) := by
  let r := [b].count true
  let T := forest A (s, n-r)
  have dec {t : Tree g} (h : t ∈ roots A (.terminal b :: s, n)) :
      ∃ u ∈ T, t = .term b u ∧ r ≤ n := by
    obtain ⟨he,hb⟩ := h
    cases t with
    | nil => simp [Tree.key, Tree.src] at he
    | node => simp [Tree.key, Tree.src] at he
    | term b' u =>
      have hs : b' = b ∧ u.src = s := by
        simpa [Tree.key, Tree.src] using congrArg Prod.fst he
      have hbb := hs.1
      subst b'
      have hh : r + u.word.count true = n := by
        simpa only [List.count_append] using
          (show ([b] ++ u.word).count true = n from branch_count he)
      exact ⟨u, ⟨Prod.ext hs.2 (show u.word.count true = n - r by omega), hb⟩, rfl, by omega⟩
  by_cases hr : r ≤ n
  · have build (u : Tree g) (h : u ∈ T) : Tree.term b u ∈ roots A (.terminal b :: s, n) := by
      have h1 : u.src = s := congrArg Prod.fst h.1
      have h2 : u.word.count true = n-r := branch_count h.1
      refine ⟨Prod.ext (congrArg (List.cons (Symbol.terminal b : Symbol Bool g.NT)) h1) ?_, h.2⟩
      change ([b] ++ u.word).count true = n
      rw [List.count_append, h2]
      change r + (n-r) = n
      omega
    have ut : Unamb T := by
      intro u h v k e
      exact (Tree.term.inj (hu (build u h) (build v k) (congrArg (List.cons b) e))).2
    have ht : Covered d (spec (i+r) T) :=
      ih (s, n-r) (i+r) (show i+r+(n-r) < d by omega) ut
    have hx : Short d (vec i [b]) := by
      intro a ha
      exact vec_bounds i [b] a (Or.inr (show i+r < a by omega))
    have heq : spec i (roots A (.terminal b :: s, n)) =
        {z | ∃ x ∈ ({vec i [b]} : Set V), ∃ y ∈ spec (i+r) T, z = x + y} := by
      ext z
      constructor
      · rintro ⟨t,ht',rfl⟩
        obtain ⟨u,h,rfl,_⟩ := dec ht'
        exact ⟨_,rfl,_,⟨u,h,rfl⟩,vec_append i [b] u.word⟩
      rintro ⟨_,rfl,_,⟨u,h,rfl⟩,rfl⟩
      exact ⟨_,build u h,vec_append i [b] u.word⟩
    rw [heq]
    apply cover_add (cover_single hx) ht
    rintro _ rfl y _ _ rfl z _ he
    exact ⟨rfl,add_left_cancel he⟩
  · have ht : spec i (roots A (.terminal b :: s, n)) = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      rintro _ ⟨t,h,_⟩
      obtain ⟨_,_,_,h'⟩ := dec h
      exact hr h'
    rw [ht]
    exact cover_empty d

private theorem branch_node (A : Set (Key g))
    (s : List (Symbol Bool g.NT)) (a : g.NT) (n i d : ℕ) (hd : i+n < d)
    (hu : Unamb (roots A (.nonterminal a :: s, n)))
    (ih : ∀ (l : Key g) (j : ℕ), j + l.2 < d → Unamb (forest A l) →
      Covered d (spec j (forest A l))) :
    Covered d (spec i (roots A (.nonterminal a :: s, n))) := by
  classical
  let J := {r : ↥g.rules // r.val.input = a} × Fin (n+1)
  let L (p : J) := forest A (p.1.val.val.output, p.2.val)
  let R (p : J) := forest A (s, n-p.2.val)
  let B (p : J) := {z | ∃ x ∈ spec i (L p), ∃ y ∈ spec (i+p.2.val) (R p), z = x+y}
  have build {p : J} {l t : Tree g} (hl : l ∈ L p) (ht : t ∈ R p) :
      Tree.node p.1.val l t ∈ roots A (.nonterminal a :: s, n) := by
    have hl' : l.src = p.1.val.val.output := congrArg Prod.fst hl.1
    have ht' : t.src = s := congrArg Prod.fst ht.1
    refine ⟨Prod.ext ?_ ?_, hl', hl.2, ht.2⟩
    · change .nonterminal p.1.val.val.input :: t.src = .nonterminal a :: s
      rw [p.1.property, ht']
    · change (l.word ++ t.word).count true = n
      rw [List.count_append, branch_count hl.1, branch_count ht.1]
      change p.2.val + (n-p.2.val) = n
      omega
  have app {p : J} {l : Tree g} (hl : l ∈ L p) (t : Tree g) :
      vec i (Tree.node p.1.val l t).word = vec i l.word + vec (i+p.2.val) t.word := by
    rw [Tree.word, vec_append, branch_count hl.1]
  have unique {p q : J} {l t u v : Tree g}
      (hl : l ∈ L p) (ht : t ∈ R p) (hu' : u ∈ L q) (hv : v ∈ R q)
      (he : vec i l.word + vec (i+p.2.val) t.word =
        vec i u.word + vec (i+q.2.val) v.word) :
      p = q ∧ l = u ∧ t = v := by
    rw [← app hl t, ← app hu' v] at he
    have H := build hl ht
    have K := build hu' hv
    have hw := vec_inj ((branch_count H.1).trans (branch_count K.1).symm) he
    obtain ⟨heq, rfl, rfl⟩ := Tree.node.inj (hu H K hw)
    exact ⟨Prod.ext (Subtype.ext heq)
      (Fin.ext ((branch_count hl.1).symm.trans (branch_count hu'.1))), rfl, rfl⟩
  have heq : spec i (roots A (.nonterminal a :: s, n)) =
      {z | ∃ p ∈ (Set.univ : Set J), z ∈ B p} := by
    ext z
    constructor
    · rintro ⟨t,⟨he,hb⟩,rfl⟩
      cases t with
      | nil => simp [Tree.key, Tree.src] at he
      | term => simp [Tree.key, Tree.src] at he
      | node r l t =>
        have hs : r.val.input = a ∧ t.src = s := by
          simpa [Tree.key, Tree.src] using congrArg Prod.fst he
        have hh : l.word.count true + t.word.count true = n := by
          simpa only [Tree.word,List.count_append] using branch_count he
        let p : J := (⟨r, hs.1⟩, ⟨l.word.count true, by omega⟩)
        have hl : l ∈ L p := ⟨Prod.ext hb.1 rfl,hb.2.1⟩
        have ht : t ∈ R p := ⟨Prod.ext hs.2
          (show t.word.count true = n-l.word.count true by omega), hb.2.2⟩
        exact ⟨p,Set.mem_univ _,_,⟨l,hl,rfl⟩,_,⟨t,ht,rfl⟩,app hl t⟩
    rintro ⟨p,_,_,⟨l,hl,rfl⟩,_,⟨t,ht,rfl⟩,rfl⟩
    exact ⟨_,build hl ht,app hl t⟩
  rw [heq]
  apply cover_union _ (Set.toFinite _) B
  · intro p _
    by_cases h : (B p).Nonempty
    · obtain ⟨_,_,⟨l,hl,rfl⟩,_,⟨t,ht,rfl⟩,_⟩ := h
      have ul : Unamb (L p) := by
        intro x hx y hy e
        exact (unique hx ht hy ht (by rw [e])).2.1
      have ur : Unamb (R p) := by
        intro x hx y hy e
        exact (unique hl hx hl hy (by rw [e])).2.2
      have cl := ih (p.1.val.val.output,p.2.val) i (show i + p.2.val < d by omega) ul
      have cr := ih (s,n-p.2.val) (i+p.2.val)
        (show i+p.2.val + (n-p.2.val) < d by omega) ur
      apply cover_add cl cr
      rintro _ ⟨l',hl',rfl⟩ _ ⟨t',ht',rfl⟩ _ ⟨u,hu',rfl⟩ _ ⟨v,hv,rfl⟩ e
      obtain ⟨_,rfl,rfl⟩ := unique (p := p) (q := p) hl' ht' hu' hv e
      exact ⟨rfl,rfl⟩
    · rw [Set.not_nonempty_iff_eq_empty.mp h]
      exact cover_empty d
  · rintro p _ q _ z ⟨_,⟨l,hl,rfl⟩,_,⟨t,ht,rfl⟩,e⟩ ⟨_,⟨u,hu',rfl⟩,_,⟨v,hv,rfl⟩,e'⟩
    exact (unique hl ht hu' hv (e.symm.trans e')).1

theorem cover_roots (A : Set (Key g)) (k : Key g) (i d : ℕ) (hd : i + k.2 < d)
    (hu : Unamb (roots A k)) (ih : ∀ (l : Key g) (j : ℕ), j + l.2 < d →
      Unamb (forest A l) → Covered d (spec j (forest A l))) :
    Covered d (spec i (roots A k)) := by
  rcases k with ⟨(_ | ⟨(b | a), s⟩), n⟩
  · by_cases h : (roots A ([],n)).Nonempty
    · have h0 : spec i (roots A ([],n)) = {(0 : V)} := by
        ext z
        constructor
        · rintro ⟨t,⟨he,_⟩,rfl⟩
          cases t with
          | nil => rfl
          | term => simp [Tree.key, Tree.src] at he
          | node => simp [Tree.key, Tree.src] at he
        rintro rfl
        obtain ⟨t,he,hb⟩ := h
        refine ⟨t,⟨he,hb⟩,?_⟩
        cases t with
        | nil => rfl
        | term => simp [Tree.key, Tree.src] at he
        | node => simp [Tree.key, Tree.src] at he
      rw [h0]
      exact cover_single (fun _ _ => rfl)
    · rw [Set.not_nonempty_iff_eq_empty.mp h]
      simpa [spec] using cover_empty d
  · exact branch_terminal _ _ _ _ _ _ hd hu ih
  · exact branch_node _ _ _ _ _ _ hd hu ih

end CF

namespace CF

variable {g : ContextFreeGrammar Bool}

theorem plug_change (A : Set (Key g)) (k : Key g) (C : Ctx g) {t u : Tree g}
    (ht : t ∈ forest A k) (hu : u ∈ forest A k) (hc : (C.plug t).OK A) :
    (C.plug u).OK A ∧ (C.plug u).key = (C.plug t).key := by
  induction C with
  | hole => exact ⟨hu.2, hu.1.trans ht.1.symm⟩
  | term b c ih =>
    simp only [Ctx.plug, Tree.OK] at hc ⊢
    obtain ⟨hok, hkey⟩ := ih hc.2
    have hsrc : (c.plug u).src = (c.plug t).src := congrArg Prod.fst hkey
    have hcnt : (c.plug u).word.count true = (c.plug t).word.count true :=
      congrArg Prod.snd hkey
    have he : (Tree.term b (c.plug u)).key = (Tree.term b (c.plug t)).key := by
      simp only [Tree.key, Tree.src, Tree.word, List.count_cons, hsrc, hcnt]
    exact ⟨⟨he.symm ▸ hc.1, hok⟩, he⟩
  | left r c s ih =>
    simp only [Ctx.plug, Tree.OK] at hc ⊢
    obtain ⟨hok, hkey⟩ := ih hc.2.2.1
    have hsrc : (c.plug u).src = (c.plug t).src := congrArg Prod.fst hkey
    have hcnt : (c.plug u).word.count true = (c.plug t).word.count true :=
      congrArg Prod.snd hkey
    have he : (Tree.node r (c.plug u) s).key = (Tree.node r (c.plug t) s).key := by
      simp only [Tree.key, Tree.src, Tree.word, List.count_append, hcnt]
    exact ⟨⟨he.symm ▸ hc.1, hsrc.trans hc.2.1, hok, hc.2.2.2⟩, he⟩
  | right r s c ih =>
    simp only [Ctx.plug, Tree.OK] at hc ⊢
    obtain ⟨hok, hkey⟩ := ih hc.2.2.2
    have hsrc : (c.plug u).src = (c.plug t).src := congrArg Prod.fst hkey
    have hcnt : (c.plug u).word.count true = (c.plug t).word.count true :=
      congrArg Prod.snd hkey
    have he : (Tree.node r s (c.plug u)).key = (Tree.node r s (c.plug t)).key := by
      simp only [Tree.key, Tree.src, Tree.word, List.count_append, hsrc, hcnt]
    exact ⟨⟨he.symm ▸ hc.1, hc.2.1, hc.2.2.1, hok⟩, he⟩

theorem ok_mono {A B : Set (Key g)} (h : A ⊆ B) {t : Tree g} (ht : t.OK A) : t.OK B := by
  induction t with
  | nil => exact h ht
  | term _ _ ih => exact ⟨h ht.1, ih ht.2⟩
  | node _ _ _ il ir => exact ⟨h ht.1, ht.2.1, il ht.2.2.1, ir ht.2.2.2⟩

theorem roots_subset (A : Set (Key g)) (k : Key g) (hk : k ∈ A) :
    roots (A \ {k}) k ⊆ forest A k := by
  intro t ht
  refine ⟨ht.1, (Tree.ok_iff A t).mpr ⟨ht.1.symm ▸ hk, ?_⟩⟩
  have hs : A \ {k} ⊆ A := Set.sdiff_subset
  have hb := ht.2
  cases t with
  | nil => trivial
  | term _ _ => exact ok_mono hs hb
  | node _ _ _ => exact ⟨hb.1, ok_mono hs hb.2.1, ok_mono hs hb.2.2⟩

theorem plug_ok_below {A : Set (Key g)} (C : Ctx g) {t : Tree g}
    (h : (C.plug t).OK A) : t.OK A := by
  induction C with
  | hole => exact h
  | term _ _ ih => exact ih h.2
  | left _ _ _ ih => exact ih h.2.2.1
  | right _ _ _ ih => exact ih h.2.2.2

private theorem find_key_below (A : Set (Key g)) (k : Key g) (t : Tree g)
    (ht : t.OK A) (hn : ¬t.OK (A \ {k})) :
    ∃ (C : Ctx g) (s : Tree g), s ∈ forest A k ∧ t = C.plug s := by
  induction t with
  | nil =>
    by_cases hk : (Tree.nil : Tree g).key = k
    · exact ⟨.hole, .nil, ⟨hk, ht⟩, rfl⟩
    exact (hn ⟨ht, hk⟩).elim
  | term b t ih =>
    by_cases hk : (Tree.term b t).key = k
    · exact ⟨.hole, _, ⟨hk, ht⟩, rfl⟩
    obtain ⟨c, s, hs, rfl⟩ := ih ht.2 (fun h => hn ⟨⟨ht.1, hk⟩, h⟩)
    exact ⟨.term b c, s, hs, rfl⟩
  | node r l t il ir =>
    by_cases hk : (Tree.node r l t).key = k
    · exact ⟨.hole, _, ⟨hk, ht⟩, rfl⟩
    by_cases hl : l.OK (A \ {k})
    · obtain ⟨c, s, hs, rfl⟩ :=
        ir ht.2.2.2 (fun h => hn ⟨⟨ht.1, hk⟩, ht.2.1, hl, h⟩)
      exact ⟨.right r l c, s, hs, rfl⟩
    · obtain ⟨c, s, hs, rfl⟩ := il ht.2.2.1 hl
      exact ⟨.left r c t, s, hs, rfl⟩

theorem returns_iff (A : Set (Key g)) (k : Key g) (t : Tree g) (ht : t ∈ forest A k) :
    t ∉ roots (A \ {k}) k ↔
    ∃ (C : Ctx g) (s : Tree g), 0 < C.depth ∧ s ∈ forest A k ∧ t = C.plug s := by
  constructor
  · intro hn
    have hb : ¬t.Body (A \ {k}) := fun h => hn ⟨ht.1, h⟩
    have ho := ht.2
    cases t with
    | nil => exact (hb trivial).elim
    | term b t =>
      obtain ⟨c, s, hs, rfl⟩ := find_key_below A k t ho.2 hb
      exact ⟨.term b c, s, Nat.succ_pos _, hs, rfl⟩
    | node r l t =>
      by_cases hl : l.OK (A \ {k})
      · obtain ⟨c, s, hs, rfl⟩ :=
          find_key_below A k t ho.2.2.2 (fun h => hb ⟨ho.2.1, hl, h⟩)
        exact ⟨.right r l c, s, Nat.succ_pos _, hs, rfl⟩
      · obtain ⟨c, s, hs, rfl⟩ := find_key_below A k l ho.2.2.1 hl
        exact ⟨.left r c t, s, Nat.succ_pos _, hs, rfl⟩
  · rintro ⟨C, s, hd, hs, rfl⟩ hr
    have hb := hr.2
    have ho : s.OK (A \ {k}) := by
      cases C with
      | hole => exact False.elim (Nat.lt_irrefl 0 hd)
      | term _ c => exact plug_ok_below c hb
      | left _ c _ => exact plug_ok_below c hb.2.1
      | right _ _ c => exact plug_ok_below c hb.2.2
    exact ((Tree.ok_iff _ s).mp ho).1.2 hs.1

end CF

namespace CF

variable {g : ContextFreeGrammar Bool}

/-- A return to the same key adds no separators, so only the two end runs can grow. -/
def Loop (A : Set (Key g)) (k : Key g) (C : Ctx g) : Prop :=
  0 < C.depth ∧ ∃ t ∈ forest A k, C.plug t ∈ forest A k

theorem Ctx.word_form (C : Ctx g) :
    ∃ l r : List Bool, ∀ t, (C.plug t).word = l ++ t.word ++ r := by
  induction C with
  | hole => exact ⟨[], [], fun t => by simp [Ctx.plug]⟩
  | term b C ih =>
    obtain ⟨l,r,h⟩ := ih
    exact ⟨b::l,r,fun t => by simp [Ctx.plug, Tree.word, h]⟩
  | left a C s ih =>
    obtain ⟨l,r,h⟩ := ih
    exact ⟨l,r ++ s.word,fun t => by simp [Ctx.plug, Tree.word, h]⟩
  | right a s C ih =>
    obtain ⟨l,r,h⟩ := ih
    exact ⟨s.word ++ l,r,fun t => by simp [Ctx.plug, Tree.word, h]⟩

theorem forest_count {A : Set (Key g)} {k : Key g} {t : Tree g} (ht : t ∈ forest A k) :
    t.word.count true = k.2 :=
  congrArg Prod.snd ht.1

theorem Loop.incr {A : Set (Key g)} {k : Key g} {C : Ctx g} (hc : Loop A k C)
    (i d : ℕ) (hd : i + k.2 < d) :
    ∃ p : V, Short d p ∧ Sparse p ∧
      ∀ t ∈ forest A k, vec i (C.plug t).word = vec i t.word + p := by
  obtain ⟨l,r,hw⟩ := C.word_form
  obtain ⟨s,hs,hcs⟩ := hc.2
  have h := forest_count hcs
  rw [hw, List.count_append, List.count_append, forest_count hs] at h
  have hl : l.count true = 0 := by omega
  have hr : r.count true = 0 := by omega
  refine ⟨vec i l + vec (i + k.2) r, ?_, ?_, ?_⟩
  · intro a ha
    simp only [Pi.add_apply, vec_bounds i l a (by omega),
      vec_bounds (i + k.2) r a (by omega), zero_add]
  · refine ⟨i,i+k.2,?_⟩
    intro a ha hb
    simp only [Pi.add_apply, vec_bounds i l a (by omega),
      vec_bounds (i + k.2) r a (by omega), zero_add]
  · intro t ht
    rw [hw, vec_append, vec_append, List.count_append, hl, forest_count ht, zero_add,
      add_zero, add_comm (vec i l) (vec i t.word), add_assoc]

theorem forest_inj {A : Set (Key g)} {k : Key g} (hu : Unamb (forest A k)) (i : ℕ)
    {t u : Tree g} (ht : t ∈ forest A k) (hs : u ∈ forest A k)
    (he : vec i t.word = vec i u.word) : t = u :=
  hu ht hs (vec_inj ((forest_count ht).trans (forest_count hs).symm) he)

end CF

namespace CF

variable {g : ContextFreeGrammar Bool}
variable {A : Set (Key g)} {k : Key g} {C D : Ctx g}

theorem Loop.act (hc : Loop A k C) {s : Tree g} (hs : s ∈ forest A k) :
    C.plug s ∈ forest A k := by
  obtain ⟨t,ht,hct⟩ := hc.2
  obtain ⟨h₁,h₂⟩ := plug_change A k C ht hs hct.2
  exact ⟨h₂.trans hct.1, h₁⟩

/-- Both placements of two return contexts have identical run lengths.
Unambiguity identifies the parse trees, not just their terminal words. -/
theorem Loop.commute (hu : Unamb (forest A k)) (hc : Loop A k C) (hd : Loop A k D)
    {s : Tree g} (hs : s ∈ forest A k) :
    C.plug (D.plug s) = D.plug (C.plug s) := by
  obtain ⟨p,_,_,hp⟩ := hc.incr 0 (k.2+1) (by omega)
  obtain ⟨q,_,_,hq⟩ := hd.incr 0 (k.2+1) (by omega)
  apply forest_inj hu 0 (hc.act (hd.act hs)) (hd.act (hc.act hs))
  rw [hp _ (hd.act hs), hq _ (hc.act hs), hp s hs, hq s hs, add_right_comm]

/-- Any return begins with a shortest return. Removing that prefix leaves
a valid tree of the same key because the two contexts commute. -/
theorem strip_loop (hu : Unamb (forest A k)) (hc : Loop A k C)
    (hmin : ∀ D, Loop A k D → C.depth ≤ D.depth) (s : Tree g)
    (hs : s ∈ forest A k) (hr : s ∉ roots (A \ {k}) k) :
    ∃ t ∈ forest A k, s = C.plug t := by
  obtain ⟨D,u,hd,hu',rfl⟩ := (returns_iff A k s hs).mp hr
  have hD : Loop A k D := ⟨hd,u,hu',hs⟩
  have he := Loop.commute hu hc hD hu'
  obtain ⟨E,rfl⟩ := ctx_nested he (hmin D hD)
  rw [Ctx.plug_comp C E (C.plug u)] at he
  have hr' : E.plug (C.plug u) ∈ forest A k := (C.plug_inj he) ▸ hs
  obtain ⟨h₁,h₂⟩ := plug_change A k E (hc.act hu') hu' hr'.2
  exact ⟨E.plug u, ⟨h₂.trans hr'.1,h₁⟩, C.plug_comp E u⟩

theorem Loop.repeat_mem (hc : Loop A k C) {t : Tree g} (ht : t ∈ forest A k) (m : ℕ) :
    C.plug^[m] t ∈ forest A k := by
  induction m with
  | zero => exact ht
  | succ m ih => rw [Function.iterate_succ_apply']; exact hc.act ih

theorem exit_exists (hu : Unamb (forest A k)) (hc : Loop A k C)
    (hmin : ∀ D, Loop A k D → C.depth ≤ D.depth)
    (s : Tree g) (hs : s ∈ forest A k) :
    ∃ t ∈ roots (A \ {k}) k, ∃ n : ℕ, s = C.plug^[n] t := by
  by_cases hr : s ∈ roots (A \ {k}) k
  · exact ⟨s,hr,0,rfl⟩
  obtain ⟨u,hu',hstr⟩ := strip_loop hu hc hmin s hs hr
  obtain ⟨t,ht,n,rfl⟩ := exit_exists hu hc hmin u hu'
  exact ⟨t,ht,n+1,hstr.trans (Function.iterate_succ_apply' C.plug n t).symm⟩
termination_by s.nodeCount
decreasing_by rw [hstr]; exact depth_smaller C u hc.1

theorem exit_unique (hk : k ∈ A) (hc : Loop A k C)
    {t u : Tree g} (ht : t ∈ roots (A \ {k}) k) (hs : u ∈ roots (A \ {k}) k)
    {m n : ℕ} (he : C.plug^[m] t = C.plug^[n] u) : t = u := by
  have hnr : ∀ v ∈ roots (A \ {k}) k, ∀ w ∈ forest A k, v ≠ C.plug w := by
    intro v hv w hw heq
    exact (returns_iff A k v (roots_subset A k hk hv)).mpr ⟨C,w,hc.1,hw,heq⟩ hv
  induction m generalizing n with
  | zero =>
    cases n with
    | zero => exact he
    | succ n =>
      rw [Function.iterate_succ_apply'] at he
      exact False.elim (hnr t ht _ (hc.repeat_mem (roots_subset A k hk hs) n) he)
  | succ m ih =>
    rw [Function.iterate_succ_apply'] at he
    cases n with
    | zero => exact False.elim (hnr u hs _ (hc.repeat_mem (roots_subset A k hk ht) m) he.symm)
    | succ n =>
      rw [Function.iterate_succ_apply' C.plug n] at he
      exact ih (C.plug_inj he)

theorem sweep {d i : ℕ} (hk : k ∈ A) (hd : i + k.2 < d) (hu : Unamb (forest A k))
    (hr : Covered d (spec i (roots (A \ {k}) k))) : Covered d (spec i (forest A k)) := by
  classical
  by_cases hex : ∃ n, ∃ C, Loop A k C ∧ C.depth = n
  · obtain ⟨C,hc,hdep⟩ := Nat.find_spec hex
    have hmin : ∀ D, Loop A k D → C.depth ≤ D.depth :=
      fun D hD => hdep.trans_le (Nat.find_min' hex ⟨D,hD,rfl⟩)
    obtain ⟨p,hp,hsp,hv⟩ := hc.incr i d hd
    have hi : ∀ t ∈ roots (A \ {k}) k, ∀ n : ℕ,
        vec i (C.plug^[n] t).word = vec i t.word + n • p := by
      intro t ht n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Function.iterate_succ_apply', hv _ (hc.repeat_mem (roots_subset A k hk ht) n),
          ih, succ_nsmul, add_assoc]
    have he : spec i (forest A k) =
        {v | ∃ a ∈ spec i (roots (A \ {k}) k), ∃ n : ℕ, v = a + n • p} := by
      ext v
      constructor
      · rintro ⟨s,hs,rfl⟩
        obtain ⟨t,ht,n,rfl⟩ := exit_exists hu hc hmin s hs
        exact ⟨_,⟨t,ht,rfl⟩,n,hi t ht n⟩
      · rintro ⟨a,⟨t,ht,rfl⟩,n,rfl⟩
        exact ⟨_,hc.repeat_mem (roots_subset A k hk ht) n,hi t ht n⟩
    rw [he]
    apply cover_loop hr hp hsp
    rintro _ ⟨t,ht,rfl⟩ _ ⟨u,hs,rfl⟩ m n heq
    have hs' := hc.repeat_mem (roots_subset A k hk hs) n
    have ht' := hc.repeat_mem (roots_subset A k hk ht) m
    have he' := forest_inj hu i ht' hs' ((hi t ht m).trans (heq.trans (hi u hs n).symm))
    rw [exit_unique hk hc ht hs he']
  · have he : forest A k = roots (A \ {k}) k := by
      apply Set.Subset.antisymm _ (roots_subset A k hk)
      intro t ht
      by_contra hn
      obtain ⟨C,u,hd',hu',rfl⟩ := (returns_iff _ _ _ ht).mp hn
      exact hex ⟨_,C,⟨hd',u,hu',ht⟩,rfl⟩
    rw [he]
    exact hr

end CF

namespace CF

/-- Eliminate a key by separating first exits from repetitions of a shortest
return, and then recurse with that key forbidden in the children. -/
theorem cover_forest {g : ContextFreeGrammar Bool} (A : Set (Key g)) (hf : A.Finite)
    (k : Key g) (i d : ℕ) (hd : i + k.2 < d) (hu : Unamb (forest A k)) :
    Covered d (spec i (forest A k)) := by
  by_cases hk : k ∈ A
  · apply sweep hk hd hu
    have hsub := roots_subset A k hk
    apply cover_roots (A \ {k}) k i d hd (fun _ ha _ hb => hu (hsub ha) (hsub hb))
    intro l j hj hj'
    exact cover_forest (A \ {k}) (hf.sdiff) l j d hj hj'
  · have he : forest A k = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro t ht
      exact hk (ht.1 ▸ ((Tree.ok_iff A t).mp ht.2).1)
    rw [he]
    simpa [spec] using cover_empty d
termination_by A.ncard
decreasing_by exact Set.ncard_lt_ncard (Set.sdiff_singleton_ssubset.mpr hk) hf

end CF

namespace CF
/-! The intersection argument uses three nearby points. The centre is (N,N,N);
the target raises its middle coordinate by m and violates both equalities.
In a cell containing the centre, take a period p with positive middle coordinate
and a large coefficient. Subtract m / p₁ copies of p from the target. This pivot
point lies on one of the equality planes because p has at most two entries.

A cell at the pivot point has two independent periods u and v with large
coefficients. If p is in their span, we can move to the target within this
cell. Otherwise the plane through the pivot point parallel to u,v intersects
the line through the centre parallel to p. Both cells contain the intersection
point, so disjointness forces them to coincide. We then reach the target by
adding copies of p to the pivot point. We first choose m to clear all possible
denominators, then N to provide the required coefficient bounds. -/
namespace PlaneArg
open Filter

def δ (i : ℕ) : ℤ := if i = 1 then 1 else 0

def Pivot (u v : V) : Prop :=
  0 < u 1 ∧ ∃ j : ℕ, (j = 0 ∨ j = 2) ∧ u j = 0 ∧ 0 < v j

-- Eliminate the middle coordinate and one endpoint over the integers.
-- The remaining coordinate gives a linear functional R vanishing on u and v.
private theorem plane (p u v : V) (h : Pivot u v) :
    ∃ D a b c : ℤ, D ≠ 0 ∧
      ((∀ i, i < 3 → D * p i = b * u i + c * v i) ∨
       (∀ i, i < 3 → D * (p 1 * δ i) = a * p i - (b * u i + c * v i))) := by
  obtain ⟨hu,j,hj,huj,hvj⟩ := h
  obtain ⟨k,hk⟩ : ∃ k : ℕ, (j = 0 ∧ k = 2) ∨ (j = 2 ∧ k = 0) := by
    rcases hj with rfl | rfl
    · exact ⟨2, Or.inl ⟨rfl,rfl⟩⟩
    · exact ⟨0, Or.inr ⟨rfl,rfl⟩⟩
  let H : ℤ := (u 1 : ℤ) * v j
  let A (x : ℕ → ℤ) := x 1 * v j - x j * v 1
  let B (x : ℕ → ℤ) := x j * u 1
  let R (x : ℕ → ℤ) := H * x k - (A x * u k + B x * v k)
  have hH : H ≠ 0 := by unfold H; positivity
  have split (x : ℕ → ℤ) (i : ℕ) (hi : i < 3) :
      H * x i = A x * u i + B x * v i + R x * (if i = k then 1 else 0) := by
    by_cases e : i = k
    · rw [if_pos e, e]; unfold R; ring
    rw [if_neg e]
    have h' : i = 1 ∨ i = j := by omega
    rcases h' with rfl | rfl
    · unfold H A B; ring
    · unfold H A B; rw [huj]; push_cast; ring
  let P (i : ℕ) : ℤ := p i
  let E (i : ℕ) : ℤ := p 1 * δ i
  by_cases z : R P = 0
  · refine ⟨H, 0, A P, B P, hH, Or.inl ?_⟩
    intro i hi
    simpa only [z, zero_mul, add_zero, P] using split P i hi
  refine ⟨H * R P, H * R E, R E * A P - R P * A E, R E * B P - R P * B E,
    mul_ne_zero hH z, Or.inr ?_⟩
  intro i hi
  change H * R P * E i = H * R E * P i - _
  linear_combination R P * split E i hi - R E * split P i hi

def Can (m k : ℕ) (p u v : V) : Prop :=
  0 < p 1 → Pivot u v →
    ∃ a b c : ℤ, -(k : ℤ) ≤ a ∧ -(k : ℤ) ≤ b ∧ -(k : ℤ) ≤ c ∧
      ((∀ i, i < 3 → (↑(m / p 1) : ℤ) * p i = b * u i + c * v i) ∨
       (∀ i, i < 3 → (m : ℤ) * δ i = a * p i - (b * u i + c * v i)))

private theorem ev_can (p u v : V) :
    ∀ᶠ t : ℕ in atTop, ∀ᶠ k : ℕ in atTop, Can t.factorial k p u v := by
  by_cases h : 0 < p 1 ∧ Pivot u v
  case neg =>
    exact Eventually.of_forall fun _ => Eventually.of_forall fun _ hp huv =>
      (h ⟨hp,huv⟩).elim
  obtain ⟨hp,huv⟩ := h
  obtain ⟨D,a,b,c,hD,he⟩ := plane p u v huv
  filter_upwards [eventually_ge_atTop (p 1 * D.natAbs)] with t ht
  have hd := Nat.dvd_factorial (Nat.mul_pos hp (Int.natAbs_pos.mpr hD)) ht
  obtain ⟨r,hr⟩ := hd
  obtain ⟨z,hz⟩ : D ∣ (↑(t.factorial / p 1) : ℤ) := by
    rw [← Int.natAbs_dvd, Int.ofNat_dvd, hr, mul_assoc, Nat.mul_div_cancel_left _ hp]
    exact dvd_mul_right _ _
  have ht' : (t.factorial : ℤ) = p 1 * (D * z) := by
    rw [← hz, ← Nat.cast_mul]
    congr 1
    rw [hr, mul_assoc, Nat.mul_div_cancel_left _ hp]
  filter_upwards [eventually_ge_atTop ((a*z).natAbs + (b*z).natAbs + (c*z).natAbs)] with k hk
  intro _ _
  refine ⟨a*z, b*z, c*z, by omega, by omega, by omega, ?_⟩
  rcases he with h | h
  · left
    intro i hi
    rw [hz]
    linear_combination z * h i hi
  · right
    intro i hi
    rw [ht']
    linear_combination z * h i hi

def Vsum (C : Cell) (f : V → ℕ) : V :=
  C.base + ∑ v ∈ C.periods, f v • v

theorem vval (C : Cell) (f : V → ℕ) (i : ℕ) :
    Vsum C f i = C.base i + ∑ v ∈ C.periods, f v * v i := by
  simp [Vsum, Finset.sum_apply]

theorem large (C : Cell) (f : V → ℕ) (k i : ℕ)
    (h : Vsum C (fun _ => k) i < Vsum C f i) :
    ∃ u ∈ C.periods, 0 < u i ∧ k ≤ f u := by
  by_contra! h'
  rw [vval, vval] at h
  apply not_le_of_gt h
  apply Nat.add_le_add_left
  refine Finset.sum_le_sum fun u hu => ?_
  by_cases e : u i = 0
  · simp [e]
  · exact Nat.mul_le_mul_right _ (h' u hu (Nat.pos_of_ne_zero e)).le

open scoped Classical in
noncomputable def bump (f : V → ℕ) (p : V) (a : ℤ) (v : V) : ℕ :=
  if v = p then ((f p : ℤ) + a).toNat else f v

theorem bumped (C : Cell) (f : V → ℕ) (p : V) (a : ℤ) (hp : p ∈ C.periods)
    (ha : -(f p : ℤ) ≤ a) (i : ℕ) :
    (Vsum C (bump f p a) i : ℤ) = Vsum C f i + a * p i := by
  classical
  rw [vval, vval, ← Finset.add_sum_erase _ _ hp, ← Finset.add_sum_erase _ _ hp]
  have hh : (∑ v ∈ C.periods.erase p, bump f p a v * v i) =
      ∑ v ∈ C.periods.erase p, f v * v i :=
    Finset.sum_congr rfl fun v hv => by simp [bump, (Finset.mem_erase.mp hv).1]
  rw [hh]
  simp only [bump, if_true, Nat.cast_add, Nat.cast_mul, Int.toNat_of_nonneg (show
    0 ≤ (f p : ℤ) + a by omega)]
  ring

private theorem sparse_mid (p : V) (h : Sparse p) (hp : 0 < p 1) :
    ∃ j : ℕ, (j = 0 ∨ j = 2) ∧ p j = 0 := by
  obtain ⟨i,j,H⟩ := h
  have t : 1 = i ∨ 1 = j := by
    by_contra! hn
    exact (Nat.ne_of_gt hp) (H _ hn.1 hn.2)
  by_cases z : 0 = i ∨ 0 = j
  · exact ⟨2, Or.inr rfl, H 2 (by omega) (by omega)⟩
  · exact ⟨0, Or.inl rfl, H 0 (by omega) (by omega)⟩

private theorem pair (C : Cell) (f : V → ℕ) (k : ℕ)
    (sp : ∀ u ∈ C.periods, Sparse u)
    (h : ∀ i, i < 3 → Vsum C (fun _ => k) i < Vsum C f i) :
    ∃ u ∈ C.periods, ∃ v ∈ C.periods, Pivot u v ∧ k ≤ f u ∧ k ≤ f v := by
  obtain ⟨u,hu,hu',ku⟩ := large C f k 1 (h _ (by decide))
  obtain ⟨j,hj,huj⟩ := sparse_mid u (sp u hu) hu'
  obtain ⟨v,hv,hv',kv⟩ := large C f k j (h _ (by omega))
  exact ⟨u,hu,v,hv,⟨hu',j,hj,huj,hv'⟩,ku,kv⟩

private theorem move (C : Cell) (f : V → ℕ) (u v : V) (hu : u ∈ C.periods)
    (hv : v ∈ C.periods) (h : Pivot u v) (b c : ℤ)
    (hb : -(f u : ℤ) ≤ b) (hc : -(f v : ℤ) ≤ c) :
    ∃ y : V, C.Has y ∧ ∀ i, (y i : ℤ) = Vsum C f i + (b * u i + c * v i) := by
  classical
  have hn : v ≠ u := by
    obtain ⟨_,j,_,hj,hj'⟩ := h
    intro e
    rw [e,hj] at hj'
    omega
  let g := bump f u b
  have hg : g v = f v := by simp [g,bump,hn]
  refine ⟨Vsum C (bump g v c), ⟨_,rfl⟩, fun i => ?_⟩
  rw [bumped C g v c hv (by rw [hg]; exact hc), bumped C f u b hu hb, add_assoc]

def Valid (C : Cell) : Prop :=
  Short 3 C.base ∧ ∀ p ∈ C.periods, Short 3 p ∧ Sparse p

theorem short {C : Cell} (hC : Valid C) {x : V} (h : C.Has x) : Short 3 x := by
  obtain ⟨f,rfl⟩ := h
  intro i hi
  change Vsum C f i = 0
  rw [vval, hC.1 i hi, zero_add]
  exact Finset.sum_eq_zero fun v hv => by simp [(hC.2 v hv).1 i hi]

theorem eq_short {x y : V} (hx : Short 3 x) (hy : Short 3 y)
    (h : ∀ i, i < 3 → (x i : ℤ) = y i) : x = y := by
  funext i
  by_cases hi : i < 3
  · exact_mod_cast h i hi
  · rw [hx i (by omega), hy i (by omega)]


def centre (N : ℕ) : V := fun i => if i < 3 then N else 0

def target (N m : ℕ) : V := fun i => if i = 1 then N + m else centre N i

def pivotPoint (N m : ℕ) (p : V) : V := fun i => target N m i - m / p 1 * p i

theorem target_short (N m : ℕ) : Short 3 (target N m) := by
  intro i hi
  simp [target, centre, show i ≠ 1 by omega, not_lt.mpr hi]

theorem target_diff (N m : ℕ) (i : ℕ) (hi : i < 3) :
    (target N m i : ℤ) = (centre N i : ℤ) + (m : ℤ) * δ i := by
  by_cases h : i = 1 <;> simp [target, centre, δ, h, hi]

theorem pivotGood {N m : ℕ} (p : V) (hs : Sparse p)
    (hp : 0 < p 1) (hd : p 1 ∣ m) : Good 1 (pivotPoint N m p) := by
  intro i hi
  have hi' : i = 0 := by omega
  obtain ⟨j,hj,z⟩ := sparse_mid p hs hp
  have mid : pivotPoint N m p 1 = N := by
    simp [pivotPoint, target, Nat.div_mul_cancel hd]
  subst i
  change pivotPoint N m p 0 = pivotPoint N m p 1 ∨ pivotPoint N m p 1 = pivotPoint N m p 2
  rw [mid]
  rcases hj with rfl | rfl
  · left; simp [pivotPoint, target, centre, z]
  · right; simp [pivotPoint, target, centre, z]

private theorem assemble {N m k : ℕ} {C D : Cell} {p u v : V} {f g : V → ℕ}
    (hC : Valid C) (hD : Valid D)
    (ho : ∀ y, C.Has y → D.Has y → C = D)
    (hO : centre N = Vsum C f) (hX : pivotPoint N m p = Vsum D g)
    (hsub : ∀ i, i < 3 → m / p 1 * p i ≤ target N m i)
    (hp : p ∈ C.periods) (hp' : 0 < p 1) (kp : k + m ≤ f p)
    (hu : u ∈ D.periods) (hv : v ∈ D.periods) (hpiv : Pivot u v)
    (ku : k + m ≤ g u) (kv : k + m ≤ g v)
    (hc : Can m k p u v) : D.Has (target N m) := by
  have ht : ∀ i, i < 3 → (target N m i : ℤ) = Vsum D g i + (↑(m / p 1) : ℤ) * p i := by
    intro i hi
    rw [← hX, pivotPoint, Nat.cast_sub (hsub i hi), Nat.cast_mul, sub_add_cancel]
  obtain ⟨a,b,c,ha,hb,hc',hrel⟩ := hc hp' hpiv
  obtain ⟨y,hy,hy'⟩ := move D g u v hu hv hpiv b c (by omega) (by omega)
  rcases hrel with he | he
  · have e : target N m = y := by
      refine eq_short (target_short _ _) (short hD hy) ?_
      intro i hi
      rw [ht i hi, he i hi, hy']
    exact e.symm ▸ hy
  · have hdiv := Nat.div_le_self m (p 1)
    have hsmall : -(f p : ℤ) ≤ a - ↑(m / p 1) := by omega
    let z := Vsum C (bump f p (a - ↑(m / p 1)))
    have hz : C.Has z := ⟨_,rfl⟩
    have eq : z = y := by
      refine eq_short (short hC hz) (short hD hy) ?_
      intro i hi
      unfold z
      rw [bumped C f p _ hp hsmall, ← hO, hy']
      linear_combination ht i hi - target_diff N m i hi - he i hi
    rw [eq] at hz
    have hpD : p ∈ D.periods := by rw [← ho y hz hy]; exact hp
    let z' := Vsum D (bump g p ↑(m / p 1))
    have hz' : D.Has z' := ⟨_,rfl⟩
    have eq' : target N m = z' := by
      refine eq_short (target_short _ _) (short hD hz') ?_
      intro i hi
      unfold z'
      rw [ht i hi, bumped D g p (↑(m / p 1) : ℤ) hpD
        (le_trans (neg_nonpos.mpr (Int.natCast_nonneg _)) (Int.natCast_nonneg _))]
    exact eq'.symm ▸ hz'

private theorem uniform (F : Finset V) :
    ∃ m k : ℕ, 0 < m ∧ (∀ p ∈ F, 0 < p 1 → p 1 ∣ m) ∧
      ∀ p ∈ F, ∀ u ∈ F, ∀ v ∈ F, Can m k p u v := by
  have he : ∀ᶠ t : ℕ in atTop, ∀ᶠ k : ℕ in atTop,
      ∀ p ∈ F, ∀ u ∈ F, ∀ v ∈ F, Can t.factorial k p u v := by
    simp only [eventually_all_finset]
    exact fun p _ u _ v _ => ev_can p u v
  have hd : ∀ᶠ t : ℕ in atTop, ∀ p ∈ F, p 1 ≤ t :=
    (eventually_all_finset F).mpr fun p _ => eventually_ge_atTop _
  obtain ⟨t,ht,ht'⟩ := (he.and hd).exists
  obtain ⟨k,hk⟩ := ht.exists
  exact ⟨t.factorial,k,Nat.factorial_pos _,fun p hp h => Nat.dvd_factorial h (ht' p hp),hk⟩

private theorem reserve (F : Finset V) (G : Finset Cell) (k m : ℕ) :
    ∃ N : ℕ, ∀ C ∈ G, ∀ i, i < 3 →
      Vsum C (fun _ => k + m) i < N ∧
      ∀ p ∈ F, Vsum C (fun _ => k + m) i + m / p 1 * p i < N := by
  have he : ∀ᶠ N : ℕ in atTop, ∀ C ∈ G, ∀ i ∈ Finset.range 3,
      Vsum C (fun _ => k + m) i < N ∧
      ∀ p ∈ F, Vsum C (fun _ => k + m) i + m / p 1 * p i < N := by
    simp only [eventually_all_finset]
    intro C _ i _
    apply Eventually.and (eventually_gt_atTop _)
    exact (eventually_all_finset F).mpr fun p _ => eventually_gt_atTop _
  simpa only [Finset.mem_range] using he.exists

end PlaneArg

open PlaneArg in
theorem no_inter (n : ℕ) (S : Fin n → Set V) (hc : ∀ a, Covered 3 (S a))
    (he : ∀ x, Short 3 x → ((∀ a, x ∈ S a) ↔ Good 1 x)) : False := by
  classical
  unfold Covered at hc
  choose cs valC disj cov using hc
  let G := Finset.univ.biUnion cs
  let F := G.biUnion Cell.periods
  have toG (a : Fin n) (C : Cell) (h : C ∈ cs a) : C ∈ G :=
    Finset.mem_biUnion.mpr ⟨a,Finset.mem_univ _,h⟩
  have toF (C : Cell) (hC : C ∈ G) (p : V) (hp : p ∈ C.periods) : p ∈ F :=
    Finset.mem_biUnion.mpr ⟨C,hC,hp⟩
  obtain ⟨m,k,hm,hd,hcan⟩ := PlaneArg.uniform F
  obtain ⟨N,hN⟩ := PlaneArg.reserve F G k m
  have absurd : ¬ Good 1 (target N m) := by
    intro h
    have h' := h 0 (by decide)
    simp [target, centre] at h'
    omega
  apply absurd
  apply (he _ (target_short N m)).mp
  intro a
  apply (cov a _).mpr
  have ho : Good 1 (centre N) := by
    intro i hi
    have : i = 0 := by omega
    subst i
    simp [centre]
  have ho' : Short 3 (centre N) := by
    intro i hi
    simp [centre, not_lt.mpr hi]
  obtain ⟨C,hC,⟨f,hf⟩⟩ := (cov a _).mp ((he _ ho').mpr ho a)
  change centre N = Vsum C f at hf
  have hGC := toG a C hC
  obtain ⟨p,hp,hp',kp⟩ := PlaneArg.large C f (k+m) 1 (by
    rw [← hf]
    exact (hN C hGC 1 (by decide)).1)
  have hF := toF C hGC p hp
  have hX := pivotGood (N := N) p ((valC a C hC).2 p hp).2 hp' (hd p hF hp')
  have hsX : Short 3 (pivotPoint N m p) := by
    intro i hi
    simp [pivotPoint, target_short N m i hi]
  obtain ⟨D,hD,⟨g,hg⟩⟩ := (cov a _).mp ((he _ hsX).mpr hX a)
  change pivotPoint N m p = Vsum D g at hg
  have hGD := toG a D hD
  have hbig (i : ℕ) (hi : i < 3) :
      Vsum D (fun _ => k+m) i + m / p 1 * p i < target N m i := by
    have hl := (hN D hGD i hi).2 p hF
    exact lt_of_lt_of_le hl (by unfold target; split <;> simp [centre,hi])
  obtain ⟨u,hu,v,hv,hpiv,ku,kv⟩ := PlaneArg.pair D g (k+m)
    (fun q hq => ((valC a D hD).2 q hq).2) (by
      intro i hi
      rw [← hg]
      change _ < target N m i - m / p 1 * p i
      exact Nat.lt_sub_of_add_lt (hbig i hi))
  exact ⟨D,hD,PlaneArg.assemble (valC a C hC) (valC a D hD) (disj a C hC D hD) hf hg
    (fun i hi => le_trans (Nat.le_add_left _ _) (hbig i hi).le)
    hp hp' kp hu hv hpiv ku kv (hcan p hF u (toF D hGD u hu) v (toF D hGD v hv))⟩

end CF

namespace CF

/-! For n blocks, n+1 patterns suffice. Pattern j matches the right pair only
in block j, so pattern n uses only left pairs. -/

private def uMate (j i : ℕ) : ℕ := if i = j then 3*i+2 else 3*i
private def uSolo (j i : ℕ) : ℕ := if i = j then 3*i else 3*i+2

private def uProbe (n j d m : ℕ) : V :=
  fun a => if 3*n ≤ a then 0 else if a = uSolo j (a/3) then d+m else d

private def uDiag (n r : ℕ) : V := fun a => if 3*n ≤ a then 0 else r

private theorem uCoords {n i : ℕ} (hi : i < n) (j d m : ℕ) :
    uProbe n j d m (3*i+1) = d ∧
    uProbe n j d m (uMate j i) = d ∧
    uProbe n j d m (uSolo j i) = d+m := by
  have h (a : ℕ) (ha : a/3=i) :
      uProbe n j d m a = (if a = uSolo j i then d+m else d) := by
    rw [uProbe, if_neg (by omega), ha]
  rw [h _ (by omega), h _ (by unfold uMate; split <;> omega),
    h _ (by unfold uSolo; split <;> omega)]
  unfold uSolo uMate
  split_ifs <;> omega

private theorem uOr {n i : ℕ} (_hi : i < n) (j : ℕ) (x : V) :
    (x (3*i) = x (3*i+1) ∨ x (3*i+1) = x (3*i+2)) ↔
      (x (3*i+1) = x (uMate j i) ∨ x (3*i+1) = x (uSolo j i)) := by
  unfold uMate uSolo
  split_ifs <;> tauto

private theorem uGood (n j d m : ℕ) :
    Short (3*n) (uProbe n j d m) ∧ Good n (uProbe n j d m) := by
  constructor
  · intro i hi
    simp [uProbe, hi]
  intro i hi
  apply (uOr hi j _).mpr
  exact Or.inl ((uCoords hi j d m).1.trans (uCoords hi j d m).2.1.symm)

private theorem uPush {C : Cell} {x p : V} (hx : C.Has x) (hp : p ∈ C.periods)
    (s : ℕ) : C.Has (x + s • p) := by
  classical
  obtain ⟨c,rfl⟩ := hx
  refine ⟨fun q => c q + if q = p then s else 0, ?_⟩
  simp only [add_smul, Finset.sum_add_distrib, ite_smul, zero_smul,
    Finset.sum_ite_eq', if_pos hp, add_assoc]

private theorem uGrowing {C : Cell} {x : V} (hx : C.Has x) (a : ℕ)
    (ha : C.base a < x a) : ∃ p ∈ C.periods, 0 < p a := by
  classical
  by_contra! h
  obtain ⟨c,rfl⟩ := hx
  rw [Pi.add_apply, Finset.sum_apply, Finset.sum_eq_zero] at ha
  · omega
  intro p hp
  simp [Nat.eq_zero_of_le_zero (h p hp)]

private theorem uPreserve {n j d m i : ℕ} {C : Cell} (hi : i < n) (hm : 0 < m)
    (hs : ∀ x, C.Has x → Good n x) (hx : C.Has (uProbe n j d m))
    {p : V} (hp : p ∈ C.periods) :
    p (uMate j i) = p (3*i+1) := by
  have h1 := (uOr hi j _).mp (hs _ (uPush hx hp 1) i hi)
  have h2 := (uOr hi j _).mp (hs _ (uPush hx hp 2) i hi)
  obtain ⟨hc, hl, hr⟩ := uCoords hi j d m
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hc, hl, hr] at h1 h2
  omega

private theorem uSupport {p : V} {b c : ℕ} (hs : Sparse p) (hb : 0 < p b)
    (hc : 0 < p c) (hbc : b ≠ c) :
    ∀ a, a ≠ b → a ≠ c → p a = 0 := by
  obtain ⟨u, v, h⟩ := hs
  have ub : b = u ∨ b = v := by
    by_contra! hh
    exact (Nat.ne_of_gt hb) (h _ hh.1 hh.2)
  have uc : c = u ∨ c = v := by
    by_contra! hh
    exact (Nat.ne_of_gt hc) (h _ hh.1 hh.2)
  intro a hab hac
  apply h <;> omega

private def uStep (j i m : ℕ) : V :=
  fun a => if a = 3*i+1 ∨ a = uMate j i then m else 0

private def uBound (n : ℕ) (C : Cell) : ℕ :=
  (Finset.range n).sup fun i =>
    C.base (3*i+1) + C.periods.sup (fun p => p (3*i+1))

private theorem uCanStep {n j i b : ℕ} {C : Cell} (hi : i < n)
    (hb : uBound n C ≤ b)
    (hs : ∀ x, C.Has x → Good n x)
    (hp : ∀ p ∈ C.periods, Sparse p)
    (hx : C.Has (uProbe n j (b+1) b.factorial)) :
    ∀ x, C.Has x → C.Has (x + uStep j i b.factorial) := by
  classical
  have hbound : C.base (3*i+1) + C.periods.sup (fun p => p (3*i+1)) ≤ b :=
    le_trans (Finset.le_sup (f := fun r => C.base (3*r+1) +
      C.periods.sup (fun p => p (3*r+1))) (Finset.mem_range.mpr hi)) hb
  obtain ⟨p,hpC,hpos⟩ := uGrowing hx (3*i+1) (by
    rw [(uCoords hi j (b+1) b.factorial).1]
    omega)
  have he := uPreserve hi (Nat.factorial_pos _) hs hx hpC
  have hle : p (3*i+1) ≤ b := le_trans
    (Finset.le_sup (f := fun p : V => p (3*i+1)) hpC) (by omega)
  have hne : 3*i+1 ≠ uMate j i := by unfold uMate; split <;> omega
  have hrest := uSupport (hp p hpC) hpos (show 0 < p (uMate j i) by omega) hne
  obtain ⟨s,hs'⟩ := Nat.dvd_factorial hpos hle
  have hstep : uStep j i b.factorial = s • p := by
    ext a
    rw [uStep, Pi.smul_apply, smul_eq_mul, mul_comm s (p a)]
    split
    · next ha =>
        rcases ha with rfl | rfl
        · exact hs'
        · rw [he, hs']
    · next ha =>
        rw [hrest a (by tauto) (by tauto), zero_mul]
  intro x h
  rw [hstep]
  exact uPush h hpC s

private theorem uMerge {n j d m : ℕ} {C : Cell} (hx : C.Has (uProbe n j d m))
    (hp : ∀ i < n, ∀ x, C.Has x → C.Has (x + uStep j i m)) :
    C.Has (uDiag n (d+m)) := by
  classical
  have ht : ∀ s : Finset ℕ, s ⊆ Finset.range n →
      C.Has (uProbe n j d m + ∑ i ∈ s, uStep j i m) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa
    | @insert i s hi ih =>
      intro h
      rw [Finset.sum_insert hi, add_comm (uStep j i m), ← add_assoc]
      exact hp i (Finset.mem_range.mp (h (Finset.mem_insert_self _ _))) _
        (ih (fun _ ha => h (Finset.mem_insert_of_mem ha)))
  have hh : uDiag n (d+m) = uProbe n j d m + ∑ i ∈ Finset.range n, uStep j i m := by
    funext a
    rw [Pi.add_apply, Finset.sum_apply]
    unfold uDiag uProbe
    by_cases ha : 3*n ≤ a
    · rw [if_pos ha, if_pos ha, Finset.sum_eq_zero, add_zero]
      intro i hi
      have hi' := Finset.mem_range.mp hi
      unfold uStep uMate
      split_ifs <;> omega
    · rw [if_neg ha, if_neg ha, Finset.sum_eq_single_of_mem (a/3)
        (Finset.mem_range.mpr (by omega))]
      · unfold uStep uSolo uMate
        split_ifs <;> omega
      intro i _ hi
      unfold uStep uMate
      split_ifs <;> omega
  rw [hh]
  exact ht _ (by exact fun _ hi => hi)

private theorem uDifferent {n j k d m : ℕ} (hj : j < n) (hjk : j ≠ k) (hm : 0 < m) :
    ¬ Good n (uProbe n k d m + uStep j j m) := by
  intro h
  have ht := h j hj
  obtain ⟨hc,hl,hr⟩ := uCoords hj k d m
  simp only [uMate, uSolo, if_neg hjk] at hl hr
  have h0 : uStep j j m (3*j) = 0 := by unfold uStep uMate; split_ifs <;> omega
  have h1 : uStep j j m (3*j+1) = m := by simp [uStep]
  have h2 : uStep j j m (3*j+2) = m := by simp [uStep, uMate]
  simp only [Pi.add_apply, hl, hr, hc, h0, h1, h2] at ht
  omega

/-- Each of n+1 patterns requires a cell containing the same diagonal point.
Cells for two different patterns cannot coincide, since increasing the matched
pair for one pattern violates the defining condition for the other. -/
theorem no_union (n : ℕ) (S : Fin n → Set V) (hc : ∀ a, Covered (3*n) (S a))
    (he : ∀ x, (∃ a, x ∈ S a) ↔ Short (3*n) x ∧ Good n x) : False := by
  classical
  unfold Covered at hc
  choose cs hcs using hc
  let b := Finset.univ.sup (fun a : Fin n => (cs a).sup (uBound n))
  let x : Fin (n+1) → V := fun j => uProbe n j (b+1) b.factorial
  have many : ∀ j : Fin (n+1), ∃ a, ∃ C ∈ cs a, C.Has (x j) := by
    intro j
    obtain ⟨a,ha⟩ := (he (x j)).mpr (uGood _ _ _ _)
    exact ⟨a, ((hcs a).2.2 (x j)).mp ha⟩
  choose a C hC using many
  have good (j : Fin (n+1)) (y : V) (hy : (C j).Has y) : Good n y :=
    ((he y).mp ⟨a j, ((hcs (a j)).2.2 y).mpr ⟨C j, (hC j).1, hy⟩⟩).2
  have step (j : Fin (n+1)) (i : ℕ) (hi : i < n) :
      ∀ y, (C j).Has y → (C j).Has (y + uStep j i b.factorial) := by
    have hb : uBound n (C j) ≤ b := le_trans
      (Finset.le_sup (f := uBound n) (hC j).1)
      (Finset.le_sup (f := fun t : Fin n => (cs t).sup (uBound n)) (Finset.mem_univ (a j)))
    exact uCanStep hi hb (good j) (fun p hp =>
      (((hcs (a j)).1 _ (hC j).1).2 p hp).2) (hC j).2
  have diag (j : Fin (n+1)) : (C j).Has (uDiag n (b+1+b.factorial)) :=
    uMerge (hC j).2 (step j)
  have sep (j k : Fin (n+1)) (hj : j.val < n) (hne : j.val ≠ k.val) (hjk : C j = C k) :
      False := by
    have hm : (C j).Has (x k) := hjk.symm ▸ (hC k).2
    exact uDifferent hj hne (Nat.factorial_pos _) (good j _ (step j j hj _ hm))
  obtain ⟨j,k,hne,heq⟩ := Fintype.exists_ne_map_eq_of_card_lt a (by simp)
  have hk : C k ∈ cs (a j) := heq.symm ▸ (hC k).1
  have eq := (hcs (a j)).2.1 _ (hC j).1 _ hk _ (diag j) (diag k)
  have ne : j.val ≠ k.val := fun h => hne (Fin.ext h)
  by_cases hj : j.val < n
  · exact sep j k hj ne eq
  exact sep k j (by omega) (Ne.symm ne) eq.symm

end CF

namespace CF

/-- Each triple has a free choice of which two adjacent lengths agree. -/
def target : Language Bool :=
  {w | ∃ bs : List (ℕ × ℕ × ℕ), (∀ b ∈ bs, b.1 = b.2.1 ∨ b.2.1 = b.2.2) ∧ sample bs = w}

namespace Blocks

abbrev unary (i : ℕ) := List.replicate i false ++ [true]

abbrev pair (i : ℕ) := unary i ++ List.replicate i false

theorem cons (i j k : ℕ) (bs : List (ℕ × ℕ × ℕ)) : sample ((i,j,k) :: bs) =
    unary i ++ (unary j ++ (unary k ++ sample bs)) := by
  simp [sample, unary]

theorem split {i j : ℕ} {t s : List Bool} (h : unary i ++ t = unary j ++ s) :
    i = j ∧ t = s := by
  induction i generalizing j with
  | zero =>
    cases j <;> simp [unary, List.replicate_succ] at h ⊢
    exact h
  | succ i ih =>
    cases j with
    | zero => simp [unary, List.replicate_succ] at h
    | succ j =>
      simp only [unary, List.replicate_succ, List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, rfl⟩ := ih (j := j) h.2
      exact ⟨rfl, rfl⟩

end Blocks

theorem sample_injective : Function.Injective sample := by
  intro bs cs h
  induction bs generalizing cs with
  | nil =>
    cases cs with
    | nil => rfl
    | cons c cs => simp [sample] at h
  | cons b bs ih =>
    cases cs with
    | nil => simp [sample] at h
    | cons c cs =>
      rcases b with ⟨i,j,k⟩
      rcases c with ⟨i',j',k'⟩
      rw [Blocks.cons, Blocks.cons] at h
      obtain ⟨rfl, h₁⟩ := Blocks.split h
      obtain ⟨rfl, h₂⟩ := Blocks.split h₁
      obtain ⟨rfl, h₃⟩ := Blocks.split h₂
      exact congrArg (List.cons _) (ih h₃)

theorem sample_mem (bs : List (ℕ × ℕ × ℕ)) :
    sample bs ∈ target ↔ ∀ b ∈ bs, b.1 = b.2.1 ∨ b.2.1 = b.2.2 := by
  constructor
  · rintro ⟨cs, hc, he⟩
    exact sample_injective he ▸ hc
  · exact fun h => ⟨bs, h, rfl⟩

namespace Blocks

inductive N where | root | single | both
  deriving DecidableEq

open Symbol N

def productions : Finset (ContextFreeRule Bool N) := {
    ⟨root, []⟩,
    ⟨root, [nonterminal N.both, terminal true, nonterminal single, nonterminal root]⟩,
    ⟨root, [nonterminal single, nonterminal N.both, terminal true, nonterminal root]⟩,
    ⟨single, [terminal true]⟩,
    ⟨single, [terminal false, nonterminal single]⟩,
    ⟨N.both, [terminal true]⟩,
    ⟨N.both, [terminal false, nonterminal N.both, terminal false]⟩ }

abbrev grammar : ContextFreeGrammar Bool := ⟨N, root, productions⟩

def sem : Symbol Bool N → Language Bool
  | terminal b => {[b]}
  | nonterminal root => target
  | nonterminal single => {w | ∃ i, unary i = w}
  | nonterminal N.both => {w | ∃ i, pair i = w}

def eval : List (Symbol Bool N) → Language Bool
  | [] => 1
  | x :: xs => sem x * eval xs

theorem eval_append (xs ys : List (Symbol Bool N)) :
    eval (xs ++ ys) = eval xs * eval ys := by
  induction xs with
  | nil => simp [eval]
  | cons x xs ih => simp [eval, ih, mul_assoc]

theorem epsilon : [] ∈ target := ⟨[], by simp, rfl⟩

theorem goodCons {w : List Bool} (hw : w ∈ target) (i j k : ℕ) (h : i = j ∨ j = k) :
    unary i ++ (unary j ++ (unary k ++ w)) ∈ target := by
  obtain ⟨bs, hb, rfl⟩ := hw
  rw [← cons]
  exact (sample_mem _).mpr (List.forall_mem_cons.mpr ⟨h, hb⟩)

theorem rule_sound (r : ContextFreeRule Bool N) (hr : r ∈ productions) :
    eval r.output ≤ sem (nonterminal r.input) := by
  simp only [productions, Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    intro w hw
    simp only [eval, mul_one] at hw
  · subst w
    exact epsilon
  · rcases hw with ⟨_, ⟨i, rfl⟩, _, ⟨_, rfl, _, ⟨_, ⟨k, rfl⟩, _, hw, rfl⟩, rfl⟩, rfl⟩
    change pair i ++ ([true] ++ (unary k ++ _)) ∈ target
    simpa [pair, unary] using goodCons hw i i k (.inl rfl)
  · rcases hw with ⟨_, ⟨i, rfl⟩, _, ⟨_, ⟨j, rfl⟩, _, ⟨_, rfl, _, hw, rfl⟩, rfl⟩, rfl⟩
    change unary i ++ (pair j ++ ([true] ++ _)) ∈ target
    simpa [pair, unary] using goodCons hw i j j (.inr rfl)
  · exact ⟨0, (show w = [true] from hw).symm⟩
  · rcases hw with ⟨_, rfl, _, ⟨i, rfl⟩, rfl⟩
    exact ⟨i+1, by simp [unary, List.replicate_succ]⟩
  · exact ⟨0, (show w = [true] from hw).symm⟩
  · rcases hw with ⟨_, rfl, _, ⟨_, ⟨i, rfl⟩, _, rfl, rfl⟩, rfl⟩
    refine ⟨i+1, ?_⟩
    change unary (i+1) ++ List.replicate (i+1) false = _
    rw [show unary (i+1) = false :: unary i by simp [unary, List.replicate_succ],
      List.replicate_succ']
    simp [pair]

theorem derives_sound {s t : List (Symbol Bool N)} (h : grammar.Derives s t) :
    eval t ≤ eval s := by
  induction h with
  | refl => exact le_rfl
  | tail _ h ih =>
    obtain ⟨r, hr, hs⟩ := h
    obtain ⟨u, v, rfl, rfl⟩ := hs.exists_parts
    refine le_trans ?_ ih
    rw [eval_append, eval_append u, eval_append, eval_append u]
    have hr' : eval r.output ≤ eval [nonterminal r.input] := by
      simpa only [eval, mul_one] using rule_sound r hr
    exact mul_le_mul' (mul_le_mul' le_rfl hr') le_rfl

theorem term_mem (w : List Bool) : w ∈ eval (w.map terminal) := by
  induction w with
  | nil => exact Language.nil_mem_one
  | cons b w ih => exact Language.append_mem_mul (a := [b]) (show [b] ∈ sem (terminal b) from rfl) ih

theorem sound (w : List Bool) (hw : w ∈ grammar.language) : w ∈ target := by
  have h := derives_sound ((grammar.mem_language_iff w).mp hw) (term_mem w)
  change w ∈ eval [nonterminal root] at h
  rw [eval, eval, mul_one] at h
  exact h

abbrev runs (u v : List (Symbol Bool N)) := grammar.Derives u v

theorem step (x : N) (v : List (Symbol Bool N)) (h : (⟨x, v⟩ : ContextFreeRule Bool N) ∈ productions) :
    runs [nonterminal x] v :=
  Relation.ReflTransGen.single ⟨⟨x, v⟩, h, ContextFreeRule.Rewrites.input_output⟩

theorem join {s t u v : List (Symbol Bool N)} (h : runs s t) (j : runs u v) :
    runs (s ++ u) (t ++ v) :=
  Relation.ReflTransGen.trans (ContextFreeGrammar.Derives.append_right h u)
    (ContextFreeGrammar.Derives.append_left j t)

theorem keep (b : Bool) : runs [terminal b] [terminal b] := Relation.ReflTransGen.refl

theorem run_single (i : ℕ) : runs [nonterminal single] ((unary i).map terminal) := by
  induction i with
  | zero => exact step single [terminal true] (by simp [productions])
  | succ i ih =>
    refine Relation.ReflTransGen.trans
      (step single [terminal false, nonterminal single] (by simp [productions])) ?_
    simpa [unary, List.replicate_succ] using join (keep false) ih

theorem run_both (i : ℕ) : runs [nonterminal N.both] ((pair i).map terminal) := by
  induction i with
  | zero => exact step N.both [terminal true] (by simp [productions])
  | succ i ih =>
    refine Relation.ReflTransGen.trans
      (step N.both [terminal false, nonterminal N.both, terminal false] (by simp [productions])) ?_
    rw [show pair (i+1) = false :: (pair i ++ [false]) by
      change unary (i+1) ++ List.replicate (i+1) false = _
      rw [show unary (i+1) = false :: unary i by simp [unary, List.replicate_succ],
        List.replicate_succ']
      simp [pair]]
    simpa using join (keep false) (join ih (keep false))

theorem complete (bs : List (ℕ × ℕ × ℕ))
    (h : ∀ b ∈ bs, b.1 = b.2.1 ∨ b.2.1 = b.2.2) :
    runs [nonterminal root] ((sample bs).map terminal) := by
  induction bs with
  | nil => exact step root [] (by simp [productions])
  | cons b bs ih =>
    rcases b with ⟨i, j, k⟩
    obtain ⟨hb, hb'⟩ := List.forall_mem_cons.mp h
    change i = j ∨ j = k at hb
    rw [cons]
    rcases hb with rfl | rfl
    · refine Relation.ReflTransGen.trans
        (step root [nonterminal N.both, terminal true, nonterminal single, nonterminal root]
          (by simp [productions])) ?_
      simpa [pair, unary] using join (run_both i) (join (keep true) (join (run_single k) (ih hb')))
    · refine Relation.ReflTransGen.trans
        (step root [nonterminal single, nonterminal N.both, terminal true, nonterminal root]
          (by simp [productions])) ?_
      simpa [pair, unary] using join (run_single i) (join (run_both j) (join (keep true) (ih hb')))

end Blocks

theorem target_cf : target.IsContextFree := by
  refine ⟨Blocks.grammar, Language.ext fun w => ⟨Blocks.sound w, ?_⟩⟩
  rintro ⟨bs, h, rfl⟩
  exact Blocks.complete bs h

end CF

open OMA.S_mo_123937

namespace CF

/-- Run-length vectors for words with exactly d separators and no trailing false letters. -/
def slice (d : ℕ) (L : Language Bool) : Set V :=
  {x | Short d x ∧ ∃ w ∈ L, w.count true = d ∧ vec 0 w = x}

theorem slice_word {d : ℕ} {x : V} {w : List Bool} (L : Language Bool)
    (hx : Short d x) (hw : w.count true = d) (hv : vec 0 w = x) :
    x ∈ slice d L ↔ w ∈ L := by
  constructor
  · rintro ⟨_, u, hu, hc, he⟩
    exact vec_inj (hc.trans hw.symm) (he.trans hv.symm) ▸ hu
  · exact fun h => ⟨hx, w, h, hw, hv⟩

theorem mem_language_inf {n : ℕ} (fam : Fin n → Language Bool) (w : List Bool) :
    w ∈ (⨅ i, fam i) ↔ ∀ i, w ∈ fam i :=
  Set.mem_iInter (s := fun i => (fam i : Set (List Bool)))

end CF

section
open CF

theorem CF.slice_covered (d : ℕ) {L : Language Bool} (h : NotInherentlyAmbiguous L) :
    Covered d (slice d L) := by
  obtain ⟨_, g, rfl, hg⟩ := h
  obtain ⟨A, hf, hA⟩ := bound_forest g d
  have hu : Unamb (forest A ([.nonterminal g.initial], d)) := by
    rw [hA]
    intro t ht u hu hw
    exact parse_unique g hg ht.1 hu.1 hw
  have hcov := cover_cut (cover_forest A hf ([.nonterminal g.initial], d) 0 (d+1)
    (by simp) hu)
  rw [hA] at hcov
  convert hcov using 1
  ext x
  constructor
  · rintro ⟨hx, w, hw, hc, hv⟩
    obtain ⟨t, ht, rfl⟩ := (lang_parse g w).mp hw
    exact ⟨hx, t, ⟨ht, hc⟩, hv⟩
  · rintro ⟨hx, t, ⟨ht, hc⟩, hv⟩
    exact ⟨hx, t.word, (lang_parse g _).mpr ⟨t, ht, rfl⟩, hc, hv⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_123937.main) := by
  intro h
  rcases h Bool target target_cf with ⟨n, fam, hf, he⟩ | ⟨n, fam, hf, he⟩
  · apply no_inter n (fun a => slice 3 (fam a)) (fun a => slice_covered 3 (hf a))
    intro x hx
    obtain ⟨bs, hc, hv, hg⟩ := sample_vec 1 x hx
    rw [← hg, ← sample_mem, he, mem_language_inf]
    exact forall_congr' fun a => slice_word (fam a) hx hc hv
  · apply no_union n (fun a => slice (3*n) (fam a))
      (fun a => slice_covered (3*n) (hf a))
    intro x
    by_cases hx : Short (3*n) x
    · obtain ⟨bs, hc, hv, hg⟩ := sample_vec n x hx
      rw [and_iff_right hx, ← hg, ← sample_mem, he, Language.mem_iSup]
      exact exists_congr fun a => slice_word (fam a) hx hc hv
    · exact iff_of_false (fun ⟨_, ha⟩ => hx ha.1) (fun hh => hx hh.1)

end
