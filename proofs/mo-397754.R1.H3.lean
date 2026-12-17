import OMAReductions.R_mo_397754_R1

-- Credit: @longvvy

namespace MarkoffMin

open OMA.S_mo_397754

structure Mat where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ

def mul (X Y : Mat) : Mat :=
  ⟨X.a*Y.a + X.b*Y.c, X.a*Y.b + X.b*Y.d, X.c*Y.a + X.d*Y.c, X.c*Y.b + X.d*Y.d⟩

def I : Mat := ⟨1,0,0,1⟩
def L : Mat := ⟨1,1,0,1⟩
def R : Mat := ⟨1,0,1,1⟩
def U : Mat := ⟨2,1,1,1⟩
def V : Mat := ⟨5,2,2,1⟩
def tr (X : Mat) := X.a + X.d
def det (X : Mat) := X.a*X.d - X.b*X.c
def flip (X : Mat) : Mat := ⟨X.a,X.c,X.b,X.d⟩
def F (X : Mat) (x y : ℤ) := X.c*x^2 + (X.d-X.a)*x*y - X.b*y^2

lemma assoc (X Y Z : Mat) : mul (mul X Y) Z = mul X (mul Y Z) := by
  unfold mul
  congr 1 <;> ring

lemma cyc (X Y : Mat) : tr (mul X Y) = tr (mul Y X) := by
  simp only [tr, mul]
  ring

lemma det_mul (X Y : Mat) : det (mul X Y) = det X * det Y := by
  simp only [det, mul]
  ring

-- A block U raises the height by q, and V lowers it by p.
-- Keeping the height inside one interval controls every cyclic cut.
def Step (p q i j : ℤ) (A : Mat) : Prop :=
  0 ≤ i ∧ i < p+q ∧ 0 ≤ j ∧ j < p+q ∧
    ((A = U ∧ j = i+q) ∨ (A = V ∧ j = i-p))

inductive Path (p q : ℤ) : ℕ → ℤ → ℤ → Mat → Prop
  | nil (i) : Path p q 0 i i I
  | cons {k i j l A X} : Step p q i j A → Path p q k j l X →
      Path p q (k+1) i l (mul A X)

variable {p q i j l : ℤ} {k t : ℕ} {A X Y : Mat}

lemma single (h : Step p q i j A) : Path p q 1 i j A := by
  simpa [mul, I] using Path.cons h (Path.nil j)

lemma join (h : Path p q k i j X) (g : Path p q t j l Y) :
    Path p q (k+t) i l (mul X Y) := by
  induction h with
  | nil => simpa [I, mul] using g
  | cons s _ ih =>
    rw [assoc, Nat.succ_add]
    exact .cons s (ih g)

lemma lastStep (h : Path p q (k+1) i j X) :
    ∃ l Y A, Path p q k i l Y ∧ Step p q l j A ∧ X = mul Y A := by
  induction k generalizing i X with
  | zero =>
    cases h with
    | cons s r =>
      cases r
      exact ⟨_, I, _, .nil _, s, by simp [mul, I]⟩
  | succ k ih =>
    cases h with
    | cons s r =>
      obtain ⟨_, _, _, g, u, rfl⟩ := ih r
      exact ⟨_, _, _, .cons s g, u, (assoc ..).symm⟩

lemma revPath (h : Path p q k i j X) :
    Path p q k (p+q-1-j) (p+q-1-i) (flip X) := by
  induction h with
  | nil => exact .nil _
  | @cons k i j l A X s _ ih =>
    have g : Step p q (p+q-1-j) (p+q-1-i) (flip A) := by
      rcases s with ⟨_,_,_,_,(⟨rfl,_⟩|⟨rfl,_⟩)⟩
      · exact ⟨by omega, by omega, by omega, by omega, .inl ⟨rfl, by omega⟩⟩
      · exact ⟨by omega, by omega, by omega, by omega, .inr ⟨rfl, by omega⟩⟩
    rw [show flip (mul A X) = mul (flip X) (flip A) by
          unfold flip mul; congr 1 <;> ring]
    exact join ih (single g)

lemma posPath (h : Path p q k i j X) :
    0 ≤ X.a ∧ 0 ≤ X.b ∧ 0 ≤ X.c ∧ 0 ≤ X.d := by
  induction h with
  | nil => decide
  | cons s _ ih =>
    rcases s.2.2.2.2 with (⟨rfl,_⟩|⟨rfl,_⟩) <;> simp only [mul,U,V] <;> omega

-- Peel matching blocks from both ends. An unmatched U ... V would
-- force the two endpoint heights to have sum strictly below p+q.
lemma compareEnds (h : Path p q k i j X) (hs : p+q ≤ i+j) : X.c ≤ X.b := by
  induction k using Nat.strong_induction_on generalizing i j X with
  | h k ih =>
    match k with
    | 0 => cases h; decide
    | 1 =>
      cases h with
      | cons s g =>
        cases g
        rcases s.2.2.2.2 with (⟨rfl,_⟩|⟨rfl,_⟩) <;> decide
    | k+2 =>
      cases h with
      | @cons _ _ m _ _ _ s g =>
        obtain ⟨n, Y, B, f, u, rfl⟩ := lastStep g
        have hn := posPath f
        have hi := ih k (by omega) f
        rcases s with ⟨_,_,_,_,(⟨rfl,_⟩|⟨rfl,_⟩)⟩ <;>
          rcases u with ⟨_,_,_,_,(⟨rfl,_⟩|⟨rfl,_⟩)⟩ <;>
          simp only [mul,U,V] <;> omega

lemma cut (h : Path p q (k+1) i i X) : tr X ≤ 3*X.b := by
  cases h with
  | @cons _ _ m _ _ _ s g =>
    cases k with
    | zero =>
      cases g
      rcases s.2.2.2.2 with (⟨rfl,_⟩|⟨rfl,_⟩) <;> decide
    | succ k =>
      obtain ⟨n, Y, B, f, u, rfl⟩ := lastStep g
      have hn := posPath f
      have hi := compareEnds f
      rcases s with ⟨_,_,_,_,(⟨rfl,_⟩|⟨rfl,_⟩)⟩ <;>
        rcases u with ⟨_,_,_,_,(⟨rfl,_⟩|⟨rfl,_⟩)⟩ <;>
        simp only [tr,mul,U,V] <;> omega

def Good (n : ℤ) (k : ℕ) (X : Mat) :=
  ∀ x y : ℤ, 0 < x → 0 < y → x+y ≤ k → n ≤ |F X x y|

def Pos (X : Mat) := 0 ≤ X.a ∧ 0 ≤ X.b ∧ 0 ≤ X.c ∧ 0 ≤ X.d

lemma posL (h : Pos X) : Pos (mul L X) := by
  simp only [Pos,L,mul] at *
  omega

lemma posR (h : Pos X) : Pos (mul R X) := by
  simp only [Pos,R,mul] at *
  omega

variable {n : ℤ}

lemma weaken (h : Good n (k+1) X) : Good n k X :=
  fun x y hx hy hs => h x y hx hy (by omega)

lemma shiftL (h : Pos X) (hb : n ≤ (mul X L).b) (g : Good n k (mul X L)) :
    Good n (k+1) (mul L X) := by
  intro x y hx hy hs
  by_cases e : y < x
  · rw [show F (mul L X) x y = F (mul X L) (x-y) y by simp only [F,L,mul]; ring]
    exact g _ _ (by omega) hy (by omega)
  have hz : 0 ≤ y-x := by omega
  simp only [L,mul] at hb
  obtain ⟨ha,hb',hc,hd⟩ := h
  apply le_trans _ (neg_le_abs _)
  calc
    n ≤ (X.a+X.b)*x^2 := by
      have h1 : 1 ≤ x^2 := by nlinarith
      nlinarith only [hb, mul_nonneg (add_nonneg ha hb') (sub_nonneg.mpr h1)]
    _ ≤ (X.a+X.b)*x^2 + (X.a+2*X.b+X.c+X.d)*x*(y-x) + (X.b+X.d)*(y-x)^2 :=
      le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (by positivity)
    _ = -F (mul L X) x y := by simp only [F,L,mul]; ring

lemma shiftR (h : Pos X) (hc : n ≤ (mul X R).c) (g : Good n k (mul X R)) :
    Good n (k+1) (mul R X) := by
  intro x y hx hy hs
  by_cases e : x < y
  · rw [show F (mul R X) x y = F (mul X R) x (y-x) by simp only [F,R,mul]; ring]
    exact g _ _ hx (by omega) (by omega)
  have hz : 0 ≤ x-y := by omega
  simp only [R,mul] at hc
  obtain ⟨ha,hb,hc',hd⟩ := h
  apply le_trans _ (le_abs_self _)
  calc
    n ≤ (X.c+X.d)*y^2 := by
      have h1 : 1 ≤ y^2 := by nlinarith
      nlinarith only [hc, mul_nonneg (add_nonneg hc' hd) (sub_nonneg.mpr h1)]
    _ ≤ (X.c+X.d)*y^2 + (X.a+X.b+2*X.c+X.d)*y*(x-y) + (X.a+X.c)*(x-y)^2 :=
      le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (by positivity)
    _ = F (mul R X) x y := by simp only [F,R,mul]; ring

lemma blockU (h : Pos X) (hb : n ≤ (mul X U).b) (hc : n ≤ (mul X U).c)
    (g : Good n k (mul X U)) : Good n (k+1) (mul U X) := by
  change Good _ _ (mul (mul L R) X)
  rw [assoc]
  apply shiftL (posR h)
  · simp only [mul,L,R,U] at hb ⊢; omega
  rw [assoc]
  apply weaken
  apply shiftR (show Pos (mul X L) by simp only [Pos,L,mul] at h ⊢; omega)
  · rw [assoc]; exact hc
  rw [assoc]; exact g

lemma blockV (h : Pos X) (ht : tr (mul V X) = 3*n) (hb : n ≤ (mul X V).b) (hc : n ≤ (mul X V).c)
    (g : Good n k (mul X V)) : Good n (k+1) (mul V X) := by
  change Good _ _ (mul (mul L (mul L (mul R R))) X)
  simp only [assoc]
  apply shiftL (posL (posR (posR h)))
  · simp only [tr,mul,L,R,V,Pos] at ht h hb ⊢; omega
  simp only [assoc]
  apply weaken
  apply shiftL (posR (posR (show Pos (mul X L) by simp only [Pos,L,mul] at h ⊢; omega)))
  · simp only [tr,mul,L,R,V,Pos] at ht h hb ⊢; omega
  simp only [assoc]
  have hp : Pos (mul X (mul L L)) := by simp only [Pos,L,mul] at h ⊢; omega
  apply weaken
  apply shiftR (posR hp)
  · simp only [mul,L,R,V,tr,Pos] at ht h ⊢; omega
  simp only [assoc]
  apply weaken
  apply shiftR (show Pos (mul X (mul L (mul L R))) by simp only [Pos,L,R,mul] at h ⊢; omega)
  · simp only [assoc]; exact hc
  simp only [assoc]; exact g

lemma descent (t : ℕ) (h : Path p q (k+1) i i X) (ht : tr X = 3*n) :
    Good n t X := by
  induction t generalizing i X with
  | zero => intro x y hx hy hs; omega
  | succ t ih =>
    cases h with
    | cons s f =>
      have hr := join f (single s)
      rw [cyc] at ht
      have hb := cut hr
      have hc := cut (revPath hr)
      simp only [flip,tr] at hc
      have g := ih hr ht
      have hp := posPath f
      rcases s.2.2.2.2 with (⟨rfl,_⟩|⟨rfl,_⟩)
      · exact blockU hp (by omega) (by unfold tr at ht; omega) g
      · exact blockV hp ((cyc ..).trans ht) (by omega) (by unfold tr at ht; omega) g

lemma quadrant (h : Path p q (k+1) i i X) (ht : tr X = 3*n) (hn : 0 ≤ n)
    (x y : ℤ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : x ≠ 0 ∨ y ≠ 0) : n ≤ |F X x y| := by
  rcases hx.eq_or_lt with e|hx'
  · subst x
    have hb := cut h
    have h1 : 1 ≤ y^2 := by nlinarith [show 1 ≤ y by omega]
    apply le_trans _ (neg_le_abs _)
    unfold F
    nlinarith only [mul_le_mul_of_nonneg_left h1 (show 0 ≤ X.b by omega), ht, hb]
  rcases hy.eq_or_lt with e|hy'
  · subst y
    have hc : tr X ≤ 3*X.c := cut (revPath h)
    have h1 : 1 ≤ x^2 := by nlinarith
    apply le_trans _ (le_abs_self _)
    unfold F
    nlinarith only [mul_le_mul_of_nonneg_left h1 (show 0 ≤ X.c by omega), ht, hc]
  exact descent (x+y).toNat h ht x y hx' hy' (by omega)

lemma minimumForm (h : Path p q (k+1) i i X) (ht : tr X = 3*n) (hn : 0 ≤ n)
    (x y : ℤ) (hz : x ≠ 0 ∨ y ≠ 0) : n ≤ |F X x y| := by
  rcases le_total 0 x with hx|hx <;> rcases le_total 0 y with hy|hy
  · exact quadrant h ht hn x y hx hy hz
  · rw [show F X x y = -F (flip X) (-y) x by simp only [F,flip]; ring, abs_neg]
    exact quadrant (revPath h) ht hn _ _ (by omega) hx (by omega)
  · rw [show F X x y = -F (flip X) y (-x) by simp only [F,flip]; ring, abs_neg]
    exact quadrant (revPath h) ht hn _ _ hy (by omega) (by omega)
  · rw [show F X x y = F X (-x) (-y) by unfold F; ring]
    exact quadrant h ht hn _ _ (by omega) (by omega) (by omega)

-- The two words can realize a step of either sign at any prescribed scale.
def Words (X Y : Mat) : Prop :=
  ∀ a b : ℤ, 0 < a → 0 < b → ∃ p q : ℤ,
    (∀ i : ℤ, 0 ≤ i → i < b → ∃ k : ℕ, Path p q (k+1) i (i+a) X) ∧
    (∀ i : ℤ, b ≤ i → i < a+b → ∃ k : ℕ, Path p q (k+1) i (i-b) Y)

lemma wordsLeft (h : Words X Y) : Words X (mul X Y) := by
  intro a b ha hb
  obtain ⟨p,q,f,g⟩ := h a (a+b) ha (by omega)
  refine ⟨p,q,fun i hi hj => f i hi (by omega), ?_⟩
  intro i hi hj
  obtain ⟨k,u⟩ := f i (by omega) hj
  obtain ⟨t,v⟩ := g (i+a) (by omega) (by omega)
  rw [show i+a-(a+b) = i-b by omega] at v
  exact ⟨k+1+t,join (t := t+1) u v⟩

lemma wordsRight (h : Words X Y) : Words (mul X Y) Y := by
  intro a b ha hb
  obtain ⟨p,q,f,g⟩ := h (a+b) b (by omega) hb
  refine ⟨p,q,?_,fun i hi hj => g i hi (by omega)⟩
  intro i hi hj
  obtain ⟨k,u⟩ := f i hi hj
  obtain ⟨t,v⟩ := g (i+(a+b)) (by omega) (by omega)
  rw [show i+(a+b)-b = i+a by omega] at v
  exact ⟨k+1+t,join (t := t+1) u v⟩

def Fits (X : Mat) (r : ℤ) := det X = 1 ∧ tr X = 3*r ∧ X.b = r

def Node (r s n : ℤ) :=
  ∃ X Y, Words X Y ∧ Fits X r ∧ Fits Y s ∧ Fits (mul X Y) n

lemma base : Node 1 2 5 := by
  refine ⟨U,V,?_,by unfold Fits; decide,by unfold Fits; decide,by unfold Fits; decide⟩
  intro a b ha hb
  refine ⟨b,a,?_,?_⟩
  · intro i hi hj
    exact ⟨0, single ⟨hi, by omega, by omega, by omega, .inl ⟨rfl,rfl⟩⟩⟩
  · intro i hi hj
    exact ⟨0, single ⟨by omega, by omega, by omega, by omega, .inr ⟨rfl,rfl⟩⟩⟩

variable {r s : ℤ}

-- Cayley-Hamilton gives the Vieta recurrence for both trace and upper right entry.
lemma nodeLeft (h : Node r s n) : Node r n (3*r*n-s) := by
  obtain ⟨X,Y,w,hx,hy,hz⟩ := h
  refine ⟨X,mul X Y,wordsLeft w,hx,hz,?_⟩
  refine ⟨by rw [det_mul,hx.1,hz.1,mul_one],?_,?_⟩
  · rw [show tr (mul X (mul X Y)) = tr X*tr (mul X Y) - det X*tr Y by
          simp only [tr,mul,det]; ring, hx.2.1,hz.2.1,hx.1,hy.2.1]
    ring
  · rw [show (mul X (mul X Y)).b = tr X*(mul X Y).b - det X*Y.b by
          simp only [tr,mul,det]; ring, hx.2.1,hz.2.2,hx.1,hy.2.2,one_mul]

lemma nodeRight (h : Node r s n) : Node n s (3*s*n-r) := by
  obtain ⟨X,Y,w,hx,hy,hz⟩ := h
  refine ⟨mul X Y,Y,wordsRight w,hz,hy,?_⟩
  refine ⟨by rw [det_mul,hz.1,hy.1,mul_one],?_,?_⟩
  · rw [show tr (mul (mul X Y) Y) = tr Y*tr (mul X Y) - det Y*tr X by
          simp only [tr,mul,det]; ring, hy.2.1,hz.2.1,hy.1,hx.2.1]
    ring
  · rw [show (mul (mul X Y) Y).b = tr Y*(mul X Y).b - det Y*X.b by
          simp only [tr,mul,det]; ring, hy.2.1,hz.2.2,hy.1,hx.2.2,one_mul]

def Realized (r s n : ℤ) :=
  IsCoprime r n ∧ IsCoprime s n ∧
    ((r = 1 ∧ s = 1 ∧ n = 2) ∨ Node r s n ∨ Node s r n)

lemma swap (h : Realized r s n) : Realized s r n := by
  unfold Realized at *
  tauto

lemma grow (h : Realized r s n) (hrs : IsCoprime r s) :
    Realized r n (3*r*n-s) := by
  obtain ⟨h₁,h₂,h₃⟩ := h
  refine ⟨?_,?_,.inr ?_⟩
  · obtain ⟨a,b,e⟩ := hrs
    exact ⟨a+3*b*n,-b,by linear_combination e⟩
  · obtain ⟨a,b,e⟩ := h₂
    exact ⟨b+3*a*r,-a,by linear_combination e⟩
  rcases h₃ with ⟨rfl,rfl,rfl⟩|g|g
  · exact .inl base
  · exact .inl (nodeLeft g)
  · exact .inr (nodeRight g)

set_option maxHeartbeats 800000 in
lemma tree {r s n : ℤ} (hr : 0 < r) (hs : r ≤ s) (hn : s ≤ n) (hn2 : 2 ≤ n)
    (eq : r^2+s^2+n^2 = 3*r*s*n) : IsCoprime r s ∧ Realized r s n := by
  by_cases h : s = 1
  · have e : r = 1 := by omega
    subst s r
    have en : n = 2 := by nlinarith
    subst n
    exact ⟨⟨1,0,rfl⟩,⟨1,0,rfl⟩,⟨1,0,rfl⟩,.inl ⟨rfl,rfl,rfl⟩⟩
  let z := 3*r*s-n
  have prod : z*n = r^2+s^2 := by unfold z; nlinarith
  have hz : 0 < z := by
    by_contra! h'
    nlinarith [mul_nonpos_of_nonpos_of_nonneg h' (show 0 ≤ n by omega)]
  have neg : r^2+2*s^2 < 3*r*s*s := by
    by_cases h' : r = 1
    · subst r; nlinarith [show 2 ≤ s by omega]
    have h2 : 2 ≤ r := by omega
    nlinarith [mul_nonneg (sub_nonneg.mpr h2) (sq_nonneg s)]
  have sign : (n-s)*(z-s) < 0 := by
    have e : z+n = 3*r*s := by unfold z; ring
    nlinarith only [prod,neg,congrArg (fun t => t*s) e]
  have hz' : z < s := by
    by_contra! h'
    exact (not_lt_of_ge (mul_nonneg (sub_nonneg.mpr hn) (sub_nonneg.mpr h'))) sign
  have hsn : s < n := by
    by_contra! h'
    have e : n = s := by omega
    rw [e,sub_self,zero_mul] at sign
    omega
  have ez : r^2+z^2+s^2 = 3*r*z*s := by unfold z; linear_combination eq
  have recH : IsCoprime r z ∧ Realized r z s := by
    rcases le_total r z with e|e
    · exact tree hr e hz'.le (by omega) ez
    · obtain ⟨a,b⟩ := tree hz e hs (by omega : 2 ≤ s)
        (by linear_combination ez)
      exact ⟨a.symm,swap b⟩
  have g := grow recH.2 recH.1
  rw [show 3*r*s-z = n by unfold z; ring] at g
  exact ⟨recH.2.1,g⟩
termination_by n.toNat
decreasing_by all_goals omega

def Cert (r s n : ℤ) :=
  ∃ X : Mat, Fits X n ∧ (n ∣ X.d*s-r ∨ n ∣ X.d*s+r) ∧
    ∀ x y, x ≠ 0 ∨ y ≠ 0 → n ≤ |F X x y|

lemma nodeCert (h : Node r s n) (hn : 0 ≤ n) : Cert r s n ∧ Cert s r n := by
  obtain ⟨X,Y,w,hx,hy,hz⟩ := h
  obtain ⟨p,q,f,g⟩ := w 1 1 (by decide) (by decide)
  obtain ⟨k,u⟩ := f 0 (by decide) (by decide)
  obtain ⟨t,v⟩ := g 1 (by decide) (by decide)
  have hm := minimumForm (k := k+1+t) (join (t := t+1) u v) hz.2.1 hn
  refine ⟨⟨_,hz,.inl ?_,hm⟩,⟨_,hz,.inr ?_,hm⟩⟩
  · refine ⟨3*Y.b-Y.a,?_⟩
    rw [← hx.2.2,← hy.2.2,← hz.2.2]
    have he := hz.2.1
    rw [← hz.2.2] at he
    have hd := hy.1
    simp only [mul,tr,det] at hd he ⊢
    linear_combination Y.b * he + X.b * hd
  · refine ⟨X.d,?_⟩
    rw [← hx.2.2,← hy.2.2,← hz.2.2]
    have hd := hx.1
    simp only [mul,det] at hd ⊢
    linear_combination -Y.b * hd

lemma certificate (h : Realized r s n) (hn : 0 ≤ n) : Cert r s n := by
  rcases h.2.2 with ⟨rfl,rfl,rfl⟩|g|g
  · have f : Path 0 1 1 0 0 V := single
      ⟨by decide,by decide,by decide,by decide,.inr ⟨rfl,rfl⟩⟩
    exact ⟨V,by unfold Fits; decide,.inl (by decide),
      minimumForm f (by decide : tr V = 3*2) hn⟩
  · exact (nodeCert g hn).1
  · exact (nodeCert g hn).2

lemma orient {u d : ℤ} (hc : IsCoprime s n)
    (hd : n ∣ d*s-r ∨ n ∣ d*s+r) (hu : n ∣ u*s-r ∨ n ∣ u*s+r) :
    n ∣ d-u ∨ n ∣ d+u := by
  rcases hd with hd|hd <;> rcases hu with hu|hu
  · left; apply hc.symm.dvd_of_dvd_mul_right
    convert dvd_sub hd hu using 1; ring
  · right; apply hc.symm.dvd_of_dvd_mul_right
    convert dvd_add hd hu using 1; ring
  · right; apply hc.symm.dvd_of_dvd_mul_right
    convert dvd_add hd hu using 1; ring
  · left; apply hc.symm.dvd_of_dvd_mul_right
    convert dvd_sub hd hu using 1; ring

def Form (n A B C : ℤ) :=
  B^2 - 4*A*C = 9*n^2-4 ∧
  ∀ x y : ℤ, x ≠ 0 ∨ y ≠ 0 → n ≤ |A*x^2+B*x*y+C*y^2|

lemma shifted {B C e w : ℤ} (h : Form n n B C) (he : e^2 = 1) :
    Form n n (e*(B+2*n*w)) (n*w^2+B*w+C) := by
  constructor
  · rw [mul_pow,he]
    linear_combination h.1
  intro x y hz
  have hne : e ≠ 0 := by intro eq; simp [eq] at he
  have hxy : e*x+w*y ≠ 0 ∨ y ≠ 0 := by
    by_cases hy : y = 0
    · left
      rw [hy,mul_zero,add_zero]
      exact mul_ne_zero hne (hz.resolve_right (not_not.mpr hy))
    · exact .inr hy
  convert h.2 (e*x+w*y) y hxy using 2
  linear_combination -n*x^2*he

lemma repForm {u : ℤ} (h : Realized r s n) (hn : 0 ≤ n)
    (hu : n ∣ u*s-r ∨ n ∣ u*s+r) : ∃ C, Form n n (3*n-2*u) C := by
  obtain ⟨X,⟨hd,ht,hb⟩,hm,hmin⟩ := certificate h hn
  unfold tr at ht
  have baseF : Form n n (X.a-X.d) (-X.c) := by
    constructor
    · unfold det at hd
      rw [hb] at hd
      linear_combination (X.a+X.d+3*n)*ht - 4*hd
    intro x y hz
    have he : n*x^2+(X.a-X.d)*x*y + -X.c*y^2 = -F X y x := by
      rw [F,hb]; ring
    rw [he,abs_neg]
    exact hmin y x hz.symm
  rcases orient h.2.1 hm hu with ⟨w,hw⟩|⟨w,hw⟩
  · rw [show 3*n-2*u = 1*((X.a-X.d)+2*n*w) by linear_combination -ht + 2*hw]
    exact ⟨_,shifted baseF (by decide : (1 : ℤ)^2 = 1)⟩
  · rw [show 3*n-2*u = -1*((X.a-X.d)+2*n*(w-3)) by linear_combination ht - 2*hw]
    exact ⟨_,shifted baseF (by decide : (-1 : ℤ)^2 = 1)⟩

lemma rootForm {m : ℕ} {x : ℝ} (hm : 2 ≤ m) (hx : IsRepresentative m x) :
    ∃ A B C : ℤ, Form m A B C ∧ (A : ℝ)*x^2+B*x+C = 0 := by
  obtain ⟨a,b,u,⟨ha,hab,hbm,he⟩,hu,hx⟩ := hx
  have ht := tree (r := a) (s := b) (n := m) (by exact_mod_cast ha)
    (by exact_mod_cast hab) (by exact_mod_cast hbm) (by exact_mod_cast hm)
    (by exact_mod_cast he)
  have hmod : (m : ℤ) ∣ (u : ℤ)*b-a ∨ (m : ℤ) ∣ (u : ℤ)*b+a := by
    rcases hu.1.2 with h|h
    · left
      have e := (Int.natCast_modEq_iff.mpr h).symm.dvd
      push_cast at e
      exact e
    · right; exact_mod_cast h
  obtain ⟨C,hC⟩ := repForm ht.2 (by positivity) hmod
  refine ⟨_,_,_,hC,?_⟩
  have hn : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hd : (3*(m : ℝ)-2*u)^2-4*m*C = 9*(m : ℝ)^2-4 := by exact_mod_cast hC.1
  have eq : 2*(m : ℝ)*x+(3*m-2*u) = Real.sqrt (9*(m : ℝ)^2-4) := by
    rw [hx, mul_div_cancel₀ _ (by linarith : 2*(m : ℝ) ≠ 0)]
    ring
  have es := congrArg (fun z : ℝ => z^2) eq
  rw [Real.sq_sqrt (by nlinarith)] at es
  push_cast
  apply mul_left_cancel₀ (by linarith : 4*(m : ℝ) ≠ 0)
  linear_combination es - hd

set_option maxHeartbeats 1000000 in
lemma transfer {A B C : ℤ} {x α : ℝ} (h : Form n A B C)
    (hx : (A : ℝ)*x^2+B*x+C = 0) (he : Equivalent x α) :
    ∃ D E G : ℤ, Form n D E G ∧ (D : ℝ)*α^2+E*α+G = 0 := by
  obtain ⟨a,b,c,d,hd,hden,hα⟩ := he
  let D := A*d^2-B*d*c+C*c^2
  let E := -2*A*d*b+B*(d*a+b*c)-2*C*c*a
  let G := A*b^2-B*b*a+C*a^2
  have hs : (a*d-b*c)^2 = 1 := by rw [← sq_abs,hd,one_pow]
  refine ⟨D,E,G,⟨?_,?_⟩,?_⟩
  · calc
      E^2 - 4*D*G = (B^2-4*A*C)*(a*d-b*c)^2 := by dsimp [D,E,G]; ring
      _ = _ := by rw [hs,mul_one,h.1]
  · intro p q hz
    have ha : a*d-b*c ≠ 0 := by intro e; simp [e] at hd
    have hne : d*p-b*q ≠ 0 ∨ a*q-c*p ≠ 0 := by
      by_contra! f
      apply hz.elim
      · intro hp
        apply mul_ne_zero ha hp
        linear_combination a*f.1 + b*f.2
      · intro hq
        apply mul_ne_zero ha hq
        linear_combination c*f.1 + d*f.2
    convert h.2 (d*p-b*q) (a*q-c*p) hne using 2
    dsimp [D,E,G]
    ring
  · have e : (d : ℝ)*α-b = x*((a : ℝ)-c*α) := by
      linear_combination (eq_div_iff hden).mp hα
    calc
      (D : ℝ)*α^2+E*α+G = (A : ℝ)*(d*α-b)^2+B*(d*α-b)*(a-c*α)+C*(a-c*α)^2 := by
        dsimp [D,E,G]
        push_cast
        ring
      _ = ((A : ℝ)*x^2+B*x+C)*(a-c*α)^2 := by rw [e]; ring
      _ = 0 := by rw [hx,zero_mul]

lemma gap {m n : ℕ} {A B C : ℤ} {α : ℝ} (hn : 2 ≤ n) (hm : n < m)
    (h : Form n A B C) (hr : (A : ℝ)*α^2+B*α+C = 0) :
    1 ≤ Real.sqrt (9-4/(m : ℝ)^2) ∧
      |2*(A : ℝ)*α+B| < (n : ℝ)*Real.sqrt (9-4/(m : ℝ)^2) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hm' : (n : ℝ) < m := by exact_mod_cast hm
  have hm2 : (4 : ℝ) < (m : ℝ)^2 := by nlinarith
  have he : (4 : ℝ)/(m : ℝ)^2 < 1 := by
    rw [div_lt_iff₀ (by linarith : 0 < (m : ℝ)^2)]
    linarith
  have hd : (B : ℝ)^2-4*A*C = 9*(n : ℝ)^2-4 := by exact_mod_cast h.1
  have hder : (2*(A : ℝ)*α+B)^2 = 9*(n : ℝ)^2-4 := by
    linear_combination hd + 4*(A : ℝ)*hr
  have hpos : 0 ≤ 9-4/(m : ℝ)^2 := by linarith
  constructor
  · apply (sq_le_sq₀ zero_le_one (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt hpos]
    linarith
  apply (sq_lt_sq₀ (abs_nonneg _) (by positivity)).mp
  rw [sq_abs,hder,mul_pow,Real.sq_sqrt hpos]
  have hlt : (n : ℝ)^2*(4/(m : ℝ)^2) < 4 := by
    rw [← mul_div_assoc,div_lt_iff₀ (by linarith : 0 < (m : ℝ)^2)]
    nlinarith
  linarith

-- At a root the absolute derivative is the square root of the discriminant.
-- The positive gap absorbs the quadratic error for all large denominators.
set_option maxHeartbeats 600000 in
lemma finiteForm {n : ℕ} {A B C : ℤ} {α T : ℝ} (hn : 2 ≤ n) (h : Form n A B C)
    (hr : (A : ℝ)*α^2+B*α+C = 0) (ht : 1 ≤ T)
    (hg : |2*(A : ℝ)*α+B| < (n : ℝ)*T) :
    Set.Finite {q : ℕ | 0 < q ∧ ∃ p : ℤ, |α-(p : ℝ)/q| < 1/(T*(q : ℝ)^2)} := by
  let δ := (n : ℝ)*T - |2*(A : ℝ)*α+B|
  have hd : 0 < δ := sub_pos.mpr hg
  have ht0 : 0 < T := by linarith
  obtain ⟨N,hN⟩ := exists_nat_gt (|(A : ℝ)|/δ)
  apply (Set.finite_lt_nat N).subset
  rintro q ⟨hq,p,hp⟩
  change q < N
  by_contra! hqN
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hq2 : (N : ℝ) ≤ (q : ℝ)^2 := by
    nlinarith [show (N : ℝ) ≤ q by exact_mod_cast hqN]
  have hA := (div_lt_iff₀ hd).mp (hN.trans_le hq2)
  let t := (p : ℝ)/q
  change |α-t| < 1/(T*(q : ℝ)^2) at hp
  rw [abs_sub_comm,lt_div_iff₀ (by positivity)] at hp
  have htq : |t-α| * (q : ℝ)^2 < 1 := by
    nlinarith only [hp,mul_le_mul_of_nonneg_left ht
      (mul_nonneg (abs_nonneg (t-α)) (sq_nonneg (q : ℝ)))]
  have he : |(A : ℝ)| * |t-α| ≤ δ := by
    nlinarith only [mul_le_mul_of_nonneg_right hA.le (abs_nonneg (t-α)),
      mul_lt_mul_of_pos_right htq hd]
  have hbd : |(A : ℝ)*(t-α)+(2*A*α+B)| ≤ (n : ℝ)*T := by
    apply (abs_add_le _ _).trans
    rw [abs_mul]
    unfold δ at he
    linarith
  let z := A*p^2+B*p*(q : ℤ)+C*(q : ℤ)^2
  have hz : (n : ℝ) ≤ |(z : ℝ)| := by
    exact_mod_cast h.2 p q (.inr (by omega))
  have heval : (z : ℝ) = ((A : ℝ)*t^2+B*t+C)*(q : ℝ)^2 := by
    dsimp [z]
    push_cast
    rw [← show t*(q : ℝ) = p from div_mul_cancel₀ _ hq0.ne']
    ring
  have hf : (A : ℝ)*t^2+B*t+C = (t-α)*((A : ℝ)*(t-α)+(2*A*α+B)) := by
    linear_combination hr
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  apply (not_lt_of_ge hz)
  calc
    |(z : ℝ)| = |t-α| * (q : ℝ)^2* |(A : ℝ)*(t-α)+(2*A*α+B)| := by
      rw [heval,hf,abs_mul,abs_mul,abs_of_nonneg (sq_nonneg (q : ℝ))]
      ring
    _ ≤ |t-α| * (q : ℝ)^2*((n : ℝ)*T) :=
      mul_le_mul_of_nonneg_left hbd (by positivity)
    _ < n := by nlinarith only [mul_lt_mul_of_pos_right hp hn0]

end MarkoffMin

open MarkoffMin

theorem OMA.solution : OMA.R_mo_397754_R1.H3 := by
  intro m n _ hn hm α _ x hx he
  obtain ⟨A,B,C,h,hr⟩ := rootForm hn hx
  obtain ⟨D,E,G,g,gr⟩ := transfer h hr he
  obtain ⟨ht,hg⟩ := gap hn hm g gr
  exact finiteForm hn g gr ht hg
