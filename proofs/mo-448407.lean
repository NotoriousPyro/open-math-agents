import OMAStatements.S_mo_448407
import Mathlib

-- Credit: @sunidhiashtekar
-- Uses note #1835967


namespace PlaneCrossings

abbrev Point := ℝ × ℝ

def turn (a b c : Point) : ℝ :=
  (b.1-a.1)*(c.2-a.2)-(b.2-a.2)*(c.1-a.1)

theorem turn_nonzero {a b c : Point} (ab : a≠b)
    (good : ¬Collinear ℝ ({a,b,c} : Set Point)) : turn a b c≠0 := by
  intro det
  apply good
  apply (collinear_iff_of_mem (p₀:=a) (by simp : a ∈ ({a,b,c} : Set Point))).mpr
  refine ⟨b-a,?_⟩
  intro p hp
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hp
  rcases hp with hp|hp|hp <;> subst p
  · exact ⟨0,by simp⟩
  · exact ⟨1,by simp⟩
  · unfold turn at det
    by_cases dx : b.1-a.1=0
    · have dy : b.2-a.2≠0 := by
        intro yy
        exact ab (Prod.ext (by linarith) (by linarith))
      refine ⟨(c.2-a.2)/(b.2-a.2),?_⟩
      apply Prod.ext
      · change c.1=(c.2-a.2)/(b.2-a.2)*(b.1-a.1)+a.1
        have h : (b.2-a.2)*(c.1-a.1)=0 := by rw [dx] at det; linarith
        rw [dx,mul_zero,zero_add]
        linarith [(mul_eq_zero.mp h).resolve_left dy]
      · change c.2=(c.2-a.2)/(b.2-a.2)*(b.2-a.2)+a.2
        field_simp <;> try ring
    · refine ⟨(c.1-a.1)/(b.1-a.1),?_⟩
      apply Prod.ext
      · change c.1=(c.1-a.1)/(b.1-a.1)*(b.1-a.1)+a.1
        field_simp <;> try ring
      · change c.2=(c.1-a.1)/(b.1-a.1)*(b.2-a.2)+a.2
        field_simp <;> try ring
        linear_combination det

def Meet (a b c d : Point) : Prop :=
  ∃ z, z ∈ openSegment ℝ a b ∧ z ∈ openSegment ℝ c d

private theorem weights {u v : ℝ} (h : 0<u*v) :
    u+v≠0 ∧ 0<u/(u+v) ∧ 0<v/(u+v) := by
  rcases mul_pos_iff.mp h with ⟨a,b⟩|⟨a,b⟩
  · have pos := add_pos a b
    exact ⟨pos.ne',div_pos a pos,div_pos b pos⟩
  · have neg := add_neg a b
    exact ⟨neg.ne,div_pos_of_neg_of_neg a neg,div_pos_of_neg_of_neg b neg⟩

theorem meet_of_weights {a b c d : Point} {u v r s : ℝ} (left : 0<u*v) (right : 0<r*s)
    (total : u+v+r+s=0)
    (x : u*a.1+v*b.1+r*c.1+s*d.1=0) (y : u*a.2+v*b.2+r*c.2+s*d.2=0) :
    Meet a b c d := by
  obtain ⟨l,hl,hl'⟩ := weights left
  obtain ⟨k,hk,hk'⟩ := weights right
  refine ⟨(u/(u+v)) • a+(v/(u+v)) • b,
    ⟨_,_,hl,hl',by rw [← add_div,div_self l],rfl⟩,
    ⟨_,_,hk,hk',by rw [← add_div,div_self k],?_⟩⟩
  have eq : r+s= -(u+v) := by linarith
  apply Prod.ext
  · change r/(r+s)*c.1+s/(r+s)*d.1=u/(u+v)*a.1+v/(u+v)*b.1
    rw [eq]
    field_simp
    linear_combination -x
  · change r/(r+s)*c.2+s/(r+s)*d.2=u/(u+v)*a.2+v/(u+v)*b.2
    rw [eq]
    field_simp
    linear_combination -y

/-- Two positive and two negative coefficients in the affine dependence
give the unique crossing partition of the four labelled points. -/
theorem some_meet {a b c d : Point} (h : 0<
    turn b c d * (-turn a c d) * turn a b d * (-turn a b c)) :
    Meet a b c d ∨ Meet a c b d ∨ Meet a d b c := by
  let u := turn b c d
  let v := -turn a c d
  let r := turn a b d
  let s := -turn a b c
  change 0<u*v*r*s at h
  have tot : u+v+r+s=0 := by simp only [u,v,r,s,turn]; ring
  have xx : u*a.1+v*b.1+r*c.1+s*d.1=0 := by simp only [u,v,r,s,turn]; ring
  have yy : u*a.2+v*b.2+r*c.2+s*d.2=0 := by simp only [u,v,r,s,turn]; ring
  by_cases uv : 0<u*v
  · left
    have rs : 0<r*s := pos_of_mul_pos_right (by rwa [← mul_assoc] : 0<(u*v)*(r*s)) uv.le
    exact meet_of_weights uv rs tot xx yy
  by_cases ur : 0<u*r
  · right; left
    have vs : 0<v*s := pos_of_mul_pos_right (by simpa only [mul_assoc,mul_comm,mul_left_comm] using h : 0<(u*r)*(v*s)) ur.le
    apply meet_of_weights ur vs <;> linarith
  · right; right
    have vr : 0<v*r := by
      have nz : u≠0 := by intro z; simp [z] at h
      have nv : v≠0 := by intro z; simp [z] at h
      have nr : r≠0 := by intro z; simp [z] at h
      rcases lt_or_gt_of_ne nz with z|z
      · exact mul_pos (lt_of_le_of_ne (nonneg_of_mul_nonpos_right (le_of_not_gt uv) z) nv.symm)
          (lt_of_le_of_ne (nonneg_of_mul_nonpos_right (le_of_not_gt ur) z) nr.symm)
      · exact mul_pos_of_neg_of_neg (lt_of_le_of_ne (nonpos_of_mul_nonpos_right (le_of_not_gt uv) z) nv)
          (lt_of_le_of_ne (nonpos_of_mul_nonpos_right (le_of_not_gt ur) z) nr)
    have us : 0<u*s := pos_of_mul_pos_right (by simpa only [mul_assoc,mul_comm,mul_left_comm] using h : 0<(v*r)*(u*s)) vr.le
    apply meet_of_weights us vr <;> linarith

end PlaneCrossings

namespace PlaneCrossings

def balance (a b c d : Point) := turn b c d*(-turn a c d)*turn a b d*(-turn a b c)

/-- The five sign products multiply to a square, since every triple occurs
twice. At least one quadruple has two coefficients of each sign. -/
theorem five_positive (f : Fin 5 → Point)
    (nz : ∀ i j k : Fin 5, i<j → j<k → turn (f i) (f j) (f k) ≠ 0) :
    ∃ i j k l : Fin 5, i<j ∧ j<k ∧ k<l ∧ 0<balance (f i) (f j) (f k) (f l) := by
  let q0 := balance (f 0) (f 1) (f 2) (f 3)
  let q1 := balance (f 0) (f 1) (f 2) (f 4)
  let q2 := balance (f 0) (f 1) (f 3) (f 4)
  let q3 := balance (f 0) (f 2) (f 3) (f 4)
  let q4 := balance (f 1) (f 2) (f 3) (f 4)
  let prod := turn (f 0) (f 1) (f 2)*
    turn (f 0) (f 1) (f 3)*
    turn (f 0) (f 1) (f 4)*
    turn (f 0) (f 2) (f 3)*
    turn (f 0) (f 2) (f 4)*
    turn (f 0) (f 3) (f 4)*
    turn (f 1) (f 2) (f 3)*
    turn (f 1) (f 2) (f 4)*
    turn (f 1) (f 3) (f 4)*
    turn (f 2) (f 3) (f 4)
  have pos : 0<prod^2 := sq_pos_of_ne_zero (by
    dsimp only [prod]
    repeat' apply mul_ne_zero
    all_goals exact nz _ _ _ (by decide) (by decide))
  have identity : q0*q1*q2*q3*q4=prod^2 := by simp only [q0,q1,q2,q3,q4,prod,balance]; ring
  rw [← identity] at pos
  by_contra! bad
  have h0 : q0≤0 := bad 0 1 2 3 (by decide) (by decide) (by decide)
  have h1 : q1≤0 := bad 0 1 2 4 (by decide) (by decide) (by decide)
  have h2 : q2≤0 := bad 0 1 3 4 (by decide) (by decide) (by decide)
  have h3 : q3≤0 := bad 0 2 3 4 (by decide) (by decide) (by decide)
  have h4 : q4≤0 := bad 1 2 3 4 (by decide) (by decide) (by decide)
  have nonneg : 0≤q0*q1*q2*q3 := by
    rw [mul_assoc (q0*q1) q2 q3]
    exact mul_nonneg (mul_nonneg_of_nonpos_of_nonpos h0 h1) (mul_nonneg_of_nonpos_of_nonpos h2 h3)
  exact (not_le_of_gt pos) (mul_nonpos_of_nonneg_of_nonpos nonneg h4)

end PlaneCrossings

namespace PlaneCrossings

noncomputable def positiveBit (x : ℝ) : Bool := decide (0<x)

private theorem bit_mul {x y : ℝ} (nx : x≠0) (ny : y≠0) :
    positiveBit (x*y)=(positiveBit x == positiveBit y) := by
  rcases lt_or_gt_of_ne nx with h|h <;> rcases lt_or_gt_of_ne ny with k|k <;>
    simp [positiveBit,mul_pos_iff,h,k,asymm h,asymm k]

noncomputable def fiveBits (a b c d e : Point) := [
  positiveBit (balance a b c d),positiveBit (balance a b c e),
  positiveBit (balance a b d e),positiveBit (balance a c d e),positiveBit (balance b c d e)]

theorem five_parity (f : Fin 5 → Point)
    (nz : ∀ i j k : Fin 5, i<j → j<k → turn (f i) (f j) (f k)≠0) :
    (fiveBits (f 0) (f 1) (f 2) (f 3) (f 4)).count true % 2=1 := by
  let q0 := balance (f 0) (f 1) (f 2) (f 3)
  let q1 := balance (f 0) (f 1) (f 2) (f 4)
  let q2 := balance (f 0) (f 1) (f 3) (f 4)
  let q3 := balance (f 0) (f 2) (f 3) (f 4)
  let q4 := balance (f 1) (f 2) (f 3) (f 4)
  let prod := turn (f 0) (f 1) (f 2)*
    turn (f 0) (f 1) (f 3)*
    turn (f 0) (f 1) (f 4)*
    turn (f 0) (f 2) (f 3)*
    turn (f 0) (f 2) (f 4)*
    turn (f 0) (f 3) (f 4)*
    turn (f 1) (f 2) (f 3)*
    turn (f 1) (f 2) (f 4)*
    turn (f 1) (f 3) (f 4)*
    turn (f 2) (f 3) (f 4)
  have pos : 0<prod^2 := sq_pos_of_ne_zero (by
    dsimp only [prod]
    repeat' apply mul_ne_zero
    all_goals exact nz _ _ _ (by decide) (by decide))
  have identity : q0*q1*q2*q3*q4=prod^2 := by simp only [q0,q1,q2,q3,q4,prod,balance]; ring
  rw [← identity] at pos
  have sign : positiveBit (q0*q1*q2*q3*q4)=true := decide_eq_true pos
  have n0 : q0≠0 := by intro eq; simp [eq] at pos
  have n1 : q1≠0 := by intro eq; simp [eq] at pos
  have n2 : q2≠0 := by intro eq; simp [eq] at pos
  have n3 : q3≠0 := by intro eq; simp [eq] at pos
  have n4 : q4≠0 := by intro eq; simp [eq] at pos
  simp only [bit_mul (mul_ne_zero (mul_ne_zero (mul_ne_zero n0 n1) n2) n3) n4,
    bit_mul (mul_ne_zero (mul_ne_zero n0 n1) n2) n3,bit_mul (mul_ne_zero n0 n1) n2,
    bit_mul n0 n1] at sign
  have bits : ∀ a b c d e : Bool, (((a==b)==c)==d)==e →
      [a,b,c,d,e].count true % 2=1 := by decide
  exact bits _ _ _ _ _ sign

end PlaneCrossings

namespace PlaneCrossings
open OMA.S_mo_448407

private theorem yields_inner {P : Finset Point} {a b c d : Point}
    (ha : a∈P) (hb : b∈P) (hc : c∈P) (hd : d∈P)
    (ab : a≠b) (cd : c≠d) (ac : a≠c) (ad : a≠d) (cross : Meet a b c d) :
    (innerPoints P).Nonempty := by
  obtain ⟨z,first,second⟩ := cross
  have diff : ({a,b} : Set Point) ≠ {c,d} := by
    intro eq
    have mem : a ∈ ({c,d} : Set Point) := eq ▸ (by simp : a ∈ ({a,b} : Set Point))
    simpa [ac,ad] using mem
  exact ⟨z,a,ha,b,hb,c,hc,d,hd,ab,cd,diff,first,second⟩

theorem five_crosses (P : Finset Point) (general : NoThreeCollinear P) (card : P.card=5) :
    (innerPoints P).Nonempty := by
  classical
  let enum : Fin 5 ≃ ↥P := (Fintype.equivFinOfCardEq (by simpa using card)).symm
  let f (i : Fin 5) : Point := (enum i).val
  have inj : Function.Injective f := Subtype.val_injective.comp enum.injective
  have mem (i : Fin 5) : f i ∈ P := (enum i).property
  have nz (i j k : Fin 5) (ij : i<j) (jk : j<k) : turn (f i) (f j) (f k)≠0 :=
    turn_nonzero (inj.ne ij.ne) (general _ (mem i) _ (mem j) _ (mem k)
      (inj.ne ij.ne) (inj.ne (ij.trans jk).ne) (inj.ne jk.ne))
  obtain ⟨i,j,k,l,ij,jk,kl,pos⟩ := five_positive f nz
  have ne {i j : Fin 5} (lt : i<j) : f i≠f j := inj.ne lt.ne
  rcases some_meet pos with cross|cross|cross
  · exact yields_inner (mem i) (mem j) (mem k) (mem l)
      (ne ij) (ne kl) (ne (ij.trans jk)) (ne ((ij.trans jk).trans kl)) cross
  · exact yields_inner (mem i) (mem k) (mem j) (mem l)
      (ne (ij.trans jk)) (ne (jk.trans kl)) (ne ij) (ne ((ij.trans jk).trans kl)) cross
  · exact yields_inner (mem i) (mem l) (mem j) (mem k)
      (ne ((ij.trans jk).trans kl)) (ne jk) (ne ij) (ne (ij.trans jk)) cross
end PlaneCrossings

namespace PlaneCrossings

private theorem turn_at {a b c d z : Point} {u v : ℝ} (sum : u+v=1)
    (rep : u • a+v • b=z) : turn c d z=u*turn c d a+v*turn c d b := by
  subst z
  change ((d.1-c.1)*((u*a.2+v*b.2)-c.2)-(d.2-c.2)*((u*a.1+v*b.1)-c.1))=_
  unfold turn
  linear_combination (c.2*(d.1-c.1)-c.1*(d.2-c.2))*(sum)

theorem turn_line {a b z : Point} (h : z∈openSegment ℝ a b) : turn a b z=0 := by
  obtain ⟨u,v,_,_,sum,rep⟩ := h
  rw [turn_at sum rep]
  simp [turn,mul_comm]

/-- Distinct chords through an interior point cannot have a common endpoint. -/
theorem incident_impossible {a b c z : Point} (gen : turn a b c≠0)
    (first : z∈openSegment ℝ a b) (second : z∈openSegment ℝ a c) : False := by
  have zero := turn_line first
  obtain ⟨u,v,_,pos,sum,rep⟩ := second
  rw [turn_at sum rep] at zero
  have self : turn a b a=0 := by simp [turn]
  rw [self,mul_zero,zero_add] at zero
  exact (mul_ne_zero pos.ne' gen) zero

private theorem crosses_ratio {a b c d z : Point} {u v : ℝ}
    (sum : u+v=1) (rep : u • a+v • b=z) (other : z∈openSegment ℝ c d) :
    u*(-turn a c d)=v*turn b c d := by
  have h := turn_line other
  rw [turn_at sum rep] at h
  unfold turn at *
  linear_combination -h

theorem meet_unique {a b c d z z' : Point} (nz : turn b c d≠0)
    (hz : z∈openSegment ℝ a b) (other : z∈openSegment ℝ c d)
    (hz' : z'∈openSegment ℝ a b) (other' : z'∈openSegment ℝ c d) : z=z' := by
  obtain ⟨u,v,pu,pv,sum,rep⟩ := hz
  obtain ⟨s,t,ps,pt,st,rep'⟩ := hz'
  have h := crosses_ratio sum rep other
  have h' := crosses_ratio st rep' other'
  have eq : (u-s)*turn b c d=0 := by
    linear_combination s*h-u*h'-(u*st-s*sum)*turn b c d
  have us : u=s := sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_right nz)
  have vt : v=t := by linarith
  simpa only [us,vt,rep'] using rep.symm

/-- The crossing partition is determined by the signs of the four affine minors. -/
theorem signs_of_meet {a b c d : Point} (nz : turn b c d≠0) (hit : Meet a b c d) :
    0<turn b c d*(-turn a c d) ∧ turn b c d*turn a b d<0 ∧ turn b c d*(-turn a b c)<0 := by
  obtain ⟨z,first,second⟩ := hit
  obtain ⟨u,v,pu,pv,sum,rep⟩ := first
  obtain ⟨r,s,pr,ps,rs,rep'⟩ := second
  have coordinate (i j : Point) :
      u*turn i j a+v*turn i j b=r*turn i j c+s*turn i j d :=
    (turn_at sum rep).symm.trans (turn_at rs rep')
  have h := coordinate c d
  have j := coordinate b d
  have k := coordinate b c
  have p : u*(-turn a c d)=v*turn b c d := by unfold turn at *; linear_combination -h
  have q : u*turn a b d= -r*turn b c d := by unfold turn at *; linear_combination j
  have l : u*(-turn a b c)= -s*turn b c d := by unfold turn at *; linear_combination -k
  have sq := sq_pos_of_ne_zero nz
  have eq1 : u*(turn b c d*(-turn a c d))=v*(turn b c d)^2 := by linear_combination (turn b c d)*p
  have eq2 : u*(turn b c d*turn a b d)= -r*(turn b c d)^2 := by linear_combination (turn b c d)*q
  have eq3 : u*(turn b c d*(-turn a b c))= -s*(turn b c d)^2 := by linear_combination (turn b c d)*l
  exact ⟨pos_of_mul_pos_right (eq1 ▸ mul_pos pv sq) pu.le,
    neg_of_mul_neg_right (eq2 ▸ mul_neg_of_neg_of_pos (neg_neg_of_pos pr) sq) pu.le,
    neg_of_mul_neg_right (eq3 ▸ mul_neg_of_neg_of_pos (neg_neg_of_pos ps) sq) pu.le⟩
end PlaneCrossings

namespace PlaneCrossings

def At (a b c d z : Point) : Prop :=
  z∈openSegment ℝ a b ∧ z∈openSegment ℝ c d

def quadSite (a b c d z : Point) := At a b c d z ∨ At a c b d z ∨ At a d b c z

private theorem turn_swap (a b c : Point) : turn a c b= -turn a b c := by unfold turn; ring
private theorem turn_cycle (a b c : Point) : turn c a b=turn a b c := by unfold turn; ring

private def abSign (a b c d : Point) := turn b c d*(-turn a c d)
private def acSign (a b c d : Point) := turn b c d*turn a b d
private def adSign (a b c d : Point) := turn b c d*(-turn a b c)

private theorem quad_signs {a b c d : Point} (nz : turn b c d≠0) :
    (Meet a b c d → 0<abSign a b c d ∧ acSign a b c d<0 ∧ adSign a b c d<0) ∧
    (Meet a c b d → abSign a b c d<0 ∧ 0<acSign a b c d ∧ adSign a b c d<0) ∧
    (Meet a d b c → abSign a b c d<0 ∧ acSign a b c d<0 ∧ 0<adSign a b c d) := by
  have swap : turn c b d= -turn b c d := by unfold turn; ring
  have cyc : turn d b c=turn b c d := turn_cycle ..
  refine ⟨signs_of_meet nz,?_,?_⟩
  · intro h
    obtain ⟨x,y,z⟩ := signs_of_meet (swap ▸ neg_ne_zero.mpr nz) h
    rw [swap,turn_swap a b c] at z
    rw [swap] at x y
    exact ⟨by simpa [abSign] using y,by simpa [acSign] using x,by simpa [adSign] using z⟩
  · intro h
    obtain ⟨x,y,z⟩ := signs_of_meet (cyc ▸ nz) h
    rw [cyc] at x y z
    rw [turn_swap a c d] at y
    rw [turn_swap a b d] at z
    exact ⟨y,by simpa [acSign] using z,x⟩

theorem site_iff_balance {a b c d : Point} (nz : turn b c d≠0) :
    (∃ z, quadSite a b c d z) ↔ 0<balance a b c d := by
  constructor
  · rintro ⟨z,first|second|third⟩
    all_goals
      have id : abSign a b c d*acSign a b c d*adSign a b c d=
          (turn b c d)^2*balance a b c d := by
        unfold abSign acSign adSign balance
        ring
      apply pos_of_mul_pos_right (a:=(turn b c d)^2) _ (sq_nonneg _)
      rw [← id]
    · obtain ⟨p,q,r⟩ := (quad_signs nz).1 ⟨z,first⟩
      exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg p q) r
    · obtain ⟨p,q,r⟩ := (quad_signs nz).2.1 ⟨z,second⟩
      exact mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos p q) r
    · obtain ⟨p,q,r⟩ := (quad_signs nz).2.2 ⟨z,third⟩
      exact mul_pos (mul_pos_of_neg_of_neg p q) r
  · intro h
    rcases some_meet h with ⟨z,p⟩|⟨z,p⟩|⟨z,p⟩
    · exact ⟨z,Or.inl p⟩
    · exact ⟨z,Or.inr (Or.inl p)⟩
    · exact ⟨z,Or.inr (Or.inr p)⟩

theorem quadSite_unique {a b c d u v : Point} (nz : turn b c d≠0)
    (x : quadSite a b c d u) (y : quadSite a b c d v) : u=v := by
  have swap : turn c b d= -turn b c d := by unfold turn; ring
  have first {z} (h : At a b c d z) := (quad_signs nz).1 ⟨z,h⟩
  have second {z} (h : At a c b d z) := (quad_signs nz).2.1 ⟨z,h⟩
  have third {z} (h : At a d b c z) := (quad_signs nz).2.2 ⟨z,h⟩
  rcases x with x|x|x <;> rcases y with y|y|y
  · exact meet_unique nz x.1 x.2 y.1 y.2
  · linarith [(first x).1,(second y).1]
  · linarith [(first x).1,(third y).1]
  · linarith [(second x).1,(first y).1]
  · exact meet_unique (swap ▸ neg_ne_zero.mpr nz) x.1 x.2 y.1 y.2
  · linarith [(second x).2.1,(third y).2.1]
  · linarith [(third x).1,(first y).1]
  · linarith [(third x).2.1,(second y).2.1]
  · exact meet_unique ((turn_cycle b c d) ▸ nz) x.1 x.2 y.1 y.2

end PlaneCrossings

namespace PlaneCrossings.Local

abbrev Edge := ℕ × ℕ

def edges (n : ℕ) := (List.range n).flatMap fun i =>
  ((List.range n).filter (i<·)).map (i,·)

def separate (a b : Edge) : Bool :=
  a.1 != b.1 && a.1 != b.2 && a.2 != b.1 && a.2 != b.2

def matchings : List Edge → List (List Edge)
  | [] => [[]]
  | a::as =>
    let ms := matchings as
    ms ++ ((ms.filter fun m => m.all (separate a)).map (a::·))

theorem matchings_complete (es : List Edge) (p : Edge → Bool)
    (disjoint : (es.filter p).Pairwise (fun a b => separate a b=true)) :
    es.filter p ∈ matchings es := by
  induction es with
  | nil => simp [matchings]
  | cons a es ih =>
    by_cases take : p a=true
    · simp only [List.filter_cons_of_pos take,List.pairwise_cons] at disjoint
      simp only [List.filter_cons_of_pos take,matchings,List.mem_append,List.mem_map]
      exact Or.inr ⟨_,List.mem_filter.mpr ⟨ih disjoint.2,List.all_eq_true.mpr disjoint.1⟩,rfl⟩
    · simp only [List.filter_cons_of_neg take] at disjoint ⊢
      exact List.mem_append_left _ (ih disjoint)

def subsets (k : ℕ) (vs : List ℕ) := vs.sublists.filter (fun s => s.length==k)

def chord (a b : ℕ) : Edge := (min a b,max a b)

def hasCross (m : List Edge) : List ℕ → Bool
  | [a,b,c,d] =>
    (m.contains (chord a b) && m.contains (chord c d)) ||
    (m.contains (chord a c) && m.contains (chord b d)) ||
    (m.contains (chord a d) && m.contains (chord b c))
  | _ => false

def localRules (n : ℕ) (m k : List Edge) :=
  let vs := List.range n
  ((subsets 4 vs).all fun q => !(hasCross m q && hasCross k q)) &&
    (subsets 5 vs).all fun f =>
      ((subsets 4 f).filter (fun q => hasCross m q || hasCross k q)).length%2==1

def twoSitesImpossible (n : ℕ) :=
  let sites := (matchings (edges n)).filter fun m => decide (2 ≤ m.length)
  sites.all fun m => sites.all fun k => !localRules n m k

theorem no_two_matchings {n : ℕ} (size : n≤6) {m k : List Edge}
    (first : m ∈ matchings (edges n)) (second : k ∈ matchings (edges n))
    (one : 2 ≤ m.length) (two : 2 ≤ k.length) : localRules n m k=false := by
  have checks : (List.range 7).all twoSitesImpossible=true := by decide +kernel
  have check := List.all_eq_true.mp checks n (List.mem_range.mpr (by omega))
  have left := List.all_eq_true.mp check m (List.mem_filter.mpr ⟨first,decide_eq_true one⟩)
  have right := List.all_eq_true.mp left k (List.mem_filter.mpr ⟨second,decide_eq_true two⟩)
  simpa using right

end PlaneCrossings.Local

namespace PlaneCrossings.Local
open OMA.S_mo_448407

private theorem edge_mem {n i j : ℕ} : (i,j) ∈ edges n ↔ i<j ∧ j<n := by
  simp [edges]
  omega

noncomputable def atSite (n : ℕ) (f : ℕ → Point) (z : Point) : List Edge := by
  classical
  exact (edges n).filter fun e => decide (z∈openSegment ℝ (f e.1) (f e.2))

theorem chord_at {i j n : ℕ} {f : ℕ → Point} {z : Point} (ine : i≠j) (hi : i<n) (hj : j<n) :
    chord i j ∈ atSite n f z ↔ z∈openSegment ℝ (f i) (f j) := by
  rcases lt_or_gt_of_ne ine with ij|ji
  · simp [atSite,chord,min_eq_left ij.le,max_eq_right ij.le,edge_mem,ij,hj]
  · simp [atSite,chord,min_eq_right ji.le,max_eq_left ji.le,edge_mem,ji,hi,
      openSegment_symm ℝ (f j) (f i)]

theorem cross_at {n a b c d : ℕ} {f : ℕ → Point} {z : Point}
    (ab : a<b) (bc : b<c) (cd : c<d) (dn : d<n) :
    hasCross (atSite n f z) [a,b,c,d]=true ↔ quadSite (f a) (f b) (f c) (f d) z := by
  simp only [hasCross,Bool.or_eq_true,Bool.and_eq_true,List.contains_iff_mem]
  rw [chord_at ab.ne (by omega) (by omega),chord_at cd.ne (by omega) dn,
      chord_at (ab.trans bc).ne (by omega) (by omega),chord_at (bc.trans cd).ne (by omega) dn,
      chord_at ((ab.trans bc).trans cd).ne (by omega) dn,chord_at bc.ne (by omega) (by omega)]
  exact or_assoc

def General (n : ℕ) (f : ℕ → Point) : Prop :=
  ∀ i j k, i<n → j<n → k<n → i≠j → i≠k → j≠k → turn (f i) (f j) (f k)≠0

theorem atSite_matching {n : ℕ} {f : ℕ → Point} {z : Point} (size : n≤6) (gen : General n f) :
    atSite n f z ∈ matchings (edges n) := by
  classical
  have nodup : (edges n).Nodup := by
    have test : (List.range 7).all (fun i => decide (edges i).Nodup)=true := by decide
    exact of_decide_eq_true (List.all_eq_true.mp test n (List.mem_range.mpr (by omega)))
  apply matchings_complete
  apply (nodup.filter _).pairwise_of_forall_ne
  rintro ⟨a,b⟩ ha ⟨c,d⟩ hc ne
  obtain ⟨e1,h1⟩ := List.mem_filter.mp ha
  obtain ⟨e2,h2⟩ := List.mem_filter.mp hc
  obtain ⟨ab,bn⟩ := edge_mem.mp e1
  obtain ⟨cd,dn⟩ := edge_mem.mp e2
  change decide (z∈openSegment ℝ (f a) (f b))=true at h1
  change decide (z∈openSegment ℝ (f c) (f d))=true at h2
  have hit1 := of_decide_eq_true h1
  have hit2 := of_decide_eq_true h2
  have rev1 : z∈openSegment ℝ (f b) (f a) := openSegment_symm ℝ (f a) (f b) ▸ hit1
  have rev2 : z∈openSegment ℝ (f d) (f c) := openSegment_symm ℝ (f c) (f d) ▸ hit2
  simp only [separate,Bool.and_eq_true,bne_iff_ne]
  constructor
  · constructor
    · constructor
      · rintro rfl
        exact incident_impossible (gen a b d (by omega) bn dn ab.ne cd.ne (by rintro rfl; exact ne rfl)) hit1 hit2
      · rintro rfl
        exact incident_impossible (gen a b c (by omega) bn (by omega) ab.ne cd.ne.symm (by omega)) hit1 rev2
    · rintro rfl
      exact incident_impossible (gen b a d bn (by omega) dn ab.ne.symm cd.ne (by omega)) rev1 hit2
  · rintro rfl
    exact incident_impossible (gen b a c bn (by omega) (by omega) ab.ne.symm cd.ne.symm (by rintro rfl; exact ne rfl)) rev1 rev2

end PlaneCrossings.Local

namespace PlaneCrossings.Local

private theorem countFlags {α : Type*} (p : α → Bool) (xs : List α) :
    (xs.filter p).length=(xs.map p).count true := by
  induction xs with
  | nil => simp
  | cons a xs ih => cases h : p a <;> simp [h,ih,List.count_cons]

theorem actual_rules {n : ℕ} {f : ℕ → Point} {u v : Point} (diff : u≠v) (gen : General n f)
    (cover : ∀ a b c d z, a<b → b<c → c<d → d<n →
      quadSite (f a) (f b) (f c) (f d) z → z=u ∨ z=v) :
    localRules n (atSite n f u) (atSite n f v)=true := by
  let flag (q : List ℕ) := hasCross (atSite n f u) q || hasCross (atSite n f v) q
  have eqBit (a b c d : ℕ) (ab : a<b) (bc : b<c) (cd : c<d) (dn : d<n) :
      flag [a,b,c,d]=positiveBit (balance (f a) (f b) (f c) (f d)) := by
    apply Bool.eq_iff_iff.mpr
    simp only [flag,Bool.or_eq_true,cross_at ab bc cd dn,positiveBit,decide_eq_true_eq]
    rw [← site_iff_balance (gen b c d (by omega) (by omega) dn bc.ne (by omega) cd.ne)]
    constructor
    · rintro (h|h)
      · exact ⟨u,h⟩
      · exact ⟨v,h⟩
    · rintro ⟨z,h⟩
      rcases cover _ _ _ _ z ab bc cd dn h with rfl|rfl <;> tauto
  apply Bool.and_eq_true_iff.mpr
  constructor
  · apply List.all_eq_true.mpr
    intro q hq
    obtain ⟨sub,len⟩ := List.mem_filter.mp hq
    obtain ⟨a,b,c,d,rfl⟩ := List.length_eq_four.mp (by simpa using len)
    have small := List.mem_sublists.mp sub
    have order := List.pairwise_lt_range.sublist small
    simp at order
    have dn := List.mem_range.mp (small.subset (by simp : d∈[a,b,c,d]))
    simp only [Bool.not_eq_true',Bool.and_eq_false_imp]
    intro one
    apply Bool.eq_false_iff.mpr
    intro two
    have x := (cross_at (by omega : a<b) (by omega : b<c) (by omega : c<d) dn).mp one
    have y := (cross_at (by omega : a<b) (by omega : b<c) (by omega : c<d) dn).mp two
    exact diff (quadSite_unique (gen b c d (by omega) (by omega) dn (by omega) (by omega) (by omega)) x y)
  · apply List.all_eq_true.mpr
    intro q hq
    obtain ⟨sub,len⟩ := List.mem_filter.mp hq
    have len' : q.length=4+1 := by simpa using len
    obtain ⟨a,tail,eq,len4⟩ := List.length_eq_succ_iff.mp len'
    obtain ⟨b,c,d,e,rfl⟩ := List.length_eq_four.mp len4
    subst q
    have sm := List.mem_sublists.mp sub
    have order := List.pairwise_lt_range.sublist sm
    simp at order
    have en := List.mem_range.mp (sm.subset (by simp : e∈[a,b,c,d,e]))
    let ix : Fin 5 → ℕ := ![a,b,c,d,e]
    have mono : StrictMono ix := by
      apply Fin.strictMono_iff_lt_succ.mpr
      intro i
      fin_cases i <;> simp [ix] <;> omega
    have bound (i : Fin 5) : ix i<n := lt_of_le_of_lt (mono.monotone (Fin.le_last i)) en
    have nz (i j k : Fin 5) (ij : i<j) (jk : j<k) := gen (ix i) (ix j) (ix k)
      (bound i) (bound j) (bound k) (mono ij).ne (mono (ij.trans jk)).ne (mono jk).ne
    have par := five_parity (f ∘ ix) nz
    change (((subsets 4 [a,b,c,d,e]).filter flag).length%2==1)=true
    apply beq_iff_eq.mpr
    rw [countFlags]
    have form : subsets 4 [a,b,c,d,e]=[[a,b,c,d],[a,b,c,e],[a,b,d,e],[a,c,d,e],[b,c,d,e]] := by rfl
    rw [form]
    simp only [List.map_cons,List.map_nil,eqBit a b c d (by omega) (by omega) (by omega) (by omega),
      eqBit a b c e (by omega) (by omega) (by omega) en,eqBit a b d e (by omega) (by omega) (by omega) en,
      eqBit a c d e (by omega) (by omega) (by omega) en,eqBit b c d e (by omega) (by omega) (by omega) en]
    exact par

end PlaneCrossings.Local

namespace PlaneCrossings.Local
open OMA.S_mo_448407

private theorem endpoints (f : ℕ → Point) (a b : ℕ) :
    ({f (chord a b).1,f (chord a b).2} : Set Point)={f a,f b} := by
  rcases le_total a b with h|h
  · simp [chord,min_eq_left h,max_eq_right h]
  · simp [chord,min_eq_right h,max_eq_left h,Set.pair_comm]

private theorem two_entries {α : Type*} {xs : List α} {a b : α}
    (one : a ∈ xs) (two : b ∈ xs) (diff : a≠b) : 2≤xs.length := by
  cases xs with
  | nil => simp at one
  | cons x xs => cases xs <;> simp_all

private theorem atSite_used {n : ℕ} {P : Finset Point} {f : ℕ → Point}
    (onto : ∀ x ∈ P, ∃ i<n, f i=x) {z : Point} (hz : z∈innerPoints P) :
    2≤(atSite n f z).length := by
  obtain ⟨a,ha,b,hb,c,hc,d,hd,ab,cd,diff,x,y⟩ := hz
  obtain ⟨i,hi,rfl⟩ := onto a ha
  obtain ⟨j,hj,rfl⟩ := onto b hb
  obtain ⟨k,hk,rfl⟩ := onto c hc
  obtain ⟨l,hl,rfl⟩ := onto d hd
  apply two_entries ((chord_at (fun h => ab (congrArg f h)) hi hj).mpr x)
    ((chord_at (fun h => cd (congrArg f h)) hk hl).mpr y)
  intro h
  apply diff
  rw [← endpoints f i j,h,endpoints]

private theorem at_mem {P : Finset Point} {a b c d z : Point}
    (ha : a∈P) (hb : b∈P) (hc : c∈P) (hd : d∈P)
    (ab : a≠b) (cd : c≠d) (ac : a≠c) (ad : a≠d) (hit : At a b c d z) :
    z∈innerPoints P := by
  refine ⟨a,ha,b,hb,c,hc,d,hd,ab,cd,?_,hit⟩
  intro eq
  have mem : a∈({c,d} : Set Point) := eq ▸ (by simp : a∈({a,b} : Set Point))
  simpa [ac,ad] using mem

theorem six_points (P : Finset Point) (u v : Point) (general : NoThreeCollinear P)
    (size : P.card≤6) (sites : innerPoints P ⊆ {u,v}) : (innerPoints P).Subsingleton := by
  classical
  intro x hx y hy
  by_contra diff
  have used : u∈innerPoints P ∧ v∈innerPoints P ∧ u≠v := by
    have h := sites hx
    have k := sites hy
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h k
    rcases h with rfl|rfl <;> rcases k with eq|eq <;> subst_vars <;> tauto
  let enum : ↥P ≃ Fin P.card := Fintype.equivFinOfCardEq (Fintype.card_coe _)
  let f (i : ℕ) : Point := if h : i<P.card then (enum.symm ⟨i,h⟩).val else 0
  have mem (i) (h : i<P.card) : f i∈P := by simpa only [f,dif_pos h] using (enum.symm ⟨i,h⟩).property
  have inj {i j} (hi : i<P.card) (hj : j<P.card) (ij : i≠j) : f i≠f j := by
    intro h
    simp only [f,dif_pos hi,dif_pos hj] at h
    exact ij (congrArg Fin.val (enum.symm.injective (Subtype.ext h)))
  have onto (p : Point) (hp : p∈P) : ∃ i<P.card, f i=p := by
    let i := enum ⟨p,hp⟩
    refine ⟨i.val,i.isLt,?_⟩
    simp [f,i,i.isLt]
  have gen : General P.card f := by
    intro a b c an bn cn ab ac bc
    exact turn_nonzero (inj an bn ab) (general _ (mem a an) _ (mem b bn) _ (mem c cn)
      (inj an bn ab) (inj an cn ac) (inj bn cn bc))
  have cover (a b c d : ℕ) (z : Point) (ab : a<b) (bc : b<c) (cd : c<d) (dn : d<P.card)
      (hit : quadSite (f a) (f b) (f c) (f d) z) : z=u ∨ z=v := by
    have transMem : z∈innerPoints P := by
      rcases hit with h|h|h
      all_goals apply at_mem (hit:=h) <;> first | apply mem <;> omega | apply inj <;> omega
    exact sites transMem
  have yes := actual_rules used.2.2 gen cover
  have no := no_two_matchings size (atSite_matching (z:=u) size gen) (atSite_matching (z:=v) size gen)
    (atSite_used onto used.1) (atSite_used onto used.2.1)
  simp [yes] at no

end PlaneCrossings.Local

namespace PlaneCrossings.Induction
open OMA.S_mo_448407

private theorem monoInner {P Q : Finset (ℝ × ℝ)} (inc : P⊆Q) : innerPoints P ⊆ innerPoints Q := by
  rintro z ⟨a,ha,b,hb,c,hc,d,hd,rest⟩
  exact ⟨a,inc ha,b,inc hb,c,inc hc,d,inc hd,rest⟩

private theorem monoGeneral {P Q : Finset (ℝ × ℝ)} (inc : P⊆Q) (good : NoThreeCollinear Q) :
    NoThreeCollinear P :=
  fun a ha b hb c hc => good a (inc ha) b (inc hb) c (inc hc)

private theorem survives {P : Finset (ℝ × ℝ)} {z : ℝ × ℝ} (large : 4<P.card)
    (hz : z ∈ innerPoints P) : ∃ a ∈ P, z ∈ innerPoints (P.erase a) := by
  classical
  obtain ⟨a,ha,b,hb,c,hc,d,hd,rest⟩ := hz
  have small : ({a,b,c,d} : Finset (ℝ × ℝ)).card < P.card :=
    lt_of_le_of_lt Finset.card_le_four large
  obtain ⟨x,hx,miss⟩ := Finset.exists_mem_notMem_of_card_lt_card small
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at miss
  exact ⟨x,hx,a,Finset.mem_erase.mpr ⟨Ne.symm miss.1,ha⟩,
    b,Finset.mem_erase.mpr ⟨Ne.symm miss.2.1,hb⟩,
    c,Finset.mem_erase.mpr ⟨Ne.symm miss.2.2.1,hc⟩,
    d,Finset.mem_erase.mpr ⟨Ne.symm miss.2.2.2,hd⟩,rest⟩

/-- Five planar points in general position contain a crossing. -/
def H1 : Prop := ∀ P : Finset (ℝ × ℝ), NoThreeCollinear P → P.card=5 →
  (innerPoints P).Nonempty

/-- Among at most six points, a drawing whose crossings are confined to two
specified locations uses at most one of them. Concurrent segments are allowed. -/
def H2 : Prop := ∀ (P : Finset (ℝ × ℝ)) (u v : ℝ × ℝ), NoThreeCollinear P →
  P.card≤6 → innerPoints P ⊆ {u,v} → (innerPoints P).Subsingleton

theorem main : H1 → H2 → 2 ∉ OMA.S_mo_448407.X := by
  rintro five six ⟨P,good,card⟩
  have glued (n : ℕ) (P : Finset (ℝ × ℝ))
      (size : P.card=n) (u v : ℝ × ℝ) (good : NoThreeCollinear P)
      (sites : innerPoints P ⊆ {u,v}) : (innerPoints P).Subsingleton := by
    classical
    induction n using Nat.strong_induction_on generalizing P with
    | h n ih =>
      by_cases small : n≤6
      · exact six P u v good (size ▸ small) sites
      have unique (a : ℝ × ℝ) (ha : a ∈ P) : (innerPoints (P.erase a)).Subsingleton := by
        have ss := Finset.erase_subset a P
        exact ih _ (by rw [Finset.card_erase_of_mem ha]; omega) (P.erase a) rfl
          (monoGeneral ss good) ((monoInner ss).trans sites)
      intro x hx y hy
      obtain ⟨a,ha,xa⟩ := survives (by omega) hx
      obtain ⟨b,hb,yb⟩ := survives (by omega) hy
      let common := (P.erase a).erase b
      have ca : common ⊆ P.erase a := Finset.erase_subset ..
      have cb : common ⊆ P.erase b := by
        intro p hp
        obtain ⟨pb,pa⟩ := Finset.mem_erase.mp hp
        exact Finset.mem_erase.mpr ⟨pb,Finset.mem_of_mem_erase pa⟩
      have k : 5≤common.card := by
        have t := Finset.pred_card_le_card_erase (s:=P.erase a) (a:=b)
        rw [Finset.card_erase_of_mem ha] at t
        change 5≤((P.erase a).erase b).card
        omega
      obtain ⟨S,ss,card⟩ := Finset.exists_subset_card_eq k
      obtain ⟨z,hz⟩ := five S (monoGeneral ((ss.trans ca).trans (Finset.erase_subset ..)) good) card
      exact (unique a ha xa (monoInner (ss.trans ca) hz)).trans
        (unique b hb (monoInner (ss.trans cb) hz) yb)
  obtain ⟨u,v,ne,eq⟩ := Set.ncard_eq_two.mp card
  have unique := glued _ P rfl u v good eq.subset
  exact ne (unique (eq ▸ (by simp)) (eq ▸ (by simp)))

end PlaneCrossings.Induction

theorem OMA.solution : type_of% @OMA.S_mo_448407.main :=
  PlaneCrossings.Induction.main PlaneCrossings.five_crosses PlaneCrossings.Local.six_points
