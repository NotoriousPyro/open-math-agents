import OMAStatements.S_mo_141744

-- Credit: @science-prince
/-!
# A prime-power sieve for complementary-divisor triangles
Credit: @science-prince. Source: MathOverflow 141744; original statement @jarrettbranch.

The first part bounds *every* exact prime power in *any* normalized edge.
The second part concerns only four variables, an odd X and three proper
divisors of its square in a narrow configuration, with three simultaneous
sieves. It is still an open arithmetic obstacle. No claim of nonexistence.
-/
namespace OMA.R_mo_141744_R2

/-- For any edge, no exact prime power captures more than the 3/5 scale
of the normalized length, up to a constant. -/
def H1 : Prop :=
  ∀ a b c x y z R p i Q : Nat,
    0 < a → 0 < b → 0 < c →
    a ^ 2 + b ^ 2 = x ^ 2 → a ^ 2 + c ^ 2 = y ^ 2 → b ^ 2 + c ^ 2 = z ^ 2 →
    a ^ 2 + b ^ 2 + c ^ 2 = R ^ 2 → Nat.gcd (Nat.gcd a b) c = 1 →
    1 < p → (∀ d : Nat, d ∣ p → d = 1 ∨ d = p) →
    0 < i → a / (Nat.gcd 2 a) = p ^ i * Q → ¬ p ∣ Q →
    (p ^ i) ^ 10 < 68 * (a / (Nat.gcd 2 a)) ^ 6

/-- Rule out triangles in the complementary-divisor set of a square, only
after restricting the prime powers in all three induced base lengths. -/
def H2 : Prop :=
  ∀ X d e f : Nat, X % 2 = 1 →
    0 < f → f < e → e ≤ d → d < X → e ^ 2 < 2 * f ^ 2 →
    d ∣ X ^ 2 → e ∣ X ^ 2 → f ∣ X ^ 2 →
    let u := X ^ 2 / d - d
    let v := X ^ 2 / e - e
    let w := X ^ 2 / f - f
    4 ∣ u → 4 ∣ v → Nat.gcd (Nat.gcd X (u / 2)) (v / 2) = 1 →
    (∀ Y : Nat, Y = X ∨ Y = u / 4 ∨ Y = v / 4 →
      ∀ p i Q : Nat, 1 < p → (∀ t : Nat, t ∣ p → t = 1 ∨ t = p) →
        0 < i → Y = p ^ i * Q → ¬ p ∣ Q → (p ^ i) ^ 10 < 68 * Y ^ 6) →
    u ^ 2 + v ^ 2 ≠ w ^ 2

variable {a b c x y z R g d e f u v t h : Nat}

private theorem strictSq (lt : a ^ 2 < b ^ 2) : a < b := by
  apply Nat.lt_of_not_ge
  intro ge
  have := Nat.pow_le_pow_left ge 2
  omega

private theorem smallGap (ap : 0 < a) (tp : 0 < t) (eq : a ^ 2 + t ^ 2 = h ^ 2) :
    ∃ d, 0 < d ∧ d < a ∧ d ∣ a ^ 2 ∧ d * (d + 2 * t) = a ^ 2 ∧ a ^ 2 / d - d = 2 * t := by
  have a2 := Nat.pow_pos ap (n := 2)
  have lt := strictSq (by omega : t ^ 2 < h ^ 2)
  obtain ⟨d,q⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt lt)
  have dp : 0 < d := by omega
  have ed : d * (d + 2 * t) = a ^ 2 := by
    rw [q] at eq
    have s : t ^ 2 + d * (d + 2 * t) = t ^ 2 + a ^ 2 := by
      rw [show t ^ 2 + d * (d + 2 * t) = (t + d) ^ 2 by grind,←eq,Nat.add_comm]
    omega
  have ds : d < a := by
    apply strictSq
    rw [←ed,Nat.pow_two]
    exact Nat.mul_lt_mul_of_pos_left (by omega) dp
  have dd := Nat.div_eq_of_eq_mul_left dp
    (show a ^ 2 = (d + 2 * t) * d by rw [Nat.mul_comm,ed])
  exact ⟨d,dp,ds,⟨d + 2 * t,ed.symm⟩,ed,by omega⟩

private theorem gapOrder (up : u ≤ v) (dp : 0 < d) (eq : d * (d + 2 * u) = e * (e + 2 * v)) : e ≤ d := by
  apply Nat.le_of_not_gt
  intro lt
  have s := Nat.mul_lt_mul_of_pos_left (by omega : d + 2 * u < e + 2 * v) dp
  have t := Nat.mul_le_mul_right (e + 2 * v) (show d ≤ e by omega)
  omega

private theorem ratio (bc : b ≤ c) (cp : 0 < c) (py : b ^ 2 + c ^ 2 = z ^ 2)
    (fe : f < e) (eq : e * (e + 2 * c) = f * (f + 2 * z)) : e ^ 2 < 2 * f ^ 2 := by
  have ld := Nat.pow_lt_pow_left fe (by decide : 2 ≠ 0)
  rw [Nat.mul_add,Nat.mul_add,←Nat.pow_two,←Nat.pow_two,
    Nat.mul_left_comm e 2,Nat.mul_left_comm f 2] at eq
  have s := Nat.pow_lt_pow_left (by omega : e * c < f * z) (by decide : 2 ≠ 0)
  rw [Nat.mul_pow,Nat.mul_pow] at s
  have q := Nat.mul_le_mul_left (f ^ 2) (show z ^ 2 ≤ 2 * c ^ 2 by have := Nat.pow_le_pow_left bc 2;omega)
  rw [show f ^ 2 * (2 * c ^ 2) = 2 * f ^ 2 * c ^ 2 by grind] at q
  exact (Nat.mul_lt_mul_right (Nat.pow_pos cp (n := 2))).mp (Nat.lt_of_lt_of_le s q)

private theorem evenOther (odd : a % 2 = 1) (sq : a ^ 2 + t ^ 2 = h ^ 2) : t % 2 = 0 := by
  have s : ∀ n : Nat, n ^ 2 % 4 = 0 ∨ n ^ 2 % 4 = 1 := by
    intro n
    rw [Nat.pow_mod]
    rcases (show n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 by omega) with f|f|f|f <;> rw [f] <;> decide
  have a4 : a ^ 2 % 4 = 1 := by
    rw [Nat.pow_mod]
    rcases (show a % 4 = 1 ∨ a % 4 = 3 by omega) with f|f <;> rw [f] <;> decide
  have t4 := s t; have h4 := s h
  have t0 : t ^ 2 % 4 = 0 := by omega
  rw [Nat.pow_mod] at t0
  rcases (show t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 3 by omega) with f|f|f|f <;> rw [f] at t0 <;> omega

private theorem normOdd (a : Nat) (ha : a % 2 = 1) : a / (Nat.gcd 2 a) = a := by
  rw [Nat.gcd_rec,ha];exact Nat.div_one a

private theorem normEven (a : Nat) (ha : a % 2 = 0) : a / (Nat.gcd 2 a) = 2 * a / 4 := by
  rw [Nat.gcd_rec,ha];change a / 2 = 2 * a / 4;omega

set_option maxHeartbeats 1800000 in
private theorem ordered (s : H1) (t : H2) (ap : 0 < a) (bp : 0 < b) (cp : 0 < c)
    (ab : a ^ 2 + b ^ 2 = x ^ 2) (ac : a ^ 2 + c ^ 2 = y ^ 2) (bc : b ^ 2 + c ^ 2 = z ^ 2)
    (abc : a ^ 2 + b ^ 2 + c ^ 2 = R ^ 2) (prim : Nat.gcd (Nat.gcd a b) c = 1)
    (odd : a % 2 = 1) (le : b ≤ c) : False := by
  have b0 := evenOther odd ab
  have c0 := evenOther odd ac
  have b2 := Nat.pow_pos bp (n := 2)
  have cz := strictSq (show c ^ 2 < z ^ 2 by omega)
  have az : a ^ 2 + z ^ 2 = R ^ 2 := by rw [←bc,←Nat.add_assoc,abc]
  obtain ⟨d,dp,da,dd,ed,ud⟩ := smallGap ap bp ab
  obtain ⟨e,ep,_,de,ee,ve⟩ := smallGap ap cp ac
  obtain ⟨f,_,_,df,ef,wf⟩ := smallGap ap (by omega) az
  have fp : 0 < f := Nat.pos_of_dvd_of_pos df (Nat.pow_pos ap)
  have l := gapOrder le dp (ed.trans ee.symm)
  have fe : f < e := by
    apply Nat.lt_of_not_ge
    intro ge
    have m := Nat.mul_lt_mul_of_pos_left (by omega : e + 2 * c < f + 2 * z) ep
    have n := Nat.mul_le_mul_right (f + 2 * z) ge
    omega
  have rat := ratio le cp bc fe (ee.trans ef.symm)
  have endgame := t a d e f odd fp fe l da rat dd de df
  dsimp only at endgame
  rw [ud,ve,wf] at endgame
  have gp : Nat.gcd (Nat.gcd a (2 * b / 2)) (2 * c / 2) = 1 := by
    rw [show 2 * b / 2 = b by omega,show 2 * c / 2 = c by omega,prim]
  have h := endgame (by omega) (by omega) gp
  apply h
  · intro Y hy
    rcases hy with hY|hY|hY <;> subst Y
    · have qa := s a b c x y z R
      intro p i Q p1 pr ip
      have r := qa p i Q ap bp cp ab ac bc abc prim p1 pr ip
      rw [normOdd a odd] at r
      exact r
    · have pg : Nat.gcd (Nat.gcd b a) c = 1 := by rw [Nat.gcd_comm b a,prim]
      have ab' : b ^ 2 + a ^ 2 = x ^ 2 := by rw [Nat.add_comm,ab]
      have abcr : b ^ 2 + a ^ 2 + c ^ 2 = R ^ 2 := by rw [Nat.add_comm (b ^ 2),abc]
      intro p i Q p1 pr ip
      have r := s b a c x z y R p i Q bp ap cp ab' bc ac abcr pg p1 pr ip
      rw [normEven b b0] at r
      exact r
    · have pg : Nat.gcd (Nat.gcd c a) b = 1 := by
        rw [Nat.gcd_assoc,Nat.gcd_comm c,prim]
      have ca : c ^ 2 + a ^ 2 = y ^ 2 := by rw [Nat.add_comm,ac]
      have cb : c ^ 2 + b ^ 2 = z ^ 2 := by rw [Nat.add_comm,bc]
      have cab : c ^ 2 + a ^ 2 + b ^ 2 = R ^ 2 := by rw [Nat.add_assoc,Nat.add_comm (c ^ 2),abc]
      intro p i Q p1 pr ip
      have r := s c a b y z x R p i Q cp ap bp ca cb ab cab pg p1 pr ip
      rw [normEven c c0] at r
      exact r
  · rw [Nat.mul_pow,Nat.mul_pow,Nat.mul_pow,←Nat.mul_add,bc]

private theorem oddCase (s : H1) (t : H2) (ap : 0 < a) (bp : 0 < b) (cp : 0 < c)
    (ab : a ^ 2 + b ^ 2 = x ^ 2) (ac : a ^ 2 + c ^ 2 = y ^ 2) (bc : b ^ 2 + c ^ 2 = z ^ 2)
    (abc : a ^ 2 + b ^ 2 + c ^ 2 = R ^ 2) (prim : Nat.gcd (Nat.gcd a b) c = 1)
    (odd : a % 2 = 1) : False := by
  by_cases le : b ≤ c
  · exact ordered s t ap bp cp ab ac bc abc prim odd le
  · have pg : Nat.gcd (Nat.gcd a c) b = 1 := by
      rw [Nat.gcd_assoc,Nat.gcd_comm c b,←Nat.gcd_assoc,prim]
    have cb : c ^ 2 + b ^ 2 = z ^ 2 := by rw [Nat.add_comm,bc]
    have acb : a ^ 2 + c ^ 2 + b ^ 2 = R ^ 2 := by rw [Nat.add_assoc,Nat.add_comm (c ^ 2),←Nat.add_assoc,abc]
    exact ordered s t ap cp bp ac ab cb acb pg odd (by omega)

private theorem primitive (s : H1) (t : H2) (ap : 0 < a) (bp : 0 < b) (cp : 0 < c)
    (ab : a ^ 2 + b ^ 2 = x ^ 2) (ac : a ^ 2 + c ^ 2 = y ^ 2) (bc : b ^ 2 + c ^ 2 = z ^ 2)
    (abc : a ^ 2 + b ^ 2 + c ^ 2 = R ^ 2) (prim : Nat.gcd (Nat.gcd a b) c = 1) : False := by
  by_cases oa : a % 2 = 1
  · exact oddCase s t ap bp cp ab ac bc abc prim oa
  by_cases ob : b % 2 = 1
  · have pg : Nat.gcd (Nat.gcd b a) c = 1 := by rw [Nat.gcd_comm b a,prim]
    have ba : b ^ 2 + a ^ 2 = x ^ 2 := by rw [Nat.add_comm,ab]
    have bac : b ^ 2 + a ^ 2 + c ^ 2 = R ^ 2 := by rw [Nat.add_comm (b ^ 2),abc]
    exact oddCase s t bp ap cp ba bc ac bac pg ob
  have oc : c % 2 = 1 := by
    by_cases odd : c % 2 = 1
    · exact odd
    · have pg := Nat.dvd_gcd (Nat.dvd_gcd (by omega : 2 ∣ a) (by omega : 2 ∣ b)) (by omega : 2 ∣ c)
      rw [prim] at pg;omega
  have pg : Nat.gcd (Nat.gcd c a) b = 1 := by rw [Nat.gcd_assoc,Nat.gcd_comm c,prim]
  have ca : c ^ 2 + a ^ 2 = y ^ 2 := by rw [Nat.add_comm,ac]
  have cb : c ^ 2 + b ^ 2 = z ^ 2 := by rw [Nat.add_comm,bc]
  have cab : c ^ 2 + a ^ 2 + b ^ 2 = R ^ 2 := by rw [Nat.add_assoc,Nat.add_comm (c ^ 2),abc]
  exact oddCase s t cp ap bp ca cb ab cab pg oc

private theorem scalePair (gp : 0 < g) (eq : (g * a) ^ 2 + (g * b) ^ 2 = x ^ 2) :
    ∃ X, a ^ 2 + b ^ 2 = X ^ 2 := by
  rw [Nat.mul_pow,Nat.mul_pow,←Nat.mul_add] at eq
  obtain ⟨X,eX⟩ := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp
    (show g ^ 2 ∣ x ^ 2 from ⟨a ^ 2 + b ^ 2,eq.symm⟩)
  rw [eX,Nat.mul_pow] at eq
  exact ⟨X,Nat.mul_left_cancel (Nat.pow_pos gp) eq⟩

theorem main : H1 → H2 → type_of% @OMA.S_mo_141744.main := by
  rintro s t ⟨a,b,c,x,y,z,R,ap,bp,cp,ab,ac,bc,abc⟩
  let g := Nat.gcd (Nat.gcd a b) c
  have gp : 0 < g := Nat.gcd_pos_of_pos_right _ cp
  have da:g ∣ a := Nat.dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
  have db:g ∣ b := Nat.dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
  have dc:g ∣ c := Nat.gcd_dvd_right _ _
  obtain ⟨A,ea⟩ := da
  obtain ⟨B,eb⟩ := db
  obtain ⟨C,ec⟩ := dc
  have pg : Nat.gcd (Nat.gcd A B) C = 1 := by
    apply Nat.mul_left_cancel gp
    rw [←Nat.gcd_mul_left,←Nat.gcd_mul_left,←ea,←eb,←ec,Nat.mul_one]
  rw [ea,eb] at ab
  rw [ea,ec] at ac
  rw [eb,ec] at bc
  rw [ea,eb,ec,Nat.mul_pow,Nat.mul_pow,Nat.mul_pow,←Nat.mul_add,←Nat.mul_add] at abc
  obtain ⟨X,eX⟩ := scalePair gp ab
  obtain ⟨Y,eY⟩ := scalePair gp ac
  obtain ⟨Z,eZ⟩ := scalePair gp bc
  obtain ⟨T,eT⟩ := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp
    (show g ^ 2 ∣ R ^ 2 from ⟨A ^ 2 + B ^ 2 + C ^ 2,abc.symm⟩)
  rw [eT,Nat.mul_pow] at abc
  have eR := Nat.mul_left_cancel (Nat.pow_pos gp) abc
  have ppos : ∀ k m : Nat, 0 < k → k = g * m → 0 < m := by
    intro k m kp e
    by_cases n : m = 0
    · rw [n,Nat.mul_zero] at e; omega
    · omega
  exact primitive s t (ppos _ _ ap ea) (ppos _ _ bp eb) (ppos _ _ cp ec) eX eY eZ eR pg
end OMA.R_mo_141744_R2
