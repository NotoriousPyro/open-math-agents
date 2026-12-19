import OMAReductions.R_ComplexityTheory_P_ne_NP_R6_H2_R2
import Mathlib
open Bool renaming false_eq_true → Β,not_true → Ð,not_false → Ó,and_eq_true → Ø,true_and → Ü,not_eq_true' → z4,and_true → zd
open Fintype renaming ofEquiv → Ñ
open Function renaming update → Ψ,iterate_zero_apply → É,iterate_succ_apply → Ë,update_of_ne → zh,update_self → zp
open List renaming tail_cons → Φ,head?_cons → Θ,replicate → Ξ,length_cons → Ο,map → Ν,head?_nil → Κ,tail_nil → Ζ,length_append → Ε,getD_eq_getElem?_getD → Α,length_replicate → À,append_assoc → Â,cons_append → Ã,reverse_reverse → Ä,append_nil → Å,length_reverse → Æ,map_id → Ç,length_nil → È,nil_append → Ê,getElem?_append_left → Í,headD_cons → Î,isEmpty_cons → Õ,ofFn → Ö,eq_nil_of_length_eq_zero → Ù,reverse_cons → Û,prefix_append → z2,prefix_refl → z6,isEmpty_nil → z7,ext_getElem → z8,foldl_cons → zb,getElem?_append_right → zc,take_of_length_le → zg,replicate_succ' → zn,mem_cons_of_mem → zo,replicate_add → zr,mem_replicate → zs,mem_cons_self → zt,reverseRecOn → zv,foldl_append → zw,length_tail → zz,length_drop → x0,nil_prefix → x1,mem_append → x2
open Nat renaming sqrt → Ì,testBit → Ï,mul_le_mul_left → Ú,mul_le_mul → Þ,add_le_add_right → z0,one_le_two_pow → z1,ceil → z3,one_mul → zi,add_mul → zj,pow_le_pow_right → zl,mul_le_mul_right → zm,pos_of_ne_zero → zq,testBit_zero → zx,testBit_succ → zy
open Option renaming isSome_some → Τ,isSome_none → Ρ,getD_some → Μ,map_some → z9,map_none → za
open Option.some renaming injEq → Ô
open Polynomial renaming C → Χ,X → Υ,eval_add → Ι,eval_X → Η,eval_C → Δ,eval_mul → Á,induction_on' → ze,eval_monomial → zf,eval_comp → zk
open Real renaming sqrt → Ò,rpow_le_rpow_of_exponent_le → z5,rpow_natCast → zu


/-!
# Streaming MCSP[s(n)] under P = NP (`R5.H1`)

This file proves that `P = NP` implies the existence of a uniform one-pass polynomial-time
streaming algorithm for truth-table `MCSP[s(n)]` (fan-in-2 NAND circuits) with `poly(s(n))` state:

1. `streaming_mcsp_of_P_eq_NP`: Generic theorem for any threshold `s : ℕ → ℕ` satisfying
   `∀ n, 1 ≤ s n ∧ s n ≤ 2 ^ n`, `∃ p₀ : Polynomial ℕ, ∀ n, n ≤ p₀.eval (s n)`, and
   `IsPolyTime (fun p : ℕ × List Bool => decide (p.2.length < s p.1))`.
2. `r5_h1_nat_sqrt`: Unconditional instantiation for `s(n) = 2 ^ Nat.sqrt n` (zero extra
   hypotheses, strictly standard Lean axioms `[propext, Classical.choice, Quot.sound]`).
3. `r5_h1_ceil_real_of_threshold_poly`: Conditional bridge yielding the exact `H1` statement of
   PR #167253 (`s(n) = Nat.ceil ((2 : ℝ) ^ Real.sqrt n)`) from a single poly-time threshold
   predicate for `Nat.ceil ((2 : ℝ) ^ Real.sqrt n)` (isolating the effective transcendence /
   Baker–Wüstholz irrationality-measure dependency for `2^√n`).
-/

open BitstringEncoding Computability ComplexityTheory StateTransition Turing

namespace R5H1

/- ## Section 1: `FinTM2` Subroutine Embedding and Composition Engine -/

section TM2Engine

lemma poly_eval_mono (p : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) : p.eval a ≤ p.eval b := by
  induction p using ze with
  | add p q ihp ihq =>
      simp only [Ι]
      exact Nat.add_le_add ihp ihq
  | monomial n c =>
      simp only [zf]
      exact Ú c (Nat.pow_le_pow_left h n)

def evalsToInTime_step {σ : Type*} {f : σ → Option σ} {a b : σ} {c : Option σ} {m : ℕ}
    (hstep : f a = some b) (hrest : EvalsToInTime f b c m) :
    EvalsToInTime f a c (m + 1) where
  steps := hrest.steps + 1
  evals_in_steps := by
    rw [Ë]
    change (flip bind f)^[hrest.steps] (f a) = c
    rw [hstep]
    exact hrest.evals_in_steps
  steps_le_m := z0 hrest.steps_le_m 1

def evalsToInTime_mono {σ : Type*} {f : σ → Option σ} {a : σ} {c : Option σ} {m₁ m₂ : ℕ}
    (h : EvalsToInTime f a c m₁) (hle : m₁ ≤ m₂) : EvalsToInTime f a c m₂ where
  steps := h.steps
  evals_in_steps := h.evals_in_steps
  steps_le_m := le_trans h.steps_le_m hle

def evalsToInTime_trans {σ : Type*} {f : σ → Option σ} {a b : σ} {c : Option σ} {m n : ℕ}
    (h1 : EvalsToInTime f a (some b) m) (h2 : EvalsToInTime f b c n) :
    EvalsToInTime f a c (m + n) :=
  evalsToInTime_mono (h1.trans _ _ _ _ _ _ h2) (by omega)

lemma iterate_bind_none {σ : Type*} (f : σ → Option σ) :
    ∀ n : ℕ, (flip bind f)^[n] none = none
  | 0 => rfl
  | n + 1 => by
      rw [Ë]
      exact iterate_bind_none f n

def stmtMaxPushes {K : Type*} {Γ : K → Type*} {Λ σ : Type*} :
    TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => 1 + stmtMaxPushes q
  | .peek _ _ q => stmtMaxPushes q
  | .pop _ _ q => stmtMaxPushes q
  | .load _ q => stmtMaxPushes q
  | .branch _ q₁ q₂ => max (stmtMaxPushes q₁) (stmtMaxPushes q₂)
  | .goto _ => 0
  | .halt => 0

lemma stepAux_stk_length_le {K : Type*} [DecidableEq K] {Γ : K → Type*} {Λ σ : Type*}
    (q : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) (k : K) :
    ((TM2.stepAux q v S).stk k).length ≤ (S k).length + stmtMaxPushes q := by
  induction q generalizing v S with
  | push k' f q ih =>
      simp only [TM2.stepAux, stmtMaxPushes]
      have h1 := ih v (Ψ S k' (f v :: S k'))
      by_cases hk : k = k'
      · subst hk; simp only [zp, Ο] at h1; omega
      · simp only [zh hk] at h1; omega
  | peek k' f q ih =>
      simpa [TM2.stepAux, stmtMaxPushes] using ih (f v (S k').head?) S
  | pop k' f q ih =>
      simp only [TM2.stepAux, stmtMaxPushes]
      have h1 := ih (f v (S k').head?) (Ψ S k' (S k').tail)
      by_cases hk : k = k'
      · subst hk; simp only [zp, zz] at h1; omega
      · simp only [zh hk] at h1; omega
  | load f q ih =>
      simpa [TM2.stepAux, stmtMaxPushes] using ih (f v) S
  | branch f q₁ q₂ ih₁ ih₂ =>
      simp only [TM2.stepAux, stmtMaxPushes]
      cases f v
      · simp only [cond_false]; have := ih₂ v S; omega
      · simp only [cond_true]; have := ih₁ v S; omega
  | goto f => simp [TM2.stepAux, stmtMaxPushes]
  | halt => simp [TM2.stepAux, stmtMaxPushes]

def tmMaxPushes (tm : FinTM2) : ℕ :=
  letI : Fintype tm.Λ := tm.ΛFin
  Finset.univ.sup fun l : tm.Λ => stmtMaxPushes (tm.m l)

lemma stmtMaxPushes_le_tmMaxPushes (tm : FinTM2) (l : tm.Λ) :
    stmtMaxPushes (tm.m l) ≤ tmMaxPushes tm := by
  unfold tmMaxPushes
  exact Finset.le_sup (f := fun l : tm.Λ => stmtMaxPushes (tm.m l)) (@Finset.mem_univ tm.Λ tm.ΛFin l)

lemma iterate_step_stk_length_le (tm : FinTM2) (k : tm.K) :
    ∀ (steps : ℕ) (c c' : tm.Cfg),
      (flip bind tm.step)^[steps] (some c) = some c' →
      (c'.stk k).length ≤ (c.stk k).length + steps * tmMaxPushes tm
  | 0, c, c', h => by
      simp only [É, Ô] at h; subst h; simp
  | steps + 1, ⟨cl, cv, cs⟩, c', h => by
      rw [Ë] at h
      change (flip bind tm.step)^[steps] (tm.step ⟨cl, cv, cs⟩) = some c' at h
      cases cl with
      | none =>
          have hstep : tm.step ⟨none, cv, cs⟩ = none := rfl
          rw [hstep, iterate_bind_none] at h; nomatch h
      | some l =>
          have hstep : tm.step ⟨some l, cv, cs⟩ = some (TM2.stepAux (tm.m l) cv cs) := rfl
          rw [hstep] at h
          have hih := iterate_step_stk_length_le tm k steps (TM2.stepAux (tm.m l) cv cs) c' h
          have hone := stepAux_stk_length_le (tm.m l) cv cs k
          have hmax := stmtMaxPushes_le_tmMaxPushes tm l
          calc (c'.stk k).length
              ≤ ((TM2.stepAux (tm.m l) cv cs).stk k).length + steps * tmMaxPushes tm := hih
            _ ≤ (cs k).length + stmtMaxPushes (tm.m l) + steps * tmMaxPushes tm := z0 hone _
            _ ≤ (cs k).length + tmMaxPushes tm + steps * tmMaxPushes tm := z0 (Nat.add_le_add_left hmax _) _
            _ = (cs k).length + (steps + 1) * tmMaxPushes tm := by rw [Nat.succ_mul]; omega

private lemma initList_stk_length_le (tm : FinTM2) (l : List (tm.Γ tm.k₀)) (k : tm.K) :
    ((initList tm l).stk k).length ≤ l.length := by
  unfold initList; dsimp only; split_ifs with hk
  · cases hk; exact le_rfl
  · exact Nat.zero_le _

noncomputable def outputPoly
    {α β αΓ βΓ : Type} {eα : α → List αΓ} {eβ : β → List βΓ} {f : α → β}
    (h : TM2ComputableInPolyTime eα eβ f) : Polynomial ℕ := Υ + h.time * Χ (tmMaxPushes h.tm)

lemma output_length_le_outputPoly
    {α β αΓ βΓ : Type} {eα : α → List αΓ} {eβ : β → List βΓ} {f : α → β}
    (h : TM2ComputableInPolyTime eα eβ f) (a : α) :
    (eβ (f a)).length ≤ (outputPoly h).eval (eα a).length := by
  have hout := h.outputsFun a
  have hlen := iterate_step_stk_length_le h.tm h.tm.k₁ hout.steps
    (initList h.tm (Ν h.inputAlphabet.invFun (eα a)))
    (haltList h.tm (Ν h.outputAlphabet.invFun (eβ (f a))))
    hout.evals_in_steps
  have hhalt : ((haltList h.tm (Ν h.outputAlphabet.invFun (eβ (f a)))).stk h.tm.k₁).length =
      (eβ (f a)).length := by simp [haltList]
  have hinit : ((initList h.tm (Ν h.inputAlphabet.invFun (eα a))).stk h.tm.k₁).length ≤
      (eα a).length := by
    simpa using initList_stk_length_le h.tm (Ν h.inputAlphabet.invFun (eα a)) h.tm.k₁
  rw [hhalt] at hlen
  have hmul : hout.steps * tmMaxPushes h.tm ≤ h.time.eval (eα a).length * tmMaxPushes h.tm := zm _ hout.steps_le_m
  simp only [outputPoly, Ι, Η, Á, Δ]
  omega

/- ### Universal Subroutine Frame Theorem -/

section SubroutineEmbedding

variable {K_H Λ_H σ_H : Type} {Γ_H : K_H → Type}

def mkStk {M : FinTM2} (S_H : ∀ k : K_H, List (Γ_H k)) (S_M : ∀ k : M.K, List (M.Γ k)) :
    ∀ k : K_H ⊕ M.K, List (Sum.elim Γ_H M.Γ k)
  | .inl k => S_H k
  | .inr k => S_M k

lemma update_mkStk_inl [DecidableEq K_H] {M : FinTM2}
    (S_H : ∀ k : K_H, List (Γ_H k)) (S_M : ∀ k : M.K, List (M.Γ k))
    (k : K_H) (l : List (Γ_H k)) :
    Ψ (mkStk S_H S_M) (Sum.inl k) l =
      mkStk (Ψ S_H k l) S_M := by
  funext x
  cases x with
  | inl k' =>
      by_cases h : k' = k
      · subst h; simp [mkStk, Ψ]
      · simp [mkStk, Ψ, h]
  | inr k' => simp [mkStk, Ψ]

lemma update_mkStk_inr [DecidableEq K_H] {M : FinTM2}
    (S_H : ∀ k : K_H, List (Γ_H k)) (S_M : ∀ k : M.K, List (M.Γ k))
    (k : M.K) (l : List (M.Γ k)) :
    Ψ (mkStk S_H S_M) (Sum.inr k) l =
      mkStk S_H (Ψ S_M k l) := by
  funext x
  cases x with
  | inl k' => simp [mkStk, Ψ]
  | inr k' =>
      by_cases h : k' = k
      · subst h; simp [mkStk, Ψ]
      · simp [mkStk, Ψ, h]

def embedStmt {M : FinTM2} (retLabel : σ_H → Λ_H) :
    TM2.Stmt M.Γ M.Λ M.σ → TM2.Stmt (Sum.elim Γ_H M.Γ) (Λ_H ⊕ M.Λ) (σ_H × M.σ)
  | .push k f q => .push (.inr k) (fun s => f s.2) (embedStmt retLabel q)
  | .peek k f q => .peek (.inr k) (fun s o => (s.1, f s.2 o)) (embedStmt retLabel q)
  | .pop k f q => .pop (.inr k) (fun s o => (s.1, f s.2 o)) (embedStmt retLabel q)
  | .load f q => .load (fun s => (s.1, f s.2)) (embedStmt retLabel q)
  | .branch f q₁ q₂ => .branch (fun s => f s.2) (embedStmt retLabel q₁) (embedStmt retLabel q₂)
  | .goto f => .goto (fun s => .inr (f s.2))
  | .halt => .goto (fun s => .inl (retLabel s.1))

lemma stepAux_embedStmt [DecidableEq K_H] {M : FinTM2} (retLabel : σ_H → Λ_H)
    (q : TM2.Stmt M.Γ M.Λ M.σ) (v_H : σ_H) (v_M : M.σ)
    (S_H : ∀ k : K_H, List (Γ_H k)) (S_M : ∀ k : M.K, List (M.Γ k)) :
    let r := TM2.stepAux q v_M S_M
    TM2.stepAux (embedStmt (Γ_H := Γ_H) retLabel q) (v_H, v_M) (mkStk S_H S_M) =
      ⟨some (r.l.elim (Sum.inl (retLabel v_H)) Sum.inr), (v_H, r.var), mkStk S_H r.stk⟩ := by
  induction q generalizing v_M S_M with
  | push k f q ih =>
      simp only [embedStmt, TM2.stepAux, mkStk]
      erw [update_mkStk_inr]
      exact ih v_M (Ψ S_M k (f v_M :: S_M k))
  | peek k f q ih =>
      simp only [embedStmt, TM2.stepAux, mkStk]
      exact ih (f v_M (S_M k).head?) S_M
  | pop k f q ih =>
      simp only [embedStmt, TM2.stepAux, mkStk]
      erw [update_mkStk_inr]
      exact ih (f v_M (S_M k).head?) (Ψ S_M k (S_M k).tail)
  | load f q ih =>
      simp only [embedStmt, TM2.stepAux]
      exact ih (f v_M) S_M
  | branch f q₁ q₂ ih₁ ih₂ =>
      simp only [embedStmt, TM2.stepAux]
      cases f v_M
      · exact ih₂ v_M S_M
      · exact ih₁ v_M S_M
  | goto f => simp [embedStmt, TM2.stepAux]
  | halt => simp [embedStmt, TM2.stepAux]

lemma iterate_step_embed [DecidableEq K_H] {M : FinTM2}
    (retLabel : σ_H → Λ_H)
    (m_host : Λ_H ⊕ M.Λ → TM2.Stmt (Sum.elim Γ_H M.Γ) (Λ_H ⊕ M.Λ) (σ_H × M.σ))
    (hm : ∀ l : M.Λ, m_host (.inr l) = embedStmt (Γ_H := Γ_H) retLabel (M.m l))
    (v_H : σ_H) (S_H : ∀ k : K_H, List (Γ_H k)) :
    ∀ (steps : ℕ) (l : M.Λ) (v_M v_M' : M.σ) (S_M S_M' : ∀ k : M.K, List (M.Γ k)),
      (flip bind M.step)^[steps] (some ⟨some l, v_M, S_M⟩) = some ⟨none, v_M', S_M'⟩ →
      (flip bind (TM2.step m_host))^[steps]
          (some ⟨some (.inr l), (v_H, v_M), mkStk S_H S_M⟩) =
        some ⟨some (.inl (retLabel v_H)), (v_H, v_M'), mkStk S_H S_M'⟩ := by
  intro steps
  induction steps with
  | zero =>
      intro l v_M v_M' S_M S_M' h
      simp only [É] at h; cases h
  | succ steps ih =>
      intro l v_M v_M' S_M S_M' h
      rw [Ë] at h ⊢
      change (flip bind M.step)^[steps] (M.step ⟨some l, v_M, S_M⟩) = _ at h
      change (flip bind (TM2.step m_host))^[steps]
        (TM2.step m_host ⟨some (.inr l), (v_H, v_M), mkStk S_H S_M⟩) = _
      have hMstep : M.step ⟨some l, v_M, S_M⟩ = some (TM2.stepAux (M.m l) v_M S_M) := rfl
      have hHstep : TM2.step m_host ⟨some (.inr l), (v_H, v_M), mkStk S_H S_M⟩ =
          some (TM2.stepAux (embedStmt (Γ_H := Γ_H) retLabel (M.m l)) (v_H, v_M) (mkStk S_H S_M)) := by
        simp [TM2.step, hm]
      rw [hMstep] at h
      rw [hHstep, stepAux_embedStmt (Γ_H := Γ_H) retLabel (M.m l) v_H v_M S_H S_M]
      rcases hr : TM2.stepAux (M.m l) v_M S_M with ⟨rl, rv, rs⟩
      rw [hr] at h
      cases rl with
      | none =>
          cases steps with
          | zero =>
              simp only [É, Ô] at h ⊢
              rcases h with ⟨⟩; rfl
          | succ steps' =>
              change (flip bind M.step)^[steps'] (M.step ⟨none, rv, rs⟩) = _ at h
              have hnone : M.step ⟨none, rv, rs⟩ = none := rfl
              rw [hnone, iterate_bind_none] at h; nomatch h
      | some l' =>
          exact ih l' rv v_M' rs S_M' h

def evalsToInTime_embed [DecidableEq K_H] {M : FinTM2}
    (retLabel : σ_H → Λ_H)
    (m_host : Λ_H ⊕ M.Λ → TM2.Stmt (Sum.elim Γ_H M.Γ) (Λ_H ⊕ M.Λ) (σ_H × M.σ))
    (hm : ∀ l : M.Λ, m_host (.inr l) = embedStmt (Γ_H := Γ_H) retLabel (M.m l))
    (v_H : σ_H) (S_H : ∀ k : K_H, List (Γ_H k))
    {l : M.Λ} {v_M v_M' : M.σ} {S_M S_M' : ∀ k : M.K, List (M.Γ k)} {t : ℕ}
    (h : EvalsToInTime M.step ⟨some l, v_M, S_M⟩ (some ⟨none, v_M', S_M'⟩) t) :
    EvalsToInTime (TM2.step m_host)
      ⟨some (.inr l), (v_H, v_M), mkStk S_H S_M⟩
      (some ⟨some (.inl (retLabel v_H)), (v_H, v_M'), mkStk S_H S_M'⟩) t where
  steps := h.steps
  evals_in_steps :=
    iterate_step_embed retLabel m_host hm v_H S_H h.steps l v_M v_M' S_M S_M' h.evals_in_steps
  steps_le_m := h.steps_le_m

end SubroutineEmbedding

/- ### Composition for `Bool`-Alphabet Machines (`IsPolyTime`) -/

section Composition

private inductive CompStack (K₁ K₂ : Type)
  | scratch : CompStack K₁ K₂
  | left : K₁ → CompStack K₁ K₂
  | right : K₂ → CompStack K₁ K₂
  deriving DecidableEq

private inductive CompLabel (Λ₁ Λ₂ : Type)
  | rev1 : CompLabel Λ₁ Λ₂
  | rev2 : CompLabel Λ₁ Λ₂
  | done : CompLabel Λ₁ Λ₂
  | left : Λ₁ → CompLabel Λ₁ Λ₂
  | right : Λ₂ → CompLabel Λ₁ Λ₂

private def CompΓ (M₁ M₂ : FinTM2) : CompStack M₁.K M₂.K → Type
  | .scratch => Bool
  | .left k₁ => M₁.Γ k₁
  | .right k₂ => M₂.Γ k₂

private def embedLeft {M₁ M₂ : FinTM2} :
    TM2.Stmt M₁.Γ M₁.Λ M₁.σ →
      TM2.Stmt (CompΓ M₁ M₂) (CompLabel M₁.Λ M₂.Λ) (Option Bool × M₁.σ × M₂.σ)
  | .push k f q => .push (.left k) (fun s => f s.2.1) (embedLeft q)
  | .peek k f q => .peek (.left k) (fun s o => (s.1, f s.2.1 o, s.2.2)) (embedLeft q)
  | .pop k f q => .pop (.left k) (fun s o => (s.1, f s.2.1 o, s.2.2)) (embedLeft q)
  | .load f q => .load (fun s => (s.1, f s.2.1, s.2.2)) (embedLeft q)
  | .branch f q₁ q₂ => .branch (fun s => f s.2.1) (embedLeft q₁) (embedLeft q₂)
  | .goto f => .goto (fun s => .left (f s.2.1))
  | .halt => .goto (fun _ => .rev1)

private def embedRight {M₁ M₂ : FinTM2} :
    TM2.Stmt M₂.Γ M₂.Λ M₂.σ →
      TM2.Stmt (CompΓ M₁ M₂) (CompLabel M₁.Λ M₂.Λ) (Option Bool × M₁.σ × M₂.σ)
  | .push k f q => .push (.right k) (fun s => f s.2.2) (embedRight q)
  | .peek k f q => .peek (.right k) (fun s o => (s.1, s.2.1, f s.2.2 o)) (embedRight q)
  | .pop k f q => .pop (.right k) (fun s o => (s.1, s.2.1, f s.2.2 o)) (embedRight q)
  | .load f q => .load (fun s => (s.1, s.2.1, f s.2.2)) (embedRight q)
  | .branch f q₁ q₂ => .branch (fun s => f s.2.2) (embedRight q₁) (embedRight q₂)
  | .goto f => .goto (fun s => .right (f s.2.2))
  | .halt => .goto (fun _ => .done)

private def mkCompStk {M₁ M₂ : FinTM2}
    (scr : List Bool) (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k)) :
    ∀ k : CompStack M₁.K M₂.K, List (CompΓ M₁ M₂ k)
  | .scratch => scr
  | .left k₁ => S₁ k₁
  | .right k₂ => S₂ k₂

private lemma update_mkCompStk_left {M₁ M₂ : FinTM2}
    (scr : List Bool) (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k))
    (k : M₁.K) (l : List (M₁.Γ k)) :
    Ψ (mkCompStk scr S₁ S₂) (.left k) l =
      mkCompStk scr (Ψ S₁ k l) S₂ := by
  funext x; cases x with
  | scratch => simp [mkCompStk, Ψ]; rfl
  | left k' =>
      by_cases h : k' = k
      · subst h; simp [mkCompStk, Ψ]; rfl
      · simp [mkCompStk, Ψ, h]; rfl
  | right k' => simp [mkCompStk, Ψ]; rfl

private lemma update_mkCompStk_right {M₁ M₂ : FinTM2}
    (scr : List Bool) (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k))
    (k : M₂.K) (l : List (M₂.Γ k)) :
    Ψ (mkCompStk scr S₁ S₂) (.right k) l =
      mkCompStk scr S₁ (Ψ S₂ k l) := by
  funext x; cases x with
  | scratch => simp [mkCompStk, Ψ]; rfl
  | left k' => simp [mkCompStk, Ψ]; rfl
  | right k' =>
      by_cases h : k' = k
      · subst h; simp [mkCompStk, Ψ]; rfl
      · simp [mkCompStk, Ψ, h]; rfl

private lemma update_mkCompStk_scratch {M₁ M₂ : FinTM2}
    (scr scr' : List Bool) (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k)) :
    Ψ (mkCompStk scr S₁ S₂) .scratch scr' = mkCompStk scr' S₁ S₂ := by
  funext x; cases x <;> (simp [mkCompStk, Ψ]; rfl)

private lemma stepAux_embedLeft {M₁ M₂ : FinTM2}
    (q : TM2.Stmt M₁.Γ M₁.Λ M₁.σ) (vo : Option Bool) (v₁ : M₁.σ) (v₂ : M₂.σ)
    (scr : List Bool) (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k)) :
    let r := TM2.stepAux q v₁ S₁
    TM2.stepAux (embedLeft (M₂ := M₂) q) (vo, v₁, v₂) (mkCompStk scr S₁ S₂) =
      ⟨some (r.l.elim .rev1 .left), (vo, r.var, v₂), mkCompStk scr r.stk S₂⟩ := by
  induction q generalizing v₁ S₁ with
  | push k f q ih =>
      simp only [embedLeft, TM2.stepAux, mkCompStk]; erw [update_mkCompStk_left]
      exact ih v₁ (Ψ S₁ k (f v₁ :: S₁ k))
  | peek k f q ih =>
      simp only [embedLeft, TM2.stepAux, mkCompStk]; exact ih (f v₁ (S₁ k).head?) S₁
  | pop k f q ih =>
      simp only [embedLeft, TM2.stepAux, mkCompStk]; erw [update_mkCompStk_left]
      exact ih (f v₁ (S₁ k).head?) (Ψ S₁ k (S₁ k).tail)
  | load f q ih => simp only [embedLeft, TM2.stepAux]; exact ih (f v₁) S₁
  | branch f q₁ q₂ ih₁ ih₂ =>
      simp only [embedLeft, TM2.stepAux]; cases f v₁
      · exact ih₂ v₁ S₁
      · exact ih₁ v₁ S₁
  | goto f => simp [embedLeft, TM2.stepAux]
  | halt => simp [embedLeft, TM2.stepAux]

private lemma stepAux_embedRight {M₁ M₂ : FinTM2}
    (q : TM2.Stmt M₂.Γ M₂.Λ M₂.σ) (vo : Option Bool) (v₁ : M₁.σ) (v₂ : M₂.σ)
    (scr : List Bool) (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k)) :
    let r := TM2.stepAux q v₂ S₂
    TM2.stepAux (embedRight (M₁ := M₁) q) (vo, v₁, v₂) (mkCompStk scr S₁ S₂) =
      ⟨some (r.l.elim .done .right), (vo, v₁, r.var), mkCompStk scr S₁ r.stk⟩ := by
  induction q generalizing v₂ S₂ with
  | push k f q ih =>
      simp only [embedRight, TM2.stepAux, mkCompStk]; erw [update_mkCompStk_right]
      exact ih v₂ (Ψ S₂ k (f v₂ :: S₂ k))
  | peek k f q ih =>
      simp only [embedRight, TM2.stepAux, mkCompStk]; exact ih (f v₂ (S₂ k).head?) S₂
  | pop k f q ih =>
      simp only [embedRight, TM2.stepAux, mkCompStk]; erw [update_mkCompStk_right]
      exact ih (f v₂ (S₂ k).head?) (Ψ S₂ k (S₂ k).tail)
  | load f q ih => simp only [embedRight, TM2.stepAux]; exact ih (f v₂) S₂
  | branch f q₁ q₂ ih₁ ih₂ =>
      simp only [embedRight, TM2.stepAux]; cases f v₂
      · exact ih₂ v₂ S₂
      · exact ih₁ v₂ S₂
  | goto f => simp [embedRight, TM2.stepAux]
  | halt => simp [embedRight, TM2.stepAux]

private lemma iterate_step_embedLeft {M₁ M₂ : FinTM2}
    (m_host : CompLabel M₁.Λ M₂.Λ →
      TM2.Stmt (CompΓ M₁ M₂) (CompLabel M₁.Λ M₂.Λ) (Option Bool × M₁.σ × M₂.σ))
    (hm : ∀ l : M₁.Λ, m_host (.left l) = embedLeft (M₂ := M₂) (M₁.m l)) :
    ∀ (steps : ℕ) (l : M₁.Λ) (v₁ v₁' : M₁.σ) (S₁ S₁' : ∀ k, List (M₁.Γ k)),
      (flip bind M₁.step)^[steps] (some ⟨some l, v₁, S₁⟩) = some ⟨none, v₁', S₁'⟩ →
      (flip bind (TM2.step m_host))^[steps]
          (some ⟨some (.left l), (none, v₁, M₂.initialState),
            mkCompStk [] S₁ (fun _ => [])⟩) =
        some ⟨some .rev1, (none, v₁', M₂.initialState),
          mkCompStk [] S₁' (fun _ => [])⟩ := by
  intro steps; induction steps with
  | zero => intro l v₁ v₁' S₁ S₁' h; simp only [É] at h; cases h
  | succ steps ih =>
      intro l v₁ v₁' S₁ S₁' h
      rw [Ë] at h ⊢
      change (flip bind M₁.step)^[steps] (M₁.step ⟨some l, v₁, S₁⟩) = _ at h
      change (flip bind (TM2.step m_host))^[steps]
        (TM2.step m_host ⟨some (.left l), (none, v₁, M₂.initialState),
          mkCompStk [] S₁ (fun _ => [])⟩) = _
      have hMstep : M₁.step ⟨some l, v₁, S₁⟩ = some (TM2.stepAux (M₁.m l) v₁ S₁) := rfl
      have hHstep : TM2.step m_host ⟨some (.left l), (none, v₁, M₂.initialState),
          mkCompStk [] S₁ (fun _ => [])⟩ =
          some (TM2.stepAux (embedLeft (M₂ := M₂) (M₁.m l))
            (none, v₁, M₂.initialState) (mkCompStk [] S₁ (fun _ => []))) := by
        simp [TM2.step, hm]
      rw [hMstep] at h; rw [hHstep, stepAux_embedLeft]
      rcases hr : TM2.stepAux (M₁.m l) v₁ S₁ with ⟨rl, rv, rs⟩; rw [hr] at h
      cases rl with
      | none =>
          cases steps with
          | zero => simp only [É, Ô] at h ⊢; rcases h with ⟨⟩; rfl
          | succ steps' =>
              change (flip bind M₁.step)^[steps'] (M₁.step ⟨none, rv, rs⟩) = _ at h
              have hnone : M₁.step ⟨none, rv, rs⟩ = none := rfl
              rw [hnone, iterate_bind_none] at h; nomatch h
      | some l' => exact ih l' rv v₁' rs S₁' h

private lemma iterate_step_embedRight {M₁ M₂ : FinTM2}
    (m_host : CompLabel M₁.Λ M₂.Λ →
      TM2.Stmt (CompΓ M₁ M₂) (CompLabel M₁.Λ M₂.Λ) (Option Bool × M₁.σ × M₂.σ))
    (hm : ∀ l : M₂.Λ, m_host (.right l) = embedRight (M₁ := M₁) (M₂.m l)) :
    ∀ (steps : ℕ) (l : M₂.Λ) (v₂ v₂' : M₂.σ) (S₂ S₂' : ∀ k, List (M₂.Γ k)),
      (flip bind M₂.step)^[steps] (some ⟨some l, v₂, S₂⟩) = some ⟨none, v₂', S₂'⟩ →
      (flip bind (TM2.step m_host))^[steps]
          (some ⟨some (.right l), (none, M₁.initialState, v₂),
            mkCompStk [] (fun _ => []) S₂⟩) =
        some ⟨some .done, (none, M₁.initialState, v₂'),
          mkCompStk [] (fun _ => []) S₂'⟩ := by
  intro steps; induction steps with
  | zero => intro l v₂ v₂' S₂ S₂' h; simp only [É] at h; cases h
  | succ steps ih =>
      intro l v₂ v₂' S₂ S₂' h
      rw [Ë] at h ⊢
      change (flip bind M₂.step)^[steps] (M₂.step ⟨some l, v₂, S₂⟩) = _ at h
      change (flip bind (TM2.step m_host))^[steps]
        (TM2.step m_host ⟨some (.right l), (none, M₁.initialState, v₂),
          mkCompStk [] (fun _ => []) S₂⟩) = _
      have hMstep : M₂.step ⟨some l, v₂, S₂⟩ = some (TM2.stepAux (M₂.m l) v₂ S₂) := rfl
      have hHstep : TM2.step m_host ⟨some (.right l), (none, M₁.initialState, v₂),
          mkCompStk [] (fun _ => []) S₂⟩ =
          some (TM2.stepAux (embedRight (M₁ := M₁) (M₂.m l))
            (none, M₁.initialState, v₂) (mkCompStk [] (fun _ => []) S₂)) := by
        simp [TM2.step, hm]
      rw [hMstep] at h; rw [hHstep, stepAux_embedRight]
      rcases hr : TM2.stepAux (M₂.m l) v₂ S₂ with ⟨rl, rv, rs⟩; rw [hr] at h
      cases rl with
      | none =>
          cases steps with
          | zero => simp only [É, Ô] at h ⊢; rcases h with ⟨⟩; rfl
          | succ steps' =>
              change (flip bind M₂.step)^[steps'] (M₂.step ⟨none, rv, rs⟩) = _ at h
              have hnone : M₂.step ⟨none, rv, rs⟩ = none := rfl
              rw [hnone, iterate_bind_none] at h; nomatch h
      | some l' => exact ih l' rv v₂' rs S₂' h

theorem tm2_comp_bool
    {α β γ : Type} {eα : α → List Bool} {eβ : β → List Bool}
    {eγ : γ → List Bool} {f : α → β} {g : β → γ}
    (h1 : TM2ComputableInPolyTime eα eβ f)
    (h2 : TM2ComputableInPolyTime eβ eγ g) :
    Nonempty (TM2ComputableInPolyTime eα eγ (g ∘ f)) := by
  let M₁ := h1.tm
  let M₂ := h2.tm
  have : Fintype M₁.K := M₁.kFin
  have : Fintype M₂.K := M₂.kFin
  have : Fintype M₁.Λ := M₁.ΛFin
  have : Fintype M₂.Λ := M₂.ΛFin
  have : Fintype M₁.σ := M₁.σFin
  have : Fintype M₂.σ := M₂.σFin
  have : Fintype (CompStack M₁.K M₂.K) := Ñ (Unit ⊕ (M₁.K ⊕ M₂.K))
      { toFun := fun | .inl () => .scratch | .inr (.inl k) => .left k | .inr (.inr k) => .right k
        invFun := fun | .scratch => .inl () | .left k => .inr (.inl k) | .right k => .inr (.inr k)
        left_inv := fun x => by rcases x with ⟨⟩ | (k | k) <;> rfl
        right_inv := fun x => by cases x <;> rfl }
  have : Fintype (CompLabel M₁.Λ M₂.Λ) := Ñ (Fin 3 ⊕ (M₁.Λ ⊕ M₂.Λ))
      { toFun := fun
          | .inl 0 => .rev1 | .inl 1 => .rev2 | .inl 2 => .done
          | .inr (.inl l) => .left l | .inr (.inr l) => .right l
        invFun := fun
          | .rev1 => .inl 0 | .rev2 => .inl 1 | .done => .inl 2
          | .left l => .inr (.inl l) | .right l => .inr (.inr l)
        left_inv := fun x => by
          rcases x with i | (l | l)
          · fin_cases i <;> rfl
          · rfl
          · rfl
        right_inv := fun x => by cases x <;> rfl }
  let tm : FinTM2 :=
    { K := CompStack M₁.K M₂.K
      k₀ := .left M₁.k₀
      k₁ := .right M₂.k₁
      Γ := CompΓ M₁ M₂
      Λ := CompLabel M₁.Λ M₂.Λ
      main := .left M₁.main
      σ := Option Bool × M₁.σ × M₂.σ
      initialState := (none, M₁.initialState, M₂.initialState)
      Γk₀Fin := M₁.Γk₀Fin
      m := fun l => match l with
        | .left l₁ => embedLeft (M₂ := M₂) (M₁.m l₁)
        | .right l₂ => embedRight (M₁ := M₁) (M₂.m l₂)
        | .rev1 =>
            .pop (.left M₁.k₁) (fun s o => (o.map h1.outputAlphabet, s.2.1, s.2.2))
              (.branch (fun s => s.1.isSome)
                (.push .scratch (fun s => s.1.getD false)
                  (.load (fun s => (none, s.2.1, s.2.2)) (.goto fun _ => .rev1)))
                (.load (fun s => (none, s.2.1, s.2.2)) (.goto fun _ => .rev2)))
        | .rev2 =>
            .pop .scratch (fun s o => (o, s.2.1, s.2.2))
              (.branch (fun s => s.1.isSome)
                (.push (.right M₂.k₀) (fun s => h2.inputAlphabet.invFun (s.1.getD false))
                  (.load (fun s => (none, s.2.1, s.2.2)) (.goto fun _ => .rev2)))
                (.load (fun s => (none, s.2.1, s.2.2)) (.goto fun _ => .right M₂.main)))
        | .done => .halt }
  have hrev1 : ∀ (xs acc : List Bool),
      EvalsToInTime tm.step
        ⟨some .rev1, (none, M₁.initialState, M₂.initialState),
          mkCompStk acc (haltList M₁ (xs.map h1.outputAlphabet.invFun)).stk (fun _ => [])⟩
        (some ⟨some .rev2, (none, M₁.initialState, M₂.initialState),
          mkCompStk (xs.reverse ++ acc) (fun _ => []) (fun _ => [])⟩)
        (xs.length + 1) := by
    intro xs; induction xs with
    | nil =>
        intro acc
        have hstep : tm.step
            ⟨some .rev1, (none, M₁.initialState, M₂.initialState),
              mkCompStk acc (haltList M₁ ([].map h1.outputAlphabet.invFun)).stk (fun _ => [])⟩ =
            some ⟨some .rev2, (none, M₁.initialState, M₂.initialState),
              mkCompStk acc (fun _ => []) (fun _ => [])⟩ := by
          have hhd : (haltList M₁ ([].map h1.outputAlphabet.invFun)).stk M₁.k₁ = [] := by simp [haltList]
          change some (TM2.stepAux (tm.m .rev1) _ _) = _
          dsimp only [tm, TM2.stepAux, mkCompStk, CompΓ]
          rw [hhd]; simp only [Κ, za, Ρ, cond_false, Ζ]
          congr 1; congr 1; erw [update_mkCompStk_left]; congr 1
          funext k
          by_cases hk : k = M₁.k₁
          · subst hk; simp
          · simp [haltList, hk]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons x xs ih =>
        intro acc
        have hstep : tm.step
            ⟨some .rev1, (none, M₁.initialState, M₂.initialState),
              mkCompStk acc (haltList M₁ ((x :: xs).map h1.outputAlphabet.invFun)).stk
                (fun _ => [])⟩ =
            some ⟨some .rev1, (none, M₁.initialState, M₂.initialState),
              mkCompStk (x :: acc) (haltList M₁ (xs.map h1.outputAlphabet.invFun)).stk
                (fun _ => [])⟩ := by
          have hhd : (haltList M₁ ((x :: xs).map h1.outputAlphabet.invFun)).stk M₁.k₁ =
              h1.outputAlphabet.invFun x :: xs.map h1.outputAlphabet.invFun := by simp [haltList]
          change some (TM2.stepAux (tm.m .rev1) _ _) = _
          dsimp only [tm, TM2.stepAux, mkCompStk, CompΓ]
          rw [hhd]; simp only [Θ, z9, Τ,
            cond_true, Μ, Φ]
          congr 1; congr 1; erw [update_mkCompStk_left, update_mkCompStk_scratch]
          dsimp only [mkCompStk]; congr 1
          · exact congrArg (· :: acc) (h1.outputAlphabet.right_inv x)
          · funext k
            by_cases hk : k = M₁.k₁
            · subst hk; simp [haltList]
            · simp [haltList, hk]
        have hrest := ih (x :: acc)
        have hrev_eq : xs.reverse ++ x :: acc = (x :: xs).reverse ++ acc := by simp
        rw [hrev_eq] at hrest
        exact evalsToInTime_step hstep hrest
  have hrev2 : ∀ (xs acc : List Bool),
      EvalsToInTime tm.step
        ⟨some .rev2, (none, M₁.initialState, M₂.initialState),
          mkCompStk xs (fun _ => []) (initList M₂ (acc.map h2.inputAlphabet.invFun)).stk⟩
        (some ⟨some (.right M₂.main), (none, M₁.initialState, M₂.initialState),
          mkCompStk [] (fun _ => [])
            (initList M₂ ((xs.reverse ++ acc).map h2.inputAlphabet.invFun)).stk⟩)
        (xs.length + 1) := by
    intro xs; induction xs with
    | nil =>
        intro acc
        have hstep : tm.step
            ⟨some .rev2, (none, M₁.initialState, M₂.initialState),
              mkCompStk [] (fun _ => []) (initList M₂ (acc.map h2.inputAlphabet.invFun)).stk⟩ =
            some ⟨some (.right M₂.main), (none, M₁.initialState, M₂.initialState),
              mkCompStk [] (fun _ => []) (initList M₂ (acc.map h2.inputAlphabet.invFun)).stk⟩ := by
          change some (TM2.stepAux (tm.m .rev2) _ _) = _
          dsimp only [tm, TM2.stepAux, mkCompStk, CompΓ]
          simp only [Κ, Ρ, cond_false, Ζ]
          congr 1; congr 1; erw [update_mkCompStk_scratch]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons x xs ih =>
        intro acc
        have hstep : tm.step
            ⟨some .rev2, (none, M₁.initialState, M₂.initialState),
              mkCompStk (x :: xs) (fun _ => [])
                (initList M₂ (acc.map h2.inputAlphabet.invFun)).stk⟩ =
            some ⟨some .rev2, (none, M₁.initialState, M₂.initialState),
              mkCompStk xs (fun _ => [])
                (initList M₂ ((x :: acc).map h2.inputAlphabet.invFun)).stk⟩ := by
          change some (TM2.stepAux (tm.m .rev2) _ _) = _
          dsimp only [tm, TM2.stepAux, mkCompStk, CompΓ]
          simp only [Θ, Τ, cond_true, Μ, Φ]
          congr 1; congr 1; erw [update_mkCompStk_scratch, update_mkCompStk_right]
          dsimp only [mkCompStk]; congr 1
          funext k
          by_cases hk : k = M₂.k₀
          · subst hk; simp [initList]
          · simp [initList, hk]
        have hrest := ih (x :: acc)
        have hrev_eq : xs.reverse ++ x :: acc = (x :: xs).reverse ++ acc := by simp
        rw [hrev_eq] at hrest
        exact evalsToInTime_step hstep hrest
  let T : Polynomial ℕ :=
    h1.time + Χ 2 * outputPoly h1 + Χ 3 + h2.time.comp (outputPoly h1)
  refine ⟨{
    tm := tm
    inputAlphabet := h1.inputAlphabet
    outputAlphabet := h2.outputAlphabet
    time := T
    outputsFun := fun a => by
      let n := (eα a).length
      let y := eβ (f a)
      have hinit_eq : initList tm (Ν h1.inputAlphabet.invFun (eα a)) =
          ⟨some (.left M₁.main), (none, M₁.initialState, M₂.initialState),
            mkCompStk [] (initList M₁ (Ν h1.inputAlphabet.invFun (eα a))).stk
              (fun _ => [])⟩ := by
        unfold initList; congr 1; funext k; cases k with
        | scratch => simp [tm, mkCompStk]; rfl
        | left k₁ =>
            by_cases hk : k₁ = M₁.k₀
            · subst hk; simp [tm, mkCompStk]; rfl
            · simp [tm, mkCompStk, hk]; rfl
        | right k₂ => simp [tm, mkCompStk]; rfl
      have hhalt_eq : haltList tm (Ν h2.outputAlphabet.invFun (eγ (g (f a)))) =
          ⟨none, (none, M₁.initialState, M₂.initialState),
            mkCompStk [] (fun _ => [])
              (haltList M₂ (Ν h2.outputAlphabet.invFun (eγ (g (f a))))).stk⟩ := by
        unfold haltList; congr 1; funext k; cases k with
        | scratch => simp [tm, mkCompStk]; rfl
        | left k₁ => simp [tm, mkCompStk]; rfl
        | right k₂ =>
            by_cases hk : k₂ = M₂.k₁
            · subst hk; simp [tm, mkCompStk]; rfl
            · simp [tm, mkCompStk, hk]; rfl
      have hp1_raw := h1.outputsFun a
      have hp1 : EvalsToInTime tm.step
          (initList tm (Ν h1.inputAlphabet.invFun (eα a)))
          (some ⟨some .rev1, (none, M₁.initialState, M₂.initialState),
            mkCompStk [] (haltList M₁ (y.map h1.outputAlphabet.invFun)).stk (fun _ => [])⟩)
          (h1.time.eval n) := by
        rw [hinit_eq]
        exact ⟨⟨hp1_raw.steps, iterate_step_embedLeft tm.m (fun _ => rfl) hp1_raw.steps
          M₁.main M₁.initialState M₁.initialState _ _ hp1_raw.evals_in_steps⟩, hp1_raw.steps_le_m⟩
      have hp2 : EvalsToInTime tm.step
          ⟨some .rev1, (none, M₁.initialState, M₂.initialState),
            mkCompStk [] (haltList M₁ (y.map h1.outputAlphabet.invFun)).stk (fun _ => [])⟩
          (some ⟨some .rev2, (none, M₁.initialState, M₂.initialState),
            mkCompStk y.reverse (fun _ => []) (fun _ => [])⟩)
          (y.length + 1) := by simpa using hrev1 y []
      have hp3 : EvalsToInTime tm.step
          ⟨some .rev2, (none, M₁.initialState, M₂.initialState),
            mkCompStk y.reverse (fun _ => []) (fun _ => [])⟩
          (some ⟨some (.right M₂.main), (none, M₁.initialState, M₂.initialState),
            mkCompStk [] (fun _ => []) (initList M₂ (y.map h2.inputAlphabet.invFun)).stk⟩)
          (y.length + 1) := by
        have hinit_nil : (initList M₂ ([].map h2.inputAlphabet.invFun)).stk = fun _ => [] := by
          funext k; unfold initList; dsimp only; split_ifs with hk
          · cases hk; rfl
          · rfl
        have h := hrev2 y.reverse []
        rw [hinit_nil, Ä, Å, Æ] at h; exact h
      have hp4_raw := h2.outputsFun (f a)
      have hp4 : EvalsToInTime tm.step
          ⟨some (.right M₂.main), (none, M₁.initialState, M₂.initialState),
            mkCompStk [] (fun _ => []) (initList M₂ (y.map h2.inputAlphabet.invFun)).stk⟩
          (some ⟨some .done, (none, M₁.initialState, M₂.initialState),
            mkCompStk [] (fun _ => [])
              (haltList M₂ (Ν h2.outputAlphabet.invFun (eγ (g (f a))))).stk⟩)
          (h2.time.eval y.length) :=
        ⟨⟨hp4_raw.steps, iterate_step_embedRight tm.m (fun _ => rfl) hp4_raw.steps
          M₂.main M₂.initialState M₂.initialState _ _ hp4_raw.evals_in_steps⟩, hp4_raw.steps_le_m⟩
      have hp5 : EvalsToInTime tm.step
          ⟨some .done, (none, M₁.initialState, M₂.initialState),
            mkCompStk [] (fun _ => [])
              (haltList M₂ (Ν h2.outputAlphabet.invFun (eγ (g (f a))))).stk⟩
          (some (haltList tm (Ν h2.outputAlphabet.invFun (eγ (g (f a)))))) 1 := by
        rw [hhalt_eq]; exact evalsToInTime_step rfl (EvalsToInTime.refl _ _)
      have hchain := ((((hp1.trans _ _ _ _ _ _ hp2).trans _ _ _ _ _ _ hp3).trans
        _ _ _ _ _ _ hp4).trans _ _ _ _ _ _ hp5)
      have hylen : y.length ≤ (outputPoly h1).eval n := output_length_le_outputPoly h1 a
      have hh2_mono : h2.time.eval y.length ≤ (h2.time.comp (outputPoly h1)).eval n := by
        rw [zk]; exact poly_eval_mono h2.time hylen
      have hbound : 1 + (h2.time.eval y.length + ((y.length + 1) + ((y.length + 1) +
          h1.time.eval n))) ≤ T.eval n := by
        simp only [T, Ι, Á, Δ]; omega
      exact evalsToInTime_mono hchain hbound }⟩

theorem isPolyTime_comp {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β]
    [BitstringEncoding γ] {f : α → β} {g : β → γ}
    (hf : IsPolyTime f) (hg : IsPolyTime g) : IsPolyTime (g ∘ f) := by
  obtain ⟨m1⟩ := hf; obtain ⟨m2⟩ := hg; exact tm2_comp_bool m1 m2

theorem isPolyTime_not : IsPolyTime Bool.not := by
  let tm : FinTM2 :=
    { K := Unit, k₀ := (), k₁ := (), Γ := fun _ => Bool, Λ := Unit, main := (),
      σ := Bool, initialState := false,
      m := fun _ =>
        .pop () (fun _ o => o.getD false)
          (.push () (fun b => !b) (.load (fun _ => false) .halt)) }
  refine ⟨{
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := 1
    outputsFun := fun b =>
      { steps := 1, evals_in_steps := by cases b <;> rfl, steps_le_m := by simp } }⟩

theorem isPolyTime_fst {α β : Type} [BitstringEncoding α] [BitstringEncoding β] :
    IsPolyTime (Prod.fst : α × β → α) := by
  let tm : FinTM2 :=
    { K := Fin 3, k₀ := 0, k₁ := 2, Γ := fun _ => Bool, Λ := Fin 3, main := 0,
      σ := Option Bool, initialState := none,
      m := fun
        | 0 => .pop 0 (fun _ o => o)
            (.branch (fun v => v == some true)
              (.pop 0 (fun _ o => o)
                (.push 1 (fun v => v.getD false) (.load (fun _ => none) (.goto fun _ => 0))))
              (.load (fun _ => none) (.goto fun _ => 1)))
        | 1 => .pop 0 (fun _ o => o)
            (.branch (fun v => v.isSome)
              (.load (fun _ => none) (.goto fun _ => 1))
              (.load (fun _ => none) (.goto fun _ => 2)))
        | 2 => .pop 1 (fun _ o => o)
            (.branch (fun v => v.isSome)
              (.push 2 (fun v => v.getD false) (.load (fun _ => none) (.goto fun _ => 2)))
              (.load (fun _ => none) .halt)) }
  let mkS (s0 s1 s2 : List Bool) : ∀ _ : Fin 3, List Bool | 0 => s0 | 1 => s1 | 2 => s2
  have hupd0 : ∀ s0 s0' s1 s2, Ψ (mkS s0 s1 s2) 0 s0' = mkS s0' s1 s2 := by
    intro s0 s0' s1 s2; funext k; fin_cases k <;> rfl
  have hupd1 : ∀ s0 s1 s1' s2, Ψ (mkS s0 s1 s2) 1 s1' = mkS s0 s1' s2 := by
    intro s0 s1 s1' s2; funext k; fin_cases k <;> rfl
  have hupd2 : ∀ s0 s1 s2 s2', Ψ (mkS s0 s1 s2) 2 s2' = mkS s0 s1 s2' := by
    intro s0 s1 s2 s2'; funext k; fin_cases k <;> rfl
  have hparse : ∀ (l rest acc : List Bool),
      EvalsToInTime tm.step ⟨some 0, none, mkS (delimit l ++ rest) acc []⟩
        (some ⟨some 1, none, mkS rest (l.reverse ++ acc) []⟩) (l.length + 1) := by
    intro l; induction l with
    | nil =>
        intro rest acc
        have hstep : tm.step ⟨some 0, none, mkS (delimit [] ++ rest) acc []⟩ =
            some ⟨some 1, none, mkS rest acc []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, delimit, Ã, Ê, mkS, Θ, Φ, hupd0]; rfl
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons b l ih =>
        intro rest acc
        have hstep : tm.step ⟨some 0, none, mkS (delimit (b :: l) ++ rest) acc []⟩ =
            some ⟨some 0, none, mkS (delimit l ++ rest) (b :: acc) []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, delimit, Ã,
            mkS, Θ, Φ, beq_self_eq_true, cond_true, Μ,
            hupd0, hupd1]; rfl
        have hrest := ih rest (b :: acc)
        have hrev : l.reverse ++ b :: acc = (b :: l).reverse ++ acc := by simp
        rw [hrev] at hrest; exact evalsToInTime_step hstep hrest
  have hdrain : ∀ (rest s1 : List Bool),
      EvalsToInTime tm.step ⟨some 1, none, mkS rest s1 []⟩
        (some ⟨some 2, none, mkS [] s1 []⟩) (rest.length + 1) := by
    intro rest; induction rest with
    | nil =>
        intro s1
        have hstep : tm.step ⟨some 1, none, mkS [] s1 []⟩ = some ⟨some 2, none, mkS [] s1 []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, Κ, Ζ, Ρ, cond_false, hupd0]; rfl
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons b rest ih =>
        intro s1
        have hstep : tm.step ⟨some 1, none, mkS (b :: rest) s1 []⟩ =
            some ⟨some 1, none, mkS rest s1 []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, Θ, Φ, Τ, cond_true, hupd0]; rfl
        exact evalsToInTime_step hstep (ih s1)
  have hrev : ∀ (s1 acc : List Bool),
      EvalsToInTime tm.step ⟨some 2, none, mkS [] s1 acc⟩
        (some ⟨none, none, mkS [] [] (s1.reverse ++ acc)⟩) (s1.length + 1) := by
    intro s1; induction s1 with
    | nil =>
        intro acc
        have hstep : tm.step ⟨some 2, none, mkS [] [] acc⟩ = some ⟨none, none, mkS [] [] acc⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, Κ, Ζ, Ρ, cond_false, hupd1]; rfl
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons b s1 ih =>
        intro acc
        have hstep : tm.step ⟨some 2, none, mkS [] (b :: s1) acc⟩ =
            some ⟨some 2, none, mkS [] s1 (b :: acc)⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, Θ, Φ, Τ, cond_true, Μ, hupd1, hupd2]; rfl
        have hrest := ih (b :: acc)
        have hrev_eq : s1.reverse ++ b :: acc = (b :: s1).reverse ++ acc := by simp
        rw [hrev_eq] at hrest; exact evalsToInTime_step hstep hrest
  refine ⟨{
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Υ + Χ 2
    outputsFun := fun p => by
      have hinit : initList tm (Ν (Equiv.refl Bool).invFun (bitEncode p)) =
          ⟨some 0, none, mkS (delimit (bitEncode p.1) ++ bitEncode p.2) [] []⟩ := by
        change initList tm (Ν id (bitEncode p)) = _; rw [Ç]
        unfold initList; congr 1; funext k; fin_cases k <;> rfl
      have hhalt : haltList tm (Ν (Equiv.refl Bool).invFun (bitEncode p.1)) =
          ⟨none, none, mkS [] [] (bitEncode p.1)⟩ := by
        change haltList tm (Ν id (bitEncode p.1)) = _; rw [Ç]
        unfold haltList; congr 1; funext k; fin_cases k <;> rfl
      have hp1 := hparse (bitEncode p.1) (bitEncode p.2) []
      have hp2 := hdrain (bitEncode p.2) (bitEncode p.1).reverse
      have hp3 := hrev (bitEncode p.1).reverse []
      simp only [Å, Ä, Æ] at hp1 hp3
      have hchain := (hp1.trans _ _ _ _ _ _ hp2).trans _ _ _ _ _ _ hp3
      rw [← hinit, ← hhalt] at hchain
      have hlen : (bitEncode p).length = 2 * (bitEncode p.1).length + 1 + (bitEncode p.2).length := by
        change (delimit (bitEncode p.1) ++ bitEncode p.2).length = _
        rw [Ε, length_delimit]
      have hbound :
          (bitEncode p.1).length + 1 + ((bitEncode p.2).length + 1 + ((bitEncode p.1).length + 1)) ≤
            (Υ + Χ 2).eval (bitEncode p).length := by
        simp only [Ι, Η, Δ]; omega
      exact evalsToInTime_mono hchain hbound }⟩

theorem isPolyTime_snd {α β : Type} [BitstringEncoding α] [BitstringEncoding β] :
    IsPolyTime (Prod.snd : α × β → β) := by
  let tm : FinTM2 :=
    { K := Unit, k₀ := (), k₁ := (), Γ := fun _ => Bool, Λ := Unit, main := (),
      σ := Option Bool, initialState := none,
      m := fun _ =>
        .pop () (fun _ o => o)
          (.branch (fun v => v == some true)
            (.pop () (fun _ _ => none) (.goto fun _ => ()))
            (.load (fun _ => none) .halt)) }
  have hskip : ∀ (l rest : List Bool),
      EvalsToInTime tm.step ⟨some (), none, fun _ => delimit l ++ rest⟩
        (some ⟨none, none, fun _ => rest⟩) (l.length + 1) := by
    intro l; induction l with
    | nil =>
        intro rest
        have hstep : tm.step ⟨some (), none, fun _ => delimit [] ++ rest⟩ =
            some ⟨none, none, fun _ => rest⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, delimit, Ã, Ê, Θ, Φ]; rfl
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons b l ih =>
        intro rest
        have hstep : tm.step ⟨some (), none, fun _ => delimit (b :: l) ++ rest⟩ =
            some ⟨some (), none, fun _ => delimit l ++ rest⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, delimit, Ã, Θ, Φ, beq_self_eq_true, cond_true]; rfl
        exact evalsToInTime_step hstep (ih rest)
  refine ⟨{
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Υ
    outputsFun := fun p => by
      have hinit : initList tm (Ν (Equiv.refl Bool).invFun (bitEncode p)) =
          ⟨some (), none, fun _ => delimit (bitEncode p.1) ++ bitEncode p.2⟩ := by
        change initList tm (Ν id (bitEncode p)) = _; rw [Ç]; rfl
      have hhalt : haltList tm (Ν (Equiv.refl Bool).invFun (bitEncode p.2)) =
          ⟨none, none, fun _ => bitEncode p.2⟩ := by
        change haltList tm (Ν id (bitEncode p.2)) = _; rw [Ç]; rfl
      have hrun := hskip (bitEncode p.1) (bitEncode p.2)
      rw [← hinit, ← hhalt] at hrun
      have hbound : (bitEncode p.1).length + 1 ≤ Υ.eval (bitEncode p).length := by
        simp only [Η]
        change _ ≤ (delimit (bitEncode p.1) ++ bitEncode p.2).length
        rw [Ε, length_delimit]; omega
      exact evalsToInTime_mono hrun hbound }⟩

theorem isPolyTime_compl {L : DecisionProblem} (hL : L ∈ P) : Lᶜ ∈ P := by
  have heq : Lᶜ = Bool.not ∘ L := by funext x; rfl
  rw [P, Set.mem_ofPred_eq, heq]
  exact isPolyTime_comp hL isPolyTime_not

end Composition

end TM2Engine

/- ## Section 2: Poly-Time Combinator Library & Leaf Primitives -/

section Combinators

lemma bitEncode_listBool_nil : bitEncode ([] : List Bool) = [] := rfl
lemma bitEncode_listBool_cons (b : Bool) (l : List Bool) :
    bitEncode (b :: l) = true :: b :: false :: bitEncode l := rfl
lemma length_bitEncode_listBool (l : List Bool) : (bitEncode l).length = 3 * l.length := by
  induction l with
  | nil => rfl
  | cons b l ih => rw [bitEncode_listBool_cons]; simp only [Ο, ih]; omega
lemma bitEncode_listBool_append (l₁ l₂ : List Bool) :
    bitEncode (l₁ ++ l₂) = bitEncode l₁ ++ bitEncode l₂ := by
  induction l₁ with
  | nil => rfl
  | cons b l₁ ih => simp [bitEncode_listBool_cons, ih]
lemma bitEncode_pair_eq {α β : Type} [BitstringEncoding α] [BitstringEncoding β] (a : α) (b : β) :
    bitEncode (a, b) = delimit (bitEncode a) ++ bitEncode b := rfl
lemma length_bitEncode_pair {α β : Type} [BitstringEncoding α] [BitstringEncoding β] (a : α) (b : β) :
    (bitEncode (a, b)).length = 2 * (bitEncode a).length + 1 + (bitEncode b).length := by
  rw [bitEncode_pair_eq, Ε, length_delimit]

private def delimitAux : List Bool → List Bool → List Bool
  | [], acc => acc
  | b :: l, acc => true :: b :: delimitAux l acc

private lemma delimitAux_false (l acc : List Bool) :
    delimitAux l (false :: acc) = delimit l ++ acc := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [delimitAux, delimit, ih]

private lemma delimitAux_snoc (l : List Bool) (b : Bool) (acc : List Bool) :
    delimitAux (l ++ [b]) acc = delimitAux l (true :: b :: acc) := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [delimitAux, ih]

private def pushConstStmt : List Bool → TM2.Stmt (fun _ : Unit => Bool) Unit (Option Bool)
  | [] => .load (fun _ => none) .halt
  | b :: bs => .push () (fun _ => b) (pushConstStmt bs)

private lemma stepAux_pushConstStmt (l acc : List Bool) (v : Option Bool) :
    TM2.stepAux (pushConstStmt l) v (fun _ => acc) =
      ⟨none, none, fun _ => l.reverse ++ acc⟩ := by
  induction l generalizing acc with
  | nil => rfl
  | cons b l ih =>
      simp only [pushConstStmt, TM2.stepAux]
      have hupd : Ψ (fun _ : Unit => acc) () (b :: acc) = fun _ => b :: acc := by
        funext ⟨⟩; rfl
      rw [hupd, ih (b :: acc)]
      simp

/-- Constant functions are computable in linear (hence polynomial) time. -/
theorem isPolyTime_const {α β : Type} [BitstringEncoding α] [BitstringEncoding β] (c : β) :
    IsPolyTime (fun _ : α => c) := by
  let tm : FinTM2 :=
    { K := Unit, k₀ := (), k₁ := (), Γ := fun _ => Bool, Λ := Unit, main := (),
      σ := Option Bool, initialState := none,
      m := fun _ =>
        .pop () (fun _ o => o)
          (.branch (fun v => v.isSome)
            (.load (fun _ => none) (.goto fun _ => ()))
            (pushConstStmt (bitEncode c).reverse)) }
  have hrun : ∀ l : List Bool,
      EvalsToInTime tm.step ⟨some (), none, fun _ => l⟩
        (some ⟨none, none, fun _ => bitEncode c⟩) (l.length + 1) := by
    intro l; induction l with
    | nil =>
        have hstep : tm.step ⟨some (), none, fun _ => []⟩ =
            some ⟨none, none, fun _ => bitEncode c⟩ := by
          change some (TM2.stepAux (tm.m ()) none (fun _ => [])) = _
          simp only [tm, TM2.stepAux, Κ, Ζ, Ρ, cond_false]
          have hupd : Ψ (fun _ : Unit => ([] : List Bool)) () [] = fun _ => [] := by
            funext ⟨⟩; rfl
          erw [hupd, stepAux_pushConstStmt]; simp; rfl
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons b l ih =>
        have hstep : tm.step ⟨some (), none, fun _ => b :: l⟩ =
            some ⟨some (), none, fun _ => l⟩ := by
          change some (TM2.stepAux (tm.m ()) none (fun _ => b :: l)) = _
          simp only [tm, TM2.stepAux, Θ, Φ, Τ, cond_true]
          congr 1
        exact evalsToInTime_step hstep ih
  refine ⟨{
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Υ + Χ 1
    outputsFun := fun a => by
      change EvalsToInTime tm.step
        (initList tm (Ν (Equiv.refl Bool).invFun (bitEncode a)))
        (some (haltList tm (Ν (Equiv.refl Bool).invFun (bitEncode c))))
        ((Υ + Χ 1).eval (bitEncode a).length)
      have hinit : initList tm (Ν (Equiv.refl Bool).invFun (bitEncode a)) =
          ⟨some (), none, fun _ => bitEncode a⟩ := by
        change initList tm (Ν id (bitEncode a)) = _; rw [Ç]; rfl
      have hhalt : haltList tm (Ν (Equiv.refl Bool).invFun (bitEncode c)) =
          ⟨none, none, fun _ => bitEncode c⟩ := by
        change haltList tm (Ν id (bitEncode c)) = _; rw [Ç]; rfl
      rw [hinit, hhalt]
      exact evalsToInTime_mono (hrun (bitEncode a)) (by simp) }⟩

/-- Diagonal duplication `x ↦ (x, x)` is computable in linear time. -/
theorem isPolyTime_dup {α : Type} [BitstringEncoding α] :
    IsPolyTime (fun x : α => (x, x)) := by
  let tm : FinTM2 :=
    { K := Fin 4, k₀ := 0, k₁ := 3, Γ := fun _ => Bool, Λ := Fin 3, main := 0,
      σ := Option Bool, initialState := none,
      m := fun
        | 0 => .pop 0 (fun _ o => o)
            (.branch (fun v => v.isSome)
              (.push 1 (fun v => v.getD false)
                (.push 2 (fun v => v.getD false)
                  (.load (fun _ => none) (.goto fun _ => 0))))
              (.load (fun _ => none) (.goto fun _ => 1)))
        | 1 => .pop 2 (fun _ o => o)
            (.branch (fun v => v.isSome)
              (.push 3 (fun v => v.getD false) (.load (fun _ => none) (.goto fun _ => 1)))
              (.push 3 (fun _ => false) (.load (fun _ => none) (.goto fun _ => 2))))
        | 2 => .pop 1 (fun _ o => o)
            (.branch (fun v => v.isSome)
              (.push 3 (fun v => v.getD false)
                (.push 3 (fun _ => true)
                  (.load (fun _ => none) (.goto fun _ => 2))))
              (.load (fun _ => none) .halt)) }
  let mkS (s0 s1 s2 s3 : List Bool) : ∀ _ : Fin 4, List Bool
    | 0 => s0 | 1 => s1 | 2 => s2 | 3 => s3
  have h0 : ∀ s0 s0' s1 s2 s3, Ψ (mkS s0 s1 s2 s3) 0 s0' = mkS s0' s1 s2 s3 := by
    intro s0 s0' s1 s2 s3; funext k; fin_cases k <;> rfl
  have h1 : ∀ s0 s1 s1' s2 s3, Ψ (mkS s0 s1 s2 s3) 1 s1' = mkS s0 s1' s2 s3 := by
    intro s0 s1 s1' s2 s3; funext k; fin_cases k <;> rfl
  have h2 : ∀ s0 s1 s2 s2' s3, Ψ (mkS s0 s1 s2 s3) 2 s2' = mkS s0 s1 s2' s3 := by
    intro s0 s1 s2 s2' s3; funext k; fin_cases k <;> rfl
  have h3 : ∀ s0 s1 s2 s3 s3', Ψ (mkS s0 s1 s2 s3) 3 s3' = mkS s0 s1 s2 s3' := by
    intro s0 s1 s2 s3 s3'; funext k; fin_cases k <;> rfl
  have hp0 : ∀ (l a1 a2 : List Bool),
      EvalsToInTime tm.step ⟨some 0, none, mkS l a1 a2 []⟩
        (some ⟨some 1, none, mkS [] (l.reverse ++ a1) (l.reverse ++ a2) []⟩) (l.length + 1) := by
    intro l; induction l with
    | nil =>
        intro a1 a2
        have hs : tm.step ⟨some 0, none, mkS [] a1 a2 []⟩ = some ⟨some 1, none, mkS [] a1 a2 []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, Κ, Ζ, Ρ, cond_false, h0]; rfl
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons b l ih =>
        intro a1 a2
        have hs : tm.step ⟨some 0, none, mkS (b :: l) a1 a2 []⟩ =
            some ⟨some 0, none, mkS l (b :: a1) (b :: a2) []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, Θ, Φ, Τ, cond_true, Μ, h0, h1, h2]; rfl
        have hr := ih (b :: a1) (b :: a2)
        have he1 : l.reverse ++ b :: a1 = (b :: l).reverse ++ a1 := by simp
        have he2 : l.reverse ++ b :: a2 = (b :: l).reverse ++ a2 := by simp
        rw [he1, he2] at hr; exact evalsToInTime_step hs hr
  have hp1 : ∀ (l s1 acc : List Bool),
      EvalsToInTime tm.step ⟨some 1, none, mkS [] s1 l acc⟩
        (some ⟨some 2, none, mkS [] s1 [] (false :: (l.reverse ++ acc))⟩) (l.length + 1) := by
    intro l; induction l with
    | nil =>
        intro s1 acc
        have hs : tm.step ⟨some 1, none, mkS [] s1 [] acc⟩ =
            some ⟨some 2, none, mkS [] s1 [] (false :: acc)⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, Κ, Ζ, Ρ, cond_false, h2, h3]; rfl
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons b l ih =>
        intro s1 acc
        have hs : tm.step ⟨some 1, none, mkS [] s1 (b :: l) acc⟩ =
            some ⟨some 1, none, mkS [] s1 l (b :: acc)⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, Θ, Φ, Τ, cond_true, Μ, h2, h3]; rfl
        have hr := ih s1 (b :: acc)
        have he : l.reverse ++ b :: acc = (b :: l).reverse ++ acc := by simp
        rw [he] at hr; exact evalsToInTime_step hs hr
  have hp2 : ∀ (l acc : List Bool),
      EvalsToInTime tm.step ⟨some 2, none, mkS [] l [] acc⟩
        (some ⟨none, none, mkS [] [] [] (delimitAux l.reverse acc)⟩) (l.length + 1) := by
    intro l; induction l with
    | nil =>
        intro acc
        have hs : tm.step ⟨some 2, none, mkS [] [] [] acc⟩ = some ⟨none, none, mkS [] [] [] acc⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, Κ, Ζ, Ρ, cond_false, h1]; rfl
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons b l ih =>
        intro acc
        have hs : tm.step ⟨some 2, none, mkS [] (b :: l) [] acc⟩ =
            some ⟨some 2, none, mkS [] l [] (true :: b :: acc)⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, Θ, Φ, Τ, cond_true, Μ, h1, h3]; rfl
        have hr := ih (true :: b :: acc)
        have he : delimitAux l.reverse (true :: b :: acc) = delimitAux (b :: l).reverse acc := by
          rw [Û, delimitAux_snoc]
        rw [he] at hr; exact evalsToInTime_step hs hr
  refine ⟨{
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Χ 3 * Υ + Χ 3
    outputsFun := fun a => by
      have hinit : initList tm (Ν (Equiv.refl Bool).invFun (bitEncode a)) =
          ⟨some 0, none, mkS (bitEncode a) [] [] []⟩ := by
        change initList tm (Ν id (bitEncode a)) = _; rw [Ç]
        unfold initList; congr 1; funext k; fin_cases k <;> rfl
      have hhalt : haltList tm (Ν (Equiv.refl Bool).invFun (bitEncode (a, a))) =
          ⟨none, none, mkS [] [] [] (delimit (bitEncode a) ++ bitEncode a)⟩ := by
        change haltList tm (Ν id (bitEncode (a, a))) = _; rw [Ç]
        unfold haltList; congr 1; funext k; fin_cases k <;> rfl
      have r0 := hp0 (bitEncode a) [] []
      have r1 := hp1 (bitEncode a).reverse (bitEncode a).reverse []
      have r2 := hp2 (bitEncode a).reverse (false :: bitEncode a)
      simp only [Å, Ä, Æ, delimitAux_false] at r0 r1 r2
      have hch := evalsToInTime_trans (evalsToInTime_trans r0 r1) r2
      rw [← hinit, ← hhalt] at hch
      exact evalsToInTime_mono hch (by
        change _ ≤ (Χ 3 * Υ + Χ 3).eval (bitEncode a).length
        simp; omega) }⟩

/-- Pair swap `(a, b) ↦ (b, a)` is computable in linear time. -/
theorem isPolyTime_swap {α β : Type} [BitstringEncoding α] [BitstringEncoding β] :
    IsPolyTime (fun p : α × β => (p.2, p.1)) := by
  let tm : FinTM2 :=
    { K := Fin 4, k₀ := 0, k₁ := 3, Γ := fun _ => Bool, Λ := Fin 4, main := 0,
      σ := Option Bool, initialState := none,
      m := fun
        | 0 => .pop 0 (fun _ o => o)
            (.branch (fun v => v == some true)
              (.pop 0 (fun _ o => o)
                (.push 1 (fun v => v.getD false) (.load (fun _ => none) (.goto fun _ => 0))))
              (.load (fun _ => none) (.goto fun _ => 1)))
        | 1 => .pop 0 (fun _ o => o)
            (.branch (fun v => v.isSome)
              (.push 2 (fun v => v.getD false) (.load (fun _ => none) (.goto fun _ => 1)))
              (.load (fun _ => none) (.goto fun _ => 2)))
        | 2 => .pop 1 (fun _ o => o)
            (.branch (fun v => v.isSome)
              (.push 3 (fun v => v.getD false) (.load (fun _ => none) (.goto fun _ => 2)))
              (.push 3 (fun _ => false) (.load (fun _ => none) (.goto fun _ => 3))))
        | 3 => .pop 2 (fun _ o => o)
            (.branch (fun v => v.isSome)
              (.push 3 (fun v => v.getD false)
                (.push 3 (fun _ => true) (.load (fun _ => none) (.goto fun _ => 3))))
              (.load (fun _ => none) .halt)) }
  let mkS (s0 s1 s2 s3 : List Bool) : ∀ _ : Fin 4, List Bool
    | 0 => s0 | 1 => s1 | 2 => s2 | 3 => s3
  have h0 : ∀ s0 s0' s1 s2 s3, Ψ (mkS s0 s1 s2 s3) 0 s0' = mkS s0' s1 s2 s3 := by
    intro s0 s0' s1 s2 s3; funext k; fin_cases k <;> rfl
  have h1 : ∀ s0 s1 s1' s2 s3, Ψ (mkS s0 s1 s2 s3) 1 s1' = mkS s0 s1' s2 s3 := by
    intro s0 s1 s1' s2 s3; funext k; fin_cases k <;> rfl
  have h2 : ∀ s0 s1 s2 s2' s3, Ψ (mkS s0 s1 s2 s3) 2 s2' = mkS s0 s1 s2' s3 := by
    intro s0 s1 s2 s2' s3; funext k; fin_cases k <;> rfl
  have h3 : ∀ s0 s1 s2 s3 s3', Ψ (mkS s0 s1 s2 s3) 3 s3' = mkS s0 s1 s2 s3' := by
    intro s0 s1 s2 s3 s3'; funext k; fin_cases k <;> rfl
  have hp0 : ∀ (l rest acc : List Bool),
      EvalsToInTime tm.step ⟨some 0, none, mkS (delimit l ++ rest) acc [] []⟩
        (some ⟨some 1, none, mkS rest (l.reverse ++ acc) [] []⟩) (l.length + 1) := by
    intro l; induction l with
    | nil =>
        intro rest acc
        have hs : tm.step ⟨some 0, none, mkS (delimit [] ++ rest) acc [] []⟩ =
            some ⟨some 1, none, mkS rest acc [] []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, delimit, Ã, Ê, mkS, Θ, Φ, h0]; rfl
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons b l ih =>
        intro rest acc
        have hs : tm.step ⟨some 0, none, mkS (delimit (b :: l) ++ rest) acc [] []⟩ =
            some ⟨some 0, none, mkS (delimit l ++ rest) (b :: acc) [] []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, delimit, Ã, mkS, Θ, Φ, beq_self_eq_true, cond_true, Μ, h0, h1]; rfl
        have hr := ih rest (b :: acc)
        have he : l.reverse ++ b :: acc = (b :: l).reverse ++ acc := by simp
        rw [he] at hr; exact evalsToInTime_step hs hr
  have hp1 : ∀ (l s1 acc : List Bool),
      EvalsToInTime tm.step ⟨some 1, none, mkS l s1 acc []⟩
        (some ⟨some 2, none, mkS [] s1 (l.reverse ++ acc) []⟩) (l.length + 1) := by
    intro l; induction l with
    | nil =>
        intro s1 acc
        have hs : tm.step ⟨some 1, none, mkS [] s1 acc []⟩ = some ⟨some 2, none, mkS [] s1 acc []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, Κ, Ζ, Ρ, cond_false, h0]; rfl
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons b l ih =>
        intro s1 acc
        have hs : tm.step ⟨some 1, none, mkS (b :: l) s1 acc []⟩ =
            some ⟨some 1, none, mkS l s1 (b :: acc) []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, Θ, Φ, Τ, cond_true, Μ, h0, h2]; rfl
        have hr := ih s1 (b :: acc)
        have he : l.reverse ++ b :: acc = (b :: l).reverse ++ acc := by simp
        rw [he] at hr; exact evalsToInTime_step hs hr
  have hp2 : ∀ (l s2 acc : List Bool),
      EvalsToInTime tm.step ⟨some 2, none, mkS [] l s2 acc⟩
        (some ⟨some 3, none, mkS [] [] s2 (false :: (l.reverse ++ acc))⟩) (l.length + 1) := by
    intro l; induction l with
    | nil =>
        intro s2 acc
        have hs : tm.step ⟨some 2, none, mkS [] [] s2 acc⟩ =
            some ⟨some 3, none, mkS [] [] s2 (false :: acc)⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, Κ, Ζ, Ρ, cond_false, h1, h3]; rfl
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons b l ih =>
        intro s2 acc
        have hs : tm.step ⟨some 2, none, mkS [] (b :: l) s2 acc⟩ =
            some ⟨some 2, none, mkS [] l s2 (b :: acc)⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, Θ, Φ, Τ, cond_true, Μ, h1, h3]; rfl
        have hr := ih s2 (b :: acc)
        have he : l.reverse ++ b :: acc = (b :: l).reverse ++ acc := by simp
        rw [he] at hr; exact evalsToInTime_step hs hr
  have hp3 : ∀ (l acc : List Bool),
      EvalsToInTime tm.step ⟨some 3, none, mkS [] [] l acc⟩
        (some ⟨none, none, mkS [] [] [] (delimitAux l.reverse acc)⟩) (l.length + 1) := by
    intro l; induction l with
    | nil =>
        intro acc
        have hs : tm.step ⟨some 3, none, mkS [] [] [] acc⟩ = some ⟨none, none, mkS [] [] [] acc⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, Κ, Ζ, Ρ, cond_false, h2]; rfl
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons b l ih =>
        intro acc
        have hs : tm.step ⟨some 3, none, mkS [] [] (b :: l) acc⟩ =
            some ⟨some 3, none, mkS [] [] l (true :: b :: acc)⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, Θ, Φ, Τ, cond_true, Μ, h2, h3]; rfl
        have hr := ih (true :: b :: acc)
        have he : delimitAux l.reverse (true :: b :: acc) = delimitAux (b :: l).reverse acc := by
          rw [Û, delimitAux_snoc]
        rw [he] at hr; exact evalsToInTime_step hs hr
  refine ⟨{
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Χ 2 * Υ + Χ 4
    outputsFun := fun ⟨a, b⟩ => by
      have hinit : initList tm (Ν (Equiv.refl Bool).invFun (bitEncode (a, b))) =
          ⟨some 0, none, mkS (delimit (bitEncode a) ++ bitEncode b) [] [] []⟩ := by
        change initList tm (Ν id (bitEncode (a, b))) = _; rw [Ç]
        unfold initList; congr 1; funext k; fin_cases k <;> rfl
      have hhalt : haltList tm (Ν (Equiv.refl Bool).invFun (bitEncode (b, a))) =
          ⟨none, none, mkS [] [] [] (delimit (bitEncode b) ++ bitEncode a)⟩ := by
        change haltList tm (Ν id (bitEncode (b, a))) = _; rw [Ç]
        unfold haltList; congr 1; funext k; fin_cases k <;> rfl
      have r0 := hp0 (bitEncode a) (bitEncode b) []
      have r1 := hp1 (bitEncode b) (bitEncode a).reverse []
      have r2 := hp2 (bitEncode a).reverse (bitEncode b).reverse []
      have r3 := hp3 (bitEncode b).reverse (false :: bitEncode a)
      simp only [Å, Ä, Æ, delimitAux_false] at r0 r1 r2 r3
      have hch := evalsToInTime_trans (evalsToInTime_trans (evalsToInTime_trans r0 r1) r2) r3
      rw [← hinit, ← hhalt] at hch
      have hlen := length_bitEncode_pair a b
      exact evalsToInTime_mono hch (by
        change _ ≤ (Χ 2 * Υ + Χ 4).eval (bitEncode (a, b)).length
        simp; omega) }⟩

/-- Conditional selector `(c, (x, y)) ↦ if c then x else y` is computable in linear time. -/
theorem isPolyTime_select {α : Type} [BitstringEncoding α] :
    IsPolyTime (fun p : Bool × (α × α) => if p.1 then p.2.1 else p.2.2) := by
  let tm : FinTM2 :=
    { K := Fin 3, k₀ := 0, k₁ := 2, Γ := fun _ => Bool, Λ := Fin 6, main := 0,
      σ := Option Bool, initialState := none,
      m := fun
        | 0 => .pop 0 (fun _ _ => none)
            (.pop 0 (fun _ o => o)
              (.pop 0 (fun v _ => v)
                (.branch (fun v => v == some true)
                  (.load (fun _ => none) (.goto fun _ => 1))
                  (.load (fun _ => none) (.goto fun _ => 4)))))
        | 1 => .pop 0 (fun _ o => o)
            (.branch (fun v => v == some true)
              (.pop 0 (fun _ o => o)
                (.push 1 (fun v => v.getD false) (.load (fun _ => none) (.goto fun _ => 1))))
              (.load (fun _ => none) (.goto fun _ => 2)))
        | 2 => .pop 0 (fun _ o => o)
            (.branch (fun v => v.isSome)
              (.load (fun _ => none) (.goto fun _ => 2))
              (.load (fun _ => none) (.goto fun _ => 3)))
        | 3 => .pop 1 (fun _ o => o)
            (.branch (fun v => v.isSome)
              (.push 2 (fun v => v.getD false) (.load (fun _ => none) (.goto fun _ => 3)))
              (.load (fun _ => none) .halt))
        | 4 => .pop 0 (fun _ o => o)
            (.branch (fun v => v == some true)
              (.pop 0 (fun _ _ => none) (.goto fun _ => 4))
              (.load (fun _ => none) (.goto fun _ => 5)))
        | 5 => .pop 0 (fun _ o => o)
            (.branch (fun v => v.isSome)
              (.push 1 (fun v => v.getD false) (.load (fun _ => none) (.goto fun _ => 5)))
              (.load (fun _ => none) (.goto fun _ => 3))) }
  let mkS (s0 s1 s2 : List Bool) : ∀ _ : Fin 3, List Bool | 0 => s0 | 1 => s1 | 2 => s2
  have h0 : ∀ s0 s0' s1 s2, Ψ (mkS s0 s1 s2) 0 s0' = mkS s0' s1 s2 := by
    intro s0 s0' s1 s2; funext k; fin_cases k <;> rfl
  have h1 : ∀ s0 s1 s1' s2, Ψ (mkS s0 s1 s2) 1 s1' = mkS s0 s1' s2 := by
    intro s0 s1 s1' s2; funext k; fin_cases k <;> rfl
  have h2 : ∀ s0 s1 s2 s2', Ψ (mkS s0 s1 s2) 2 s2' = mkS s0 s1 s2' := by
    intro s0 s1 s2 s2'; funext k; fin_cases k <;> rfl
  have hp1 : ∀ (l rest acc : List Bool),
      EvalsToInTime tm.step ⟨some 1, none, mkS (delimit l ++ rest) acc []⟩
        (some ⟨some 2, none, mkS rest (l.reverse ++ acc) []⟩) (l.length + 1) := by
    intro l; induction l with
    | nil =>
        intro rest acc
        have hs : tm.step ⟨some 1, none, mkS (delimit [] ++ rest) acc []⟩ =
            some ⟨some 2, none, mkS rest acc []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, delimit, Ã, Ê, mkS, Θ, Φ, h0]; rfl
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons b l ih =>
        intro rest acc
        have hs : tm.step ⟨some 1, none, mkS (delimit (b :: l) ++ rest) acc []⟩ =
            some ⟨some 1, none, mkS (delimit l ++ rest) (b :: acc) []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, delimit, Ã, mkS, Θ, Φ, beq_self_eq_true, cond_true, Μ, h0, h1]; rfl
        have hr := ih rest (b :: acc)
        have he : l.reverse ++ b :: acc = (b :: l).reverse ++ acc := by simp
        rw [he] at hr; exact evalsToInTime_step hs hr
  have hp2 : ∀ (rest s1 : List Bool),
      EvalsToInTime tm.step ⟨some 2, none, mkS rest s1 []⟩
        (some ⟨some 3, none, mkS [] s1 []⟩) (rest.length + 1) := by
    intro rest; induction rest with
    | nil =>
        intro s1
        have hs : tm.step ⟨some 2, none, mkS [] s1 []⟩ = some ⟨some 3, none, mkS [] s1 []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, Κ, Ζ, Ρ, cond_false, h0]; rfl
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons b rest ih =>
        intro s1
        have hs : tm.step ⟨some 2, none, mkS (b :: rest) s1 []⟩ =
            some ⟨some 2, none, mkS rest s1 []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, Θ, Φ, Τ, cond_true, h0]; rfl
        exact evalsToInTime_step hs (ih s1)
  have hp3 : ∀ (s1 acc : List Bool),
      EvalsToInTime tm.step ⟨some 3, none, mkS [] s1 acc⟩
        (some ⟨none, none, mkS [] [] (s1.reverse ++ acc)⟩) (s1.length + 1) := by
    intro s1; induction s1 with
    | nil =>
        intro acc
        have hs : tm.step ⟨some 3, none, mkS [] [] acc⟩ = some ⟨none, none, mkS [] [] acc⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, Κ, Ζ, Ρ, cond_false, h1]; rfl
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons b s1 ih =>
        intro acc
        have hs : tm.step ⟨some 3, none, mkS [] (b :: s1) acc⟩ =
            some ⟨some 3, none, mkS [] s1 (b :: acc)⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, Θ, Φ, Τ, cond_true, Μ, h1, h2]; rfl
        have hr := ih (b :: acc)
        have he : s1.reverse ++ b :: acc = (b :: s1).reverse ++ acc := by simp
        rw [he] at hr; exact evalsToInTime_step hs hr
  have hp4 : ∀ (l rest : List Bool),
      EvalsToInTime tm.step ⟨some 4, none, mkS (delimit l ++ rest) [] []⟩
        (some ⟨some 5, none, mkS rest [] []⟩) (l.length + 1) := by
    intro l; induction l with
    | nil =>
        intro rest
        have hs : tm.step ⟨some 4, none, mkS (delimit [] ++ rest) [] []⟩ =
            some ⟨some 5, none, mkS rest [] []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, delimit, Ã, Ê, mkS, Θ, Φ, h0]; rfl
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons b l ih =>
        intro rest
        have hs : tm.step ⟨some 4, none, mkS (delimit (b :: l) ++ rest) [] []⟩ =
            some ⟨some 4, none, mkS (delimit l ++ rest) [] []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, delimit, Ã, mkS, Θ, Φ, beq_self_eq_true, cond_true, h0]; rfl
        exact evalsToInTime_step hs (ih rest)
  have hp5 : ∀ (l acc : List Bool),
      EvalsToInTime tm.step ⟨some 5, none, mkS l acc []⟩
        (some ⟨some 3, none, mkS [] (l.reverse ++ acc) []⟩) (l.length + 1) := by
    intro l; induction l with
    | nil =>
        intro acc
        have hs : tm.step ⟨some 5, none, mkS [] acc []⟩ = some ⟨some 3, none, mkS [] acc []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, Κ, Ζ, Ρ, cond_false, h0]; rfl
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons b l ih =>
        intro acc
        have hs : tm.step ⟨some 5, none, mkS (b :: l) acc []⟩ =
            some ⟨some 5, none, mkS l (b :: acc) []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, Θ, Φ, Τ, cond_true, Μ, h0, h1]; rfl
        have hr := ih (b :: acc)
        have he : l.reverse ++ b :: acc = (b :: l).reverse ++ acc := by simp
        rw [he] at hr; exact evalsToInTime_step hs hr
  refine ⟨{
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Χ 2 * Υ + Χ 4
    outputsFun := fun ⟨c, x, y⟩ => by
      have hinit : initList tm (Ν (Equiv.refl Bool).invFun (bitEncode (c, (x, y)))) =
          ⟨some 0, none, mkS (true :: c :: false :: (delimit (bitEncode x) ++ bitEncode y)) [] []⟩ := by
        change initList tm (Ν id (bitEncode (c, (x, y)))) = _; rw [Ç]
        unfold initList; congr 1; funext k; fin_cases k <;> rfl
      have hlen : (bitEncode (c, (x, y))).length =
          3 + (2 * (bitEncode x).length + 1 + (bitEncode y).length) := by
        change (true :: c :: false :: (delimit (bitEncode x) ++ bitEncode y)).length = _
        simp [length_delimit]; omega
      cases c with
      | true =>
          have hhalt : haltList tm (Ν (Equiv.refl Bool).invFun (bitEncode x)) =
              ⟨none, none, mkS [] [] (bitEncode x)⟩ := by
            change haltList tm (Ν id (bitEncode x)) = _; rw [Ç]
            unfold haltList; congr 1; funext k; fin_cases k <;> rfl
          have hs0 : tm.step ⟨some 0, none, mkS (true :: true :: false :: (delimit (bitEncode x) ++ bitEncode y)) [] []⟩ =
              some ⟨some 1, none, mkS (delimit (bitEncode x) ++ bitEncode y) [] []⟩ := by
            simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, Θ, Φ,
              beq_self_eq_true, cond_true, h0]; rfl
          have r1 := hp1 (bitEncode x) (bitEncode y) []
          have r2 := hp2 (bitEncode y) (bitEncode x).reverse
          have r3 := hp3 (bitEncode x).reverse []
          simp only [Å, Ä, Æ] at r1 r3
          have hch := evalsToInTime_step hs0 (evalsToInTime_trans (evalsToInTime_trans r1 r2) r3)
          rw [← hinit, ← hhalt] at hch
          exact evalsToInTime_mono hch (by
            change _ ≤ (Χ 2 * Υ + Χ 4).eval (bitEncode (true, (x, y))).length
            simp; omega)
      | false =>
          have hhalt : haltList tm (Ν (Equiv.refl Bool).invFun (bitEncode y)) =
              ⟨none, none, mkS [] [] (bitEncode y)⟩ := by
            change haltList tm (Ν id (bitEncode y)) = _; rw [Ç]
            unfold haltList; congr 1; funext k; fin_cases k <;> rfl
          have hs0 : tm.step ⟨some 0, none, mkS (true :: false :: false :: (delimit (bitEncode x) ++ bitEncode y)) [] []⟩ =
              some ⟨some 4, none, mkS (delimit (bitEncode x) ++ bitEncode y) [] []⟩ := by
            simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, Θ, Φ, h0]; rfl
          have r4 := hp4 (bitEncode x) (bitEncode y)
          have r5 := hp5 (bitEncode y) []
          have r3 := hp3 (bitEncode y).reverse []
          simp only [Å, Ä, Æ] at r5 r3
          have hch := evalsToInTime_step hs0 (evalsToInTime_trans (evalsToInTime_trans r4 r5) r3)
          rw [← hinit, ← hhalt] at hch
          exact evalsToInTime_mono hch (by
            change _ ≤ (Χ 2 * Υ + Χ 4).eval (bitEncode (false, (x, y))).length
            simp; omega) }⟩

/- ### `isPolyTime_mapFst`: Apply a poly-time function to the first component of a pair -/

private inductive MFStack | inp | aRev | cRev | bRev | out deriving DecidableEq
private inductive MFLabel | parseA | readC | loadM | readM | outC | outB deriving DecidableEq

private instance : Fintype MFStack := Ñ (Fin 5)
    { toFun := fun | 0 => .inp | 1 => .aRev | 2 => .cRev | 3 => .bRev | 4 => .out
      invFun := fun | .inp => 0 | .aRev => 1 | .cRev => 2 | .bRev => 3 | .out => 4
      left_inv := fun i => by fin_cases i <;> rfl
      right_inv := fun x => by cases x <;> rfl }

private instance : Fintype MFLabel := Ñ (Fin 6)
    { toFun := fun | 0 => .parseA | 1 => .readC | 2 => .loadM | 3 => .readM | 4 => .outC | 5 => .outB
      invFun := fun | .parseA => 0 | .readC => 1 | .loadM => 2 | .readM => 3 | .outC => 4 | .outB => 5
      left_inv := fun i => by fin_cases i <;> rfl
      right_inv := fun x => by cases x <;> rfl }

private def mkMFStk (s0 s1 s2 s3 s4 : List Bool) : ∀ _ : MFStack, List Bool
  | .inp => s0 | .aRev => s1 | .cRev => s2 | .bRev => s3 | .out => s4

private lemma upd_MF_inp (s0 s0' s1 s2 s3 s4 : List Bool) :
    Ψ (mkMFStk s0 s1 s2 s3 s4) .inp s0' = mkMFStk s0' s1 s2 s3 s4 := by
  funext k; cases k <;> rfl
private lemma upd_MF_aRev (s0 s1 s1' s2 s3 s4 : List Bool) :
    Ψ (mkMFStk s0 s1 s2 s3 s4) .aRev s1' = mkMFStk s0 s1' s2 s3 s4 := by
  funext k; cases k <;> rfl
private lemma upd_MF_cRev (s0 s1 s2 s2' s3 s4 : List Bool) :
    Ψ (mkMFStk s0 s1 s2 s3 s4) .cRev s2' = mkMFStk s0 s1 s2' s3 s4 := by
  funext k; cases k <;> rfl
private lemma upd_MF_bRev (s0 s1 s2 s3 s3' s4 : List Bool) :
    Ψ (mkMFStk s0 s1 s2 s3 s4) .bRev s3' = mkMFStk s0 s1 s2 s3' s4 := by
  funext k; cases k <;> rfl
private lemma upd_MF_out (s0 s1 s2 s3 s4 s4' : List Bool) :
    Ψ (mkMFStk s0 s1 s2 s3 s4) .out s4' = mkMFStk s0 s1 s2 s3 s4' := by
  funext k; cases k <;> rfl

/-- Applying a poly-time function `f` to the first component of a pair `(a, c) ↦ (f a, c)` is poly-time. -/
theorem isPolyTime_mapFst {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β]
    [BitstringEncoding γ] {f : α → β} (hf : IsPolyTime f) :
    IsPolyTime (fun p : α × γ => (f p.1, p.2)) := by
  obtain ⟨m⟩ := hf
  let M := m.tm
  have : Fintype M.K := M.kFin
  have : Fintype M.Λ := M.ΛFin
  have : Fintype M.σ := M.σFin
  let tm : FinTM2 :=
    { K := MFStack ⊕ M.K
      k₀ := .inl .inp
      k₁ := .inl .out
      Γ := Sum.elim (fun _ => Bool) M.Γ
      Λ := MFLabel ⊕ M.Λ
      main := .inl .parseA
      σ := Option Bool × M.σ
      initialState := (none, M.initialState)
      Γk₀Fin := Bool.fintype
      m := fun
        | .inr l => embedStmt (Γ_H := fun _ : MFStack => Bool) (fun _ => .readM) (M.m l)
        | .inl .parseA =>
            .pop (.inl .inp) (fun s o => (o, s.2))
              (.branch (fun s => s.1 == some true)
                (.pop (.inl .inp) (fun s o => (o, s.2))
                  (.push (.inl .aRev) (fun s => s.1.getD false)
                    (.load (fun s => (none, s.2)) (.goto fun _ => .inl .parseA))))
                (.load (fun s => (none, s.2)) (.goto fun _ => .inl .readC)))
        | .inl .readC =>
            .pop (.inl .inp) (fun s o => (o, s.2))
              (.branch (fun s => s.1.isSome)
                (.push (.inl .cRev) (fun s => s.1.getD false)
                  (.load (fun s => (none, s.2)) (.goto fun _ => .inl .readC)))
                (.load (fun s => (none, s.2)) (.goto fun _ => .inl .loadM)))
        | .inl .loadM =>
            .pop (.inl .aRev) (fun s o => (o, s.2))
              (.branch (fun s => s.1.isSome)
                (.push (.inr M.k₀) (fun s => m.inputAlphabet.invFun (s.1.getD false))
                  (.load (fun s => (none, s.2)) (.goto fun _ => .inl .loadM)))
                (.load (fun s => (none, s.2)) (.goto fun _ => .inr M.main)))
        | .inl .readM =>
            .pop (.inr M.k₁) (fun s o => (o.map m.outputAlphabet, s.2))
              (.branch (fun s => s.1.isSome)
                (.push (.inl .bRev) (fun s => s.1.getD false)
                  (.load (fun s => (none, s.2)) (.goto fun _ => .inl .readM)))
                (.load (fun s => (none, s.2)) (.goto fun _ => .inl .outC)))
        | .inl .outC =>
            .pop (.inl .cRev) (fun s o => (o, s.2))
              (.branch (fun s => s.1.isSome)
                (.push (.inl .out) (fun s => s.1.getD false)
                  (.load (fun s => (none, s.2)) (.goto fun _ => .inl .outC)))
                (.push (.inl .out) (fun _ => false)
                  (.load (fun s => (none, s.2)) (.goto fun _ => .inl .outB))))
        | .inl .outB =>
            .pop (.inl .bRev) (fun s o => (o, s.2))
              (.branch (fun s => s.1.isSome)
                (.push (.inl .out) (fun s => s.1.getD false)
                  (.push (.inl .out) (fun _ => true)
                    (.load (fun s => (none, s.2)) (.goto fun _ => .inl .outB))))
                (.load (fun s => (none, s.2)) .halt)) }
  have hparseA : ∀ (l rest acc : List Bool),
      EvalsToInTime tm.step
        ⟨some (.inl .parseA), (none, M.initialState), mkStk (mkMFStk (delimit l ++ rest) acc [] [] []) (fun _ => [])⟩
        (some ⟨some (.inl .readC), (none, M.initialState), mkStk (mkMFStk rest (l.reverse ++ acc) [] [] []) (fun _ => [])⟩)
        (l.length + 1) := by
    intro l; induction l with
    | nil =>
        intro rest acc
        have hs : tm.step ⟨some (.inl .parseA), (none, M.initialState),
            mkStk (mkMFStk (delimit [] ++ rest) acc [] [] []) (fun _ => [])⟩ =
            some ⟨some (.inl .readC), (none, M.initialState), mkStk (mkMFStk rest acc [] [] []) (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m (.inl .parseA)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkMFStk, Sum.elim, delimit, Ã, Ê, Θ, Φ]
          simp only [show ((some false : Option Bool) == some true) = false from rfl, cond_false]
          congr 1; congr 1; erw [update_mkStk_inl, upd_MF_inp]
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons b l ih =>
        intro rest acc
        have hs : tm.step ⟨some (.inl .parseA), (none, M.initialState),
            mkStk (mkMFStk (delimit (b :: l) ++ rest) acc [] [] []) (fun _ => [])⟩ =
            some ⟨some (.inl .parseA), (none, M.initialState),
              mkStk (mkMFStk (delimit l ++ rest) (b :: acc) [] [] []) (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m (.inl .parseA)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkMFStk, Sum.elim, delimit, Ã, Θ, Φ]
          simp only [beq_self_eq_true, cond_true]
          congr 1; congr 1; erw [update_mkStk_inl, upd_MF_inp, update_mkStk_inl, upd_MF_inp, update_mkStk_inl, upd_MF_aRev]
          rfl
        have hr := ih rest (b :: acc)
        have he : l.reverse ++ b :: acc = (b :: l).reverse ++ acc := by simp
        rw [he] at hr; exact evalsToInTime_step hs hr
  have hreadC : ∀ (l aR acc : List Bool),
      EvalsToInTime tm.step
        ⟨some (.inl .readC), (none, M.initialState), mkStk (mkMFStk l aR acc [] []) (fun _ => [])⟩
        (some ⟨some (.inl .loadM), (none, M.initialState), mkStk (mkMFStk [] aR (l.reverse ++ acc) [] []) (fun _ => [])⟩)
        (l.length + 1) := by
    intro l; induction l with
    | nil =>
        intro aR acc
        have hs : tm.step ⟨some (.inl .readC), (none, M.initialState), mkStk (mkMFStk [] aR acc [] []) (fun _ => [])⟩ =
            some ⟨some (.inl .loadM), (none, M.initialState), mkStk (mkMFStk [] aR acc [] []) (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m (.inl .readC)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkMFStk, Sum.elim, Κ, Ζ]
          simp only [Ρ, cond_false]; congr 1; congr 1; erw [update_mkStk_inl, upd_MF_inp]
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons b l ih =>
        intro aR acc
        have hs : tm.step ⟨some (.inl .readC), (none, M.initialState), mkStk (mkMFStk (b :: l) aR acc [] []) (fun _ => [])⟩ =
            some ⟨some (.inl .readC), (none, M.initialState), mkStk (mkMFStk l aR (b :: acc) [] []) (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m (.inl .readC)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkMFStk, Sum.elim, Θ, Φ]
          simp only [Τ, cond_true, Μ]
          congr 1; congr 1; erw [update_mkStk_inl, upd_MF_inp, update_mkStk_inl, upd_MF_cRev]; rfl
        have hr := ih aR (b :: acc)
        have he : l.reverse ++ b :: acc = (b :: l).reverse ++ acc := by simp
        rw [he] at hr; exact evalsToInTime_step hs hr
  have hloadM : ∀ (l cR acc : List Bool),
      EvalsToInTime tm.step
        ⟨some (.inl .loadM), (none, M.initialState),
          mkStk (mkMFStk [] l cR [] []) (initList M (acc.map m.inputAlphabet.invFun)).stk⟩
        (some ⟨some (.inr M.main), (none, M.initialState),
          mkStk (mkMFStk [] [] cR [] []) (initList M ((l.reverse ++ acc).map m.inputAlphabet.invFun)).stk⟩)
        (l.length + 1) := by
    intro l; induction l with
    | nil =>
        intro cR acc
        have hs : tm.step ⟨some (.inl .loadM), (none, M.initialState),
            mkStk (mkMFStk [] [] cR [] []) (initList M (acc.map m.inputAlphabet.invFun)).stk⟩ =
            some ⟨some (.inr M.main), (none, M.initialState),
              mkStk (mkMFStk [] [] cR [] []) (initList M (acc.map m.inputAlphabet.invFun)).stk⟩ := by
          change some (TM2.stepAux (tm.m (.inl .loadM)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkMFStk, Sum.elim, Κ, Ζ]
          simp only [Ρ, cond_false]; congr 1; congr 1; erw [update_mkStk_inl, upd_MF_aRev]
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons b l ih =>
        intro cR acc
        have hs : tm.step ⟨some (.inl .loadM), (none, M.initialState),
            mkStk (mkMFStk [] (b :: l) cR [] []) (initList M (acc.map m.inputAlphabet.invFun)).stk⟩ =
            some ⟨some (.inl .loadM), (none, M.initialState),
              mkStk (mkMFStk [] l cR [] []) (initList M ((b :: acc).map m.inputAlphabet.invFun)).stk⟩ := by
          change some (TM2.stepAux (tm.m (.inl .loadM)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkMFStk, Sum.elim, Θ, Φ]
          simp only [Τ, cond_true, Μ]
          congr 1; congr 1; erw [update_mkStk_inl, upd_MF_aRev, update_mkStk_inr]
          dsimp only [mkStk]; congr 1
          funext k
          by_cases hk : k = M.k₀
          · subst hk; simp [initList]
          · simp [initList, hk]
        have hr := ih cR (b :: acc)
        have he : l.reverse ++ b :: acc = (b :: l).reverse ++ acc := by simp
        rw [he] at hr; exact evalsToInTime_step hs hr
  have hreadM : ∀ (l cR acc : List Bool),
      EvalsToInTime tm.step
        ⟨some (.inl .readM), (none, M.initialState),
          mkStk (mkMFStk [] [] cR acc []) (haltList M (l.map m.outputAlphabet.invFun)).stk⟩
        (some ⟨some (.inl .outC), (none, M.initialState),
          mkStk (mkMFStk [] [] cR (l.reverse ++ acc) []) (fun _ => [])⟩)
        (l.length + 1) := by
    intro l; induction l with
    | nil =>
        intro cR acc
        have hs : tm.step ⟨some (.inl .readM), (none, M.initialState),
            mkStk (mkMFStk [] [] cR acc []) (haltList M ([].map m.outputAlphabet.invFun)).stk⟩ =
            some ⟨some (.inl .outC), (none, M.initialState),
              mkStk (mkMFStk [] [] cR acc []) (fun _ => [])⟩ := by
          have hhd : (haltList M ([].map m.outputAlphabet.invFun)).stk M.k₁ = [] := by simp [haltList]
          change some (TM2.stepAux (tm.m (.inl .readM)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkMFStk, Sum.elim]
          rw [hhd]; simp only [Κ, za, Ρ, cond_false, Ζ]
          congr 1; congr 1; erw [update_mkStk_inr]; congr 1
          funext k
          by_cases hk : k = M.k₁
          · subst hk; simp
          · simp [haltList, hk]
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons b l ih =>
        intro cR acc
        have hs : tm.step ⟨some (.inl .readM), (none, M.initialState),
            mkStk (mkMFStk [] [] cR acc []) (haltList M ((b :: l).map m.outputAlphabet.invFun)).stk⟩ =
            some ⟨some (.inl .readM), (none, M.initialState),
              mkStk (mkMFStk [] [] cR (b :: acc) []) (haltList M (l.map m.outputAlphabet.invFun)).stk⟩ := by
          have hhd : (haltList M ((b :: l).map m.outputAlphabet.invFun)).stk M.k₁ =
              m.outputAlphabet.invFun b :: l.map m.outputAlphabet.invFun := by simp [haltList]
          change some (TM2.stepAux (tm.m (.inl .readM)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkMFStk, Sum.elim]
          rw [hhd]; simp only [Θ, z9, Τ, cond_true, Μ, Φ]
          congr 1; congr 1; erw [update_mkStk_inr, update_mkStk_inl, upd_MF_bRev]
          dsimp only [mkStk]; congr 1
          · simp [mkMFStk, m.outputAlphabet.apply_symm_apply]
          · funext k
            by_cases hk : k = M.k₁
            · subst hk; simp [haltList]
            · simp [haltList, hk]
        have hr := ih cR (b :: acc)
        have he : l.reverse ++ b :: acc = (b :: l).reverse ++ acc := by simp
        rw [he] at hr; exact evalsToInTime_step hs hr
  have houtC : ∀ (l bR acc : List Bool),
      EvalsToInTime tm.step
        ⟨some (.inl .outC), (none, M.initialState), mkStk (mkMFStk [] [] l bR acc) (fun _ => [])⟩
        (some ⟨some (.inl .outB), (none, M.initialState), mkStk (mkMFStk [] [] [] bR (false :: (l.reverse ++ acc))) (fun _ => [])⟩)
        (l.length + 1) := by
    intro l; induction l with
    | nil =>
        intro bR acc
        have hs : tm.step ⟨some (.inl .outC), (none, M.initialState), mkStk (mkMFStk [] [] [] bR acc) (fun _ => [])⟩ =
            some ⟨some (.inl .outB), (none, M.initialState), mkStk (mkMFStk [] [] [] bR (false :: acc)) (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m (.inl .outC)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkMFStk, Sum.elim, Κ, Ζ]
          simp only [Ρ, cond_false]
          congr 1; congr 1; erw [update_mkStk_inl, upd_MF_cRev, update_mkStk_inl, upd_MF_out]; rfl
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons b l ih =>
        intro bR acc
        have hs : tm.step ⟨some (.inl .outC), (none, M.initialState), mkStk (mkMFStk [] [] (b :: l) bR acc) (fun _ => [])⟩ =
            some ⟨some (.inl .outC), (none, M.initialState), mkStk (mkMFStk [] [] l bR (b :: acc)) (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m (.inl .outC)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkMFStk, Sum.elim, Θ, Φ]
          simp only [Τ, cond_true, Μ]
          congr 1; congr 1; erw [update_mkStk_inl, upd_MF_cRev, update_mkStk_inl, upd_MF_out]; rfl
        have hr := ih bR (b :: acc)
        have he : l.reverse ++ b :: acc = (b :: l).reverse ++ acc := by simp
        rw [he] at hr; exact evalsToInTime_step hs hr
  have houtB : ∀ (l acc : List Bool),
      EvalsToInTime tm.step
        ⟨some (.inl .outB), (none, M.initialState), mkStk (mkMFStk [] [] [] l acc) (fun _ => [])⟩
        (some ⟨none, (none, M.initialState), mkStk (mkMFStk [] [] [] [] (delimitAux l.reverse acc)) (fun _ => [])⟩)
        (l.length + 1) := by
    intro l; induction l with
    | nil =>
        intro acc
        have hs : tm.step ⟨some (.inl .outB), (none, M.initialState), mkStk (mkMFStk [] [] [] [] acc) (fun _ => [])⟩ =
            some ⟨none, (none, M.initialState), mkStk (mkMFStk [] [] [] [] acc) (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m (.inl .outB)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkMFStk, Sum.elim, Κ, Ζ]
          simp only [Ρ, cond_false]; congr 1; congr 1; erw [update_mkStk_inl, upd_MF_bRev]
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons b l ih =>
        intro acc
        have hs : tm.step ⟨some (.inl .outB), (none, M.initialState), mkStk (mkMFStk [] [] [] (b :: l) acc) (fun _ => [])⟩ =
            some ⟨some (.inl .outB), (none, M.initialState), mkStk (mkMFStk [] [] [] l (true :: b :: acc)) (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m (.inl .outB)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkMFStk, Sum.elim, Θ, Φ]
          simp only [Τ, cond_true, Μ]
          congr 1; congr 1; erw [update_mkStk_inl, upd_MF_bRev, update_mkStk_inl, upd_MF_out,
            update_mkStk_inl, upd_MF_out]; rfl
        have hr := ih (true :: b :: acc)
        have he : delimitAux l.reverse (true :: b :: acc) = delimitAux (b :: l).reverse acc := by
          rw [Û, delimitAux_snoc]
        rw [he] at hr; exact evalsToInTime_step hs hr
  let T : Polynomial ℕ := Χ 2 * Υ + m.time + Χ 2 * outputPoly m + Χ 6
  refine ⟨{
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := T
    outputsFun := fun ⟨a, c⟩ => by
      have hinit : initList tm (Ν (Equiv.refl Bool).invFun (bitEncode (a, c))) =
          ⟨some (.inl .parseA), (none, M.initialState),
            mkStk (mkMFStk (delimit (bitEncode a) ++ bitEncode c) [] [] [] []) (fun _ => [])⟩ := by
        unfold initList; congr 1; funext k; cases k with
        | inl k => cases k <;> (simp [tm, mkStk, mkMFStk, bitEncode_pair_eq]; try rfl)
        | inr k => simp [tm, mkStk]
      have hhalt : haltList tm (Ν (Equiv.refl Bool).invFun (bitEncode (f a, c))) =
          ⟨none, (none, M.initialState),
            mkStk (mkMFStk [] [] [] [] (delimit (bitEncode (f a)) ++ bitEncode c)) (fun _ => [])⟩ := by
        unfold haltList; congr 1; funext k; cases k with
        | inl k => cases k <;> (simp [tm, mkStk, mkMFStk, bitEncode_pair_eq]; try rfl)
        | inr k => simp [tm, mkStk]
      have hnilM : (initList M ([].map m.inputAlphabet.invFun)).stk = fun _ => [] := by
        funext k; unfold initList; dsimp only; split_ifs with hk
        · cases hk; rfl
        · rfl
      have r1 := hparseA (bitEncode a) (bitEncode c) []
      have r2 := hreadC (bitEncode c) (bitEncode a).reverse []
      have r3 := hloadM (bitEncode a).reverse (bitEncode c).reverse []
      rw [hnilM] at r3
      simp only [Å, Ä, Æ] at r1 r2 r3
      have r4 := evalsToInTime_embed (Γ_H := fun _ : MFStack => Bool)
        (fun _ => .readM) tm.m (fun _ => rfl) none
        (mkMFStk [] [] (bitEncode c).reverse [] []) (m.outputsFun a)
      have r5 := hreadM (bitEncode (f a)) (bitEncode c).reverse []
      have r6 := houtC (bitEncode c).reverse (bitEncode (f a)).reverse []
      have r7 := houtB (bitEncode (f a)).reverse (false :: bitEncode c)
      simp only [Å, Ä, Æ, delimitAux_false] at r5 r6 r7
      have hch := evalsToInTime_trans (evalsToInTime_trans (evalsToInTime_trans
        (evalsToInTime_trans (evalsToInTime_trans (evalsToInTime_trans r1 r2) r3) r4) r5) r6) r7
      rw [← hinit, ← hhalt] at hch
      have hlen := length_bitEncode_pair a c
      have ha_le : (bitEncode a).length ≤ (bitEncode (a, c)).length := by omega
      have htm_le : m.time.eval (bitEncode a).length ≤ m.time.eval (bitEncode (a, c)).length :=
        poly_eval_mono m.time ha_le
      have hfa_le : (bitEncode (f a)).length ≤ (outputPoly m).eval (bitEncode (a, c)).length :=
        (output_length_le_outputPoly m a).trans (poly_eval_mono (outputPoly m) ha_le)
      have hbd :
          (bitEncode a).length + 1 + ((bitEncode c).length + 1) + ((bitEncode a).length + 1) +
            m.time.eval (bitEncode a).length + ((bitEncode (f a)).length + 1) +
            ((bitEncode c).length + 1) + ((bitEncode (f a)).length + 1) ≤
          T.eval (bitEncode (a, c)).length := by
        simp only [T, Ι, Á, Δ, Η]
        omega
      exact evalsToInTime_mono hch hbd }⟩

/-- Pairing combinator: if `f` and `g` are poly-time, then `x ↦ (f x, g x)` is poly-time. -/
theorem isPolyTime_pair {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β]
    [BitstringEncoding γ] {f : α → β} {g : α → γ}
    (hf : IsPolyTime f) (hg : IsPolyTime g) : IsPolyTime (fun x => (f x, g x)) := by
  have h1 : IsPolyTime ((fun p : α × α => (f p.1, p.2)) ∘ (fun x : α => (x, x))) :=
    isPolyTime_comp isPolyTime_dup (isPolyTime_mapFst hf)
  have h2 : IsPolyTime ((fun p : β × α => (p.2, p.1)) ∘ (fun x : α => (f x, x))) :=
    isPolyTime_comp h1 isPolyTime_swap
  have h3 : IsPolyTime ((fun p : α × β => (g p.1, p.2)) ∘ (fun x : α => (x, f x))) :=
    isPolyTime_comp h2 (isPolyTime_mapFst hg)
  exact isPolyTime_comp h3 isPolyTime_swap

/-- Conditional combinator: `x ↦ if c x then f x else g x` is poly-time. -/
theorem isPolyTime_cond {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {c : α → Bool} {f g : α → β}
    (hc : IsPolyTime c) (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun x => if c x then f x else g x) :=
  isPolyTime_comp (isPolyTime_pair hc (isPolyTime_pair hf hg)) isPolyTime_select

theorem isPolyTime_and {α : Type} [BitstringEncoding α] {f g : α → Bool}
    (hf : IsPolyTime f) (hg : IsPolyTime g) : IsPolyTime (fun x => f x && g x) := by
  have heq : (fun x => f x && g x) = (fun x => if f x then g x else false) := by
    funext x; cases f x <;> rfl
  rw [heq]; exact isPolyTime_cond hf hg (isPolyTime_const false)

theorem isPolyTime_or {α : Type} [BitstringEncoding α] {f g : α → Bool}
    (hf : IsPolyTime f) (hg : IsPolyTime g) : IsPolyTime (fun x => f x || g x) := by
  have heq : (fun x => f x || g x) = (fun x => if f x then true else g x) := by
    funext x; cases f x <;> rfl
  rw [heq]; exact isPolyTime_cond hf (isPolyTime_const true) hg

theorem isPolyTime_beq_bool {α : Type} [BitstringEncoding α] {f g : α → Bool}
    (hf : IsPolyTime f) (hg : IsPolyTime g) : IsPolyTime (fun x => f x == g x) := by
  have heq : (fun x => f x == g x) = (fun x => if f x then g x else !(g x)) := by
    funext x; cases f x <;> cases g x <;> rfl
  rw [heq]; exact isPolyTime_cond hf hg (isPolyTime_comp hg isPolyTime_not)

/- ### `isPolyTime_listFold`: Bounded-State Fold over a `List Bool` -/

/-- Bounded fold over a `List Bool` with constant context `a : α` and accumulator `st : σ`. -/
def listFold {α σ : Type} (step : α × σ × Bool → σ) (p : α × σ × List Bool) : σ :=
  p.2.2.foldl (fun s b => step (p.1, s, b)) p.2.1

lemma listFold_eq_foldl {α σ : Type} (step : α × σ × Bool → σ) (a : α) (st : σ) (bs : List Bool) :
    listFold step (a, st, bs) = bs.foldl (fun s b => step (a, s, b)) st := rfl

private inductive LFStack | inp | aDel | aBak | st | out deriving DecidableEq
private inductive LFLabel | readA | readSt | loop | pushSt | pushA | restA | readM | drainA | revOut
  deriving DecidableEq

private instance : Fintype LFStack := Ñ (Fin 5)
    { toFun := fun | 0 => .inp | 1 => .aDel | 2 => .aBak | 3 => .st | 4 => .out
      invFun := fun | .inp => 0 | .aDel => 1 | .aBak => 2 | .st => 3 | .out => 4
      left_inv := fun i => by fin_cases i <;> rfl
      right_inv := fun x => by cases x <;> rfl }

private instance : Fintype LFLabel := Ñ (Fin 9)
    { toFun := fun
        | 0 => .readA | 1 => .readSt | 2 => .loop | 3 => .pushSt | 4 => .pushA
        | 5 => .restA | 6 => .readM | 7 => .drainA | 8 => .revOut
      invFun := fun
        | .readA => 0 | .readSt => 1 | .loop => 2 | .pushSt => 3 | .pushA => 4
        | .restA => 5 | .readM => 6 | .drainA => 7 | .revOut => 8
      left_inv := fun i => by fin_cases i <;> rfl
      right_inv := fun x => by cases x <;> rfl }

private def mkLFStk (s0 s1 s2 s3 s4 : List Bool) : ∀ _ : LFStack, List Bool
  | .inp => s0 | .aDel => s1 | .aBak => s2 | .st => s3 | .out => s4

private lemma upd_LF_inp (s0 s0' s1 s2 s3 s4 : List Bool) :
    Ψ (mkLFStk s0 s1 s2 s3 s4) .inp s0' = mkLFStk s0' s1 s2 s3 s4 := by
  funext k; cases k <;> rfl
private lemma upd_LF_aDel (s0 s1 s1' s2 s3 s4 : List Bool) :
    Ψ (mkLFStk s0 s1 s2 s3 s4) .aDel s1' = mkLFStk s0 s1' s2 s3 s4 := by
  funext k; cases k <;> rfl
private lemma upd_LF_aBak (s0 s1 s2 s2' s3 s4 : List Bool) :
    Ψ (mkLFStk s0 s1 s2 s3 s4) .aBak s2' = mkLFStk s0 s1 s2' s3 s4 := by
  funext k; cases k <;> rfl
private lemma upd_LF_st (s0 s1 s2 s3 s3' s4 : List Bool) :
    Ψ (mkLFStk s0 s1 s2 s3 s4) .st s3' = mkLFStk s0 s1 s2 s3' s4 := by
  funext k; cases k <;> rfl
private lemma upd_LF_out (s0 s1 s2 s3 s4 s4' : List Bool) :
    Ψ (mkLFStk s0 s1 s2 s3 s4) .out s4' = mkLFStk s0 s1 s2 s3 s4' := by
  funext k; cases k <;> rfl

/-- If `step` is poly-time and all intermediate accumulator states along any prefix of `bs`
have encoded bit-length bounded by `Q(|input|)`, then `listFold step` is poly-time. -/
theorem isPolyTime_listFold {α σ : Type} [BitstringEncoding α] [BitstringEncoding σ]
    (step : α × σ × Bool → σ) (hstep : IsPolyTime step) (Q : Polynomial ℕ)
    (hQ : ∀ (a : α) (st : σ) (bs pref : List Bool), pref <+: bs →
      (bitEncode (listFold step (a, st, pref))).length ≤ Q.eval (bitEncode (a, st, bs)).length) :
    IsPolyTime (listFold step) := by
  obtain ⟨m⟩ := hstep
  let M := m.tm
  have : Fintype M.K := M.kFin
  have : Fintype M.Λ := M.ΛFin
  have : Fintype M.σ := M.σFin
  let tm : FinTM2 :=
    { K := LFStack ⊕ M.K
      k₀ := .inl .inp
      k₁ := .inl .out
      Γ := Sum.elim (fun _ => Bool) M.Γ
      Λ := LFLabel ⊕ M.Λ
      main := .inl .readA
      σ := Option Bool × M.σ
      initialState := (none, M.initialState)
      Γk₀Fin := Bool.fintype
      m := fun
        | .inr l => embedStmt (Γ_H := fun _ : LFStack => Bool) (fun _ => .readM) (M.m l)
        | .inl .readA =>
            .pop (.inl .inp) (fun s o => (o, s.2))
              (.branch (fun s => s.1 == some true)
                (.pop (.inl .inp) (fun s o => (o, s.2))
                  (.push (.inl .aDel) (fun _ => true)
                    (.push (.inl .aDel) (fun s => s.1.getD false)
                      (.load (fun s => (none, s.2)) (.goto fun _ => .inl .readA)))))
                (.push (.inl .aDel) (fun _ => false)
                  (.load (fun s => (none, s.2)) (.goto fun _ => .inl .readSt))))
        | .inl .readSt =>
            .pop (.inl .inp) (fun s o => (o, s.2))
              (.branch (fun s => s.1 == some true)
                (.pop (.inl .inp) (fun s o => (o, s.2))
                  (.push (.inl .st) (fun s => s.1.getD false)
                    (.load (fun s => (none, s.2)) (.goto fun _ => .inl .readSt))))
                (.load (fun s => (none, s.2)) (.goto fun _ => .inl .loop)))
        | .inl .loop =>
            .pop (.inl .inp) (fun s o => (o, s.2))
              (.branch (fun s => s.1.isSome)
                (.pop (.inl .inp) (fun s o => (o, s.2))
                  (.pop (.inl .inp) (fun s _ => s)
                    (.push (.inr M.k₀) (fun s => m.inputAlphabet.invFun (s.1.getD false))
                      (.push (.inr M.k₀) (fun _ => m.inputAlphabet.invFun false)
                        (.load (fun s => (none, s.2)) (.goto fun _ => .inl .pushSt))))))
                (.load (fun s => (none, s.2)) (.goto fun _ => .inl .drainA)))
        | .inl .pushSt =>
            .pop (.inl .st) (fun s o => (o, s.2))
              (.branch (fun s => s.1.isSome)
                (.push (.inr M.k₀) (fun s => m.inputAlphabet.invFun (s.1.getD false))
                  (.push (.inr M.k₀) (fun _ => m.inputAlphabet.invFun true)
                    (.load (fun s => (none, s.2)) (.goto fun _ => .inl .pushSt))))
                (.load (fun s => (none, s.2)) (.goto fun _ => .inl .pushA)))
        | .inl .pushA =>
            .pop (.inl .aDel) (fun s o => (o, s.2))
              (.branch (fun s => s.1.isSome)
                (.push (.inl .aBak) (fun s => s.1.getD false)
                  (.push (.inr M.k₀) (fun s => m.inputAlphabet.invFun (s.1.getD false))
                    (.load (fun s => (none, s.2)) (.goto fun _ => .inl .pushA))))
                (.load (fun s => (none, s.2)) (.goto fun _ => .inl .restA)))
        | .inl .restA =>
            .pop (.inl .aBak) (fun s o => (o, s.2))
              (.branch (fun s => s.1.isSome)
                (.push (.inl .aDel) (fun s => s.1.getD false)
                  (.load (fun s => (none, s.2)) (.goto fun _ => .inl .restA)))
                (.load (fun s => (none, s.2)) (.goto fun _ => .inr M.main)))
        | .inl .readM =>
            .pop (.inr M.k₁) (fun s o => (o.map m.outputAlphabet, s.2))
              (.branch (fun s => s.1.isSome)
                (.push (.inl .st) (fun s => s.1.getD false)
                  (.load (fun s => (none, s.2)) (.goto fun _ => .inl .readM)))
                (.load (fun s => (none, s.2)) (.goto fun _ => .inl .loop)))
        | .inl .drainA =>
            .pop (.inl .aDel) (fun s o => (o, s.2))
              (.branch (fun s => s.1.isSome)
                (.load (fun s => (none, s.2)) (.goto fun _ => .inl .drainA))
                (.load (fun s => (none, s.2)) (.goto fun _ => .inl .revOut)))
        | .inl .revOut =>
            .pop (.inl .st) (fun s o => (o, s.2))
              (.branch (fun s => s.1.isSome)
                (.push (.inl .out) (fun s => s.1.getD false)
                  (.load (fun s => (none, s.2)) (.goto fun _ => .inl .revOut)))
                (.load (fun s => (none, s.2)) .halt)) }
  have hreadA : ∀ (l rest acc : List Bool),
      EvalsToInTime tm.step
        ⟨some (.inl .readA), (none, M.initialState), mkStk (mkLFStk (delimit l ++ rest) acc [] [] []) (fun _ => [])⟩
        (some ⟨some (.inl .readSt), (none, M.initialState),
          mkStk (mkLFStk rest ((delimit l).reverse ++ acc) [] [] []) (fun _ => [])⟩)
        (l.length + 1) := by
    intro l; induction l with
    | nil =>
        intro rest acc
        have hs : tm.step ⟨some (.inl .readA), (none, M.initialState),
            mkStk (mkLFStk (delimit [] ++ rest) acc [] [] []) (fun _ => [])⟩ =
            some ⟨some (.inl .readSt), (none, M.initialState),
              mkStk (mkLFStk rest (false :: acc) [] [] []) (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m (.inl .readA)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkLFStk, Sum.elim, delimit, Ã, Ê, Θ, Φ]
          simp only [show ((some false : Option Bool) == some true) = false from rfl, cond_false]
          congr 1; congr 1; erw [update_mkStk_inl, upd_LF_inp, update_mkStk_inl, upd_LF_aDel]; rfl
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons b l ih =>
        intro rest acc
        have hs : tm.step ⟨some (.inl .readA), (none, M.initialState),
            mkStk (mkLFStk (delimit (b :: l) ++ rest) acc [] [] []) (fun _ => [])⟩ =
            some ⟨some (.inl .readA), (none, M.initialState),
              mkStk (mkLFStk (delimit l ++ rest) (b :: true :: acc) [] [] []) (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m (.inl .readA)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkLFStk, Sum.elim, delimit, Ã, Θ, Φ]
          simp only [beq_self_eq_true, cond_true]
          congr 1; congr 1; erw [update_mkStk_inl, upd_LF_inp, update_mkStk_inl, upd_LF_inp,
            update_mkStk_inl, upd_LF_aDel, update_mkStk_inl, upd_LF_aDel]; rfl
        have hr := ih rest (b :: true :: acc)
        have he : (delimit l).reverse ++ b :: true :: acc = (delimit (b :: l)).reverse ++ acc := by
          simp [delimit, Â]
        rw [he] at hr; exact evalsToInTime_step hs hr
  have hreadSt : ∀ (l rest aD acc : List Bool),
      EvalsToInTime tm.step
        ⟨some (.inl .readSt), (none, M.initialState), mkStk (mkLFStk (delimit l ++ rest) aD [] acc []) (fun _ => [])⟩
        (some ⟨some (.inl .loop), (none, M.initialState), mkStk (mkLFStk rest aD [] (l.reverse ++ acc) []) (fun _ => [])⟩)
        (l.length + 1) := by
    intro l; induction l with
    | nil =>
        intro rest aD acc
        have hs : tm.step ⟨some (.inl .readSt), (none, M.initialState),
            mkStk (mkLFStk (delimit [] ++ rest) aD [] acc []) (fun _ => [])⟩ =
            some ⟨some (.inl .loop), (none, M.initialState), mkStk (mkLFStk rest aD [] acc []) (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m (.inl .readSt)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkLFStk, Sum.elim, delimit, Ã, Ê, Θ, Φ]
          simp only [show ((some false : Option Bool) == some true) = false from rfl, cond_false]
          congr 1; congr 1; erw [update_mkStk_inl, upd_LF_inp]
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons b l ih =>
        intro rest aD acc
        have hs : tm.step ⟨some (.inl .readSt), (none, M.initialState),
            mkStk (mkLFStk (delimit (b :: l) ++ rest) aD [] acc []) (fun _ => [])⟩ =
            some ⟨some (.inl .readSt), (none, M.initialState),
              mkStk (mkLFStk (delimit l ++ rest) aD [] (b :: acc) []) (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m (.inl .readSt)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkLFStk, Sum.elim, delimit, Ã, Θ, Φ]
          simp only [beq_self_eq_true, cond_true]
          congr 1; congr 1; erw [update_mkStk_inl, upd_LF_inp, update_mkStk_inl, upd_LF_inp,
            update_mkStk_inl, upd_LF_st]; rfl
        have hr := ih rest aD (b :: acc)
        have he : l.reverse ++ b :: acc = (b :: l).reverse ++ acc := by simp
        rw [he] at hr; exact evalsToInTime_step hs hr
  have hpushSt : ∀ (l inp aD acc : List Bool),
      EvalsToInTime tm.step
        ⟨some (.inl .pushSt), (none, M.initialState),
          mkStk (mkLFStk inp aD [] l []) (initList M (acc.map m.inputAlphabet.invFun)).stk⟩
        (some ⟨some (.inl .pushA), (none, M.initialState),
          mkStk (mkLFStk inp aD [] [] []) (initList M ((delimitAux l.reverse acc).map m.inputAlphabet.invFun)).stk⟩)
        (l.length + 1) := by
    intro l; induction l with
    | nil =>
        intro inp aD acc
        have hs : tm.step ⟨some (.inl .pushSt), (none, M.initialState),
            mkStk (mkLFStk inp aD [] [] []) (initList M (acc.map m.inputAlphabet.invFun)).stk⟩ =
            some ⟨some (.inl .pushA), (none, M.initialState),
              mkStk (mkLFStk inp aD [] [] []) (initList M (acc.map m.inputAlphabet.invFun)).stk⟩ := by
          change some (TM2.stepAux (tm.m (.inl .pushSt)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkLFStk, Sum.elim, Κ, Ζ]
          simp only [Ρ, cond_false]; congr 1; congr 1; erw [update_mkStk_inl, upd_LF_st]
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons b l ih =>
        intro inp aD acc
        have hs : tm.step ⟨some (.inl .pushSt), (none, M.initialState),
            mkStk (mkLFStk inp aD [] (b :: l) []) (initList M (acc.map m.inputAlphabet.invFun)).stk⟩ =
            some ⟨some (.inl .pushSt), (none, M.initialState),
              mkStk (mkLFStk inp aD [] l []) (initList M ((true :: b :: acc).map m.inputAlphabet.invFun)).stk⟩ := by
          change some (TM2.stepAux (tm.m (.inl .pushSt)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkLFStk, Sum.elim, Θ, Φ]
          simp only [Τ, cond_true, Μ]
          congr 1; congr 1; erw [update_mkStk_inl, upd_LF_st, update_mkStk_inr, update_mkStk_inr]
          dsimp only [mkStk]; congr 1
          funext k
          by_cases hk : k = M.k₀
          · subst hk; simp [initList]
          · simp [initList, hk]
        have hr := ih inp aD (true :: b :: acc)
        have he : delimitAux l.reverse (true :: b :: acc) = delimitAux (b :: l).reverse acc := by
          rw [Û, delimitAux_snoc]
        rw [he] at hr; exact evalsToInTime_step hs hr
  have hpushA : ∀ (l inp bak acc : List Bool),
      EvalsToInTime tm.step
        ⟨some (.inl .pushA), (none, M.initialState),
          mkStk (mkLFStk inp l bak [] []) (initList M (acc.map m.inputAlphabet.invFun)).stk⟩
        (some ⟨some (.inl .restA), (none, M.initialState),
          mkStk (mkLFStk inp [] (l.reverse ++ bak) [] [])
            (initList M ((l.reverse ++ acc).map m.inputAlphabet.invFun)).stk⟩)
        (l.length + 1) := by
    intro l; induction l with
    | nil =>
        intro inp bak acc
        have hs : tm.step ⟨some (.inl .pushA), (none, M.initialState),
            mkStk (mkLFStk inp [] bak [] []) (initList M (acc.map m.inputAlphabet.invFun)).stk⟩ =
            some ⟨some (.inl .restA), (none, M.initialState),
              mkStk (mkLFStk inp [] bak [] []) (initList M (acc.map m.inputAlphabet.invFun)).stk⟩ := by
          change some (TM2.stepAux (tm.m (.inl .pushA)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkLFStk, Sum.elim, Κ, Ζ]
          simp only [Ρ, cond_false]; congr 1; congr 1; erw [update_mkStk_inl, upd_LF_aDel]
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons b l ih =>
        intro inp bak acc
        have hs : tm.step ⟨some (.inl .pushA), (none, M.initialState),
            mkStk (mkLFStk inp (b :: l) bak [] []) (initList M (acc.map m.inputAlphabet.invFun)).stk⟩ =
            some ⟨some (.inl .pushA), (none, M.initialState),
              mkStk (mkLFStk inp l (b :: bak) [] [])
                (initList M ((b :: acc).map m.inputAlphabet.invFun)).stk⟩ := by
          change some (TM2.stepAux (tm.m (.inl .pushA)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkLFStk, Sum.elim, Θ, Φ]
          simp only [Τ, cond_true, Μ]
          congr 1; congr 1; erw [update_mkStk_inl, upd_LF_aDel, update_mkStk_inl, upd_LF_aBak, update_mkStk_inr]
          dsimp only [mkStk]; congr 1
          funext k
          by_cases hk : k = M.k₀
          · subst hk; simp [initList]
          · simp [initList, hk]
        have hr := ih inp (b :: bak) (b :: acc)
        have he1 : l.reverse ++ b :: bak = (b :: l).reverse ++ bak := by simp
        have he2 : l.reverse ++ b :: acc = (b :: l).reverse ++ acc := by simp
        rw [he1, he2] at hr; exact evalsToInTime_step hs hr
  have hrestA : ∀ (l inp aD : List Bool) (sM : ∀ k, List (M.Γ k)),
      EvalsToInTime tm.step
        ⟨some (.inl .restA), (none, M.initialState), mkStk (mkLFStk inp aD l [] []) sM⟩
        (some ⟨some (.inr M.main), (none, M.initialState), mkStk (mkLFStk inp (l.reverse ++ aD) [] [] []) sM⟩)
        (l.length + 1) := by
    intro l; induction l with
    | nil =>
        intro inp aD sM
        have hs : tm.step ⟨some (.inl .restA), (none, M.initialState), mkStk (mkLFStk inp aD [] [] []) sM⟩ =
            some ⟨some (.inr M.main), (none, M.initialState), mkStk (mkLFStk inp aD [] [] []) sM⟩ := by
          change some (TM2.stepAux (tm.m (.inl .restA)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkLFStk, Sum.elim, Κ, Ζ]
          simp only [Ρ, cond_false]; congr 1; congr 1; erw [update_mkStk_inl, upd_LF_aBak]
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons b l ih =>
        intro inp aD sM
        have hs : tm.step ⟨some (.inl .restA), (none, M.initialState), mkStk (mkLFStk inp aD (b :: l) [] []) sM⟩ =
            some ⟨some (.inl .restA), (none, M.initialState), mkStk (mkLFStk inp (b :: aD) l [] []) sM⟩ := by
          change some (TM2.stepAux (tm.m (.inl .restA)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkLFStk, Sum.elim, Θ, Φ]
          simp only [Τ, cond_true, Μ]
          congr 1; congr 1; erw [update_mkStk_inl, upd_LF_aBak, update_mkStk_inl, upd_LF_aDel]; rfl
        have hr := ih inp (b :: aD) sM
        have he : l.reverse ++ b :: aD = (b :: l).reverse ++ aD := by simp
        rw [he] at hr; exact evalsToInTime_step hs hr
  have hreadM : ∀ (l inp aD acc : List Bool),
      EvalsToInTime tm.step
        ⟨some (.inl .readM), (none, M.initialState),
          mkStk (mkLFStk inp aD [] acc []) (haltList M (l.map m.outputAlphabet.invFun)).stk⟩
        (some ⟨some (.inl .loop), (none, M.initialState),
          mkStk (mkLFStk inp aD [] (l.reverse ++ acc) []) (fun _ => [])⟩)
        (l.length + 1) := by
    intro l; induction l with
    | nil =>
        intro inp aD acc
        have hs : tm.step ⟨some (.inl .readM), (none, M.initialState),
            mkStk (mkLFStk inp aD [] acc []) (haltList M ([].map m.outputAlphabet.invFun)).stk⟩ =
            some ⟨some (.inl .loop), (none, M.initialState), mkStk (mkLFStk inp aD [] acc []) (fun _ => [])⟩ := by
          have hhd : (haltList M ([].map m.outputAlphabet.invFun)).stk M.k₁ = [] := by simp [haltList]
          change some (TM2.stepAux (tm.m (.inl .readM)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkLFStk, Sum.elim]
          rw [hhd]; simp only [Κ, za, Ρ, cond_false, Ζ]
          congr 1; congr 1; erw [update_mkStk_inr]; congr 1
          funext k
          by_cases hk : k = M.k₁
          · subst hk; simp
          · simp [haltList, hk]
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons b l ih =>
        intro inp aD acc
        have hs : tm.step ⟨some (.inl .readM), (none, M.initialState),
            mkStk (mkLFStk inp aD [] acc []) (haltList M ((b :: l).map m.outputAlphabet.invFun)).stk⟩ =
            some ⟨some (.inl .readM), (none, M.initialState),
              mkStk (mkLFStk inp aD [] (b :: acc) []) (haltList M (l.map m.outputAlphabet.invFun)).stk⟩ := by
          have hhd : (haltList M ((b :: l).map m.outputAlphabet.invFun)).stk M.k₁ =
              m.outputAlphabet.invFun b :: l.map m.outputAlphabet.invFun := by simp [haltList]
          change some (TM2.stepAux (tm.m (.inl .readM)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkLFStk, Sum.elim]
          rw [hhd]; simp only [Θ, z9, Τ, cond_true, Μ, Φ]
          congr 1; congr 1; erw [update_mkStk_inr, update_mkStk_inl, upd_LF_st]
          dsimp only [mkStk]; congr 1
          · simp [mkLFStk, m.outputAlphabet.apply_symm_apply]
          · funext k
            by_cases hk : k = M.k₁
            · subst hk; simp [haltList]
            · simp [haltList, hk]
        have hr := ih inp aD (b :: acc)
        have he : l.reverse ++ b :: acc = (b :: l).reverse ++ acc := by simp
        rw [he] at hr; exact evalsToInTime_step hs hr
  have hdrainA : ∀ (l st : List Bool),
      EvalsToInTime tm.step
        ⟨some (.inl .drainA), (none, M.initialState), mkStk (mkLFStk [] l [] st []) (fun _ => [])⟩
        (some ⟨some (.inl .revOut), (none, M.initialState), mkStk (mkLFStk [] [] [] st []) (fun _ => [])⟩)
        (l.length + 1) := by
    intro l; induction l with
    | nil =>
        intro st
        have hs : tm.step ⟨some (.inl .drainA), (none, M.initialState), mkStk (mkLFStk [] [] [] st []) (fun _ => [])⟩ =
            some ⟨some (.inl .revOut), (none, M.initialState), mkStk (mkLFStk [] [] [] st []) (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m (.inl .drainA)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkLFStk, Sum.elim, Κ, Ζ]
          simp only [Ρ, cond_false]; congr 1; congr 1; erw [update_mkStk_inl, upd_LF_aDel]
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons b l ih =>
        intro st
        have hs : tm.step ⟨some (.inl .drainA), (none, M.initialState), mkStk (mkLFStk [] (b :: l) [] st []) (fun _ => [])⟩ =
            some ⟨some (.inl .drainA), (none, M.initialState), mkStk (mkLFStk [] l [] st []) (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m (.inl .drainA)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkLFStk, Sum.elim, Θ, Φ]
          simp only [Τ, cond_true]; congr 1; congr 1; erw [update_mkStk_inl, upd_LF_aDel]
        exact evalsToInTime_step hs (ih st)
  have hrevOut : ∀ (l acc : List Bool),
      EvalsToInTime tm.step
        ⟨some (.inl .revOut), (none, M.initialState), mkStk (mkLFStk [] [] [] l acc) (fun _ => [])⟩
        (some ⟨none, (none, M.initialState), mkStk (mkLFStk [] [] [] [] (l.reverse ++ acc)) (fun _ => [])⟩)
        (l.length + 1) := by
    intro l; induction l with
    | nil =>
        intro acc
        have hs : tm.step ⟨some (.inl .revOut), (none, M.initialState), mkStk (mkLFStk [] [] [] [] acc) (fun _ => [])⟩ =
            some ⟨none, (none, M.initialState), mkStk (mkLFStk [] [] [] [] acc) (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m (.inl .revOut)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkLFStk, Sum.elim, Κ, Ζ]
          simp only [Ρ, cond_false]; congr 1; congr 1; erw [update_mkStk_inl, upd_LF_st]
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons b l ih =>
        intro acc
        have hs : tm.step ⟨some (.inl .revOut), (none, M.initialState), mkStk (mkLFStk [] [] [] (b :: l) acc) (fun _ => [])⟩ =
            some ⟨some (.inl .revOut), (none, M.initialState), mkStk (mkLFStk [] [] [] l (b :: acc)) (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m (.inl .revOut)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkLFStk, Sum.elim, Θ, Φ]
          simp only [Τ, cond_true, Μ]
          congr 1; congr 1; erw [update_mkStk_inl, upd_LF_st, update_mkStk_inl, upd_LF_out]; rfl
        have hr := ih (b :: acc)
        have he : l.reverse ++ b :: acc = (b :: l).reverse ++ acc := by simp
        rw [he] at hr; exact evalsToInTime_step hs hr
  have hloop : ∀ (a : α) (B : ℕ) (bs : List Bool) (st : σ),
      (∀ pref : List Bool, pref <+: bs → (bitEncode (listFold step (a, st, pref))).length ≤ B) →
      EvalsToInTime tm.step
        ⟨some (.inl .loop), (none, M.initialState),
          mkStk (mkLFStk (bitEncode bs) (delimit (bitEncode a)).reverse [] (bitEncode st).reverse []) (fun _ => [])⟩
        (some ⟨some (.inl .drainA), (none, M.initialState),
          mkStk (mkLFStk [] (delimit (bitEncode a)).reverse [] (bitEncode (listFold step (a, st, bs))).reverse []) (fun _ => [])⟩)
        (bs.length * (2 * B + 2 * (delimit (bitEncode a)).length + 5 +
          m.time.eval ((delimit (bitEncode a)).length + 2 * B + 2)) + 1) := by
    intro a B bs
    induction bs with
    | nil =>
        intro st _
        have hs : tm.step ⟨some (.inl .loop), (none, M.initialState),
            mkStk (mkLFStk [] (delimit (bitEncode a)).reverse [] (bitEncode st).reverse []) (fun _ => [])⟩ =
            some ⟨some (.inl .drainA), (none, M.initialState),
              mkStk (mkLFStk [] (delimit (bitEncode a)).reverse [] (bitEncode st).reverse []) (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m (.inl .loop)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkLFStk, Sum.elim, Κ, Ζ]
          simp only [Ρ, cond_false]; congr 1; congr 1; erw [update_mkStk_inl, upd_LF_inp]
        exact evalsToInTime_mono (evalsToInTime_step hs (EvalsToInTime.refl _ _)) (by simp)
    | cons b bs ih =>
        intro st hB
        let st' := step (a, st, b)
        have hstB : (bitEncode st).length ≤ B := hB [] (x1)
        have hst'B : (bitEncode st').length ≤ B := hB [b] ⟨bs, rfl⟩
        have hB' : ∀ pref : List Bool, pref <+: bs →
            (bitEncode (listFold step (a, st', pref))).length ≤ B := by
          intro pref hp
          rcases hp with ⟨suf, rfl⟩
          exact hB (b :: pref) ⟨suf, rfl⟩
        have hs0 : tm.step ⟨some (.inl .loop), (none, M.initialState),
            mkStk (mkLFStk (bitEncode (b :: bs)) (delimit (bitEncode a)).reverse [] (bitEncode st).reverse []) (fun _ => [])⟩ =
            some ⟨some (.inl .pushSt), (none, M.initialState),
              mkStk (mkLFStk (bitEncode bs) (delimit (bitEncode a)).reverse [] (bitEncode st).reverse [])
                (initList M ([false, b].map m.inputAlphabet.invFun)).stk⟩ := by
          rw [bitEncode_listBool_cons]
          change some (TM2.stepAux (tm.m (.inl .loop)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkLFStk, Sum.elim, Θ, Φ]
          simp only [Τ, cond_true]
          congr 1; congr 1
          erw [update_mkStk_inl, upd_LF_inp, update_mkStk_inl, upd_LF_inp, update_mkStk_inl, upd_LF_inp,
            update_mkStk_inr, update_mkStk_inr]
          dsimp only [mkStk]; congr 1
          funext k
          by_cases hk : k = M.k₀
          · subst hk; simp [initList, Ψ, mkLFStk]
          · simp [initList, Ψ, hk]
        have r1 := hpushSt (bitEncode st).reverse (bitEncode bs) (delimit (bitEncode a)).reverse [false, b]
        rw [Ä, delimitAux_false, Æ] at r1
        have r2 := hpushA (delimit (bitEncode a)).reverse (bitEncode bs) [] (delimit (bitEncode st) ++ [b])
        rw [Ä, Å, Æ] at r2
        have harg : delimit (bitEncode a) ++ (delimit (bitEncode st) ++ [b]) = bitEncode (a, st, b) := by
          simp [bitEncode, BitstringEncoding.toEncoding]
        rw [harg] at r2
        have r3 := hrestA (delimit (bitEncode a)) (bitEncode bs) []
          (initList M ((bitEncode (a, st, b)).map m.inputAlphabet.invFun)).stk
        rw [Å] at r3
        have r4 := evalsToInTime_embed (Γ_H := fun _ : LFStack => Bool)
          (fun _ => .readM) tm.m (fun _ => rfl) none
          (mkLFStk (bitEncode bs) (delimit (bitEncode a)).reverse [] [] []) (m.outputsFun (a, st, b))
        have r5 := hreadM (bitEncode st') (bitEncode bs) (delimit (bitEncode a)).reverse []
        rw [Å] at r5
        have r6 := ih st' hB'
        have hch := evalsToInTime_step hs0 (evalsToInTime_trans (evalsToInTime_trans
          (evalsToInTime_trans (evalsToInTime_trans (evalsToInTime_trans r1 r2) r3) r4) r5) r6)
        have harglen : (bitEncode (a, st, b)).length ≤ (delimit (bitEncode a)).length + 2 * B + 2 := by
          have hdst := length_delimit (bitEncode st)
          rw [← harg, Ε, Ε, List.length_singleton]
          omega
        have htm : m.time.eval (bitEncode (a, st, b)).length ≤
            m.time.eval ((delimit (bitEncode a)).length + 2 * B + 2) :=
          poly_eval_mono m.time harglen
        have hbd :
            (bitEncode st).length + 1 + ((delimit (bitEncode a)).length + 1) +
              ((delimit (bitEncode a)).length + 1) + m.time.eval (bitEncode (a, st, b)).length +
              ((bitEncode st').length + 1) +
              (bs.length * (2 * B + 2 * (delimit (bitEncode a)).length + 5 +
                m.time.eval ((delimit (bitEncode a)).length + 2 * B + 2)) + 1) + 1 ≤
            (b :: bs).length * (2 * B + 2 * (delimit (bitEncode a)).length + 5 +
              m.time.eval ((delimit (bitEncode a)).length + 2 * B + 2)) + 1 := by
          rw [Ο, zj, zi]; omega
        exact evalsToInTime_mono hch (by
          change (bitEncode st).length + 1 + ((delimit (bitEncode a)).length + 1) +
              ((delimit (bitEncode a)).length + 1) + m.time.eval (bitEncode (a, st, b)).length +
              ((bitEncode st').length + 1) +
              (bs.length * (2 * B + 2 * (delimit (bitEncode a)).length + 5 +
                m.time.eval ((delimit (bitEncode a)).length + 2 * B + 2)) + 1) + 1 ≤ _
          exact hbd)
  let stepArgPoly : Polynomial ℕ := Υ + Χ 2 * Q + Χ 2
  let perIterPoly : Polynomial ℕ := Χ 2 * Q + Χ 2 * Υ + Χ 5 + m.time.comp stepArgPoly
  let T : Polynomial ℕ := Χ 2 * Υ + Q + Χ 5 + Υ * perIterPoly
  refine ⟨{
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := T
    outputsFun := fun ⟨a, st, bs⟩ => by
      let N := (bitEncode (a, st, bs)).length
      let B := Q.eval N
      have hinit : initList tm (Ν (Equiv.refl Bool).invFun (bitEncode (a, st, bs))) =
          ⟨some (.inl .readA), (none, M.initialState),
            mkStk (mkLFStk (delimit (bitEncode a) ++ (delimit (bitEncode st) ++ bitEncode bs)) [] [] [] [])
              (fun _ => [])⟩ := by
        unfold initList; congr 1; funext k; cases k with
        | inl k => cases k <;> (simp [tm, mkStk, mkLFStk, bitEncode_pair_eq]; try rfl)
        | inr k => simp [tm, mkStk]
      have hhalt : haltList tm (Ν (Equiv.refl Bool).invFun (bitEncode (listFold step (a, st, bs)))) =
          ⟨none, (none, M.initialState),
            mkStk (mkLFStk [] [] [] [] (bitEncode (listFold step (a, st, bs)))) (fun _ => [])⟩ := by
        unfold haltList; congr 1; funext k; cases k with
        | inl k => cases k <;> (simp [tm, mkStk, mkLFStk]; try rfl)
        | inr k => simp [tm, mkStk]
      have r1 := hreadA (bitEncode a) (delimit (bitEncode st) ++ bitEncode bs) []
      have r2 := hreadSt (bitEncode st) (bitEncode bs) (delimit (bitEncode a)).reverse []
      simp only [Å] at r1 r2
      have r3 := hloop a B bs st (fun pref hp => hQ a st bs pref hp)
      have r4 := hdrainA (delimit (bitEncode a)).reverse (bitEncode (listFold step (a, st, bs))).reverse
      have r5 := hrevOut (bitEncode (listFold step (a, st, bs))).reverse []
      simp only [Å, Ä, Æ] at r4 r5
      have hch := evalsToInTime_trans (evalsToInTime_trans (evalsToInTime_trans
        (evalsToInTime_trans r1 r2) r3) r4) r5
      rw [← hinit, ← hhalt] at hch
      have hN : N = (delimit (bitEncode a)).length + (delimit (bitEncode st)).length + 3 * bs.length := by
        change (delimit (bitEncode a) ++ (delimit (bitEncode st) ++ bitEncode bs)).length = _
        rw [Ε, Ε, length_bitEncode_listBool]; omega
      have hda_len : (delimit (bitEncode a)).length = 2 * (bitEncode a).length + 1 := length_delimit _
      have hdst_len : (delimit (bitEncode st)).length = 2 * (bitEncode st).length + 1 := length_delimit _
      have hda_le : (delimit (bitEncode a)).length ≤ N := by omega
      have hbs_le : bs.length ≤ N := by omega
      have hfin_le : (bitEncode (listFold step (a, st, bs))).length ≤ B := hQ a st bs bs (z6 _)
      have htm_le : m.time.eval ((delimit (bitEncode a)).length + 2 * B + 2) ≤
          (m.time.comp stepArgPoly).eval N := by
        rw [zk]
        refine poly_eval_mono m.time ?_
        simp only [stepArgPoly, Ι, Á, Δ, Η, B]
        omega
      have hper_le : 2 * B + 2 * (delimit (bitEncode a)).length + 5 +
          m.time.eval ((delimit (bitEncode a)).length + 2 * B + 2) ≤ perIterPoly.eval N := by
        simp only [perIterPoly, Ι, Á, Δ, Η]
        change 2 * B + 2 * (delimit (bitEncode a)).length + 5 +
            m.time.eval ((delimit (bitEncode a)).length + 2 * B + 2) ≤
          2 * B + 2 * N + 5 + (m.time.comp stepArgPoly).eval N
        omega
      have hmul_le : bs.length * (2 * B + 2 * (delimit (bitEncode a)).length + 5 +
          m.time.eval ((delimit (bitEncode a)).length + 2 * B + 2)) ≤ N * perIterPoly.eval N := Þ hbs_le hper_le
      have hbd :
          (bitEncode a).length + 1 + ((bitEncode st).length + 1) +
            (bs.length * (2 * B + 2 * (delimit (bitEncode a)).length + 5 +
              m.time.eval ((delimit (bitEncode a)).length + 2 * B + 2)) + 1) +
            ((delimit (bitEncode a)).length + 1) +
            ((bitEncode (listFold step (a, st, bs))).length + 1) ≤ T.eval N := by
        simp only [T, Ι, Á, Δ, Η]
        change _ ≤ 2 * N + B + 5 + N * perIterPoly.eval N
        omega
      exact evalsToInTime_mono hch hbd }⟩

/- ### Leaf List & Nat Primitives -/

/-- `List.cons : Bool × List Bool → List Bool` is literally the identity on `bitEncode`! -/
theorem isPolyTime_list_cons : IsPolyTime (fun p : Bool × List Bool => p.1 :: p.2) := by
  let idm := idComputableInPolyTime (bitEncode : Bool × List Bool → List Bool)
  refine ⟨{
    tm := idm.tm
    inputAlphabet := idm.inputAlphabet
    outputAlphabet := idm.outputAlphabet
    time := idm.time
    outputsFun := fun ⟨b, l⟩ => idm.outputsFun (b, l) }⟩

/-- `List.isEmpty : List Bool → Bool` is computable in linear time. -/
theorem isPolyTime_list_isEmpty : IsPolyTime (fun l : List Bool => l.isEmpty) := by
  let tm : FinTM2 :=
    { K := Unit, k₀ := (), k₁ := (), Γ := fun _ => Bool, Λ := Fin 2, main := 0,
      σ := Option Bool, initialState := none,
      m := fun
        | 0 => .pop () (fun _ o => o)
            (.branch (fun v => v.isSome)
              (.load (fun _ => none) (.goto fun _ => 1))
              (.push () (fun _ => true) (.load (fun _ => none) .halt)))
        | 1 => .pop () (fun _ o => o)
            (.branch (fun v => v.isSome)
              (.load (fun _ => none) (.goto fun _ => 1))
              (.push () (fun _ => false) (.load (fun _ => none) .halt))) }
  have hdrain : ∀ l : List Bool,
      EvalsToInTime tm.step ⟨some 1, none, fun _ => l⟩
        (some ⟨none, none, fun _ => [false]⟩) (l.length + 1) := by
    intro l; induction l with
    | nil =>
        have hs : tm.step ⟨some 1, none, fun _ => []⟩ = some ⟨none, none, fun _ => [false]⟩ := by
          change some (TM2.stepAux (tm.m 1) none (fun _ => [])) = _
          simp only [tm, TM2.stepAux, Κ, Ζ, Ρ, cond_false]
          congr 1
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons b l ih =>
        have hs : tm.step ⟨some 1, none, fun _ => b :: l⟩ = some ⟨some 1, none, fun _ => l⟩ := by
          change some (TM2.stepAux (tm.m 1) none (fun _ => b :: l)) = _
          simp only [tm, TM2.stepAux, Θ, Φ, Τ, cond_true]
          congr 1
        exact evalsToInTime_step hs ih
  refine ⟨{
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Υ + Χ 1
    outputsFun := fun l => by
      change EvalsToInTime tm.step
        (initList tm (Ν (Equiv.refl Bool).invFun (bitEncode l)))
        (some (haltList tm (Ν (Equiv.refl Bool).invFun (bitEncode l.isEmpty))))
        ((Υ + Χ 1).eval (bitEncode l).length)
      have hinit : initList tm (Ν (Equiv.refl Bool).invFun (bitEncode l)) =
          ⟨some 0, none, fun _ => bitEncode l⟩ := by
        change initList tm (Ν id (bitEncode l)) = _; rw [Ç]; rfl
      have hhalt : haltList tm (Ν (Equiv.refl Bool).invFun (bitEncode l.isEmpty)) =
          ⟨none, none, fun _ => [l.isEmpty]⟩ := by
        change haltList tm (Ν id (bitEncode l.isEmpty)) = _; rw [Ç]; rfl
      rw [hinit, hhalt]
      cases l with
      | nil =>
          have hs : tm.step ⟨some 0, none, fun _ => []⟩ = some ⟨none, none, fun _ => [true]⟩ := by
            change some (TM2.stepAux (tm.m 0) none (fun _ => [])) = _
            simp only [tm, TM2.stepAux, Κ, Ζ, Ρ, cond_false]
            congr 1
          exact evalsToInTime_mono (evalsToInTime_step hs (EvalsToInTime.refl _ _)) (by simp)
      | cons b l =>
          rw [bitEncode_listBool_cons]
          have hs : tm.step ⟨some 0, none, fun _ => true :: b :: false :: bitEncode l⟩ =
              some ⟨some 1, none, fun _ => b :: false :: bitEncode l⟩ := by
            change some (TM2.stepAux (tm.m 0) none (fun _ => true :: b :: false :: bitEncode l)) = _
            simp only [tm, TM2.stepAux, Θ, Φ, Τ, cond_true]
            congr 1
          have hrun := evalsToInTime_step hs (hdrain (b :: false :: bitEncode l))
          exact evalsToInTime_mono hrun (by simp) }⟩

/-- `headD false : List Bool → Bool` is computable in linear time. -/
theorem isPolyTime_list_headD : IsPolyTime (fun l : List Bool => l.headD false) := by
  let tm2 : FinTM2 :=
    { K := Unit, k₀ := (), k₁ := (), Γ := fun _ => Bool, Λ := Fin 2, main := 0,
      σ := Bool × Option Bool, initialState := (false, none),
      m := fun
        | 0 => .pop () (fun _ o => (false, o))
            (.branch (fun s => s.2.isSome)
              (.pop () (fun _ o => (o.getD false, none)) (.goto fun _ => 1))
              (.push () (fun _ => false) (.load (fun _ => (false, none)) .halt)))
        | 1 => .pop () (fun s o => (s.1, o))
            (.branch (fun s => s.2.isSome)
              (.load (fun s => (s.1, none)) (.goto fun _ => 1))
              (.push () (fun s => s.1) (.load (fun _ => (false, none)) .halt))) }
  have hdrain : ∀ (b : Bool) (l : List Bool),
      EvalsToInTime tm2.step ⟨some 1, (b, none), fun _ => l⟩
        (some ⟨none, (false, none), fun _ => [b]⟩) (l.length + 1) := by
    intro b l; induction l with
    | nil =>
        have hs : tm2.step ⟨some 1, (b, none), fun _ => []⟩ = some ⟨none, (false, none), fun _ => [b]⟩ := by
          change some (TM2.stepAux (tm2.m 1) (b, none) (fun _ => [])) = _
          simp only [tm2, TM2.stepAux, Κ, Ζ, Ρ, cond_false]
          congr 1
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons x l ih =>
        have hs : tm2.step ⟨some 1, (b, none), fun _ => x :: l⟩ = some ⟨some 1, (b, none), fun _ => l⟩ := by
          change some (TM2.stepAux (tm2.m 1) (b, none) (fun _ => x :: l)) = _
          simp only [tm2, TM2.stepAux, Θ, Φ, Τ, cond_true]
          congr 1
        exact evalsToInTime_step hs ih
  refine ⟨{
    tm := tm2
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Υ + Χ 1
    outputsFun := fun l => by
      change EvalsToInTime tm2.step
        (initList tm2 (Ν (Equiv.refl Bool).invFun (bitEncode l)))
        (some (haltList tm2 (Ν (Equiv.refl Bool).invFun (bitEncode (l.headD false)))))
        ((Υ + Χ 1).eval (bitEncode l).length)
      have hinit : initList tm2 (Ν (Equiv.refl Bool).invFun (bitEncode l)) =
          ⟨some 0, (false, none), fun _ => bitEncode l⟩ := by
        change initList tm2 (Ν id (bitEncode l)) = _; rw [Ç]; rfl
      have hhalt : haltList tm2 (Ν (Equiv.refl Bool).invFun (bitEncode (l.headD false))) =
          ⟨none, (false, none), fun _ => [l.headD false]⟩ := by
        change haltList tm2 (Ν id (bitEncode (l.headD false))) = _; rw [Ç]; rfl
      rw [hinit, hhalt]
      cases l with
      | nil =>
          have hs : tm2.step ⟨some 0, (false, none), fun _ => []⟩ =
              some ⟨none, (false, none), fun _ => [false]⟩ := by
            change some (TM2.stepAux (tm2.m 0) (false, none) (fun _ => [])) = _
            simp only [tm2, TM2.stepAux, Κ, Ζ, Ρ, cond_false]
            congr 1
          exact evalsToInTime_mono (evalsToInTime_step hs (EvalsToInTime.refl _ _)) (by simp)
      | cons b l =>
          rw [bitEncode_listBool_cons]
          have hs : tm2.step ⟨some 0, (false, none), fun _ => true :: b :: false :: bitEncode l⟩ =
              some ⟨some 1, (b, none), fun _ => false :: bitEncode l⟩ := by
            change some (TM2.stepAux (tm2.m 0) (false, none) (fun _ => true :: b :: false :: bitEncode l)) = _
            simp only [tm2, TM2.stepAux, Θ, Φ, Τ, cond_true]
            congr 1
          have hrun := evalsToInTime_step hs (hdrain b (false :: bitEncode l))
          exact evalsToInTime_mono hrun (by simp) }⟩

/-- `List.tail : List Bool → List Bool` is computable in constant time (1 step!). -/
theorem isPolyTime_list_tail : IsPolyTime (List.tail : List Bool → List Bool) := by
  let tm : FinTM2 :=
    { K := Unit, k₀ := (), k₁ := (), Γ := fun _ => Bool, Λ := Unit, main := (),
      σ := Unit, initialState := (),
      m := fun _ => .pop () (fun _ _ => ()) (.pop () (fun _ _ => ()) (.pop () (fun _ _ => ()) .halt)) }
  refine ⟨{
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := 1
    outputsFun := fun l =>
      { steps := 1
        evals_in_steps := by
          cases l with
          | nil => rfl
          | cons b l =>
              have hinit : initList tm (Ν (Equiv.refl Bool).invFun (bitEncode (b :: l))) =
                  ⟨some (), (), fun _ => true :: b :: false :: bitEncode l⟩ := by
                change initList tm (Ν id (bitEncode (b :: l))) = _
                rw [Ç, bitEncode_listBool_cons]; rfl
              have hhalt : haltList tm (Ν (Equiv.refl Bool).invFun (bitEncode l)) =
                  ⟨none, (), fun _ => bitEncode l⟩ := by
                change haltList tm (Ν id (bitEncode l)) = _; rw [Ç]; rfl
              change tm.step (initList tm (Ν (Equiv.refl Bool).invFun (bitEncode (b :: l)))) =
                some (haltList tm (Ν (Equiv.refl Bool).invFun (bitEncode l)))
              rw [hinit, hhalt]
              change some (TM2.stepAux (tm.m ()) () (fun _ => true :: b :: false :: bitEncode l)) = _
              simp only [tm, TM2.stepAux, Φ]
              congr 1
        steps_le_m := by simp } }⟩

/-- `List.append : List Bool × List Bool → List Bool` is computable in linear time. -/
theorem isPolyTime_list_append : IsPolyTime (fun p : List Bool × List Bool => p.1 ++ p.2) := by
  let tm : FinTM2 :=
    { K := Fin 4, k₀ := 0, k₁ := 3, Γ := fun _ => Bool, Λ := Fin 4, main := 0,
      σ := Option Bool, initialState := none,
      m := fun
        | 0 => .pop 0 (fun _ o => o)
            (.branch (fun v => v == some true)
              (.pop 0 (fun _ o => o)
                (.push 1 (fun v => v.getD false) (.load (fun _ => none) (.goto fun _ => 0))))
              (.load (fun _ => none) (.goto fun _ => 1)))
        | 1 => .pop 0 (fun _ o => o)
            (.branch (fun v => v.isSome)
              (.push 2 (fun v => v.getD false) (.load (fun _ => none) (.goto fun _ => 1)))
              (.load (fun _ => none) (.goto fun _ => 2)))
        | 2 => .pop 2 (fun _ o => o)
            (.branch (fun v => v.isSome)
              (.push 3 (fun v => v.getD false) (.load (fun _ => none) (.goto fun _ => 2)))
              (.load (fun _ => none) (.goto fun _ => 3)))
        | 3 => .pop 1 (fun _ o => o)
            (.branch (fun v => v.isSome)
              (.push 3 (fun v => v.getD false) (.load (fun _ => none) (.goto fun _ => 3)))
              (.load (fun _ => none) .halt)) }
  let mkS (s0 s1 s2 s3 : List Bool) : ∀ _ : Fin 4, List Bool
    | 0 => s0 | 1 => s1 | 2 => s2 | 3 => s3
  have h0 : ∀ s0 s0' s1 s2 s3, Ψ (mkS s0 s1 s2 s3) 0 s0' = mkS s0' s1 s2 s3 := by
    intro s0 s0' s1 s2 s3; funext k; fin_cases k <;> rfl
  have h1 : ∀ s0 s1 s1' s2 s3, Ψ (mkS s0 s1 s2 s3) 1 s1' = mkS s0 s1' s2 s3 := by
    intro s0 s1 s1' s2 s3; funext k; fin_cases k <;> rfl
  have h2 : ∀ s0 s1 s2 s2' s3, Ψ (mkS s0 s1 s2 s3) 2 s2' = mkS s0 s1 s2' s3 := by
    intro s0 s1 s2 s2' s3; funext k; fin_cases k <;> rfl
  have h3 : ∀ s0 s1 s2 s3 s3', Ψ (mkS s0 s1 s2 s3) 3 s3' = mkS s0 s1 s2 s3' := by
    intro s0 s1 s2 s3 s3'; funext k; fin_cases k <;> rfl
  have hp0 : ∀ (l rest acc : List Bool),
      EvalsToInTime tm.step ⟨some 0, none, mkS (delimit l ++ rest) acc [] []⟩
        (some ⟨some 1, none, mkS rest (l.reverse ++ acc) [] []⟩) (l.length + 1) := by
    intro l; induction l with
    | nil =>
        intro rest acc
        have hs : tm.step ⟨some 0, none, mkS (delimit [] ++ rest) acc [] []⟩ =
            some ⟨some 1, none, mkS rest acc [] []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, delimit, Ã, Ê, mkS, Θ, Φ, h0]; rfl
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons b l ih =>
        intro rest acc
        have hs : tm.step ⟨some 0, none, mkS (delimit (b :: l) ++ rest) acc [] []⟩ =
            some ⟨some 0, none, mkS (delimit l ++ rest) (b :: acc) [] []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, delimit, Ã, mkS, Θ, Φ, beq_self_eq_true, cond_true, Μ, h0, h1]; rfl
        have hr := ih rest (b :: acc)
        have he : l.reverse ++ b :: acc = (b :: l).reverse ++ acc := by simp
        rw [he] at hr; exact evalsToInTime_step hs hr
  have hp1 : ∀ (l s1 acc : List Bool),
      EvalsToInTime tm.step ⟨some 1, none, mkS l s1 acc []⟩
        (some ⟨some 2, none, mkS [] s1 (l.reverse ++ acc) []⟩) (l.length + 1) := by
    intro l; induction l with
    | nil =>
        intro s1 acc
        have hs : tm.step ⟨some 1, none, mkS [] s1 acc []⟩ = some ⟨some 2, none, mkS [] s1 acc []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, Κ, Ζ, Ρ, cond_false, h0]; rfl
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons b l ih =>
        intro s1 acc
        have hs : tm.step ⟨some 1, none, mkS (b :: l) s1 acc []⟩ =
            some ⟨some 1, none, mkS l s1 (b :: acc) []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, Θ, Φ, Τ, cond_true, Μ, h0, h2]; rfl
        have hr := ih s1 (b :: acc)
        have he : l.reverse ++ b :: acc = (b :: l).reverse ++ acc := by simp
        rw [he] at hr; exact evalsToInTime_step hs hr
  have hp2 : ∀ (l s1 acc : List Bool),
      EvalsToInTime tm.step ⟨some 2, none, mkS [] s1 l acc⟩
        (some ⟨some 3, none, mkS [] s1 [] (l.reverse ++ acc)⟩) (l.length + 1) := by
    intro l; induction l with
    | nil =>
        intro s1 acc
        have hs : tm.step ⟨some 2, none, mkS [] s1 [] acc⟩ = some ⟨some 3, none, mkS [] s1 [] acc⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, Κ, Ζ, Ρ, cond_false, h2]; rfl
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons b l ih =>
        intro s1 acc
        have hs : tm.step ⟨some 2, none, mkS [] s1 (b :: l) acc⟩ =
            some ⟨some 2, none, mkS [] s1 l (b :: acc)⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, Θ, Φ, Τ, cond_true, Μ, h2, h3]; rfl
        have hr := ih s1 (b :: acc)
        have he : l.reverse ++ b :: acc = (b :: l).reverse ++ acc := by simp
        rw [he] at hr; exact evalsToInTime_step hs hr
  have hp3 : ∀ (l acc : List Bool),
      EvalsToInTime tm.step ⟨some 3, none, mkS [] l [] acc⟩
        (some ⟨none, none, mkS [] [] [] (l.reverse ++ acc)⟩) (l.length + 1) := by
    intro l; induction l with
    | nil =>
        intro acc
        have hs : tm.step ⟨some 3, none, mkS [] [] [] acc⟩ = some ⟨none, none, mkS [] [] [] acc⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, Κ, Ζ, Ρ, cond_false, h1]; rfl
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons b l ih =>
        intro acc
        have hs : tm.step ⟨some 3, none, mkS [] (b :: l) [] acc⟩ =
            some ⟨some 3, none, mkS [] l [] (b :: acc)⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, Θ, Φ, Τ, cond_true, Μ, h1, h3]; rfl
        have hr := ih (b :: acc)
        have he : l.reverse ++ b :: acc = (b :: l).reverse ++ acc := by simp
        rw [he] at hr; exact evalsToInTime_step hs hr
  refine ⟨{
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Χ 2 * Υ + Χ 4
    outputsFun := fun ⟨l1, l2⟩ => by
      have hinit : initList tm (Ν (Equiv.refl Bool).invFun (bitEncode (l1, l2))) =
          ⟨some 0, none, mkS (delimit (bitEncode l1) ++ bitEncode l2) [] [] []⟩ := by
        change initList tm (Ν id (bitEncode (l1, l2))) = _; rw [Ç]
        unfold initList; congr 1; funext k; fin_cases k <;> rfl
      have hhalt : haltList tm (Ν (Equiv.refl Bool).invFun (bitEncode (l1 ++ l2))) =
          ⟨none, none, mkS [] [] [] (bitEncode l1 ++ bitEncode l2)⟩ := by
        change haltList tm (Ν id (bitEncode (l1 ++ l2))) = _
        rw [Ç, bitEncode_listBool_append]
        unfold haltList; congr 1; funext k; fin_cases k <;> rfl
      have r0 := hp0 (bitEncode l1) (bitEncode l2) []
      have r1 := hp1 (bitEncode l2) (bitEncode l1).reverse []
      have r2 := hp2 (bitEncode l2).reverse (bitEncode l1).reverse []
      have r3 := hp3 (bitEncode l1).reverse (bitEncode l2)
      simp only [Å, Ä, Æ] at r0 r1 r2 r3
      have hch := evalsToInTime_trans (evalsToInTime_trans (evalsToInTime_trans r0 r1) r2) r3
      rw [← hinit, ← hhalt] at hch
      have hlen := length_bitEncode_pair l1 l2
      exact evalsToInTime_mono hch (by
        change _ ≤ (Χ 2 * Υ + Χ 4).eval (bitEncode (l1, l2)).length
        simp; omega) }⟩

/-- Exposing `Computability.encodeNat : ℕ → List Bool` as a `List Bool` is computable in linear time. -/
theorem isPolyTime_encodeNat : IsPolyTime (Computability.encodeNat : ℕ → List Bool) := by
  let tm : FinTM2 :=
    { K := Fin 3, k₀ := 0, k₁ := 2, Γ := fun _ => Bool, Λ := Fin 2, main := 0,
      σ := Option Bool, initialState := none,
      m := fun
        | 0 => .pop 0 (fun _ o => o)
            (.branch (fun v => v.isSome)
              (.push 1 (fun _ => true)
                (.push 1 (fun v => v.getD false)
                  (.push 1 (fun _ => false) (.load (fun _ => none) (.goto fun _ => 0)))))
              (.load (fun _ => none) (.goto fun _ => 1)))
        | 1 => .pop 1 (fun _ o => o)
            (.branch (fun v => v.isSome)
              (.push 2 (fun v => v.getD false) (.load (fun _ => none) (.goto fun _ => 1)))
              (.load (fun _ => none) .halt)) }
  let mkS (s0 s1 s2 : List Bool) : ∀ _ : Fin 3, List Bool | 0 => s0 | 1 => s1 | 2 => s2
  have h0 : ∀ s0 s0' s1 s2, Ψ (mkS s0 s1 s2) 0 s0' = mkS s0' s1 s2 := by
    intro s0 s0' s1 s2; funext k; fin_cases k <;> rfl
  have h1 : ∀ s0 s1 s1' s2, Ψ (mkS s0 s1 s2) 1 s1' = mkS s0 s1' s2 := by
    intro s0 s1 s1' s2; funext k; fin_cases k <;> rfl
  have h2 : ∀ s0 s1 s2 s2', Ψ (mkS s0 s1 s2) 2 s2' = mkS s0 s1 s2' := by
    intro s0 s1 s2 s2'; funext k; fin_cases k <;> rfl
  have hp0 : ∀ (l acc : List Bool),
      EvalsToInTime tm.step ⟨some 0, none, mkS l acc []⟩
        (some ⟨some 1, none, mkS [] ((bitEncode l).reverse ++ acc) []⟩) (l.length + 1) := by
    intro l; induction l with
    | nil =>
        intro acc
        have hs : tm.step ⟨some 0, none, mkS [] acc []⟩ = some ⟨some 1, none, mkS [] acc []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, Κ, Ζ, Ρ, cond_false, h0]; rfl
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons b l ih =>
        intro acc
        have hs : tm.step ⟨some 0, none, mkS (b :: l) acc []⟩ =
            some ⟨some 0, none, mkS l (false :: b :: true :: acc) []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, Θ, Φ, Τ, cond_true, Μ, h0, h1]; rfl
        have hr := ih (false :: b :: true :: acc)
        have he : (bitEncode l).reverse ++ false :: b :: true :: acc =
            (bitEncode (b :: l)).reverse ++ acc := by
          rw [bitEncode_listBool_cons]; simp [Â]
        rw [he] at hr; exact evalsToInTime_step hs hr
  have hp1 : ∀ (l acc : List Bool),
      EvalsToInTime tm.step ⟨some 1, none, mkS [] l acc⟩
        (some ⟨none, none, mkS [] [] (l.reverse ++ acc)⟩) (l.length + 1) := by
    intro l; induction l with
    | nil =>
        intro acc
        have hs : tm.step ⟨some 1, none, mkS [] [] acc⟩ = some ⟨none, none, mkS [] [] acc⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, Κ, Ζ, Ρ, cond_false, h1]; rfl
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons b l ih =>
        intro acc
        have hs : tm.step ⟨some 1, none, mkS [] (b :: l) acc⟩ =
            some ⟨some 1, none, mkS [] l (b :: acc)⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, Θ, Φ, Τ, cond_true, Μ, h1, h2]; rfl
        have hr := ih (b :: acc)
        have he : l.reverse ++ b :: acc = (b :: l).reverse ++ acc := by simp
        rw [he] at hr; exact evalsToInTime_step hs hr
  refine ⟨{
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Χ 4 * Υ + Χ 2
    outputsFun := fun n => by
      have hinit : initList tm (Ν (Equiv.refl Bool).invFun (bitEncode n)) =
          ⟨some 0, none, mkS (Computability.encodeNat n) [] []⟩ := by
        change initList tm (Ν id (Computability.encodeNat n)) = _; rw [Ç]
        unfold initList; congr 1; funext k; fin_cases k <;> rfl
      have hhalt : haltList tm (Ν (Equiv.refl Bool).invFun (bitEncode (Computability.encodeNat n))) =
          ⟨none, none, mkS [] [] (bitEncode (Computability.encodeNat n))⟩ := by
        change haltList tm (Ν id (bitEncode (Computability.encodeNat n))) = _; rw [Ç]
        unfold haltList; congr 1; funext k; fin_cases k <;> rfl
      have r0 := hp0 (Computability.encodeNat n) []
      have r1 := hp1 (bitEncode (Computability.encodeNat n)).reverse []
      simp only [Å, Ä, Æ] at r0 r1
      have hch := evalsToInTime_trans r0 r1
      rw [← hinit, ← hhalt] at hch
      have hlen := length_bitEncode_listBool (Computability.encodeNat n)
      exact evalsToInTime_mono hch (by
        change _ ≤ (Χ 4 * Υ + Χ 2).eval (Computability.encodeNat n).length
        simp only [Ι, Á, Δ, Η]
        omega) }⟩

end Combinators

/- ## Section 3: Derived Poly-Time Operations (Combinatorial via `listFold`) -/

section DerivedOps

/- ### Convenience Composition Helpers -/

lemma listFold_nil {α σ : Type} (step : α × σ × Bool → σ) (a : α) (st : σ) :
    listFold step (a, st, []) = st := rfl

lemma listFold_cons {α σ : Type} (step : α × σ × Bool → σ) (a : α) (st : σ) (b : Bool) (bs : List Bool) :
    listFold step (a, st, b :: bs) = listFold step (a, step (a, st, b), bs) := rfl

lemma isPolyTime_comp' {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β]
    [BitstringEncoding γ] {f : α → β} {g : β → γ}
    (hf : IsPolyTime f) (hg : IsPolyTime g) : IsPolyTime (fun x => g (f x)) :=
  isPolyTime_comp hf hg

lemma isPolyTime_fst_of {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β]
    [BitstringEncoding γ] {f : α → β × γ} (hf : IsPolyTime f) : IsPolyTime (fun x => (f x).1) :=
  isPolyTime_comp hf isPolyTime_fst

lemma isPolyTime_snd_of {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β]
    [BitstringEncoding γ] {f : α → β × γ} (hf : IsPolyTime f) : IsPolyTime (fun x => (f x).2) :=
  isPolyTime_comp hf isPolyTime_snd

lemma isPolyTime_singleton {α : Type} [BitstringEncoding α] {f : α → Bool} (hf : IsPolyTime f) :
    IsPolyTime (fun x => [f x]) :=
  isPolyTime_comp' (isPolyTime_pair hf (isPolyTime_const ([] : List Bool))) isPolyTime_list_cons

lemma isPolyTime_cons_of {α : Type} [BitstringEncoding α] {f : α → Bool} {g : α → List Bool}
    (hf : IsPolyTime f) (hg : IsPolyTime g) : IsPolyTime (fun x => f x :: g x) :=
  isPolyTime_comp' (isPolyTime_pair hf hg) isPolyTime_list_cons

lemma isPolyTime_append_of {α : Type} [BitstringEncoding α] {f g : α → List Bool}
    (hf : IsPolyTime f) (hg : IsPolyTime g) : IsPolyTime (fun x => f x ++ g x) :=
  isPolyTime_comp' (isPolyTime_pair hf hg) isPolyTime_list_append

lemma isPolyTime_snoc_of {α : Type} [BitstringEncoding α] {f : α → List Bool} {g : α → Bool}
    (hf : IsPolyTime f) (hg : IsPolyTime g) : IsPolyTime (fun x => f x ++ [g x]) :=
  isPolyTime_append_of hf (isPolyTime_singleton hg)

lemma isPolyTime_not_of {α : Type} [BitstringEncoding α] {f : α → Bool} (hf : IsPolyTime f) :
    IsPolyTime (fun x => !(f x)) :=
  isPolyTime_comp' hf isPolyTime_not

lemma isPolyTime_headD_of {α : Type} [BitstringEncoding α] {f : α → List Bool} (hf : IsPolyTime f) :
    IsPolyTime (fun x => (f x).headD false) :=
  isPolyTime_comp' hf isPolyTime_list_headD

lemma isPolyTime_tail_of {α : Type} [BitstringEncoding α] {f : α → List Bool} (hf : IsPolyTime f) :
    IsPolyTime (fun x => (f x).tail) :=
  isPolyTime_comp' hf isPolyTime_list_tail

lemma isPolyTime_isEmpty_of {α : Type} [BitstringEncoding α] {f : α → List Bool} (hf : IsPolyTime f) :
    IsPolyTime (fun x => (f x).isEmpty) :=
  isPolyTime_comp' hf isPolyTime_list_isEmpty

lemma length_bitEncode_bool (b : Bool) : (bitEncode b).length = 1 := rfl

lemma prefix_length_le {α : Type*} {l₁ l₂ : List α} (h : l₁ <+: l₂) : l₁.length ≤ l₂.length := by
  rcases h with ⟨t, rfl⟩; simp

/- ### 1. `delimit` and `popBlock` (Self-Delimiting Packing & Unpacking) -/

private def delimitStep (p : Bool × List Bool × Bool) : List Bool :=
  p.2.1 ++ [true, p.2.2]

private lemma listFold_delimitStep (a : Bool) (acc bs : List Bool) :
    listFold delimitStep (a, acc, bs) ++ [false] = acc ++ delimit bs := by
  induction bs generalizing acc with
  | nil => simp [listFold_nil, delimit]
  | cons b bs ih =>
      rw [listFold_cons]; dsimp only [delimitStep]
      rw [ih (acc ++ [true, b])]; simp [delimit, Â]

private lemma length_listFold_delimitStep (a : Bool) (acc bs : List Bool) :
    (listFold delimitStep (a, acc, bs)).length = acc.length + 2 * bs.length := by
  induction bs generalizing acc with
  | nil => simp [listFold_nil]
  | cons b bs ih =>
      rw [listFold_cons]; dsimp only [delimitStep]
      rw [ih (acc ++ [true, b])]; simp; omega

theorem isPolyTime_delimit : IsPolyTime delimit := by
  have hstep : IsPolyTime delimitStep :=
    isPolyTime_append_of (isPolyTime_fst_of isPolyTime_snd)
      (isPolyTime_cons_of (isPolyTime_const true) (isPolyTime_singleton (isPolyTime_snd_of isPolyTime_snd)))
  have hfold : IsPolyTime (listFold delimitStep) := by
    refine isPolyTime_listFold delimitStep hstep (Χ 2 * Υ) ?_
    intro a st bs pref hp
    have hplen := prefix_length_le hp
    rw [length_bitEncode_listBool, length_listFold_delimitStep,
      length_bitEncode_pair, length_bitEncode_pair, length_bitEncode_bool,
      length_bitEncode_listBool, length_bitEncode_listBool]
    simp only [Á, Δ, Η]
    omega
  have heq : delimit = fun l => listFold delimitStep (false, [], l) ++ [false] := by
    funext l; rw [listFold_delimitStep]; rfl
  rw [heq]
  exact isPolyTime_append_of
    (isPolyTime_comp' (isPolyTime_pair (isPolyTime_const false)
      (isPolyTime_pair (isPolyTime_const ([] : List Bool)) isPolyTime_id)) hfold)
    (isPolyTime_const [false])

private abbrev PopState := (Bool × Bool) × (List Bool × List Bool)

private def popStep (p : Bool × PopState × Bool) : PopState :=
  let done := p.2.1.1.1
  let readBit := p.2.1.1.2
  let blk := p.2.1.2.1
  let rest := p.2.1.2.2
  let b := p.2.2
  if done then ((true, false), (blk, rest ++ [b]))
  else if readBit then ((false, false), (blk ++ [b], rest))
  else if b then ((false, true), (blk, rest))
  else ((true, false), (blk, rest))

/-- Parse one self-delimiting block from a raw `List Bool`, returning `(ok, blk, rest)`. -/
def popBlock (l : List Bool) : Bool × List Bool × List Bool :=
  let st := listFold popStep (false, ((false, false), ([], [])), l)
  (st.1.1, st.2.1, st.2.2)

private lemma length_popStep_sum (a : Bool) (st : PopState) (bs : List Bool) :
    (listFold popStep (a, st, bs)).2.1.length + (listFold popStep (a, st, bs)).2.2.length ≤
      st.2.1.length + st.2.2.length + bs.length := by
  induction bs generalizing st with
  | nil => simp [listFold_nil]
  | cons b bs ih =>
      rw [listFold_cons]
      have h1 := ih (popStep (a, st, b))
      have h2 : (popStep (a, st, b)).2.1.length + (popStep (a, st, b)).2.2.length ≤
          st.2.1.length + st.2.2.length + 1 := by
        unfold popStep
        rcases st with ⟨⟨d, r⟩, ⟨blk, rest⟩⟩
        cases d <;> cases r <;> cases b <;> simp <;> omega
      simp only [Ο]; omega

lemma length_popBlock_le (l : List Bool) :
    (popBlock l).2.1.length + (popBlock l).2.2.length ≤ l.length := by
  have h := length_popStep_sum false ((false, false), ([], [])) l
  simpa [popBlock] using h

lemma listFold_append (step : α × β × Bool → β) (a : α) (s : β) (l₁ l₂ : List Bool) :
    listFold step (a, s, l₁ ++ l₂) = listFold step (a, listFold step (a, s, l₁), l₂) := zw

private lemma listFold_popStep_delimit (a : Bool) (blk acc : List Bool) :
    listFold popStep (a, ((false, false), (acc, [])), delimit blk) =
      ((true, false), (acc ++ blk, [])) := by
  induction blk generalizing acc with
  | nil => simp [delimit, listFold_cons, listFold_nil, popStep]
  | cons b blk ih =>
      simp only [delimit]
      rw [listFold_cons, listFold_cons]
      dsimp only [popStep]
      simp only [Β, ↓reduceIte]
      rw [ih (acc ++ [b])]; simp [Â]

private lemma listFold_popStep_done (a : Bool) (blk rest accR : List Bool) :
    listFold popStep (a, ((true, false), (blk, accR)), rest) =
      ((true, false), (blk, accR ++ rest)) := by
  induction rest generalizing accR with
  | nil => simp [listFold_nil]
  | cons b rest ih =>
      rw [listFold_cons]; dsimp only [popStep]
      simp only [↓reduceIte]
      rw [ih (accR ++ [b])]; simp [Â]

lemma popBlock_delimit_append (blk rest : List Bool) :
    popBlock (delimit blk ++ rest) = (true, blk, rest) := by
  dsimp only [popBlock]
  rw [listFold_append, listFold_popStep_delimit, Ê, listFold_popStep_done, Ê]

theorem isPolyTime_popBlock : IsPolyTime popBlock := by
  have hSt : IsPolyTime (fun p : Bool × PopState × Bool => p.2.1) := isPolyTime_fst_of isPolyTime_snd
  have hDone := isPolyTime_fst_of (isPolyTime_fst_of hSt)
  have hRead := isPolyTime_snd_of (isPolyTime_fst_of hSt)
  have hBlk := isPolyTime_fst_of (isPolyTime_snd_of hSt)
  have hRest := isPolyTime_snd_of (isPolyTime_snd_of hSt)
  have hB : IsPolyTime (fun p : Bool × PopState × Bool => p.2.2) := isPolyTime_snd_of isPolyTime_snd
  have hstep : IsPolyTime popStep := by
    unfold popStep
    exact isPolyTime_cond hDone
      (isPolyTime_pair (isPolyTime_const (true, false)) (isPolyTime_pair hBlk (isPolyTime_snoc_of hRest hB)))
      (isPolyTime_cond hRead
        (isPolyTime_pair (isPolyTime_const (false, false)) (isPolyTime_pair (isPolyTime_snoc_of hBlk hB) hRest))
        (isPolyTime_cond hB
          (isPolyTime_pair (isPolyTime_const (false, true)) (isPolyTime_pair hBlk hRest))
          (isPolyTime_pair (isPolyTime_const (true, false)) (isPolyTime_pair hBlk hRest))))
  have hfold : IsPolyTime (listFold popStep) := by
    refine isPolyTime_listFold popStep hstep (Χ 3 * Υ + Χ 15) ?_
    intro a st bs pref hp
    have hplen := prefix_length_le hp
    have hsum := length_popStep_sum a st pref
    have hstlen : (bitEncode (listFold popStep (a, st, pref))).length =
        10 + 6 * (listFold popStep (a, st, pref)).2.1.length +
          3 * (listFold popStep (a, st, pref)).2.2.length := by
      rcases listFold popStep (a, st, pref) with ⟨⟨d, r⟩, ⟨b1, b2⟩⟩
      simp only [length_bitEncode_pair, length_bitEncode_bool, length_bitEncode_listBool]; omega
    have hinplen : (bitEncode (a, st, bs)).length =
        14 + 2 * (6 * st.2.1.length + 3 * st.2.2.length + 10) + 3 * bs.length - 10 := by
      rcases st with ⟨⟨d, r⟩, ⟨b1, b2⟩⟩
      simp only [length_bitEncode_pair, length_bitEncode_bool, length_bitEncode_listBool]; omega
    simp only [Ι, Á, Δ, Η]
    omega
  unfold popBlock
  have hrun : IsPolyTime (fun l : List Bool => listFold popStep (false, ((false, false), ([], [])), l)) :=
    isPolyTime_comp' (isPolyTime_pair (isPolyTime_const false)
      (isPolyTime_pair (isPolyTime_const ((false, false), (([] : List Bool), ([] : List Bool)))) isPolyTime_id)) hfold
  exact isPolyTime_pair (isPolyTime_fst_of (isPolyTime_fst_of hrun)) (isPolyTime_snd_of hrun)

/- ### Packing & Unpacking 4-, 5-, and 6-Tuples of `List Bool` -/

def pack4 (p : (List Bool × List Bool) × (List Bool × List Bool)) : List Bool :=
  delimit p.1.1 ++ delimit p.1.2 ++ delimit p.2.1 ++ p.2.2

def unpack4 (x : List Bool) : Bool × (List Bool × List Bool) × (List Bool × List Bool) :=
  let r1 := popBlock x
  let r2 := popBlock r1.2.2
  let r3 := popBlock r2.2.2
  (r1.1 && r2.1 && r3.1, ((r1.2.1, r2.2.1), (r3.2.1, r3.2.2)))

def pack5 (p : (List Bool × List Bool) × (List Bool × (List Bool × List Bool))) : List Bool :=
  delimit p.1.1 ++ delimit p.1.2 ++ delimit p.2.1 ++ delimit p.2.2.1 ++ p.2.2.2

def unpack5 (x : List Bool) : Bool × (List Bool × List Bool) × (List Bool × (List Bool × List Bool)) :=
  let r1 := popBlock x
  let r2 := popBlock r1.2.2
  let r3 := popBlock r2.2.2
  let r4 := popBlock r3.2.2
  (r1.1 && r2.1 && r3.1 && r4.1, ((r1.2.1, r2.2.1), (r3.2.1, (r4.2.1, r4.2.2))))

def pack6 (p : ((List Bool × List Bool) × (List Bool × List Bool)) × (Bool × List Bool)) : List Bool :=
  delimit p.1.1.1 ++ delimit p.1.1.2 ++ delimit p.1.2.1 ++ delimit p.1.2.2 ++ delimit [p.2.1] ++ p.2.2

def unpack6 (x : List Bool) : Bool × ((List Bool × List Bool) × (List Bool × List Bool)) × (Bool × List Bool) :=
  let r1 := popBlock x
  let r2 := popBlock r1.2.2
  let r3 := popBlock r2.2.2
  let r4 := popBlock r3.2.2
  let r5 := popBlock r4.2.2
  (r1.1 && r2.1 && r3.1 && r4.1 && r5.1, (((r1.2.1, r2.2.1), (r3.2.1, r4.2.1)), (r5.2.1.headD false, r5.2.2)))

lemma unpack4_pack4 (a b c d : List Bool) :
    unpack4 (pack4 ((a, b), (c, d))) = (true, ((a, b), (c, d))) := by
  simp [unpack4, pack4, Â, popBlock_delimit_append]

lemma unpack5_pack5 (a b c d e : List Bool) :
    unpack5 (pack5 ((a, b), (c, (d, e)))) = (true, ((a, b), (c, (d, e)))) := by
  simp [unpack5, pack5, Â, popBlock_delimit_append]

lemma unpack6_pack6 (a b c d : List Bool) (bit : Bool) (pref : List Bool) :
    unpack6 (pack6 (((a, b), (c, d)), (bit, pref))) = (true, (((a, b), (c, d)), (bit, pref))) := by
  simp [unpack6, pack6, Â, popBlock_delimit_append]

lemma unpack5_uN_le (x : List Bool) : (unpack5 x).2.1.1.length ≤ x.length := by
  have h := length_popBlock_le x; dsimp [unpack5]; omega

lemma unpack6_uN_uS_le (x : List Bool) :
    (unpack6 x).2.1.1.1.length + (unpack6 x).2.1.1.2.length ≤ x.length := by
  have h1 := length_popBlock_le x
  have h2 := length_popBlock_le (popBlock x).2.2
  dsimp [unpack6]; omega

theorem isPolyTime_pack4 : IsPolyTime pack4 := by
  unfold pack4
  exact isPolyTime_append_of
    (isPolyTime_append_of
      (isPolyTime_append_of
        (isPolyTime_comp' (isPolyTime_fst_of isPolyTime_fst) isPolyTime_delimit)
        (isPolyTime_comp' (isPolyTime_snd_of isPolyTime_fst) isPolyTime_delimit))
      (isPolyTime_comp' (isPolyTime_fst_of isPolyTime_snd) isPolyTime_delimit))
    (isPolyTime_snd_of isPolyTime_snd)

theorem isPolyTime_unpack4 : IsPolyTime unpack4 := by
  have h1 : IsPolyTime popBlock := isPolyTime_popBlock
  have h2 := isPolyTime_comp' (isPolyTime_snd_of (isPolyTime_snd_of h1)) isPolyTime_popBlock
  have h3 := isPolyTime_comp' (isPolyTime_snd_of (isPolyTime_snd_of h2)) isPolyTime_popBlock
  unfold unpack4
  exact isPolyTime_pair
    (isPolyTime_and (isPolyTime_and (isPolyTime_fst_of h1) (isPolyTime_fst_of h2)) (isPolyTime_fst_of h3))
    (isPolyTime_pair
      (isPolyTime_pair (isPolyTime_fst_of (isPolyTime_snd_of h1)) (isPolyTime_fst_of (isPolyTime_snd_of h2)))
      (isPolyTime_pair (isPolyTime_fst_of (isPolyTime_snd_of h3)) (isPolyTime_snd_of (isPolyTime_snd_of h3))))

theorem isPolyTime_pack5 : IsPolyTime pack5 := by
  unfold pack5
  exact isPolyTime_append_of
    (isPolyTime_append_of
      (isPolyTime_append_of
        (isPolyTime_append_of
          (isPolyTime_comp' (isPolyTime_fst_of isPolyTime_fst) isPolyTime_delimit)
          (isPolyTime_comp' (isPolyTime_snd_of isPolyTime_fst) isPolyTime_delimit))
        (isPolyTime_comp' (isPolyTime_fst_of isPolyTime_snd) isPolyTime_delimit))
      (isPolyTime_comp' (isPolyTime_fst_of (isPolyTime_snd_of isPolyTime_snd)) isPolyTime_delimit))
    (isPolyTime_snd_of (isPolyTime_snd_of isPolyTime_snd))

theorem isPolyTime_unpack5 : IsPolyTime unpack5 := by
  have h1 : IsPolyTime popBlock := isPolyTime_popBlock
  have h2 := isPolyTime_comp' (isPolyTime_snd_of (isPolyTime_snd_of h1)) isPolyTime_popBlock
  have h3 := isPolyTime_comp' (isPolyTime_snd_of (isPolyTime_snd_of h2)) isPolyTime_popBlock
  have h4 := isPolyTime_comp' (isPolyTime_snd_of (isPolyTime_snd_of h3)) isPolyTime_popBlock
  unfold unpack5
  exact isPolyTime_pair
    (isPolyTime_and (isPolyTime_and (isPolyTime_and (isPolyTime_fst_of h1) (isPolyTime_fst_of h2))
      (isPolyTime_fst_of h3)) (isPolyTime_fst_of h4))
    (isPolyTime_pair
      (isPolyTime_pair (isPolyTime_fst_of (isPolyTime_snd_of h1)) (isPolyTime_fst_of (isPolyTime_snd_of h2)))
      (isPolyTime_pair (isPolyTime_fst_of (isPolyTime_snd_of h3))
        (isPolyTime_pair (isPolyTime_fst_of (isPolyTime_snd_of h4)) (isPolyTime_snd_of (isPolyTime_snd_of h4)))))

theorem isPolyTime_pack6 : IsPolyTime pack6 := by
  unfold pack6
  exact isPolyTime_append_of
    (isPolyTime_append_of
      (isPolyTime_append_of
        (isPolyTime_append_of
          (isPolyTime_append_of
            (isPolyTime_comp' (isPolyTime_fst_of (isPolyTime_fst_of isPolyTime_fst)) isPolyTime_delimit)
            (isPolyTime_comp' (isPolyTime_snd_of (isPolyTime_fst_of isPolyTime_fst)) isPolyTime_delimit))
          (isPolyTime_comp' (isPolyTime_fst_of (isPolyTime_snd_of isPolyTime_fst)) isPolyTime_delimit))
        (isPolyTime_comp' (isPolyTime_snd_of (isPolyTime_snd_of isPolyTime_fst)) isPolyTime_delimit))
      (isPolyTime_comp' (isPolyTime_singleton (isPolyTime_fst_of isPolyTime_snd)) isPolyTime_delimit))
    (isPolyTime_snd_of isPolyTime_snd)

theorem isPolyTime_unpack6 : IsPolyTime unpack6 := by
  have h1 : IsPolyTime popBlock := isPolyTime_popBlock
  have h2 := isPolyTime_comp' (isPolyTime_snd_of (isPolyTime_snd_of h1)) isPolyTime_popBlock
  have h3 := isPolyTime_comp' (isPolyTime_snd_of (isPolyTime_snd_of h2)) isPolyTime_popBlock
  have h4 := isPolyTime_comp' (isPolyTime_snd_of (isPolyTime_snd_of h3)) isPolyTime_popBlock
  have h5 := isPolyTime_comp' (isPolyTime_snd_of (isPolyTime_snd_of h4)) isPolyTime_popBlock
  unfold unpack6
  exact isPolyTime_pair
    (isPolyTime_and (isPolyTime_and (isPolyTime_and (isPolyTime_and
      (isPolyTime_fst_of h1) (isPolyTime_fst_of h2))
      (isPolyTime_fst_of h3)) (isPolyTime_fst_of h4)) (isPolyTime_fst_of h5))
    (isPolyTime_pair
      (isPolyTime_pair
        (isPolyTime_pair (isPolyTime_fst_of (isPolyTime_snd_of h1)) (isPolyTime_fst_of (isPolyTime_snd_of h2)))
        (isPolyTime_pair (isPolyTime_fst_of (isPolyTime_snd_of h3)) (isPolyTime_fst_of (isPolyTime_snd_of h4))))
      (isPolyTime_pair
        (isPolyTime_headD_of (isPolyTime_fst_of (isPolyTime_snd_of h5)))
        (isPolyTime_snd_of (isPolyTime_snd_of h5))))

/- ### 2. List Comparison, Prefix, Splitting, Indexing, Replication, Unary Polynomials -/

private def lenEqStep (p : Bool × (Bool × List Bool) × Bool) : Bool × List Bool :=
  (p.2.1.1 && !p.2.1.2.isEmpty, p.2.1.2.tail)

def listLenEq (p : List Bool × List Bool) : Bool :=
  let st := listFold lenEqStep (false, (true, p.2), p.1)
  st.1 && st.2.isEmpty

private lemma listFold_lenEqStep_len (a : Bool) (ok : Bool) (rem bs : List Bool) :
    (listFold lenEqStep (a, (ok, rem), bs)).2.length ≤ rem.length := by
  induction bs generalizing ok rem with
  | nil => simp [listFold_nil]
  | cons b bs ih =>
      rw [listFold_cons]; dsimp only [lenEqStep]
      exact (ih _ rem.tail).trans (by simp)

private lemma listFold_lenEqStep_spec (a : Bool) (ok : Bool) (rem bs : List Bool) :
    ((listFold lenEqStep (a, (ok, rem), bs)).1 && (listFold lenEqStep (a, (ok, rem), bs)).2.isEmpty) =
      (ok && decide (bs.length = rem.length)) := by
  induction bs generalizing ok rem with
  | nil =>
      cases rem <;> cases ok <;> simp [listFold_nil]
  | cons b bs ih =>
      rw [listFold_cons]; dsimp only [lenEqStep]
      cases rem with
      | nil =>
          simp only [z7, Ð, Bool.and_false, Ζ]
          rw [ih]; simp
      | cons r rem =>
          simp only [Õ, Ó, zd, Φ]
          rw [ih]
          cases ok <;> simp

lemma listLenEq_iff (l₁ l₂ : List Bool) : listLenEq (l₁, l₂) = true ↔ l₁.length = l₂.length := by
  unfold listLenEq; rw [listFold_lenEqStep_spec]; simp

theorem isPolyTime_listLenEq : IsPolyTime listLenEq := by
  have hSt : IsPolyTime (fun p : Bool × (Bool × List Bool) × Bool => p.2.1) := isPolyTime_fst_of isPolyTime_snd
  have hstep : IsPolyTime lenEqStep := by
    unfold lenEqStep
    exact isPolyTime_pair
      (isPolyTime_and (isPolyTime_fst_of hSt) (isPolyTime_not_of (isPolyTime_isEmpty_of (isPolyTime_snd_of hSt))))
      (isPolyTime_tail_of (isPolyTime_snd_of hSt))
  have hfold : IsPolyTime (listFold lenEqStep) := by
    refine isPolyTime_listFold lenEqStep hstep (Υ + Χ 4) ?_
    intro a ⟨ok, rem⟩ bs pref _
    have hle := listFold_lenEqStep_len a ok rem pref
    rcases hst : listFold lenEqStep (a, (ok, rem), pref) with ⟨ok', rem'⟩
    rw [hst] at hle
    simp only [length_bitEncode_pair, length_bitEncode_bool, length_bitEncode_listBool, Ι, Η, Δ] at hle ⊢
    omega
  unfold listLenEq
  have hrun := isPolyTime_comp' (isPolyTime_pair (isPolyTime_const false)
    (isPolyTime_pair (isPolyTime_pair (isPolyTime_const true) isPolyTime_snd) isPolyTime_fst)) hfold
  exact isPolyTime_and (isPolyTime_fst_of hrun) (isPolyTime_isEmpty_of (isPolyTime_snd_of hrun))

private def isPrefStep (p : Bool × (Bool × List Bool) × Bool) : Bool × List Bool :=
  (p.2.1.1 && !p.2.1.2.isEmpty && (p.2.1.2.headD false == p.2.2), p.2.1.2.tail)

def listIsPrefix (p : List Bool × List Bool) : Bool :=
  (listFold isPrefStep (false, (true, p.2), p.1)).1

private lemma listFold_isPrefStep_len (a : Bool) (ok : Bool) (rem bs : List Bool) :
    (listFold isPrefStep (a, (ok, rem), bs)).2.length ≤ rem.length := by
  induction bs generalizing ok rem with
  | nil => simp [listFold_nil]
  | cons b bs ih =>
      rw [listFold_cons]; dsimp only [isPrefStep]
      exact (ih _ rem.tail).trans (by simp)

private lemma listFold_isPrefStep_spec (a : Bool) (ok : Bool) (rem bs : List Bool) :
    (listFold isPrefStep (a, (ok, rem), bs)).1 = true ↔ (ok = true ∧ bs <+: rem) := by
  induction bs generalizing ok rem with
  | nil => simp [listFold_nil]
  | cons b bs ih =>
      rw [listFold_cons]; dsimp only [isPrefStep]
      rw [ih]
      cases rem with
      | nil => simp
      | cons r rem =>
          simp only [Õ, Ó, zd, Î, Φ, Ø, beq_iff_eq, List.cons_prefix_cons]
          tauto

lemma listIsPrefix_iff (pref w : List Bool) : listIsPrefix (pref, w) = true ↔ pref <+: w := by
  unfold listIsPrefix; rw [listFold_isPrefStep_spec]; simp

theorem isPolyTime_listIsPrefix : IsPolyTime listIsPrefix := by
  have hSt : IsPolyTime (fun p : Bool × (Bool × List Bool) × Bool => p.2.1) := isPolyTime_fst_of isPolyTime_snd
  have hRem := isPolyTime_snd_of hSt
  have hstep : IsPolyTime isPrefStep := by
    unfold isPrefStep
    exact isPolyTime_pair
      (isPolyTime_and
        (isPolyTime_and (isPolyTime_fst_of hSt) (isPolyTime_not_of (isPolyTime_isEmpty_of hRem)))
        (isPolyTime_beq_bool (isPolyTime_headD_of hRem) (isPolyTime_snd_of isPolyTime_snd)))
      (isPolyTime_tail_of hRem)
  have hfold : IsPolyTime (listFold isPrefStep) := by
    refine isPolyTime_listFold isPrefStep hstep (Υ + Χ 4) ?_
    intro a ⟨ok, rem⟩ bs pref _
    have hle := listFold_isPrefStep_len a ok rem pref
    rcases hst : listFold isPrefStep (a, (ok, rem), pref) with ⟨ok', rem'⟩
    rw [hst] at hle
    simp only [length_bitEncode_pair, length_bitEncode_bool, length_bitEncode_listBool, Ι, Η, Δ] at hle ⊢
    omega
  unfold listIsPrefix
  exact isPolyTime_fst_of (isPolyTime_comp' (isPolyTime_pair (isPolyTime_const false)
    (isPolyTime_pair (isPolyTime_pair (isPolyTime_const true) isPolyTime_snd) isPolyTime_fst)) hfold)

private def takeDropStep (p : Bool × (List Bool × List Bool) × Bool) : List Bool × List Bool :=
  if p.2.1.2.isEmpty then p.2.1
  else (p.2.1.1 ++ [p.2.1.2.headD false], p.2.1.2.tail)

def takeDrop (p : List Bool × List Bool) : List Bool × List Bool :=
  listFold takeDropStep (false, ([], p.2), p.1)

private lemma listFold_takeDropStep_spec (a : Bool) (acc rem u : List Bool) :
    listFold takeDropStep (a, (acc, rem), u) = (acc ++ rem.take u.length, rem.drop u.length) := by
  induction u generalizing acc rem with
  | nil => simp [listFold_nil]
  | cons _ u ih =>
      rw [listFold_cons]; dsimp only [takeDropStep]
      cases rem with
      | nil => simp [ih]
      | cons r rem =>
          simp only [Õ, Β, ↓reduceIte, Î, Φ]
          rw [ih (acc ++ [r]) rem]
          simp [Â]

lemma takeDrop_eq (u l : List Bool) : takeDrop (u, l) = (l.take u.length, l.drop u.length) := by
  unfold takeDrop; rw [listFold_takeDropStep_spec]; simp

theorem isPolyTime_takeDrop : IsPolyTime takeDrop := by
  have hSt : IsPolyTime (fun p : Bool × (List Bool × List Bool) × Bool => p.2.1) := isPolyTime_fst_of isPolyTime_snd
  have hTaken := isPolyTime_fst_of hSt
  have hRem := isPolyTime_snd_of hSt
  have hstep : IsPolyTime takeDropStep := by
    unfold takeDropStep
    exact isPolyTime_cond (isPolyTime_isEmpty_of hRem) hSt
      (isPolyTime_pair (isPolyTime_snoc_of hTaken (isPolyTime_headD_of hRem)) (isPolyTime_tail_of hRem))
  have hfold : IsPolyTime (listFold takeDropStep) := by
    refine isPolyTime_listFold takeDropStep hstep (Χ 2 * Υ + Χ 2) ?_
    intro a ⟨acc, rem⟩ bs pref _
    rw [listFold_takeDropStep_spec]
    simp only [length_bitEncode_pair, length_bitEncode_bool, length_bitEncode_listBool, Ε, List.length_take, x0, Ι, Á, Δ, Η]
    omega
  unfold takeDrop
  exact isPolyTime_comp' (isPolyTime_pair (isPolyTime_const false)
    (isPolyTime_pair (isPolyTime_pair (isPolyTime_const ([] : List Bool)) isPolyTime_snd) isPolyTime_fst)) hfold

private def getDCountStep (p : Bool × List Bool × Bool) : List Bool :=
  if p.2.2 then p.2.1.tail else p.2.1

def getDCount (p : List Bool × List Bool) : Bool :=
  (listFold getDCountStep (false, p.1, p.2)).headD false

private lemma listFold_getDCountStep_eq (a : Bool) (w u : List Bool) :
    listFold getDCountStep (a, w, u) = w.drop (u.count true) := by
  induction u generalizing w with
  | nil => simp [listFold_nil]
  | cons b u ih =>
      rw [listFold_cons]; dsimp only [getDCountStep]
      rw [ih]
      cases b with
      | false => simp
      | true => simp [List.drop_tail]

lemma drop_headD_eq_getD (w : List Bool) (k : ℕ) : (w.drop k).headD false = w.getD k false := by
  induction w generalizing k with
  | nil => simp
  | cons x w ih =>
      cases k with
      | zero => simp
      | succ k => simp

lemma getDCount_eq (w u : List Bool) : getDCount (w, u) = w.getD (u.count true) false := by
  unfold getDCount; rw [listFold_getDCountStep_eq, drop_headD_eq_getD]

theorem isPolyTime_getDCount : IsPolyTime getDCount := by
  have hW : IsPolyTime (fun p : Bool × List Bool × Bool => p.2.1) := isPolyTime_fst_of isPolyTime_snd
  have hB : IsPolyTime (fun p : Bool × List Bool × Bool => p.2.2) := isPolyTime_snd_of isPolyTime_snd
  have hstep : IsPolyTime getDCountStep := by
    unfold getDCountStep; exact isPolyTime_cond hB (isPolyTime_tail_of hW) hW
  have hfold : IsPolyTime (listFold getDCountStep) := by
    refine isPolyTime_listFold getDCountStep hstep Υ ?_
    intro a w bs pref _
    rw [listFold_getDCountStep_eq]
    simp only [length_bitEncode_pair, length_bitEncode_bool, length_bitEncode_listBool, x0, Η]
    omega
  unfold getDCount
  exact isPolyTime_headD_of (isPolyTime_comp'
    (isPolyTime_pair (isPolyTime_const false) isPolyTime_id) hfold)

private def repStep (c : Bool) (p : Bool × List Bool × Bool) : List Bool := c :: p.2.1

def mapConstList (c : Bool) (l : List Bool) : List Bool :=
  listFold (repStep c) (false, [], l)

private lemma listFold_repStep (c a : Bool) (acc l : List Bool) :
    listFold (repStep c) (a, acc, l) = Ξ l.length c ++ acc := by
  induction l generalizing acc with
  | nil => simp [listFold_nil]
  | cons _ l ih =>
      rw [listFold_cons]; dsimp only [repStep]
      rw [ih (c :: acc), Ο, zn]
      simp [Â]

lemma mapConstList_eq (c : Bool) (l : List Bool) : mapConstList c l = Ξ l.length c := by
  unfold mapConstList; rw [listFold_repStep]; simp

theorem isPolyTime_mapConstList (c : Bool) : IsPolyTime (mapConstList c) := by
  have hstep : IsPolyTime (repStep c) :=
    isPolyTime_cons_of (isPolyTime_const c) (isPolyTime_fst_of isPolyTime_snd)
  have hfold : IsPolyTime (listFold (repStep c)) := by
    refine isPolyTime_listFold (repStep c) hstep Υ ?_
    intro a st bs pref hp
    have hplen := prefix_length_le hp
    rw [listFold_repStep]
    simp only [length_bitEncode_pair, length_bitEncode_bool, length_bitEncode_listBool, Ε, À, Η]
    omega
  unfold mapConstList
  exact isPolyTime_comp' (isPolyTime_pair (isPolyTime_const false)
    (isPolyTime_pair (isPolyTime_const ([] : List Bool)) isPolyTime_id)) hfold

private def unaryMulStep (p : List Bool × List Bool × Bool) : List Bool := p.2.1 ++ p.1

def unaryMul (p : List Bool × List Bool) : List Bool :=
  listFold unaryMulStep (p.2, [], p.1)

private lemma length_listFold_unaryMulStep (v acc u : List Bool) :
    (listFold unaryMulStep (v, acc, u)).length = acc.length + u.length * v.length := by
  induction u generalizing acc with
  | nil => simp [listFold_nil]
  | cons _ u ih =>
      rw [listFold_cons]; dsimp only [unaryMulStep]
      rw [ih (acc ++ v)]
      simp only [Ε, Ο, zj, zi]; omega

lemma length_unaryMul (u v : List Bool) : (unaryMul (u, v)).length = u.length * v.length := by
  unfold unaryMul; rw [length_listFold_unaryMulStep]; simp

lemma unaryMul_eq_replicate (u v : List Bool) (hv : v = Ξ v.length true) :
    unaryMul (u, v) = Ξ (u.length * v.length) true := by
  have haux : ∀ acc k, acc = Ξ k true →
      listFold unaryMulStep (v, acc, u) = Ξ (k + u.length * v.length) true := by
    induction u with
    | nil => intro acc k h; simp [listFold_nil, h]
    | cons _ u ih =>
        intro acc k h
        rw [listFold_cons]; dsimp only [unaryMulStep]
        rw [ih (acc ++ v) (k + v.length) (by rw [h, zr]; conv_lhs => rw [hv])]
        congr 1; rw [Ο, zj, zi]; omega
  simpa [unaryMul] using haux [] 0 rfl

theorem isPolyTime_unaryMul : IsPolyTime unaryMul := by
  have hstep : IsPolyTime unaryMulStep :=
    isPolyTime_append_of (isPolyTime_fst_of isPolyTime_snd) isPolyTime_fst
  have hfold : IsPolyTime (listFold unaryMulStep) := by
    refine isPolyTime_listFold unaryMulStep hstep (Υ + Υ * Υ) ?_
    intro v st bs pref hp
    have hplen := prefix_length_le hp
    rw [length_bitEncode_listBool, length_listFold_unaryMulStep]
    have hN : (bitEncode (v, st, bs)).length ≥ 3 * v.length + 3 * st.length + 3 * bs.length := by
      simp only [length_bitEncode_pair, length_bitEncode_listBool]; omega
    have hmul : pref.length * v.length ≤ bs.length * v.length := zm _ hplen
    have hsq : 3 * (bs.length * v.length) ≤ (bitEncode (v, st, bs)).length * (bitEncode (v, st, bs)).length := by
      have h1 : bs.length ≤ (bitEncode (v, st, bs)).length := by omega
      have h2 : 3 * v.length ≤ (bitEncode (v, st, bs)).length := by omega
      calc 3 * (bs.length * v.length) = bs.length * (3 * v.length) := by ring
        _ ≤ _ := Þ h1 h2
    simp only [Ι, Á, Η]
    omega
  unfold unaryMul
  exact isPolyTime_comp' (isPolyTime_pair isPolyTime_snd
    (isPolyTime_pair (isPolyTime_const ([] : List Bool)) isPolyTime_fst)) hfold

/-- For any fixed polynomial `p : Polynomial ℕ`, `u ↦ List.replicate (p.eval u.length) true` is poly-time. -/
theorem isPolyTime_unaryPoly (p : Polynomial ℕ) :
    IsPolyTime (fun u : List Bool => Ξ (p.eval u.length) true) := by
  induction p using ze with
  | add p q ihp ihq =>
      have heq : (fun u : List Bool => Ξ ((p + q).eval u.length) true) =
          (fun u : List Bool => Ξ (p.eval u.length) true ++ Ξ (q.eval u.length) true) := by
        funext u; rw [Ι, zr]
      rw [heq]; exact isPolyTime_append_of ihp ihq
  | monomial d c =>
      have hpow : ∀ k : ℕ, IsPolyTime (fun u : List Bool => Ξ (u.length ^ k) true) := by
        intro k; induction k with
        | zero => simpa using isPolyTime_const [true]
        | succ k ihk =>
            have heq : (fun u : List Bool => Ξ (u.length ^ (k + 1)) true) =
                (fun u : List Bool => unaryMul (mapConstList true u, Ξ (u.length ^ k) true)) := by
              funext u
              rw [unaryMul_eq_replicate _ _ (by simp), mapConstList_eq, À, À, pow_succ']
            rw [heq]
            exact isPolyTime_comp' (isPolyTime_pair (isPolyTime_mapConstList true) ihk) isPolyTime_unaryMul
      have heq : (fun u : List Bool => Ξ ((Polynomial.monomial d c).eval u.length) true) =
          (fun u : List Bool => unaryMul (Ξ c true, Ξ (u.length ^ d) true)) := by
        funext u
        rw [zf, unaryMul_eq_replicate _ _ (by simp), À, À]
      rw [heq]
      exact isPolyTime_comp' (isPolyTime_pair (isPolyTime_const (Ξ c true)) (hpow d)) isPolyTime_unaryMul

/- ### 3. Fixed-Width Little-Endian Bit Arithmetic -/

/-- Little-endian binary value of a bitstring (no implicit trailing 1). -/
def bitsToNat : List Bool → ℕ
  | [] => 0
  | b :: l => (if b then 1 else 0) + 2 * bitsToNat l

lemma bitsToNat_lt_two_pow (l : List Bool) : bitsToNat l < 2 ^ l.length := by
  induction l with
  | nil => simp [bitsToNat]
  | cons b l ih => cases b <;> simp [bitsToNat, pow_succ] <;> omega

lemma testBit_bitsToNat (l : List Bool) (k : ℕ) :
    Ï (bitsToNat l) k = l.getD k false := by
  induction l generalizing k with
  | nil => simp [bitsToNat]
  | cons b l ih =>
      cases k with
      | zero => cases b <;> simp [bitsToNat, zx]
      | succ k =>
          rw [bitsToNat, zy]
          have hdiv : ((if b then 1 else 0) + 2 * bitsToNat l) / 2 = bitsToNat l := by
            cases b
            · simp
            · simp; omega
          rw [hdiv, ih]; rfl

lemma ofFn_testBit_bitsToNat (l : List Bool) :
    Ö (fun k : Fin l.length => Ï (bitsToNat l) k.val) = l := by
  apply z8 (by simp)
  intro i _ hi
  simp only [List.getElem_ofFn, testBit_bitsToNat, Α,
    List.getElem?_eq_getElem hi, Μ]

lemma bitsToNat_replicate_false (n : ℕ) : bitsToNat (Ξ n false) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, bitsToNat, ih]

/-- Convert `j < 2 ^ n` to its fixed-width `n`-bit little-endian representation. -/
def natToBits (n j : ℕ) : List Bool := Ö fun k : Fin n => Ï j k.val

lemma length_natToBits (n j : ℕ) : (natToBits n j).length = n := by simp [natToBits]

lemma bitsToNat_natToBits {n j : ℕ} (hj : j < 2 ^ n) : bitsToNat (natToBits n j) = j := by
  induction n generalizing j with
  | zero =>
      have : j = 0 := by simp at hj; omega
      subst this; rfl
  | succ n ih =>
      have hcons : natToBits (n + 1) j = Ï j 0 :: natToBits n (j / 2) := by
        apply z8 (by simp [natToBits])
        intro i hi _
        cases i with
        | zero => simp [natToBits]
        | succ i => simp [natToBits, zy]
      rw [hcons, bitsToNat, ih (by rw [pow_succ'] at hj; omega)]
      rw [zx]
      by_cases hmod : j % 2 = 1
      · simp [hmod]; omega
      · simp [hmod]; omega

lemma natToBits_bitsToNat (l : List Bool) : natToBits l.length (bitsToNat l) = l :=
  ofFn_testBit_bitsToNat l

lemma bitsToNat_encodePosNum (p : PosNum) : bitsToNat (Computability.encodePosNum p) = (p : ℕ) := by
  induction p with
  | one => rfl
  | bit0 p ih =>
      simp only [Computability.encodePosNum, bitsToNat, Β, ↓reduceIte, zero_add, ih]
      rw [PosNum.cast_bit0]; ring
  | bit1 p ih =>
      simp only [Computability.encodePosNum, bitsToNat, ↓reduceIte, ih]
      rw [PosNum.cast_bit1]; ring

lemma bitsToNat_encodeNat (n : ℕ) : bitsToNat (Computability.encodeNat n) = n := by
  unfold Computability.encodeNat
  cases hn : (n : Num) with
  | zero =>
      have : n = 0 := by
        have := congrArg (fun x : Num => (x : ℕ)) hn
        simpa using this
      subst this; rfl
  | pos p =>
      have hval : (p : ℕ) = n := by
        have := congrArg (fun x : Num => (x : ℕ)) hn
        simpa using this.symm
      simpa [Computability.encodeNum, bitsToNat_encodePosNum] using hval

/- `incBits`: fixed-width little-endian increment -/
private def incStep (p : Bool × (Bool × List Bool) × Bool) : Bool × List Bool :=
  if p.2.1.1 then (p.2.2, p.2.1.2 ++ [!p.2.2]) else (false, p.2.1.2 ++ [p.2.2])

def incBits (l : List Bool) : List Bool :=
  (listFold incStep (false, (true, []), l)).2

private lemma listFold_incStep_spec (a : Bool) (c : Bool) (acc l : List Bool) :
    let r := listFold incStep (a, (c, acc), l)
    r.2.length = acc.length + l.length ∧
    ∃ tail, r.2 = acc ++ tail ∧ tail.length = l.length ∧
      bitsToNat tail + (if r.1 then 2 ^ l.length else 0) = bitsToNat l + (if c then 1 else 0) := by
  induction l generalizing c acc with
  | nil =>
      refine ⟨by simp [listFold_nil], [], by simp [listFold_nil], rfl, ?_⟩
      cases c <;> simp [listFold_nil, bitsToNat]
  | cons b l ih =>
      rw [listFold_cons]; dsimp only [incStep]
      cases c with
      | false =>
          simp only [Β, ↓reduceIte]
          rcases ih false (acc ++ [b]) with ⟨hlen, tail, htail, htlen, hval⟩
          refine ⟨by rw [hlen]; simp; omega, b :: tail, by rw [htail]; simp [Â],
            by simp [htlen], ?_⟩
          cases h1 : (listFold incStep (a, (false, acc ++ [b]), l)).1 <;>
            cases b <;>
            simp only [h1, bitsToNat, Ο, pow_succ', Β, ↓reduceIte] at hval ⊢ <;>
            omega
      | true =>
          simp only [↓reduceIte]
          rcases ih b (acc ++ [!b]) with ⟨hlen, tail, htail, htlen, hval⟩
          refine ⟨by rw [hlen]; simp; omega, (!b) :: tail, by rw [htail]; simp [Â],
            by simp [htlen], ?_⟩
          cases b <;>
          · simp only [Ó, Ð] at hval ⊢
            cases h1 : (listFold incStep (a, (_, acc ++ _), l)).1 <;>
            simp only [h1, bitsToNat, Ο, pow_succ', Β, ↓reduceIte] at hval ⊢ <;>
            omega

lemma length_incBits (l : List Bool) : (incBits l).length = l.length := by
  have h := (listFold_incStep_spec false true [] l).1
  simpa [incBits] using h

lemma bitsToNat_incBits {l : List Bool} (hlt : bitsToNat l + 1 < 2 ^ l.length) :
    bitsToNat (incBits l) = bitsToNat l + 1 := by
  rcases (listFold_incStep_spec false true [] l).2 with ⟨tail, htail, _, hval⟩
  have heq : incBits l = tail := by simpa [incBits] using htail
  rw [heq]
  cases hc : (listFold incStep (false, (true, []), l)).1
  · simp [hc] at hval; exact hval
  · simp [hc] at hval; omega

theorem isPolyTime_incBits : IsPolyTime incBits := by
  have hSt : IsPolyTime (fun p : Bool × (Bool × List Bool) × Bool => p.2.1) := isPolyTime_fst_of isPolyTime_snd
  have hC := isPolyTime_fst_of hSt
  have hOut := isPolyTime_snd_of hSt
  have hB : IsPolyTime (fun p : Bool × (Bool × List Bool) × Bool => p.2.2) := isPolyTime_snd_of isPolyTime_snd
  have hstep : IsPolyTime incStep := by
    unfold incStep
    exact isPolyTime_cond hC
      (isPolyTime_pair hB (isPolyTime_snoc_of hOut (isPolyTime_not_of hB)))
      (isPolyTime_pair (isPolyTime_const false) (isPolyTime_snoc_of hOut hB))
  have hfold : IsPolyTime (listFold incStep) := by
    refine isPolyTime_listFold incStep hstep (Υ + Χ 4) ?_
    intro a ⟨c, acc⟩ bs pref hp
    have hplen := prefix_length_le hp
    have hlen := (listFold_incStep_spec a c acc pref).1
    rcases hst : listFold incStep (a, (c, acc), pref) with ⟨c', out'⟩
    rw [hst] at hlen
    simp only [length_bitEncode_pair, length_bitEncode_bool, length_bitEncode_listBool, Ι, Η, Δ] at hlen ⊢
    omega
  unfold incBits
  exact isPolyTime_snd_of (isPolyTime_comp' (isPolyTime_pair (isPolyTime_const false)
    (isPolyTime_pair (isPolyTime_const (true, ([] : List Bool))) isPolyTime_id)) hfold)

/- `decBits`: fixed-width little-endian decrement returning `(underflow, out)` -/
private def decStep (p : Bool × (Bool × List Bool) × Bool) : Bool × List Bool :=
  if p.2.1.1 then (!p.2.2, p.2.1.2 ++ [!p.2.2]) else (false, p.2.1.2 ++ [p.2.2])

def decBits (l : List Bool) : Bool × List Bool :=
  listFold decStep (false, (true, []), l)

private lemma listFold_decStep_spec (a : Bool) (bor : Bool) (acc l : List Bool) :
    let r := listFold decStep (a, (bor, acc), l)
    r.2.length = acc.length + l.length ∧
    ∃ tail, r.2 = acc ++ tail ∧ tail.length = l.length ∧
      bitsToNat tail + (if bor then 1 else 0) = bitsToNat l + (if r.1 then 2 ^ l.length else 0) := by
  induction l generalizing bor acc with
  | nil =>
      refine ⟨by simp [listFold_nil], [], by simp [listFold_nil], rfl, ?_⟩
      cases bor <;> simp [listFold_nil, bitsToNat]
  | cons b l ih =>
      rw [listFold_cons]; dsimp only [decStep]
      cases bor with
      | false =>
          simp only [Β, ↓reduceIte]
          rcases ih false (acc ++ [b]) with ⟨hlen, tail, htail, htlen, hval⟩
          refine ⟨by rw [hlen]; simp; omega, b :: tail, by rw [htail]; simp [Â],
            by simp [htlen], ?_⟩
          cases h1 : (listFold decStep (a, (false, acc ++ [b]), l)).1 <;>
            cases b <;>
            simp only [h1, bitsToNat, Ο, pow_succ', Β, ↓reduceIte] at hval ⊢ <;>
            omega
      | true =>
          simp only [↓reduceIte]
          rcases ih (!b) (acc ++ [!b]) with ⟨hlen, tail, htail, htlen, hval⟩
          refine ⟨by rw [hlen]; simp; omega, (!b) :: tail, by rw [htail]; simp [Â],
            by simp [htlen], ?_⟩
          cases b <;>
          · simp only [Ó, Ð] at hval ⊢
            cases h1 : (listFold decStep (a, (_, acc ++ _), l)).1 <;>
            simp only [h1, bitsToNat, Ο, pow_succ', Β, ↓reduceIte] at hval ⊢ <;>
            omega

lemma decBits_spec (l : List Bool) :
    (decBits l).2.length = l.length ∧
    ((bitsToNat l = 0 → (decBits l).1 = true) ∧
     (bitsToNat l > 0 → (decBits l).1 = false ∧ bitsToNat (decBits l).2 + 1 = bitsToNat l)) := by
  have h1 := (listFold_decStep_spec false true [] l).1
  rcases (listFold_decStep_spec false true [] l).2 with ⟨tail, htail, htlen, hval⟩
  have htail' : (decBits l).2 = tail := by simpa [decBits] using htail
  have hlt := bitsToNat_lt_two_pow tail
  rw [htlen] at hlt
  refine ⟨by simpa [decBits] using h1, ?_, ?_⟩
  · intro hz
    cases hu : (decBits l).1
    · change (listFold decStep (false, (true, []), l)).1 = false at hu
      simp [hu, hz] at hval
    · rfl
  · intro hpos
    cases hu : (decBits l).1
    · refine ⟨rfl, ?_⟩
      change (listFold decStep (false, (true, []), l)).1 = false at hu
      rw [htail']; simp [hu] at hval; omega
    · change (listFold decStep (false, (true, []), l)).1 = true at hu
      simp [hu] at hval
      have := bitsToNat_lt_two_pow l
      omega

theorem isPolyTime_decBits : IsPolyTime decBits := by
  have hSt : IsPolyTime (fun p : Bool × (Bool × List Bool) × Bool => p.2.1) := isPolyTime_fst_of isPolyTime_snd
  have hC := isPolyTime_fst_of hSt
  have hOut := isPolyTime_snd_of hSt
  have hB : IsPolyTime (fun p : Bool × (Bool × List Bool) × Bool => p.2.2) := isPolyTime_snd_of isPolyTime_snd
  have hstep : IsPolyTime decStep := by
    unfold decStep
    exact isPolyTime_cond hC
      (isPolyTime_pair (isPolyTime_not_of hB) (isPolyTime_snoc_of hOut (isPolyTime_not_of hB)))
      (isPolyTime_pair (isPolyTime_const false) (isPolyTime_snoc_of hOut hB))
  have hfold : IsPolyTime (listFold decStep) := by
    refine isPolyTime_listFold decStep hstep (Υ + Χ 4) ?_
    intro a ⟨c, acc⟩ bs pref hp
    have hplen := prefix_length_le hp
    have hlen := (listFold_decStep_spec a c acc pref).1
    rcases hst : listFold decStep (a, (c, acc), pref) with ⟨c', out'⟩
    rw [hst] at hlen
    simp only [length_bitEncode_pair, length_bitEncode_bool, length_bitEncode_listBool, Ι, Η, Δ] at hlen ⊢
    omega
  unfold decBits
  exact isPolyTime_comp' (isPolyTime_pair (isPolyTime_const false)
    (isPolyTime_pair (isPolyTime_const (true, ([] : List Bool))) isPolyTime_id)) hfold

/- `allFalse`: checks if `bitsToNat l = 0` -/
private def allFalseStep (p : Bool × Bool × Bool) : Bool := p.2.1 && !p.2.2

def allFalse (l : List Bool) : Bool :=
  listFold allFalseStep (false, true, l)

private lemma listFold_allFalseStep (a ok : Bool) (l : List Bool) :
    listFold allFalseStep (a, ok, l) = true ↔ (ok = true ∧ bitsToNat l = 0) := by
  induction l generalizing ok with
  | nil => simp [listFold_nil, bitsToNat]
  | cons b l ih =>
      rw [listFold_cons]; dsimp only [allFalseStep]
      rw [ih]; cases b <;> cases ok <;> simp [bitsToNat]

lemma allFalse_iff (l : List Bool) : allFalse l = true ↔ bitsToNat l = 0 := by
  unfold allFalse; rw [listFold_allFalseStep]; simp

theorem isPolyTime_allFalse : IsPolyTime allFalse := by
  have hstep : IsPolyTime allFalseStep :=
    isPolyTime_and (isPolyTime_fst_of isPolyTime_snd)
      (isPolyTime_not_of (isPolyTime_snd_of isPolyTime_snd))
  have hfold : IsPolyTime (listFold allFalseStep) := by
    refine isPolyTime_listFold allFalseStep hstep (Χ 1) ?_
    intro a st bs pref _; simp [length_bitEncode_bool]
  unfold allFalse
  exact isPolyTime_comp' (isPolyTime_pair (isPolyTime_const false)
    (isPolyTime_pair (isPolyTime_const true) isPolyTime_id)) hfold

/- `ltBits`: single-pass little-endian `<` comparison on equal-length bitstrings -/
private def ltStep (p : Bool × (Bool × List Bool) × Bool) : Bool × List Bool :=
  let yb := p.2.1.2.headD false
  (if p.2.2 == yb then p.2.1.1 else yb, p.2.1.2.tail)

def ltBits (p : List Bool × List Bool) : Bool :=
  (listFold ltStep (false, (false, p.2), p.1)).1

private lemma listFold_ltStep_len (a acc : Bool) (y x : List Bool) :
    (listFold ltStep (a, (acc, y), x)).2.length ≤ y.length := by
  induction x generalizing acc y with
  | nil => simp [listFold_nil]
  | cons b x ih =>
      rw [listFold_cons]; dsimp only [ltStep]
      exact (ih _ y.tail).trans (by simp)

private lemma listFold_ltStep_spec (a acc : Bool) (x y : List Bool) (hlen : x.length = y.length) :
    (listFold ltStep (a, (acc, y), x)).1 = true ↔
      (bitsToNat x < bitsToNat y ∨ (bitsToNat x = bitsToNat y ∧ acc = true)) := by
  induction x generalizing acc y with
  | nil =>
      cases y with
      | nil => simp [listFold_nil, bitsToNat]
      | cons _ _ => simp at hlen
  | cons bx x ih =>
      cases y with
      | nil => simp at hlen
      | cons by_ y =>
          simp only [Ο, Nat.add_right_cancel_iff] at hlen
          rw [listFold_cons]; dsimp only [ltStep]
          simp only [Î, Φ]
          rw [ih _ y hlen]
          cases bx <;> cases by_ <;> simp [bitsToNat] <;> omega

lemma ltBits_iff {x y : List Bool} (hlen : x.length = y.length) :
    ltBits (x, y) = true ↔ bitsToNat x < bitsToNat y := by
  unfold ltBits; rw [listFold_ltStep_spec false false x y hlen]; simp

theorem isPolyTime_ltBits : IsPolyTime ltBits := by
  have hSt : IsPolyTime (fun p : Bool × (Bool × List Bool) × Bool => p.2.1) := isPolyTime_fst_of isPolyTime_snd
  have hAcc := isPolyTime_fst_of hSt
  have hY := isPolyTime_snd_of hSt
  have hB : IsPolyTime (fun p : Bool × (Bool × List Bool) × Bool => p.2.2) := isPolyTime_snd_of isPolyTime_snd
  have hYb := isPolyTime_headD_of hY
  have hstep : IsPolyTime ltStep := by
    unfold ltStep
    exact isPolyTime_pair (isPolyTime_cond (isPolyTime_beq_bool hB hYb) hAcc hYb)
      (isPolyTime_tail_of hY)
  have hfold : IsPolyTime (listFold ltStep) := by
    refine isPolyTime_listFold ltStep hstep (Υ + Χ 4) ?_
    intro a ⟨acc, y⟩ bs pref _
    have hle := listFold_ltStep_len a acc y pref
    rcases hst : listFold ltStep (a, (acc, y), pref) with ⟨acc', y'⟩
    rw [hst] at hle
    simp only [length_bitEncode_pair, length_bitEncode_bool, length_bitEncode_listBool, Ι, Η, Δ] at hle ⊢
    omega
  unfold ltBits
  exact isPolyTime_fst_of (isPolyTime_comp' (isPolyTime_pair (isPolyTime_const false)
    (isPolyTime_pair (isPolyTime_pair (isPolyTime_const false) isPolyTime_snd) isPolyTime_fst)) hfold)

/- `halfList`: drop every other bit (`|halfList l| = |l| / 2`) -/
private def halfStep (p : Bool × (Bool × List Bool) × Bool) : Bool × List Bool :=
  if p.2.1.1 then (false, p.2.1.2 ++ [p.2.2]) else (true, p.2.1.2)

def halfList (l : List Bool) : List Bool :=
  (listFold halfStep (false, (false, []), l)).2

private lemma length_listFold_halfStep (a keep : Bool) (acc l : List Bool) :
    (listFold halfStep (a, (keep, acc), l)).2.length =
      acc.length + (l.length + (if keep then 1 else 0)) / 2 := by
  induction l generalizing keep acc with
  | nil => cases keep <;> simp [listFold_nil]
  | cons b l ih =>
      rw [listFold_cons]; dsimp only [halfStep]
      cases keep with
      | false =>
          simp only [Β, ↓reduceIte, ih true acc, Ο]
      | true =>
          simp only [↓reduceIte, ih false (acc ++ [b]), Ε, Ο, È, Β]
          omega

lemma length_halfList (l : List Bool) : (halfList l).length = l.length / 2 := by
  unfold halfList; rw [length_listFold_halfStep]; simp

theorem isPolyTime_halfList : IsPolyTime halfList := by
  have hSt : IsPolyTime (fun p : Bool × (Bool × List Bool) × Bool => p.2.1) := isPolyTime_fst_of isPolyTime_snd
  have hK := isPolyTime_fst_of hSt
  have hOut := isPolyTime_snd_of hSt
  have hB : IsPolyTime (fun p : Bool × (Bool × List Bool) × Bool => p.2.2) := isPolyTime_snd_of isPolyTime_snd
  have hstep : IsPolyTime halfStep := by
    unfold halfStep
    exact isPolyTime_cond hK
      (isPolyTime_pair (isPolyTime_const false) (isPolyTime_snoc_of hOut hB))
      (isPolyTime_pair (isPolyTime_const true) hOut)
  have hfold : IsPolyTime (listFold halfStep) := by
    refine isPolyTime_listFold halfStep hstep (Υ + Χ 4) ?_
    intro a ⟨k, acc⟩ bs pref hp
    have hplen := prefix_length_le hp
    have hlen := length_listFold_halfStep a k acc pref
    rcases hst : listFold halfStep (a, (k, acc), pref) with ⟨k', out'⟩
    rw [hst] at hlen
    simp only [length_bitEncode_pair, length_bitEncode_bool, length_bitEncode_listBool, Ι, Η, Δ] at hlen ⊢
    cases k <;> simp at hlen <;> omega
  unfold halfList
  exact isPolyTime_snd_of (isPolyTime_comp' (isPolyTime_pair (isPolyTime_const false)
    (isPolyTime_pair (isPolyTime_const (false, ([] : List Bool))) isPolyTime_id)) hfold)

/- `natToUnaryCapped`: convert `n` to unary up to `budget.length`, returning `(n ≤ budget.length, uN)` -/
private def decToUnaryStep (p : Bool × (List Bool × List Bool) × Bool) : List Bool × List Bool :=
  let r := decBits p.2.1.1
  if r.1 then p.2.1 else (r.2, true :: p.2.1.2)

def natToUnaryCapped (p : ℕ × List Bool) : Bool × List Bool :=
  let st := listFold decToUnaryStep (false, (Computability.encodeNat p.1, []), p.2)
  (allFalse st.1, st.2)

private lemma listFold_decToUnaryStep_spec (a : Bool) (nBits uN budget : List Bool) :
    let r := listFold decToUnaryStep (a, (nBits, uN), budget)
    r.1.length = nBits.length ∧
    r.2.length ≤ uN.length + budget.length ∧
    bitsToNat r.1 = bitsToNat nBits - budget.length ∧
    (bitsToNat nBits ≤ budget.length → r.2 = Ξ (bitsToNat nBits) true ++ uN) := by
  induction budget generalizing nBits uN with
  | nil =>
      refine ⟨rfl, by simp [listFold_nil], by simp [listFold_nil], ?_⟩
      intro h; simp only [È] at h; have : bitsToNat nBits = 0 := by omega
      simp [listFold_nil, this]
  | cons _ budget ih =>
      rw [listFold_cons]; dsimp only [decToUnaryStep]
      rcases decBits_spec nBits with ⟨hdlen, hzero, hpos⟩
      by_cases hz : bitsToNat nBits = 0
      · have htrue : (decBits nBits).1 = true := hzero hz
        simp only [htrue, ↓reduceIte]
        rcases ih nBits uN with ⟨h1, h2, h3, h4⟩
        refine ⟨h1, by simp only [Ο]; omega, by rw [h3, hz]; simp, ?_⟩
        intro _; rw [h4 (by omega), hz]
      · have hgt : bitsToNat nBits > 0 := zq hz
        rcases hpos hgt with ⟨hfalse, hval⟩
        simp only [hfalse, Β, ↓reduceIte]
        rcases ih (decBits nBits).2 (true :: uN) with ⟨h1, h2, h3, h4⟩
        refine ⟨by rw [h1, hdlen], by simp only [Ο] at h2 ⊢; omega,
          by rw [h3]; simp only [Ο]; omega, ?_⟩
        intro hle
        rw [Ο] at hle
        have hle' : bitsToNat (decBits nBits).2 ≤ budget.length := by omega
        rw [h4 hle']
        have hrep : Ξ (bitsToNat (decBits nBits).2) true ++ true :: uN = Ξ (bitsToNat nBits) true ++ uN := by
          rw [← hval, zn]; simp [Â]
        exact hrep

lemma natToUnaryCapped_iff (n : ℕ) (budget : List Bool) :
    (natToUnaryCapped (n, budget)).1 = true ↔ n ≤ budget.length := by
  unfold natToUnaryCapped
  rw [allFalse_iff]
  have h := (listFold_decToUnaryStep_spec false (Computability.encodeNat n) [] budget).2.2.1
  rw [h, bitsToNat_encodeNat]; omega

lemma natToUnaryCapped_val {n : ℕ} {budget : List Bool} (h : n ≤ budget.length) :
    (natToUnaryCapped (n, budget)).2 = Ξ n true := by
  unfold natToUnaryCapped
  have h4 := (listFold_decToUnaryStep_spec false (Computability.encodeNat n) [] budget).2.2.2
  rw [bitsToNat_encodeNat] at h4
  simpa using h4 h

theorem isPolyTime_natToUnaryCapped : IsPolyTime natToUnaryCapped := by
  have hSt : IsPolyTime (fun p : Bool × (List Bool × List Bool) × Bool => p.2.1) := isPolyTime_fst_of isPolyTime_snd
  have hNB := isPolyTime_fst_of hSt
  have hUN := isPolyTime_snd_of hSt
  have hDec := isPolyTime_comp' hNB isPolyTime_decBits
  have hstep : IsPolyTime decToUnaryStep := by
    unfold decToUnaryStep
    exact isPolyTime_cond (isPolyTime_fst_of hDec) hSt
      (isPolyTime_pair (isPolyTime_snd_of hDec) (isPolyTime_cons_of (isPolyTime_const true) hUN))
  have hfold : IsPolyTime (listFold decToUnaryStep) := by
    refine isPolyTime_listFold decToUnaryStep hstep (Χ 2 * Υ + Χ 4) ?_
    intro a ⟨nB, uN⟩ bs pref hp
    have hplen := prefix_length_le hp
    have hspec := listFold_decToUnaryStep_spec a nB uN pref
    rcases hst : listFold decToUnaryStep (a, (nB, uN), pref) with ⟨nB', uN'⟩
    rw [hst] at hspec
    simp only [length_bitEncode_pair, length_bitEncode_bool, length_bitEncode_listBool, Ι, Á, Δ, Η] at hspec ⊢
    omega
  unfold natToUnaryCapped
  have hrun := isPolyTime_comp' (isPolyTime_pair (isPolyTime_const false)
    (isPolyTime_pair (isPolyTime_pair (isPolyTime_comp' isPolyTime_fst isPolyTime_encodeNat)
      (isPolyTime_const ([] : List Bool))) isPolyTime_snd)) hfold
  exact isPolyTime_pair (isPolyTime_comp' (isPolyTime_fst_of hrun) isPolyTime_allFalse) (isPolyTime_snd_of hrun)

end DerivedOps

/- ## Section 4: NAND Circuit Normalization & Fixed-Length Evaluation -/

section NANDCircuits

/-- Exact fan-in-2 NAND circuit evaluation matching `OMA.R_ComplexityTheory_P_ne_NP_R5.H1`. -/
def evalNAND (n : ℕ) (g : List (ℕ × ℕ)) (o : ℕ) (j : ℕ) : Bool :=
  (g.foldl (fun w p => w ++ [!(w.getD p.1 false && w.getD p.2 false)])
    (false :: true :: Ö fun k : Fin n => Ï j k.val)).getD o false

/-- Fixed bit-length of a unary-wire-indexed NAND circuit of size `S` on `n` inputs. -/
def circLen (n S : ℕ) : ℕ := (2 * S + 1) * (1 + n + S)

def gateStep (p : List Bool × (List Bool × List Bool) × Bool) : List Bool × List Bool :=
  let uW1 := p.1
  let w := p.2.1.1
  let cRem := p.2.1.2
  let td1 := takeDrop (uW1, cRem)
  let td2 := takeDrop (uW1, td1.2)
  let vA := getDCount (w, td1.1)
  let vB := getDCount (w, td2.1)
  (w ++ [!(vA && vB)], td2.2)

/-- Fixed-length NAND circuit evaluator taking `((uN, uS), (c, jBits))`. -/
def evalCirc (p : (List Bool × List Bool) × (List Bool × List Bool)) : Bool :=
  let uN := p.1.1
  let uS := p.1.2
  let c := p.2.1
  let jBits := p.2.2
  let uW1 := true :: (uN ++ uS)
  let w0 := false :: true :: jBits
  let res := listFold gateStep (uW1, (w0, c), uS)
  let tdO := takeDrop (uW1, res.2)
  getDCount (res.1, tdO.1)

private lemma length_listFold_gateStep (uW1 w c uS : List Bool) :
    (listFold gateStep (uW1, (w, c), uS)).1.length = w.length + uS.length ∧
    (listFold gateStep (uW1, (w, c), uS)).2.length ≤ c.length := by
  induction uS generalizing w c with
  | nil => simp [listFold_nil]
  | cons _ uS ih =>
      rw [listFold_cons]; dsimp only [gateStep]; rw [takeDrop_eq, takeDrop_eq]
      rcases ih (w ++ [!(getDCount (w, c.take uW1.length) &&
          getDCount (w, (c.drop uW1.length).take uW1.length))])
        ((c.drop uW1.length).drop uW1.length) with ⟨h1, h2⟩
      refine ⟨by rw [h1]; simp; omega, h2.trans (by simp)⟩

theorem isPolyTime_evalCirc : IsPolyTime evalCirc := by
  have hUW1 : IsPolyTime (fun p : List Bool × (List Bool × List Bool) × Bool => p.1) := isPolyTime_fst
  have hSt : IsPolyTime (fun p : List Bool × (List Bool × List Bool) × Bool => p.2.1) := isPolyTime_fst_of isPolyTime_snd
  have hW := isPolyTime_fst_of hSt
  have hC := isPolyTime_snd_of hSt
  have hTD1 := isPolyTime_comp' (isPolyTime_pair hUW1 hC) isPolyTime_takeDrop
  have hTD2 := isPolyTime_comp' (isPolyTime_pair hUW1 (isPolyTime_snd_of hTD1)) isPolyTime_takeDrop
  have hVA := isPolyTime_comp' (isPolyTime_pair hW (isPolyTime_fst_of hTD1)) isPolyTime_getDCount
  have hVB := isPolyTime_comp' (isPolyTime_pair hW (isPolyTime_fst_of hTD2)) isPolyTime_getDCount
  have hstep : IsPolyTime gateStep := by
    unfold gateStep
    exact isPolyTime_pair
      (isPolyTime_snoc_of hW (isPolyTime_not_of (isPolyTime_and hVA hVB)))
      (isPolyTime_snd_of hTD2)
  have hfold : IsPolyTime (listFold gateStep) := by
    refine isPolyTime_listFold gateStep hstep (Χ 3 * Υ + Χ 4) ?_
    intro uW1 ⟨w, c⟩ uS pref hp
    have hplen := prefix_length_le hp
    have hlen := length_listFold_gateStep uW1 w c pref
    rcases hst : listFold gateStep (uW1, (w, c), pref) with ⟨w', c'⟩
    rw [hst] at hlen
    simp only [length_bitEncode_pair, length_bitEncode_listBool, Ι, Á, Δ, Η] at hlen ⊢
    omega
  unfold evalCirc
  have hUN : IsPolyTime (fun p : (List Bool × List Bool) × (List Bool × List Bool) => p.1.1) :=
    isPolyTime_fst_of isPolyTime_fst
  have hUS : IsPolyTime (fun p : (List Bool × List Bool) × (List Bool × List Bool) => p.1.2) :=
    isPolyTime_snd_of isPolyTime_fst
  have hCirc : IsPolyTime (fun p : (List Bool × List Bool) × (List Bool × List Bool) => p.2.1) :=
    isPolyTime_fst_of isPolyTime_snd
  have hJ : IsPolyTime (fun p : (List Bool × List Bool) × (List Bool × List Bool) => p.2.2) :=
    isPolyTime_snd_of isPolyTime_snd
  have hW1 := isPolyTime_cons_of (isPolyTime_const true) (isPolyTime_append_of hUN hUS)
  have hW0 := isPolyTime_cons_of (isPolyTime_const false) (isPolyTime_cons_of (isPolyTime_const true) hJ)
  have hRes := isPolyTime_comp' (isPolyTime_pair hW1 (isPolyTime_pair (isPolyTime_pair hW0 hCirc) hUS)) hfold
  have hTDO := isPolyTime_comp' (isPolyTime_pair hW1 (isPolyTime_snd_of hRes)) isPolyTime_takeDrop
  exact isPolyTime_comp' (isPolyTime_pair (isPolyTime_fst_of hRes) (isPolyTime_fst_of hTDO)) isPolyTime_getDCount

/- ### Decoding `c : List Bool` to a NAND Circuit `(g, o)` of Size `S` -/

def decodeGates (W1 : ℕ) : ℕ → List Bool → List (ℕ × ℕ) × List Bool
  | 0, c => ([], c)
  | S + 1, c =>
      let a := (c.take W1).count true
      let c1 := c.drop W1
      let b := (c1.take W1).count true
      let c2 := c1.drop W1
      let r := decodeGates W1 S c2
      ((a, b) :: r.1, r.2)

def decodeCirc (W1 S : ℕ) (c : List Bool) : List (ℕ × ℕ) × ℕ :=
  let r := decodeGates W1 S c
  (r.1, (r.2.take W1).count true)

lemma length_decodeGates (W1 S : ℕ) (c : List Bool) :
    (decodeGates W1 S c).1.length = S := by
  induction S generalizing c with
  | zero => rfl
  | succ S ih => simp [decodeGates, ih]

private lemma listFold_gateStep_eq_decodeGates (uW1 w c uS : List Bool) :
    listFold gateStep (uW1, (w, c), uS) =
      ((decodeGates uW1.length uS.length c).1.foldl
        (fun w p => w ++ [!(w.getD p.1 false && w.getD p.2 false)]) w,
       (decodeGates uW1.length uS.length c).2) := by
  induction uS generalizing w c with
  | nil => simp [listFold_nil, decodeGates]
  | cons _ uS ih =>
      rw [listFold_cons]; dsimp only [gateStep, decodeGates]
      rw [takeDrop_eq, takeDrop_eq, getDCount_eq, getDCount_eq, ih]
      simp [Ο, decodeGates]

lemma evalCirc_eq_evalNAND (uN uS c jBits : List Bool) (hj : jBits.length = uN.length) :
    evalCirc ((uN, uS), (c, jBits)) =
      evalNAND uN.length (decodeCirc (1 + uN.length + uS.length) uS.length c).1
        (decodeCirc (1 + uN.length + uS.length) uS.length c).2 (bitsToNat jBits) := by
  dsimp only [evalCirc, evalNAND, decodeCirc]
  have hW1 : (true :: (uN ++ uS)).length = 1 + uN.length + uS.length := by simp; omega
  have hofFn : (Ö fun k : Fin uN.length => Ï (bitsToNat jBits) k.val) = jBits := by
    have h := ofFn_testBit_bitsToNat jBits
    rw [← hj]; exact h
  rw [listFold_gateStep_eq_decodeGates, takeDrop_eq, getDCount_eq, hW1, hofFn]

/- ### Encoding any NAND Circuit `(g, o)` of Size `≤ S` into Fixed Length `circLen n S` -/

private def encodeWireIdx (W1 idx : ℕ) : List Bool := Ξ idx true ++ Ξ (W1 - idx) false

private lemma length_encodeWireIdx {W1 idx : ℕ} (h : idx ≤ W1) :
    (encodeWireIdx W1 idx).length = W1 := by
  simp [encodeWireIdx]; omega

private lemma count_encodeWireIdx (W1 idx : ℕ) :
    (encodeWireIdx W1 idx).count true = idx := by
  simp [encodeWireIdx, List.count_append, List.count_replicate]

private lemma take_encodeWireIdx_append {W1 idx : ℕ} (h : idx ≤ W1) (rest : List Bool) :
    (encodeWireIdx W1 idx ++ rest).take W1 = encodeWireIdx W1 idx := by
  rw [List.take_append_of_le_length (by rw [length_encodeWireIdx h]), zg (by rw [length_encodeWireIdx h])]

private lemma drop_encodeWireIdx_append {W1 idx : ℕ} (h : idx ≤ W1) (rest : List Bool) :
    (encodeWireIdx W1 idx ++ rest).drop W1 = rest := by
  rw [List.drop_append_of_le_length (by rw [length_encodeWireIdx h]),
    List.drop_of_length_le (by rw [length_encodeWireIdx h]), Ê]

private def normGates (base : ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => []
  | (a, b) :: rest =>
      (if a < base then a else 0, if b < base then b else 0) :: normGates (base + 1) rest

private lemma length_normGates (base : ℕ) (g : List (ℕ × ℕ)) :
    (normGates base g).length = g.length := by
  induction g generalizing base with
  | nil => rfl
  | cons p g ih => rcases p with ⟨a, b⟩; simp [normGates, ih]

private lemma normGates_lt (base : ℕ) (g : List (ℕ × ℕ)) :
    ∀ p ∈ normGates base g, p.1 < base + g.length ∧ p.2 < base + g.length := by
  induction g generalizing base with
  | nil => simp [normGates]
  | cons q g ih =>
      rcases q with ⟨a, b⟩
      intro p hp
      simp only [normGates, List.mem_cons] at hp
      rcases hp with rfl | hp
      · simp only [Ο]; split_ifs <;> omega
      · have h := ih (base + 1) p hp
        simp only [Ο]; omega

private lemma getD_normIdx (w : List Bool) (h0 : w.head? = some false) (x : ℕ) :
    w.getD (if x < w.length then x else 0) false = w.getD x false := by
  split_ifs with h
  · rfl
  · cases w with
    | nil => simp at h0
    | cons a w =>
        simp only [Θ, Ô] at h0; subst h0
        have hge : (false :: w).length ≤ x := Nat.le_of_not_lt h
        rw [Α, Α, List.getElem?_eq_none hge]; rfl

private lemma foldl_normGates_eq (g : List (ℕ × ℕ)) (w : List Bool) (h0 : w.head? = some false) :
    (normGates w.length g).foldl (fun w p => w ++ [!(w.getD p.1 false && w.getD p.2 false)]) w =
      g.foldl (fun w p => w ++ [!(w.getD p.1 false && w.getD p.2 false)]) w := by
  induction g generalizing w with
  | nil => rfl
  | cons q g ih =>
      rcases q with ⟨a, b⟩
      simp only [normGates, zb]
      rw [getD_normIdx w h0 a, getD_normIdx w h0 b]
      let w' := w ++ [!(w.getD a false && w.getD b false)]
      have hw'len : w'.length = w.length + 1 := by simp [w']
      have hw'0 : w'.head? = some false := by
        cases w with
        | nil => simp at h0
        | cons x w => simpa [w'] using h0
      rw [← hw'len]
      exact ih w' hw'0

private lemma foldl_append_prefix (g : List (ℕ × ℕ)) (w : List Bool) :
    w <+: g.foldl (fun w p => w ++ [!(w.getD p.1 false && w.getD p.2 false)]) w := by
  induction g generalizing w with
  | nil => exact z6 _
  | cons q g ih =>
      simp only [zb]
      exact (z2 w _).trans (ih _)

private lemma getD_of_prefix {w w' : List Bool} (hp : w <+: w') {o : ℕ} (ho : o < w.length) :
    w'.getD o false = w.getD o false := by
  rcases hp with ⟨t, rfl⟩
  rw [Α, Α, Í ho]

private lemma foldl_length (g : List (ℕ × ℕ)) (w : List Bool) :
    (g.foldl (fun w p => w ++ [!(w.getD p.1 false && w.getD p.2 false)]) w).length =
      w.length + g.length := by
  induction g generalizing w with
  | nil => simp
  | cons q g ih => simp only [zb, ih, Ε, Ο, È]; omega

private def encodeGatesBits (W1 : ℕ) : List (ℕ × ℕ) → List Bool
  | [] => []
  | (a, b) :: rest => encodeWireIdx W1 a ++ encodeWireIdx W1 b ++ encodeGatesBits W1 rest

private lemma length_encodeGatesBits (W1 : ℕ) (g : List (ℕ × ℕ))
    (h : ∀ p ∈ g, p.1 ≤ W1 ∧ p.2 ≤ W1) :
    (encodeGatesBits W1 g).length = 2 * g.length * W1 := by
  induction g with
  | nil => simp [encodeGatesBits]
  | cons q g ih =>
      rcases q with ⟨a, b⟩
      have hq := h (a, b) (zt ..)
      have hrest := ih (fun p hp => h p (zo _ hp))
      simp only [encodeGatesBits, Ε, length_encodeWireIdx hq.1,
        length_encodeWireIdx hq.2, hrest, Ο]
      ring

private lemma decodeGates_encodeGatesBits (W1 : ℕ) (g : List (ℕ × ℕ)) (rest : List Bool)
    (h : ∀ p ∈ g, p.1 ≤ W1 ∧ p.2 ≤ W1) :
    decodeGates W1 g.length (encodeGatesBits W1 g ++ rest) = (g, rest) := by
  induction g with
  | nil => simp [encodeGatesBits, decodeGates]
  | cons q g ih =>
      rcases q with ⟨a, b⟩
      have hq := h (a, b) (zt ..)
      simp only [encodeGatesBits, Ο, decodeGates, Â]
      rw [take_encodeWireIdx_append hq.1, drop_encodeWireIdx_append hq.1,
        count_encodeWireIdx, take_encodeWireIdx_append hq.2,
        drop_encodeWireIdx_append hq.2, count_encodeWireIdx,
        ih (fun p hp => h p (zo _ hp))]

/-- Encode any NAND circuit `(g, o)` of size `g.length ≤ S` into a fixed-length `circLen n S` bitstring. -/
def encodeCirc (n S : ℕ) (g : List (ℕ × ℕ)) (o : ℕ) : List Bool :=
  let W1 := 1 + n + S
  let gNorm := normGates (2 + n) g
  let gPad := gNorm ++ Ξ (S - g.length) (0, 0)
  let oNorm := if o < 2 + n + g.length then o else 0
  encodeGatesBits W1 gPad ++ encodeWireIdx W1 oNorm

lemma length_encodeCirc {n S : ℕ} {g : List (ℕ × ℕ)} (hg : g.length ≤ S) (o : ℕ) :
    (encodeCirc n S g o).length = circLen n S := by
  dsimp only [encodeCirc, circLen]
  set W1 := 1 + n + S
  set gNorm := normGates (2 + n) g
  set gPad := gNorm ++ Ξ (S - g.length) (0, 0)
  set oNorm := if o < 2 + n + g.length then o else 0
  have hgp_len : gPad.length = S := by simp [gPad, gNorm, length_normGates]; omega
  have hgp_le : ∀ p ∈ gPad, p.1 ≤ W1 ∧ p.2 ≤ W1 := by
    intro p hp
    simp only [gPad, x2, zs] at hp
    rcases hp with hp | ⟨_, rfl⟩
    · have h := normGates_lt (2 + n) g p hp; omega
    · simp
  have ho_le : oNorm ≤ W1 := by dsimp only [oNorm]; split_ifs <;> omega
  rw [Ε, length_encodeGatesBits W1 gPad hgp_le, hgp_len, length_encodeWireIdx ho_le]
  ring

lemma evalCirc_encodeCirc {n S : ℕ} {uN uS jBits : List Bool}
    (huN : uN.length = n) (huS : uS.length = S) (hj : jBits.length = n)
    {g : List (ℕ × ℕ)} (hg : g.length ≤ S) (o : ℕ) :
    evalCirc ((uN, uS), (encodeCirc n S g o, jBits)) = evalNAND n g o (bitsToNat jBits) := by
  rw [evalCirc_eq_evalNAND uN uS (encodeCirc n S g o) jBits (by omega), huN, huS]
  dsimp only [encodeCirc, decodeCirc]
  set W1 := 1 + n + S
  set gNorm := normGates (2 + n) g
  set gPad := gNorm ++ Ξ (S - g.length) (0, 0)
  set oNorm := if o < 2 + n + g.length then o else 0
  have hgp_len : gPad.length = S := by simp [gPad, gNorm, length_normGates]; omega
  have hgp_le : ∀ p ∈ gPad, p.1 ≤ W1 ∧ p.2 ≤ W1 := by
    intro p hp
    simp only [gPad, x2, zs] at hp
    rcases hp with hp | ⟨_, rfl⟩
    · have h := normGates_lt (2 + n) g p hp; omega
    · simp
  have ho_le : oNorm ≤ W1 := by dsimp only [oNorm]; split_ifs <;> omega
  have hdec : decodeGates W1 S (encodeGatesBits W1 gPad ++ encodeWireIdx W1 oNorm) =
      (gPad, encodeWireIdx W1 oNorm) := by
    rw [← hgp_len]; exact decodeGates_encodeGatesBits W1 gPad (encodeWireIdx W1 oNorm) hgp_le
  rw [hdec]
  have htake : ((encodeWireIdx W1 oNorm).take W1).count true = oNorm := by
    rw [zg (by rw [length_encodeWireIdx ho_le]), count_encodeWireIdx]
  rw [htake]
  unfold evalNAND
  let w0 := false :: true :: Ö fun k : Fin n => Ï (bitsToNat jBits) k.val
  have hw0_len : w0.length = 2 + n := by simp [w0]; omega
  have hw0_head : w0.head? = some false := rfl
  rw [zw]
  have hnorm : gNorm.foldl (fun w p => w ++ [!(w.getD p.1 false && w.getD p.2 false)]) w0 =
      g.foldl (fun w p => w ++ [!(w.getD p.1 false && w.getD p.2 false)]) w0 := by
    dsimp only [gNorm]; rw [← hw0_len]; exact foldl_normGates_eq g w0 hw0_head
  rw [hnorm]
  let wMid := g.foldl (fun w p => w ++ [!(w.getD p.1 false && w.getD p.2 false)]) w0
  have hwMid_len : wMid.length = 2 + n + g.length := by
    dsimp only [wMid]; rw [foldl_length, hw0_len]
  have hwMid_head : wMid.head? = some false := by
    rcases foldl_append_prefix g w0 with ⟨t, ht⟩
    rw [show wMid = w0 ++ t from ht.symm]
    rfl
  have ho_lt : oNorm < wMid.length := by rw [hwMid_len]; dsimp only [oNorm]; split_ifs <;> omega
  rw [getD_of_prefix (foldl_append_prefix _ wMid) ho_lt]
  have heq : oNorm = if o < wMid.length then o else 0 := by rw [hwMid_len]
  rw [heq, getD_normIdx wMid hwMid_head o]

/-- Equivalence between arbitrary size-`≤ S` NAND circuits and fixed-length `circLen n S` bitstrings. -/
theorem exists_nand_iff_exists_circ {n S : ℕ} {uN uS : List Bool}
    (huN : uN.length = n) (huS : uS.length = S) (k : ℕ) (hk : k ≤ 2 ^ n) (P : ℕ → Bool → Prop) :
    (∃ (g : List (ℕ × ℕ)) (o : ℕ), g.length ≤ S ∧ ∀ j < k, P j (evalNAND n g o j)) ↔
    (∃ c : List Bool, c.length = circLen n S ∧ ∀ j < k, P j (evalCirc ((uN, uS), (c, natToBits n j)))) := by
  constructor
  · rintro ⟨g, o, hg, hP⟩
    refine ⟨encodeCirc n S g o, length_encodeCirc hg o, fun j hj => ?_⟩
    have hj2 : j < 2 ^ n := lt_of_lt_of_le hj hk
    rw [evalCirc_encodeCirc huN huS (length_natToBits n j) hg o, bitsToNat_natToBits hj2]
    exact hP j hj
  · rintro ⟨c, _, hP⟩
    refine ⟨(decodeCirc (1 + n + S) S c).1, (decodeCirc (1 + n + S) S c).2,
      by simp [decodeCirc, length_decodeGates], fun j hj => ?_⟩
    have hj2 : j < 2 ^ n := lt_of_lt_of_le hj hk
    have h := hP j hj
    rw [evalCirc_eq_evalNAND uN uS c (natToBits n j) (by rw [length_natToBits, huN]),
      huN, huS, bitsToNat_natToBits hj2] at h
    exact h

end NANDCircuits
def uCircLen (p : List Bool × List Bool) : List Bool :=
  unaryMul (true :: (p.2 ++ p.2), true :: (p.1 ++ p.2))

lemma length_uCircLen (uN uS : List Bool) :
    (uCircLen (uN, uS)).length = circLen uN.length uS.length := by
  simp only [uCircLen, circLen, length_unaryMul, Ο, Ε]
  ring

theorem isPolyTime_uCircLen : IsPolyTime uCircLen := by
  unfold uCircLen
  exact isPolyTime_comp'
    (isPolyTime_pair
      (isPolyTime_cons_of (isPolyTime_const true) (isPolyTime_append_of isPolyTime_snd isPolyTime_snd))
      (isPolyTime_cons_of (isPolyTime_const true) (isPolyTime_append_of isPolyTime_fst isPolyTime_snd)))
    isPolyTime_unaryMul
section Instantiations

/- ### 1. Poly-Time Threshold Predicate for `s(n) = 2 ^ Nat.sqrt n` -/

private def halveCountStep (p : Bool × (List Bool × List Bool) × Bool) : List Bool × List Bool :=
  if p.2.1.1.isEmpty then p.2.1 else (halfList p.2.1.1, true :: p.2.1.2)

/-- Returns a unary list of length `⌊log₂(buf.length)⌋ + 1` for nonempty `buf` (and `[]` for `[]`). -/
def halveCount (buf : List Bool) : List Bool :=
  (listFold halveCountStep (false, (buf, []), buf)).2

private lemma listFold_halveCountStep_len (a : Bool) (rem uK steps : List Bool) :
    (listFold halveCountStep (a, (rem, uK), steps)).1.length ≤ rem.length ∧
    (listFold halveCountStep (a, (rem, uK), steps)).2.length ≤ uK.length + steps.length := by
  induction steps generalizing rem uK with
  | nil => simp [listFold_nil]
  | cons _ steps ih =>
      rw [listFold_cons]; dsimp only [halveCountStep]
      split_ifs
      · rcases ih rem uK with ⟨h1, h2⟩
        exact ⟨h1, by simp only [Ο]; omega⟩
      · rcases ih (halfList rem) (true :: uK) with ⟨h1, h2⟩
        rw [length_halfList] at h1
        exact ⟨by omega, by simp only [Ο] at h2 ⊢; omega⟩

private lemma listFold_halveCountStep_spec (a : Bool) (rem uK steps : List Bool)
    (hsteps : rem.length ≤ steps.length) :
    let uK' := (listFold halveCountStep (a, (rem, uK), steps)).2
    uK.length ≤ uK'.length ∧
    rem.length < 2 ^ (uK'.length - uK.length) ∧
    (rem.length > 0 → 1 ≤ uK'.length - uK.length ∧ 2 ^ (uK'.length - uK.length - 1) ≤ rem.length) := by
  induction steps generalizing rem uK with
  | nil =>
      simp only [È] at hsteps
      have hrem : rem = [] := Ù (by omega)
      subst hrem
      simp [listFold_nil]
  | cons _ steps ih =>
      rw [listFold_cons]; dsimp only [halveCountStep]
      cases rem with
      | nil =>
          simp only [z7, ↓reduceIte]
          exact ih [] uK (by simp)
      | cons b rem =>
          simp only [Õ, Β, ↓reduceIte]
          have hremLen : (halfList (b :: rem)).length ≤ steps.length := by
            rw [length_halfList, Ο]
            simp only [Ο] at hsteps
            omega
          rcases ih (halfList (b :: rem)) (true :: uK) hremLen with ⟨hle, hlt, hpos⟩
          simp only [Ο, length_halfList] at hle hlt hpos ⊢
          set k' := (listFold halveCountStep (a, (halfList (b :: rem), true :: uK), steps)).2.length - (uK.length + 1)
          have hsub : (listFold halveCountStep (a, (halfList (b :: rem), true :: uK), steps)).2.length - uK.length =
              k' + 1 := by omega
          rw [hsub]
          refine ⟨by omega, ?_, fun _ => ⟨by omega, ?_⟩⟩
          · rw [pow_succ']; omega
          · simp only [Nat.add_sub_cancel]
            by_cases hdiv : (rem.length + 1) / 2 = 0
            · have : rem.length = 0 := by omega
              have hk0 : k' = 0 := by
                have hzero : halfList (b :: rem) = [] := Ù (by rw [length_halfList, Ο]; omega)
                have hnoop : ∀ (s : List Bool) (u : List Bool),
                    (listFold halveCountStep (a, ([], u), s)).2 = u := by
                  intro s; induction s with
                  | nil => intro u; rfl
                  | cons _ s ihs => intro u; rw [listFold_cons]; dsimp only [halveCountStep]; simp [ihs]
                have := hnoop steps (true :: uK)
                dsimp only [k']
                rw [hzero, this]; simp
              rw [hk0]; simp
            · rcases hpos (zq hdiv) with ⟨hk1, hpow⟩
              have hpow' : 2 ^ k' = 2 * 2 ^ (k' - 1) := by
                have hk_eq : k' = (k' - 1) + 1 := by omega
                conv_lhs => rw [hk_eq]
                rw [pow_succ']
              rw [hpow']; omega

theorem isPolyTime_halveCount : IsPolyTime halveCount := by
  have hSt : IsPolyTime (fun p : Bool × (List Bool × List Bool) × Bool => p.2.1) := isPolyTime_fst_of isPolyTime_snd
  have hRem := isPolyTime_fst_of hSt
  have hUK := isPolyTime_snd_of hSt
  have hstep : IsPolyTime halveCountStep := by
    unfold halveCountStep
    exact isPolyTime_cond (isPolyTime_isEmpty_of hRem) hSt
      (isPolyTime_pair (isPolyTime_comp' hRem isPolyTime_halfList)
        (isPolyTime_cons_of (isPolyTime_const true) hUK))
  have hfold : IsPolyTime (listFold halveCountStep) := by
    refine isPolyTime_listFold halveCountStep hstep (Χ 2 * Υ + Χ 4) ?_
    intro a ⟨rem, uK⟩ bs pref hp
    have hplen := prefix_length_le hp
    have hlen := listFold_halveCountStep_len a rem uK pref
    rcases hst : listFold halveCountStep (a, (rem, uK), pref) with ⟨rem', uK'⟩
    rw [hst] at hlen
    simp only [length_bitEncode_pair, length_bitEncode_bool, length_bitEncode_listBool, Ι, Á, Δ, Η] at hlen ⊢
    omega
  unfold halveCount
  exact isPolyTime_snd_of (isPolyTime_comp'
    (isPolyTime_pair (isPolyTime_const false)
      (isPolyTime_pair (isPolyTime_pair isPolyTime_id (isPolyTime_const ([] : List Bool))) isPolyTime_id))
    hfold)

/-- Exact poly-time decision procedure for `buf.length < 2 ^ Nat.sqrt n`. -/
def ltThreshNatSqrt (p : ℕ × List Bool) : Bool :=
  if p.2.isEmpty then true
  else
    let uK := halveCount p.2
    let uSq := unaryMul (uK, uK)
    !(natToUnaryCapped (p.1, uSq.tail)).1

lemma ltThreshNatSqrt_eq (p : ℕ × List Bool) :
    ltThreshNatSqrt p = decide (p.2.length < 2 ^ Ì p.1) := by
  rcases p with ⟨n, buf⟩
  unfold ltThreshNatSqrt
  cases buf with
  | nil =>
      simp only [z7, ↓reduceIte, È]
      have hpos : 0 < 2 ^ Ì n := z1
      simp [hpos]
  | cons b buf =>
      simp only [Õ, Β, ↓reduceIte]
      have hspec := listFold_halveCountStep_spec false (b :: buf) [] (b :: buf) (le_refl _)
      change _ ∧ (b :: buf).length < 2 ^ ((halveCount (b :: buf)).length - 0) ∧ _ at hspec
      rcases hspec with ⟨_, hlt, hpos⟩
      rcases hpos (by simp) with ⟨hk1, hge⟩
      simp only [Nat.sub_zero] at hlt hk1 hge
      set k := (halveCount (b :: buf)).length
      have hsq_pos : 1 ≤ k * k := Nat.mul_pos hk1 hk1
      have htail_len : (unaryMul (halveCount (b :: buf), halveCount (b :: buf))).tail.length = k * k - 1 := by
        rw [zz, length_unaryMul]
      have hiff : (b :: buf).length < 2 ^ Ì n ↔ k * k ≤ n := by
        rw [← Nat.le_sqrt]
        constructor
        · intro h
          have h2 : 2 ^ (k - 1) < 2 ^ Ì n := lt_of_le_of_lt hge h
          have hlt' : k - 1 < Ì n :=
            (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp h2
          omega
        · intro h
          exact lt_of_lt_of_le hlt (zl (by norm_num) h)
      rw [Bool.eq_iff_iff]
      simp only [z4, Bool.eq_false_iff, ne_eq, decide_eq_true_eq,
        natToUnaryCapped_iff, htail_len, hiff]
      omega

theorem isPolyTime_ltThreshNatSqrt :
    ComplexityTheory.IsPolyTime (fun p : ℕ × List Bool => decide (p.2.length < 2 ^ Ì p.1)) := by
  have heq : (fun p : ℕ × List Bool => decide (p.2.length < 2 ^ Ì p.1)) = ltThreshNatSqrt := by
    funext p; exact (ltThreshNatSqrt_eq p).symm
  rw [heq]
  unfold ltThreshNatSqrt
  have hUK := isPolyTime_comp' (isPolyTime_snd (α := ℕ) (β := List Bool)) isPolyTime_halveCount
  have hUSq := isPolyTime_comp' (isPolyTime_pair hUK hUK) isPolyTime_unaryMul
  have hCap := isPolyTime_comp'
    (isPolyTime_pair isPolyTime_fst (isPolyTime_tail_of hUSq)) isPolyTime_natToUnaryCapped
  exact isPolyTime_cond (isPolyTime_isEmpty_of isPolyTime_snd)
    (isPolyTime_const true)
    (isPolyTime_not_of (isPolyTime_fst_of hCap))

end Instantiations
end R5H1
namespace OMA.R_ComplexityTheory_P_eq_BPP_R1
open ComplexityTheory BitstringEncoding Turing Computability StateTransition

lemma rIn_single {σ : Type} {f : σ → Option σ} {a b : σ} (h : f a = some b) :
    ∃ n ≤ 1, (flip bind f)^[n] (some a) = some b :=
  ⟨1, le_rfl, h⟩

lemma rIn_trans {σ : Type} {f : σ → Option σ} {a b : σ} {c : Option σ} {m₁ m₂ : ℕ}
    (h₁ : ∃ n ≤ m₁, (flip bind f)^[n] (some a) = some b)
    (h₂ : ∃ n ≤ m₂, (flip bind f)^[n] (some b) = c) :
    ∃ n ≤ m₁ + m₂, (flip bind f)^[n] (some a) = c := by
  obtain ⟨n₁, hn₁, e₁⟩ := h₁
  obtain ⟨n₂, hn₂, e₂⟩ := h₂
  refine ⟨n₂ + n₁, by omega, ?_⟩
  rw [Function.iterate_add_apply, e₁, e₂]

lemma rIn_mono {σ : Type} {f : σ → Option σ} {a : σ} {b : Option σ} {m m' : ℕ}
    (h : ∃ n ≤ m, (flip bind f)^[n] (some a) = b) (hm : m ≤ m') :
    ∃ n ≤ m', (flip bind f)^[n] (some a) = b := by
  obtain ⟨n, hn, e⟩ := h
  exact ⟨n, hn.trans hm, e⟩

lemma eval_mono (q : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) : q.eval a ≤ q.eval b := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => simp only [Polynomial.eval_add]; exact Nat.add_le_add hp hq
  | monomial n c =>
    simp only [Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)

/-- If `f` is computable in polynomial time, then so is `fun p => f p.1`. -/
lemma comp_fst {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β]
    [BitstringEncoding γ] (f : α → β) (hf : IsPolyTime f) :
    IsPolyTime (fun p : α × γ => f p.1) := by
  obtain ⟨M⟩ := hf
  let tm := M.tm
  let e : tm.Γ tm.k₀ ≃ Bool := M.inputAlphabet
  let G : Bool ⊕ tm.K → Type := fun k => Sum.casesOn (motive := fun _ => Type) k (fun _ => Bool) tm.Γ
  let liftStmt : TM2.Stmt tm.Γ tm.Λ tm.σ → TM2.Stmt G (tm.Λ ⊕ Fin 3) (tm.σ × Option Bool) :=
    @TM2.Stmt.rec tm.K tm.Γ tm.Λ tm.σ
      (fun _ => TM2.Stmt G (tm.Λ ⊕ Fin 3) (tm.σ × Option Bool))
      (fun k f _ ih => TM2.Stmt.push (Sum.inr k) (fun v => f v.1) ih)
      (fun k f _ ih => TM2.Stmt.peek (Sum.inr k) (fun v o => (f v.1 o, v.2)) ih)
      (fun k f _ ih => TM2.Stmt.pop (Sum.inr k) (fun v o => (f v.1 o, v.2)) ih)
      (fun a _ ih => TM2.Stmt.load (fun v => (a v.1, v.2)) ih)
      (fun f _ _ ih₁ ih₂ => TM2.Stmt.branch (fun v => f v.1) ih₁ ih₂)
      (fun f => TM2.Stmt.goto (fun v => Sum.inl (f v.1)))
      TM2.Stmt.halt
  let prog : tm.Λ ⊕ Fin 3 → TM2.Stmt G (tm.Λ ⊕ Fin 3) (tm.σ × Option Bool) :=
    fun q => match q with
    | Sum.inl l => liftStmt (tm.m l)
    | Sum.inr p =>
      if p = 0 then
        .pop (Sum.inl false) (fun v o => (v.1, o)) <|
          .branch (fun v => v.2 == some true)
            (.pop (Sum.inl false) (fun v o => (v.1, o)) <|
              .push (Sum.inl true) (fun v => v.2.getD false) <| .goto fun _ => Sum.inr 0)
            (.goto fun _ => Sum.inr 1)
      else if p = 1 then
        .pop (Sum.inl false) (fun v o => (v.1, o)) <|
          .branch (fun v => v.2.isSome) (.goto fun _ => Sum.inr 1)
            (.goto fun _ => Sum.inr 2)
      else
        .pop (Sum.inl true) (fun v o => (v.1, o)) <|
          .branch (fun v => v.2.isSome)
            (.push (Sum.inr tm.k₀) (fun v => e.symm (v.2.getD false)) <|
              .goto fun _ => Sum.inr 2)
            (.goto fun _ => Sum.inl tm.main)
  let N : FinTM2 :=
    letI := tm.kFin
    letI := tm.ΛFin
    letI := tm.σFin
    { K := Bool ⊕ tm.K
      k₀ := Sum.inl false
      k₁ := Sum.inr tm.k₁
      Γ := G
      Λ := tm.Λ ⊕ Fin 3
      main := Sum.inr 0
      σ := tm.σ × Option Bool
      initialState := (tm.initialState, none)
      Γk₀Fin := inferInstanceAs (Fintype Bool)
      m := prog }
  let mk (i a : List Bool) (S : ∀ k, List (tm.Γ k)) : ∀ k : Bool ⊕ tm.K, List (G k) :=
    fun k => match k with
    | Sum.inl false => i
    | Sum.inl true => a
    | Sum.inr k => S k
  have upd_inp (i a : List Bool) (i' : List (G (Sum.inl false))) (S : ∀ k, List (tm.Γ k)) :
      Function.update (mk i a S) (Sum.inl false) i' = mk i' a S := by
    funext k
    rcases k with (_ | _) | k <;> simp [Function.update, mk]
  have upd_aux (i a : List Bool) (a' : List (G (Sum.inl true))) (S : ∀ k, List (tm.Γ k)) :
      Function.update (mk i a S) (Sum.inl true) a' = mk i a' S := by
    funext k
    rcases k with (_ | _) | k <;> simp [Function.update, mk]
  have upd_inr (i a : List Bool) (S : ∀ k, List (tm.Γ k)) (k : tm.K) (v : List (G (Sum.inr k))) :
      Function.update (mk i a S) (Sum.inr k) v = mk i a (Function.update S k v) := by
    funext k'
    rcases k' with (_ | _) | k'
    · simp [Function.update, mk]
    · simp [Function.update, mk]
    · by_cases h : k' = k
      · subst h
        simp [Function.update, mk]
      · simp [Function.update, mk, h]
  let liftCfg (c : TM2.Cfg tm.Γ tm.Λ tm.σ) : N.Cfg :=
    ⟨c.l.map Sum.inl, (c.var, none), mk [] [] c.stk⟩
  let cfg (l : Fin 3) (o : Option Bool) (i a : List Bool) (S : ∀ k, List (tm.Γ k)) : N.Cfg :=
    ⟨some (Sum.inr l), (tm.initialState, o), mk i a S⟩
  have stepAux_lift (q : TM2.Stmt tm.Γ tm.Λ tm.σ) (v : tm.σ) (S : ∀ k, List (tm.Γ k)) :
      TM2.stepAux (liftStmt q) (v, none) (mk [] [] S) = liftCfg (TM2.stepAux q v S) := by
    induction q generalizing v S with
    | push k f q ih =>
      change TM2.stepAux (TM2.Stmt.push (Sum.inr k) (fun v => f v.1) (liftStmt q)) (v, none) (mk [] [] S) = _
      simp only [TM2.stepAux]
      rw [upd_inr]
      exact ih _ _
    | peek k f q ih =>
      change TM2.stepAux (TM2.Stmt.peek (Sum.inr k) (fun v o => (f v.1 o, v.2)) (liftStmt q)) (v, none) (mk [] [] S) = _
      simp only [TM2.stepAux]
      exact ih _ _
    | pop k f q ih =>
      change TM2.stepAux (TM2.Stmt.pop (Sum.inr k) (fun v o => (f v.1 o, v.2)) (liftStmt q)) (v, none) (mk [] [] S) = _
      simp only [TM2.stepAux]
      rw [upd_inr]
      exact ih _ _
    | load a q ih =>
      change TM2.stepAux (TM2.Stmt.load (fun v => (a v.1, v.2)) (liftStmt q)) (v, none) (mk [] [] S) = _
      simp only [TM2.stepAux]
      exact ih _ _
    | branch f q₁ q₂ ih₁ ih₂ =>
      change TM2.stepAux (TM2.Stmt.branch (fun v => f v.1) (liftStmt q₁) (liftStmt q₂)) (v, none) (mk [] [] S) = _
      simp only [TM2.stepAux, ih₁, ih₂]
      cases f v <;> rfl
    | goto f => rfl
    | halt => rfl
  have step_lift (c : TM2.Cfg tm.Γ tm.Λ tm.σ) :
      N.step (liftCfg c) = (tm.step c).map liftCfg := by
    rcases c with ⟨_ | l, v, S⟩
    · rfl
    · show some (TM2.stepAux (liftStmt (tm.m l)) (v, none) (mk [] [] S)) = _
      rw [stepAux_lift]
      rfl
  have iterate_lift (n : ℕ) (o : Option (TM2.Cfg tm.Γ tm.Λ tm.σ)) :
      (flip bind N.step)^[n] (o.map liftCfg) = ((flip bind tm.step)^[n] o).map liftCfg := by
    have hs : Function.Semiconj (Option.map liftCfg) (flip bind tm.step) (flip bind N.step) := by
      intro o
      rcases o with _ | c
      · rfl
      · show (tm.step c).map liftCfg = N.step (liftCfg c)
        rw [step_lift]
    exact ((hs.iterate_right n) o).symm
  have step_parse_false (o : Option Bool) (rest a : List Bool) (S : ∀ k, List (tm.Γ k)) :
      N.step (cfg 0 o (false :: rest) a S) = some (cfg 1 (some false) rest a S) := by
    show some (TM2.stepAux (prog (Sum.inr 0)) (tm.initialState, o)
      (mk (false :: rest) a S)) = _
    dsimp only [prog]
    simp [TM2.stepAux, mk, upd_inp, upd_aux, cfg]
    rfl
  have step_parse_true (o : Option Bool) (c : Bool) (rest a : List Bool)
      (S : ∀ k, List (tm.Γ k)) :
      N.step (cfg 0 o (true :: c :: rest) a S) =
        some (cfg 0 (some c) rest (c :: a) S) := by
    show some (TM2.stepAux (prog (Sum.inr 0)) (tm.initialState, o)
      (mk (true :: c :: rest) a S)) = _
    dsimp only [prog]
    simp [TM2.stepAux, mk, upd_inp, upd_aux, cfg]
    rfl
  have step_erase_cons (o : Option Bool) (b : Bool) (t a : List Bool) (S : ∀ k, List (tm.Γ k)) :
      N.step (cfg 1 o (b :: t) a S) = some (cfg 1 (some b) t a S) := by
    show some (TM2.stepAux (prog (Sum.inr 1)) (tm.initialState, o)
      (mk (b :: t) a S)) = _
    dsimp only [prog]
    simp [TM2.stepAux, mk, upd_inp, cfg]
    rfl
  have step_erase_nil (o : Option Bool) (a : List Bool) (S : ∀ k, List (tm.Γ k)) :
      N.step (cfg 1 o [] a S) = some (cfg 2 none [] a S) := by
    show some (TM2.stepAux (prog (Sum.inr 1)) (tm.initialState, o) (mk [] a S)) = _
    dsimp only [prog]
    simp [TM2.stepAux, mk, cfg]
    rfl
  have step_move_cons (o : Option Bool) (c : Bool) (a : List Bool) (S : ∀ k, List (tm.Γ k)) :
      N.step (cfg 2 o [] (c :: a) S) =
        some (cfg 2 (some c) [] a
          (Function.update S tm.k₀ (e.symm c :: S tm.k₀))) := by
    show some (TM2.stepAux (prog (Sum.inr 2)) (tm.initialState, o) (mk [] (c :: a) S)) = _
    dsimp only [prog]
    simp [TM2.stepAux, mk, upd_aux, upd_inr, cfg]
    rfl
  have step_move_nil (o : Option Bool) (S : ∀ k, List (tm.Γ k)) :
      N.step (cfg 2 o [] [] S) = some (liftCfg ⟨some tm.main, tm.initialState, S⟩) := by
    show some (TM2.stepAux (prog (Sum.inr 2)) (tm.initialState, o) (mk [] [] S)) = _
    dsimp only [prog]
    simp [TM2.stepAux, mk]
    rfl
  have parse_run (s : List Bool) (rest : List Bool) (a : List Bool) (o : Option Bool)
      (S : ∀ k, List (tm.Γ k)) :
      ∃ n ≤ s.length + 1, (flip bind N.step)^[n]
        (some (cfg 0 o (BitstringEncoding.delimit s ++ rest) a S)) =
        some (cfg 1 (some false) rest (s.reverse ++ a) S) := by
    induction s generalizing a o with
    | nil => exact rIn_single (step_parse_false o rest a S)
    | cons c s ih =>
      have h1 := rIn_single (step_parse_true o c (BitstringEncoding.delimit s ++ rest) a S)
      have h2 := ih (c :: a) (some c)
      have := rIn_trans h1 h2
      simpa [BitstringEncoding.delimit, List.reverse_cons, List.append_assoc, Nat.add_comm] using this
  have erase_run (t a : List Bool) (o : Option Bool) (S : ∀ k, List (tm.Γ k)) :
      ∃ n ≤ t.length + 1, (flip bind N.step)^[n] (some (cfg 1 o t a S)) =
        some (cfg 2 none [] a S) := by
    induction t generalizing o with
    | nil => exact rIn_single (step_erase_nil o a S)
    | cons b t ih =>
      have := rIn_trans (rIn_single (step_erase_cons o b t a S)) (ih (some b))
      simpa [Nat.add_comm] using this
  have move_run (a : List Bool) (o : Option Bool) (S : ∀ k, List (tm.Γ k)) :
      ∃ n ≤ a.length + 1, (flip bind N.step)^[n] (some (cfg 2 o [] a S)) =
        some (liftCfg ⟨some tm.main, tm.initialState,
          Function.update S tm.k₀ ((a.map e.symm).reverse ++ S tm.k₀)⟩) := by
    induction a generalizing o S with
    | nil =>
      simp only [List.map_nil, List.reverse_nil, List.nil_append, Function.update_eq_self]
      exact rIn_single (step_move_nil o S)
    | cons c a ih =>
      have := rIn_trans (rIn_single (step_move_cons o c a S)) (ih (some c) _)
      simp only [Function.update_self, Function.update_idem] at this
      simpa [List.reverse_cons, List.append_assoc, Nat.add_comm] using this
  have initList_N (l : List Bool) :
      initList N l = cfg 0 none l [] (fun _ => []) := by
    simp only [initList, cfg, N]
    congr 1
    funext k
    rcases k with (_ | _) | k <;> rfl
  have initList_M (s : List (tm.Γ tm.k₀)) :
      liftCfg ⟨some tm.main, tm.initialState, Function.update (fun _ => []) tm.k₀ s⟩ =
        liftCfg (initList tm s) := by
    simp only [initList]
    congr 3
    funext k
    by_cases h : k = tm.k₀
    · subst h
      simp
    · rw [Function.update_of_ne h, dif_neg h]
  have haltList_lift (s : List (tm.Γ tm.k₁)) : liftCfg (haltList tm s) = haltList N s := by
    simp only [liftCfg, haltList, N]
    congr 1
    funext k
    rcases k with (_ | _) | k
    · rfl
    · rfl
    · by_cases h : k = tm.k₁
      · subst h
        simp only [mk]
      · simp only [mk, dif_neg h]
        split
        · rename_i heq
          exact absurd (Sum.inr_injective (heq : (Sum.inr k : Bool ⊕ tm.K) = Sum.inr tm.k₁)) h
        · rfl
  have run_M {s : List (tm.Γ tm.k₀)} {out : List (tm.Γ tm.k₁)} {T : ℕ}
      (h : TM2OutputsInTime tm s (some out) T) :
      ∃ n ≤ T, (flip bind N.step)^[n] (some (liftCfg (initList tm s))) =
        some (haltList N out) := by
    obtain ⟨⟨n, hn⟩, hle⟩ := h
    refine ⟨n, hle, ?_⟩
    have := iterate_lift n (some (initList tm s))
    change (flip bind N.step)^[n] (Option.map liftCfg (some (initList tm s))) = _
    rw [this]
    refine (congrArg (Option.map liftCfg) hn).trans ?_
    show some (liftCfg (haltList tm out)) = _
    rw [haltList_lift]
  refine ⟨{ tm := N
            inputAlphabet := Equiv.refl Bool
            outputAlphabet := M.outputAlphabet
            time := Polynomial.X + 2 + M.time
            outputsFun := fun p => ?_ }⟩
  set s := BitstringEncoding.bitEncode p.1
  set t := BitstringEncoding.bitEncode p.2
  have henc : (BitstringEncoding.toEncoding (α := α × γ)).encode p =
      BitstringEncoding.delimit s ++ t := rfl
  have hin : List.map ((Equiv.refl Bool : N.Γ N.k₀ ≃ Bool).invFun)
      ((BitstringEncoding.toEncoding (α := α × γ)).encode p) =
      BitstringEncoding.delimit s ++ t := by
    rw [henc]; exact List.map_id _
  have hrun : ∃ n ≤ (s.length + 1) + (t.length + 1) + (s.length + 1) + M.time.eval s.length,
      (flip bind N.step)^[n] (some (initList N (BitstringEncoding.delimit s ++ t))) =
        some (haltList N (List.map M.outputAlphabet.invFun
          ((BitstringEncoding.toEncoding (α := β)).encode (f p.1)))) := by
    rw [initList_N]
    have h1 := parse_run s t [] none (fun _ => [])
    have h2 := erase_run t (s.reverse ++ []) (some false) (fun _ => [])
    have h3 := move_run (s.reverse ++ []) none (fun _ => [])
    have h4 := run_M (M.outputsFun p.1)
    have hcfg : (List.map e.symm (s.reverse ++ [])).reverse ++ [] =
        List.map e.invFun s := by
      simp [List.map_reverse, e]
    rw [hcfg, initList_M] at h3
    have hlen : (s.reverse ++ []).length = s.length := by simp
    rw [hlen] at h3
    exact rIn_trans (rIn_trans (rIn_trans h1 h2) h3) h4
  have hn : ((BitstringEncoding.toEncoding (α := α × γ)).encode p).length =
      2 * s.length + 1 + t.length := by
    rw [henc]; simp [BitstringEncoding.length_delimit]
  have hb : (s.length + 1) + (t.length + 1) + (s.length + 1) + M.time.eval s.length ≤
      (Polynomial.X + 2 + M.time).eval
        ((BitstringEncoding.toEncoding (α := α × γ)).encode p).length := by
    rw [hn]
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_ofNat]
    have := eval_mono M.time (show s.length ≤ 2 * s.length + 1 + t.length by omega)
    omega
  have key : ∀ l : List Bool, l = BitstringEncoding.delimit s ++ t →
      TM2OutputsInTime N l
        (some (List.map M.outputAlphabet.invFun
          ((BitstringEncoding.toEncoding (α := β)).encode (f p.1))))
        ((Polynomial.X + 2 + M.time).eval
          ((BitstringEncoding.toEncoding (α := α × γ)).encode p).length) := by
    rintro l rfl
    exact Classical.choice (by
      obtain ⟨n, hle, he⟩ := rIn_mono hrun hb
      exact ⟨⟨⟨n, he⟩, hle⟩⟩)
  exact key _ hin

end OMA.R_ComplexityTheory_P_eq_BPP_R1


namespace OMA.PolyTimeLib

open ComplexityTheory BitstringEncoding Turing Computability StateTransition
open OMA.R_ComplexityTheory_P_eq_BPP_R1 (rIn_single rIn_trans rIn_mono eval_mono)

/- ### Stack growth -/

/-- Number of pushes in a statement: an upper bound on how much one step grows any stack. -/
def stmtPushes {K : Type} {Γ : K → Type} {Λ σ : Type} : TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => stmtPushes q + 1
  | .peek _ _ q => stmtPushes q
  | .pop _ _ q => stmtPushes q
  | .load _ q => stmtPushes q
  | .branch _ q₁ q₂ => max (stmtPushes q₁) (stmtPushes q₂)
  | .goto _ => 0
  | .halt => 0

lemma stepAux_stk_length {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    (q : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) (j : K) :
    ((TM2.stepAux q v S).stk j).length ≤ (S j).length + stmtPushes q := by
  induction q generalizing v S with
  | push k f q ih =>
    refine (ih _ _).trans ?_
    simp only [stmtPushes]
    by_cases h : j = k
    · subst h; simp; omega
    · rw [Function.update_of_ne h]; omega
  | peek k f q ih => exact (ih _ _).trans (by simp [stmtPushes])
  | pop k f q ih =>
    refine (ih _ _).trans ?_
    simp only [stmtPushes]
    by_cases h : j = k
    · subst h; simp
    · rw [Function.update_of_ne h]
  | load a q ih => exact (ih _ _).trans (by simp [stmtPushes])
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [TM2.stepAux, stmtPushes]
    cases f v
    · exact (ih₂ _ _).trans (by omega)
    · exact (ih₁ _ _).trans (by omega)
  | goto f => simp [TM2.stepAux]
  | halt => simp [TM2.stepAux]

/-- The largest number of pushes of any statement of the machine. -/
def maxPushes (tm : FinTM2) : ℕ :=
  letI := tm.ΛFin
  Finset.univ.sup fun l => stmtPushes (tm.m l)

lemma step_stk_length (tm : FinTM2) {c d : tm.Cfg} (h : tm.step c = some d) (j : tm.K) :
    (d.stk j).length ≤ (c.stk j).length + maxPushes tm := by
  rcases c with ⟨_ | l, v, S⟩
  · simp [FinTM2.step, TM2.step] at h
  · simp only [FinTM2.step, TM2.step] at h
    cases Option.some.inj h
    refine (stepAux_stk_length _ _ _ _).trans ?_
    letI := tm.ΛFin
    have : stmtPushes (tm.m l) ≤ maxPushes tm :=
      Finset.le_sup (f := fun l => stmtPushes (tm.m l)) (Finset.mem_univ l)
    exact Nat.add_le_add_left this _

lemma iterate_none {σ : Type} (f : σ → Option σ) (n : ℕ) :
    (flip bind f)^[n] none = none := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply]; exact ih

lemma iterate_stk_length (tm : FinTM2) (n : ℕ) :
    ∀ (c d : tm.Cfg), (flip bind tm.step)^[n] (some c) = some d →
      ∀ j, (d.stk j).length ≤ (c.stk j).length + maxPushes tm * n := by
  induction n with
  | zero =>
    intro c d h j
    simp only [Function.iterate_zero, id, Option.some.injEq] at h
    subst h; simp
  | succ n ih =>
    intro c d h j
    rw [Function.iterate_succ_apply] at h
    change (flip bind tm.step)^[n] (tm.step c) = some d at h
    cases hc : tm.step c with
    | none => rw [hc, iterate_none] at h; exact absurd h (by simp)
    | some c' =>
      rw [hc] at h
      have h1 := ih c' d h j
      have h2 := step_stk_length tm hc j
      rw [Nat.mul_succ]; omega

lemma initList_stk_length (tm : FinTM2) (s : List (tm.Γ tm.k₀)) (k : tm.K) :
    ((initList tm s).stk k).length ≤ s.length := by
  simp only [initList]
  split
  · rename_i h
    subst h
    rfl
  · simp

lemma haltList_stk_k₁ (tm : FinTM2) (s : List (tm.Γ tm.k₁)) :
    (haltList tm s).stk tm.k₁ = s := by
  simp [haltList]

/-- The output of a run is at most the input plus `maxPushes` per step. -/
lemma output_length_le (tm : FinTM2) {s : List (tm.Γ tm.k₀)} {out : List (tm.Γ tm.k₁)} {T : ℕ}
    (h : TM2OutputsInTime tm s (some out) T) : out.length ≤ s.length + maxPushes tm * T := by
  obtain ⟨⟨n, hn⟩, hle⟩ := h
  have := iterate_stk_length tm n _ _ hn tm.k₁
  rw [haltList_stk_k₁] at this
  have h2 := initList_stk_length tm s tm.k₁
  have h3 : maxPushes tm * n ≤ maxPushes tm * T := Nat.mul_le_mul_left _ hle
  omega


/- ### The composed machine -/

section Comp

variable (M1 M2 : FinTM2)

/-- Stacks of the composed machine: those of `M1`, those of `M2`, and one Bool buffer. -/
abbrev compK := M1.K ⊕ (M2.K ⊕ Unit)

/-- Alphabets of the composed machine. -/
abbrev compΓ (k : compK M1 M2) : Type :=
  Sum.casesOn (motive := fun _ => Type) k M1.Γ
    (fun k => Sum.casesOn (motive := fun _ => Type) k M2.Γ (fun _ => Bool))

/-- Labels: those of `M1`, those of `M2`, and two copy phases. -/
abbrev compΛ := M1.Λ ⊕ (M2.Λ ⊕ Bool)

/-- States: both machines' states and one buffered bit. -/
abbrev compσ := M1.σ × M2.σ × Option Bool

/-- `M1`'s statements, with `halt` replaced by a jump to the copy phase. -/
def lift1 : TM2.Stmt M1.Γ M1.Λ M1.σ → TM2.Stmt (compΓ M1 M2) (compΛ M1 M2) (compσ M1 M2)
  | .push k f q => .push (Sum.inl k) (fun v => f v.1) (lift1 q)
  | .peek k f q => .peek (Sum.inl k) (fun v o => (f v.1 o, v.2)) (lift1 q)
  | .pop k f q => .pop (Sum.inl k) (fun v o => (f v.1 o, v.2)) (lift1 q)
  | .load a q => .load (fun v => (a v.1, v.2)) (lift1 q)
  | .branch f q₁ q₂ => .branch (fun v => f v.1) (lift1 q₁) (lift1 q₂)
  | .goto f => .goto (fun v => Sum.inl (f v.1))
  | .halt => .goto (fun _ => Sum.inr (Sum.inr false))

/-- `M2`'s statements. -/
def lift2 : TM2.Stmt M2.Γ M2.Λ M2.σ → TM2.Stmt (compΓ M1 M2) (compΛ M1 M2) (compσ M1 M2)
  | .push k f q => .push (Sum.inr (Sum.inl k)) (fun v => f v.2.1) (lift2 q)
  | .peek k f q => .peek (Sum.inr (Sum.inl k)) (fun v o => (v.1, f v.2.1 o, v.2.2)) (lift2 q)
  | .pop k f q => .pop (Sum.inr (Sum.inl k)) (fun v o => (v.1, f v.2.1 o, v.2.2)) (lift2 q)
  | .load a q => .load (fun v => (v.1, a v.2.1, v.2.2)) (lift2 q)
  | .branch f q₁ q₂ => .branch (fun v => f v.2.1) (lift2 q₁) (lift2 q₂)
  | .goto f => .goto (fun v => Sum.inr (Sum.inl (f v.2.1)))
  | .halt => .halt

variable (e1 : M1.Γ M1.k₁ → Bool) (e2 : Bool → M2.Γ M2.k₀)

/-- The program of the composed machine. Phase `false` moves `M1`'s output onto the buffer
(reversing it), phase `true` moves the buffer onto `M2`'s input (reversing it back). -/
def compProg : compΛ M1 M2 → TM2.Stmt (compΓ M1 M2) (compΛ M1 M2) (compσ M1 M2)
  | .inl l => lift1 M1 M2 (M1.m l)
  | .inr (.inl l) => lift2 M1 M2 (M2.m l)
  | .inr (.inr false) =>
    .pop (Sum.inl M1.k₁) (fun v o => (v.1, v.2.1, o.map e1)) <|
      .branch (fun v => v.2.2.isSome)
        (.push (Sum.inr (Sum.inr ())) (fun v => v.2.2.getD false) <|
          .goto fun _ => Sum.inr (Sum.inr false))
        (.goto fun _ => Sum.inr (Sum.inr true))
  | .inr (.inr true) =>
    .pop (Sum.inr (Sum.inr ())) (fun v o => (v.1, v.2.1, o)) <|
      .branch (fun v => v.2.2.isSome)
        (.push (Sum.inr (Sum.inl M2.k₀)) (fun v => e2 (v.2.2.getD false)) <|
          .goto fun _ => Sum.inr (Sum.inr true))
        (.goto fun _ => Sum.inr (Sum.inl M2.main))

/-- The composed machine. -/
def compTM : FinTM2 :=
  letI := M1.kFin; letI := M2.kFin; letI := M1.ΛFin; letI := M2.ΛFin
  letI := M1.σFin; letI := M2.σFin
  { K := compK M1 M2
    k₀ := Sum.inl M1.k₀
    k₁ := Sum.inr (Sum.inl M2.k₁)
    Γ := compΓ M1 M2
    Λ := compΛ M1 M2
    main := Sum.inl M1.main
    σ := compσ M1 M2
    initialState := (M1.initialState, M2.initialState, none)
    Γk₀Fin := M1.Γk₀Fin
    m := compProg M1 M2 e1 e2 }

/-- Stacks of the composed machine from stacks of the parts and the buffer. -/
def mkStk (S1 : ∀ k, List (M1.Γ k)) (S2 : ∀ k, List (M2.Γ k)) (a : List Bool) :
    ∀ k : compK M1 M2, List (compΓ M1 M2 k)
  | .inl k => S1 k
  | .inr (.inl k) => S2 k
  | .inr (.inr _) => a

end Comp


section CompLemmas

variable (M1 M2 : FinTM2) (e1 : M1.Γ M1.k₁ → Bool) (e2 : Bool → M2.Γ M2.k₀)

lemma mkStk_update_inl (S1 : ∀ k, List (M1.Γ k)) (S2 : ∀ k, List (M2.Γ k)) (a : List Bool)
    (k : M1.K) (v : List (M1.Γ k)) :
    Function.update (mkStk M1 M2 S1 S2 a) (Sum.inl k) v =
      mkStk M1 M2 (Function.update S1 k v) S2 a := by
  funext k'
  rcases k' with k' | k' | u
  · by_cases h : k' = k
    · subst h; simp [mkStk]
    · rw [Function.update_of_ne (by simpa using h)]
      simp [mkStk, Function.update_of_ne h]
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl

lemma mkStk_update_inr (S1 : ∀ k, List (M1.Γ k)) (S2 : ∀ k, List (M2.Γ k)) (a : List Bool)
    (k : M2.K) (v : List (M2.Γ k)) :
    Function.update (mkStk M1 M2 S1 S2 a) (Sum.inr (Sum.inl k)) v =
      mkStk M1 M2 S1 (Function.update S2 k v) a := by
  funext k'
  rcases k' with k' | k' | u
  · rw [Function.update_of_ne (by simp)]; rfl
  · by_cases h : k' = k
    · subst h; simp [mkStk]
    · rw [Function.update_of_ne (by simpa using h)]
      simp [mkStk, Function.update_of_ne h]
  · rw [Function.update_of_ne (by simp)]; rfl

lemma mkStk_update_buf (S1 : ∀ k, List (M1.Γ k)) (S2 : ∀ k, List (M2.Γ k)) (a a' : List Bool) :
    Function.update (mkStk M1 M2 S1 S2 a) (Sum.inr (Sum.inr ())) a' = mkStk M1 M2 S1 S2 a' := by
  funext k'
  rcases k' with k' | k' | u
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
  · cases u; simp [mkStk]

/-- Configurations of `M1` inside the composed machine; a halted `M1` sits at the copy phase. -/
def liftCfg1 (c : TM2.Cfg M1.Γ M1.Λ M1.σ) : TM2.Cfg (compΓ M1 M2) (compΛ M1 M2) (compσ M1 M2) :=
  ⟨c.l.elim (some (Sum.inr (Sum.inr false))) (fun l => some (Sum.inl l)),
    (c.var, M2.initialState, none), mkStk M1 M2 c.stk (fun _ => []) []⟩

/-- Configurations of `M2` inside the composed machine. -/
def liftCfg2 (c : TM2.Cfg M2.Γ M2.Λ M2.σ) : TM2.Cfg (compΓ M1 M2) (compΛ M1 M2) (compσ M1 M2) :=
  ⟨c.l.map (fun l => Sum.inr (Sum.inl l)), (M1.initialState, c.var, none),
    mkStk M1 M2 (fun _ => []) c.stk []⟩

lemma stepAux_lift1 (q : TM2.Stmt M1.Γ M1.Λ M1.σ) (v : M1.σ) (S : ∀ k, List (M1.Γ k)) :
    TM2.stepAux (lift1 M1 M2 q) (v, M2.initialState, none) (mkStk M1 M2 S (fun _ => []) []) =
      liftCfg1 M1 M2 (TM2.stepAux q v S) := by
  induction q generalizing v S with
  | push k f q ih =>
    simp only [lift1, TM2.stepAux]
    rw [show mkStk M1 M2 S (fun _ => []) [] (Sum.inl k) = S k from rfl, mkStk_update_inl]
    exact ih _ _
  | peek k f q ih =>
    simp only [lift1, TM2.stepAux]
    exact ih _ _
  | pop k f q ih =>
    simp only [lift1, TM2.stepAux]
    rw [show mkStk M1 M2 S (fun _ => []) [] (Sum.inl k) = S k from rfl, mkStk_update_inl]
    exact ih _ _
  | load a q ih =>
    simp only [lift1, TM2.stepAux]
    exact ih _ _
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [lift1, TM2.stepAux, ih₁, ih₂]
    cases f v <;> rfl
  | goto f => rfl
  | halt => rfl

lemma stepAux_lift2 (q : TM2.Stmt M2.Γ M2.Λ M2.σ) (v : M2.σ) (S : ∀ k, List (M2.Γ k)) :
    TM2.stepAux (lift2 M1 M2 q) (M1.initialState, v, none) (mkStk M1 M2 (fun _ => []) S []) =
      liftCfg2 M1 M2 (TM2.stepAux q v S) := by
  induction q generalizing v S with
  | push k f q ih =>
    simp only [lift2, TM2.stepAux]
    rw [show mkStk M1 M2 (fun _ => []) S [] (Sum.inr (Sum.inl k)) = S k from rfl,
      mkStk_update_inr]
    exact ih _ _
  | peek k f q ih =>
    simp only [lift2, TM2.stepAux]
    exact ih _ _
  | pop k f q ih =>
    simp only [lift2, TM2.stepAux]
    rw [show mkStk M1 M2 (fun _ => []) S [] (Sum.inr (Sum.inl k)) = S k from rfl,
      mkStk_update_inr]
    exact ih _ _
  | load a q ih =>
    simp only [lift2, TM2.stepAux]
    exact ih _ _
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [lift2, TM2.stepAux, ih₁, ih₂]
    cases f v <;> rfl
  | goto f => rfl
  | halt => rfl

lemma step_lift1 (l : M1.Λ) (v : M1.σ) (S : ∀ k, List (M1.Γ k)) :
    (compTM M1 M2 e1 e2).step (liftCfg1 M1 M2 ⟨some l, v, S⟩) =
      some (liftCfg1 M1 M2 (TM2.stepAux (M1.m l) v S)) := by
  show some (TM2.stepAux (lift1 M1 M2 (M1.m l)) (v, M2.initialState, none)
    (mkStk M1 M2 S (fun _ => []) [])) = _
  rw [stepAux_lift1]

lemma step_lift2 (c : TM2.Cfg M2.Γ M2.Λ M2.σ) :
    (compTM M1 M2 e1 e2).step (liftCfg2 M1 M2 c) = (M2.step c).map (liftCfg2 M1 M2) := by
  rcases c with ⟨_ | l, v, S⟩
  · rfl
  · show some (TM2.stepAux (lift2 M1 M2 (M2.m l)) (M1.initialState, v, none)
      (mkStk M1 M2 (fun _ => []) S [])) = _
    rw [stepAux_lift2]
    rfl

lemma run_lift1 (n : ℕ) : ∀ (c d : TM2.Cfg M1.Γ M1.Λ M1.σ),
    (flip bind M1.step)^[n] (some c) = some d →
      (flip bind (compTM M1 M2 e1 e2).step)^[n] (some (liftCfg1 M1 M2 c)) =
        some (liftCfg1 M1 M2 d) := by
  induction n with
  | zero =>
    intro c d h
    cases Option.some.inj h
    rfl
  | succ n ih =>
    intro c d h
    rw [Function.iterate_succ_apply] at h ⊢
    change (flip bind M1.step)^[n] (M1.step c) = some d at h
    rcases c with ⟨_ | l, v, S⟩
    · change (flip bind M1.step)^[n] none = some d at h
      rw [iterate_none] at h; exact absurd h (by simp)
    · change (flip bind M1.step)^[n] (some (TM2.stepAux (M1.m l) v S)) = some d at h
      change (flip bind (compTM M1 M2 e1 e2).step)^[n]
        ((compTM M1 M2 e1 e2).step (liftCfg1 M1 M2 ⟨some l, v, S⟩)) = _
      rw [step_lift1]
      exact ih _ _ h

lemma run_lift2 (n : ℕ) (o : Option (TM2.Cfg M2.Γ M2.Λ M2.σ)) :
    (flip bind (compTM M1 M2 e1 e2).step)^[n] (o.map (liftCfg2 M1 M2)) =
      ((flip bind M2.step)^[n] o).map (liftCfg2 M1 M2) := by
  have hs : Function.Semiconj (Option.map (liftCfg2 M1 M2)) (flip bind M2.step)
      (flip bind (compTM M1 M2 e1 e2).step) := by
    intro o
    rcases o with _ | c
    · rfl
    · show (M2.step c).map (liftCfg2 M1 M2) = (compTM M1 M2 e1 e2).step (liftCfg2 M1 M2 c)
      rw [step_lift2]
  exact ((hs.iterate_right n) o).symm

end CompLemmas


section CompCopy

variable (M1 M2 : FinTM2) (e1 : M1.Γ M1.k₁ → Bool) (e2 : Bool → M2.Γ M2.k₀)

/-- A configuration in one of the two copy phases. -/
def copyCfg (b : Bool) (o : Option Bool) (S1 : ∀ k, List (M1.Γ k)) (S2 : ∀ k, List (M2.Γ k))
    (a : List Bool) : TM2.Cfg (compΓ M1 M2) (compΛ M1 M2) (compσ M1 M2) :=
  ⟨some (Sum.inr (Sum.inr b)), (M1.initialState, M2.initialState, o), mkStk M1 M2 S1 S2 a⟩

lemma step_copy0_cons (o : Option Bool) (S1 : ∀ k, List (M1.Γ k)) (S2 : ∀ k, List (M2.Γ k))
    (a : List Bool) (x : M1.Γ M1.k₁) (t : List (M1.Γ M1.k₁)) (h : S1 M1.k₁ = x :: t) :
    (compTM M1 M2 e1 e2).step (copyCfg M1 M2 false o S1 S2 a) =
      some (copyCfg M1 M2 false (some (e1 x)) (Function.update S1 M1.k₁ t) S2 (e1 x :: a)) := by
  show some (TM2.stepAux (compProg M1 M2 e1 e2 (Sum.inr (Sum.inr false)))
    (M1.initialState, M2.initialState, o) (mkStk M1 M2 S1 S2 a)) = _
  simp only [compProg, TM2.stepAux]
  rw [show mkStk M1 M2 S1 S2 a (Sum.inl M1.k₁) = S1 M1.k₁ from rfl, h, mkStk_update_inl]
  simp only [List.head?_cons, List.tail_cons, Option.map_some, Option.isSome_some, cond_true,
    Option.getD_some]
  rw [show mkStk M1 M2 (Function.update S1 M1.k₁ t) S2 a (Sum.inr (Sum.inr ())) = a from rfl,
    mkStk_update_buf]
  rfl

lemma step_copy0_nil (o : Option Bool) (S1 : ∀ k, List (M1.Γ k)) (S2 : ∀ k, List (M2.Γ k))
    (a : List Bool) (h : S1 M1.k₁ = []) :
    (compTM M1 M2 e1 e2).step (copyCfg M1 M2 false o S1 S2 a) =
      some (copyCfg M1 M2 true none S1 S2 a) := by
  show some (TM2.stepAux (compProg M1 M2 e1 e2 (Sum.inr (Sum.inr false)))
    (M1.initialState, M2.initialState, o) (mkStk M1 M2 S1 S2 a)) = _
  simp only [compProg, TM2.stepAux]
  rw [show mkStk M1 M2 S1 S2 a (Sum.inl M1.k₁) = S1 M1.k₁ from rfl, h, mkStk_update_inl]
  simp only [List.head?_nil, List.tail_nil, Option.map_none, Option.isSome_none, cond_false]
  rw [← h, Function.update_eq_self]
  rfl

lemma step_copy1_cons (o : Option Bool) (S1 : ∀ k, List (M1.Γ k)) (S2 : ∀ k, List (M2.Γ k))
    (b : Bool) (a : List Bool) :
    (compTM M1 M2 e1 e2).step (copyCfg M1 M2 true o S1 S2 (b :: a)) =
      some (copyCfg M1 M2 true (some b) S1 (Function.update S2 M2.k₀ (e2 b :: S2 M2.k₀)) a) := by
  show some (TM2.stepAux (compProg M1 M2 e1 e2 (Sum.inr (Sum.inr true)))
    (M1.initialState, M2.initialState, o) (mkStk M1 M2 S1 S2 (b :: a))) = _
  simp only [compProg, TM2.stepAux]
  rw [show mkStk M1 M2 S1 S2 (b :: a) (Sum.inr (Sum.inr ())) = b :: a from rfl, mkStk_update_buf]
  simp only [List.head?_cons, List.tail_cons, Option.isSome_some, cond_true, Option.getD_some]
  rw [show mkStk M1 M2 S1 S2 a (Sum.inr (Sum.inl M2.k₀)) = S2 M2.k₀ from rfl, mkStk_update_inr]
  rfl

lemma step_copy1_nil (o : Option Bool) (S2 : ∀ k, List (M2.Γ k)) :
    (compTM M1 M2 e1 e2).step (copyCfg M1 M2 true o (fun _ => []) S2 []) =
      some (liftCfg2 M1 M2 ⟨some M2.main, M2.initialState, S2⟩) := by
  show some (TM2.stepAux (compProg M1 M2 e1 e2 (Sum.inr (Sum.inr true)))
    (M1.initialState, M2.initialState, o) (mkStk M1 M2 (fun _ => []) S2 [])) = _
  simp only [compProg, TM2.stepAux]
  rw [show mkStk M1 M2 (fun _ => []) S2 [] (Sum.inr (Sum.inr ())) = [] from rfl, mkStk_update_buf]
  rfl

lemma copy0_run (S2 : ∀ k, List (M2.Γ k)) (out : List (M1.Γ M1.k₁)) :
    ∀ (o : Option Bool) (S1 : ∀ k, List (M1.Γ k)) (a : List Bool), S1 M1.k₁ = out →
      ∃ n ≤ out.length + 1, (flip bind (compTM M1 M2 e1 e2).step)^[n]
        (some (copyCfg M1 M2 false o S1 S2 a)) =
        some (copyCfg M1 M2 true none (Function.update S1 M1.k₁ []) S2
          ((out.map e1).reverse ++ a)) := by
  induction out with
  | nil =>
    intro o S1 a h
    have h' : Function.update S1 M1.k₁ [] = S1 := by rw [← h, Function.update_eq_self]
    rw [h']
    exact rIn_single (step_copy0_nil M1 M2 e1 e2 o S1 S2 a h)
  | cons x t ih =>
    intro o S1 a h
    have h1 := rIn_single (step_copy0_cons M1 M2 e1 e2 o S1 S2 a x t h)
    have h2 := ih (some (e1 x)) (Function.update S1 M1.k₁ t) (e1 x :: a) (by simp)
    obtain ⟨n, hn, he⟩ := rIn_trans h1 h2
    refine ⟨n, by simp only [List.length_cons]; omega, he.trans ?_⟩
    congr 2
    · exact Function.update_idem _ _ _
    · simp

lemma copy1_run (a : List Bool) :
    ∀ (o : Option Bool) (S2 : ∀ k, List (M2.Γ k)),
      ∃ n ≤ a.length + 1, (flip bind (compTM M1 M2 e1 e2).step)^[n]
        (some (copyCfg M1 M2 true o (fun _ => []) S2 a)) =
        some (liftCfg2 M1 M2 ⟨some M2.main, M2.initialState,
          Function.update S2 M2.k₀ ((a.map e2).reverse ++ S2 M2.k₀)⟩) := by
  induction a with
  | nil =>
    intro o S2
    simp only [List.map_nil, List.reverse_nil, List.nil_append, Function.update_eq_self]
    exact rIn_single (step_copy1_nil M1 M2 e1 e2 o S2)
  | cons b a ih =>
    intro o S2
    have h1 := rIn_single (step_copy1_cons M1 M2 e1 e2 o (fun _ => []) S2 b a)
    have h2 := ih (some b) (Function.update S2 M2.k₀ (e2 b :: S2 M2.k₀))
    obtain ⟨n, hn, he⟩ := rIn_trans h1 h2
    refine ⟨n, by simp only [List.length_cons]; omega, he.trans ?_⟩
    congr 3
    rw [Function.update_idem, Function.update_self]
    simp

lemma initList_comp (s : List (M1.Γ M1.k₀)) :
    initList (compTM M1 M2 e1 e2) s = liftCfg1 M1 M2 (initList M1 s) := by
  simp only [initList, liftCfg1]
  congr 1
  funext k
  rcases k with k | k | u
  · by_cases h : k = M1.k₀
    · subst h; simp [mkStk, compTM]; rfl
    · simp [mkStk, compTM, h]
  · simp [mkStk, compTM]
  · simp [mkStk, compTM]

lemma initList_eq_update (s : List (M2.Γ M2.k₀)) :
    (⟨some M2.main, M2.initialState, Function.update (fun _ => []) M2.k₀ s⟩ :
      TM2.Cfg M2.Γ M2.Λ M2.σ) = initList M2 s := by
  simp only [initList]
  congr 1
  funext k
  by_cases h : k = M2.k₀
  · subst h; simp
  · rw [Function.update_of_ne h, dif_neg h]

lemma haltList_update_k₁ (out : List (M1.Γ M1.k₁)) :
    Function.update (haltList M1 out).stk M1.k₁ [] = fun _ => [] := by
  funext k
  by_cases h : k = M1.k₁
  · subst h; simp
  · rw [Function.update_of_ne h]; simp [haltList, h]

lemma haltList_comp (out : List (M2.Γ M2.k₁)) :
    liftCfg2 M1 M2 (haltList M2 out) = haltList (compTM M1 M2 e1 e2) out := by
  simp only [liftCfg2, haltList]
  congr 1
  funext k
  rcases k with k | k | u
  · simp [mkStk, compTM]
  · by_cases h : k = M2.k₁
    · subst h; simp [mkStk, compTM]; rfl
    · simp [mkStk, compTM, h]
  · simp [mkStk, compTM]

end CompCopy


/-- Composition of polynomial-time machines whose intermediate alphabet is `Bool`. -/
theorem tm2_comp {α β γ αΓ γΓ : Type} {ea : α → List αΓ} {eb : β → List Bool}
    {ec : γ → List γΓ} {f : α → β} {g : β → γ} (h1 : TM2ComputableInPolyTime ea eb f)
    (h2 : TM2ComputableInPolyTime eb ec g) : Nonempty (TM2ComputableInPolyTime ea ec (g ∘ f)) := by
  classical
  let M1 := h1.tm
  let M2 := h2.tm
  let e1 : M1.Γ M1.k₁ → Bool := h1.outputAlphabet
  let e2 : Bool → M2.Γ M2.k₀ := h2.inputAlphabet.symm
  let c := maxPushes M1
  let N := compTM M1 M2 e1 e2
  let P : Polynomial ℕ := Polynomial.X + Polynomial.C c * h1.time
  let T : Polynomial ℕ := h1.time + 2 * P + 3 + h2.time.comp P
  refine ⟨⟨⟨N, h1.inputAlphabet, h2.outputAlphabet⟩, T, fun a => ?_⟩⟩
  set L := (ea a).length with hL
  set s1 : List (M1.Γ M1.k₀) := List.map h1.inputAlphabet.invFun (ea a) with hs1
  set out : List (M1.Γ M1.k₁) := List.map h1.outputAlphabet.invFun (eb (f a)) with hout
  set s2 : List (M2.Γ M2.k₀) := List.map h2.inputAlphabet.invFun (eb (f a)) with hs2
  set out2 : List (M2.Γ M2.k₁) := List.map h2.outputAlphabet.invFun (ec (g (f a))) with hout2
  have hr1 : TM2OutputsInTime M1 s1 (some out) (h1.time.eval L) := h1.outputsFun a
  have hlen := output_length_le M1 hr1
  obtain ⟨⟨n1, hn1⟩, hle1⟩ := hr1
  have hr2 : TM2OutputsInTime M2 s2 (some out2) (h2.time.eval (eb (f a)).length) :=
    h2.outputsFun (f a)
  obtain ⟨⟨n2, hn2⟩, hle2⟩ := hr2
  have A : ∃ n ≤ n1, (flip bind N.step)^[n] (some (initList N s1)) =
      some (copyCfg M1 M2 false none (haltList M1 out).stk (fun _ => []) []) := by
    refine ⟨n1, le_rfl, ?_⟩
    rw [initList_comp]
    exact run_lift1 M1 M2 e1 e2 n1 _ _ hn1
  have B := copy0_run M1 M2 e1 e2 (fun _ => []) out none (haltList M1 out).stk []
    (haltList_stk_k₁ M1 out)
  rw [haltList_update_k₁] at B
  have C := copy1_run M1 M2 e1 e2 ((out.map e1).reverse ++ []) none (fun _ => [])
  have hmid : ((((out.map e1).reverse ++ []).map e2).reverse ++ ([] : List (M2.Γ M2.k₀))) = s2 := by
    simp only [List.append_nil, List.map_reverse, List.reverse_reverse, List.map_map, hout, hs2]
    congr 1
    funext b
    simp [e1, e2]
  rw [hmid, initList_eq_update] at C
  have D : ∃ n ≤ n2, (flip bind N.step)^[n] (some (liftCfg2 M1 M2 (initList M2 s2))) =
      some (haltList N out2) := by
    refine ⟨n2, le_rfl, ?_⟩
    have := run_lift2 M1 M2 e1 e2 n2 (some (initList M2 s2))
    exact this.trans ((congrArg (Option.map (liftCfg2 M1 M2)) hn2).trans
      (congrArg some (haltList_comp M1 M2 e1 e2 out2)))
  have hall := rIn_trans (rIn_trans (rIn_trans A B) C) D
  have hs1L : s1.length = L := by simp [hs1, hL]
  have houtL : out.length = (eb (f a)).length := by simp [hout]
  have hlen' : out.length ≤ L + c * h1.time.eval L := by
    have := hlen; rw [hs1L] at this; exact this
  have hPL : P.eval L = L + c * h1.time.eval L := by
    simp [P]
  have h2b : h2.time.eval (eb (f a)).length ≤ h2.time.eval (L + c * h1.time.eval L) := by
    apply eval_mono; rw [← houtL]; exact hlen'
  have hTL : T.eval L = h1.time.eval L + 2 * (L + c * h1.time.eval L) + 3 +
      h2.time.eval (L + c * h1.time.eval L) := by
    simp only [T, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat,
      Polynomial.eval_comp, hPL]
  have hb : n1 + (out.length + 1) + (((out.map e1).reverse ++ []).length + 1) + n2 ≤ T.eval L := by
    rw [hTL]
    simp only [List.length_append, List.length_reverse, List.length_map, List.length_nil,
      Nat.add_zero]
    have hle1' : n1 ≤ h1.time.eval L := hle1
    have hle2' : n2 ≤ h2.time.eval (eb (f a)).length := hle2
    omega
  exact Classical.choice (by
    obtain ⟨n, hle, he⟩ := rIn_mono hall hb
    exact ⟨⟨⟨n, he⟩, hle⟩⟩)

theorem isPolyTime_comp {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β]
    [BitstringEncoding γ] {f : α → β} {g : β → γ} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (g ∘ f) := by
  obtain ⟨M1⟩ := hf
  obtain ⟨M2⟩ := hg
  exact tm2_comp M1 M2


/- ### Running a machine on the second component -/

section PMR

variable (M : FinTM2)

/-- Stacks: input, stash, buffer (all Bool), then `M`'s. -/
abbrev pmrΓ (k : Fin 3 ⊕ M.K) : Type := Sum.casesOn (motive := fun _ => Type) k (fun _ => Bool) M.Γ

abbrev pmrΛ := M.Λ ⊕ Fin 5

abbrev pmrσ := M.σ × Option Bool

/-- `M`'s statements, with `halt` replaced by a jump to phase 3. -/
def liftP : TM2.Stmt M.Γ M.Λ M.σ → TM2.Stmt (pmrΓ M) (pmrΛ M) (pmrσ M)
  | .push k f q => .push (Sum.inr k) (fun v => f v.1) (liftP q)
  | .peek k f q => .peek (Sum.inr k) (fun v o => (f v.1 o, v.2)) (liftP q)
  | .pop k f q => .pop (Sum.inr k) (fun v o => (f v.1 o, v.2)) (liftP q)
  | .load a q => .load (fun v => (a v.1, v.2)) (liftP q)
  | .branch f q₁ q₂ => .branch (fun v => f v.1) (liftP q₁) (liftP q₂)
  | .goto f => .goto (fun v => Sum.inl (f v.1))
  | .halt => .goto (fun _ => Sum.inr 3)

variable (ei : Bool → M.Γ M.k₀) (eo : Bool → M.Γ M.k₁)

def pmr0 : TM2.Stmt (pmrΓ M) (pmrΛ M) (pmrσ M) :=
  .pop (Sum.inl 0) (fun v o => (v.1, o)) <|
    .branch (fun v => v.2 == some true)
      (.pop (Sum.inl 0) (fun v o => (v.1, o)) <|
        .push (Sum.inl 1) (fun v => v.2.getD false) <| .goto fun _ => Sum.inr 0)
      (.goto fun _ => Sum.inr 1)

def pmr1 : TM2.Stmt (pmrΓ M) (pmrΛ M) (pmrσ M) :=
  .pop (Sum.inl 0) (fun v o => (v.1, o)) <|
    .branch (fun v => v.2.isSome)
      (.push (Sum.inl 2) (fun v => v.2.getD false) <| .goto fun _ => Sum.inr 1)
      (.goto fun _ => Sum.inr 2)

def pmr2 : TM2.Stmt (pmrΓ M) (pmrΛ M) (pmrσ M) :=
  .pop (Sum.inl 2) (fun v o => (v.1, o)) <|
    .branch (fun v => v.2.isSome)
      (.push (Sum.inr M.k₀) (fun v => ei (v.2.getD false)) <| .goto fun _ => Sum.inr 2)
      (.goto fun _ => Sum.inl M.main)

def pmr3 : TM2.Stmt (pmrΓ M) (pmrΛ M) (pmrσ M) :=
  .push (Sum.inr M.k₁) (fun _ => eo false) <| .goto fun _ => Sum.inr 4

def pmr4 : TM2.Stmt (pmrΓ M) (pmrΛ M) (pmrσ M) :=
  .pop (Sum.inl 1) (fun v o => (v.1, o)) <|
    .branch (fun v => v.2.isSome)
      (.push (Sum.inr M.k₁) (fun v => eo (v.2.getD false)) <|
        .push (Sum.inr M.k₁) (fun _ => eo true) <| .goto fun _ => Sum.inr 4)
      .halt

/-- Phases: 0 parse the first block into the stash, 1 move the rest to the buffer, 2 buffer to
`M`'s input, 3 push the block terminator, 4 stash onto the output. -/
def pmrProg : pmrΛ M → TM2.Stmt (pmrΓ M) (pmrΛ M) (pmrσ M)
  | .inl l => liftP M (M.m l)
  | .inr p =>
    if p = 0 then pmr0 M else if p = 1 then pmr1 M else if p = 2 then pmr2 M ei
    else if p = 3 then pmr3 M eo else pmr4 M eo

def pmrTM : FinTM2 :=
  letI := M.kFin; letI := M.ΛFin; letI := M.σFin
  { K := Fin 3 ⊕ M.K
    k₀ := Sum.inl 0
    k₁ := Sum.inr M.k₁
    Γ := pmrΓ M
    Λ := pmrΛ M
    main := Sum.inr 0
    σ := pmrσ M
    initialState := (M.initialState, none)
    Γk₀Fin := inferInstanceAs (Fintype Bool)
    m := pmrProg M ei eo }

def pmrStk (i st b : List Bool) (S : ∀ k, List (M.Γ k)) : ∀ k : Fin 3 ⊕ M.K, List (pmrΓ M k)
  | .inl j => if j = 0 then i else if j = 1 then st else b
  | .inr k => S k

lemma pmrStk_update_inr (i st b : List Bool) (S : ∀ k, List (M.Γ k)) (k : M.K)
    (v : List (M.Γ k)) :
    Function.update (pmrStk M i st b S) (Sum.inr k) v = pmrStk M i st b (Function.update S k v) := by
  funext k'
  rcases k' with j | k'
  · rw [Function.update_of_ne (by simp)]; rfl
  · by_cases h : k' = k
    · subst h; simp [pmrStk]
    · rw [Function.update_of_ne (by simpa using h)]
      simp [pmrStk, Function.update_of_ne h]

lemma pmrStk_update_0 (i st b i' : List Bool) (S : ∀ k, List (M.Γ k)) :
    Function.update (pmrStk M i st b S) (Sum.inl 0) i' = pmrStk M i' st b S := by
  funext k'
  rcases k' with j | k'
  · fin_cases j <;> simp [pmrStk, Function.update]
  · rw [Function.update_of_ne (by simp)]; rfl

lemma pmrStk_update_1 (i st b st' : List Bool) (S : ∀ k, List (M.Γ k)) :
    Function.update (pmrStk M i st b S) (Sum.inl 1) st' = pmrStk M i st' b S := by
  funext k'
  rcases k' with j | k'
  · fin_cases j <;> simp [pmrStk, Function.update]
  · rw [Function.update_of_ne (by simp)]; rfl

lemma pmrStk_update_2 (i st b b' : List Bool) (S : ∀ k, List (M.Γ k)) :
    Function.update (pmrStk M i st b S) (Sum.inl 2) b' = pmrStk M i st b' S := by
  funext k'
  rcases k' with j | k'
  · fin_cases j <;> simp [pmrStk, Function.update]
  · rw [Function.update_of_ne (by simp)]; rfl

end PMR


section PMRLemmas

variable (M : FinTM2) (ei : Bool → M.Γ M.k₀) (eo : Bool → M.Γ M.k₁)

def cfgP (p : Fin 5) (o : Option Bool) (i st b : List Bool) (S : ∀ k, List (M.Γ k)) :
    TM2.Cfg (pmrΓ M) (pmrΛ M) (pmrσ M) :=
  ⟨some (Sum.inr p), (M.initialState, o), pmrStk M i st b S⟩

def liftCfgP (st : List Bool) (c : TM2.Cfg M.Γ M.Λ M.σ) : TM2.Cfg (pmrΓ M) (pmrΛ M) (pmrσ M) :=
  ⟨c.l.elim (some (Sum.inr 3)) (fun l => some (Sum.inl l)), (c.var, none), pmrStk M [] st [] c.stk⟩

lemma stepAux_liftP (st : List Bool) (q : TM2.Stmt M.Γ M.Λ M.σ) (v : M.σ)
    (S : ∀ k, List (M.Γ k)) :
    TM2.stepAux (liftP M q) (v, none) (pmrStk M [] st [] S) = liftCfgP M st (TM2.stepAux q v S) := by
  induction q generalizing v S with
  | push k f q ih =>
    simp only [liftP, TM2.stepAux]
    rw [show pmrStk M [] st [] S (Sum.inr k) = S k from rfl, pmrStk_update_inr]
    exact ih _ _
  | peek k f q ih => simp only [liftP, TM2.stepAux]; exact ih _ _
  | pop k f q ih =>
    simp only [liftP, TM2.stepAux]
    rw [show pmrStk M [] st [] S (Sum.inr k) = S k from rfl, pmrStk_update_inr]
    exact ih _ _
  | load a q ih => simp only [liftP, TM2.stepAux]; exact ih _ _
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [liftP, TM2.stepAux, ih₁, ih₂]
    cases f v <;> rfl
  | goto f => rfl
  | halt => rfl

lemma step_liftP (st : List Bool) (l : M.Λ) (v : M.σ) (S : ∀ k, List (M.Γ k)) :
    (pmrTM M ei eo).step (liftCfgP M st ⟨some l, v, S⟩) =
      some (liftCfgP M st (TM2.stepAux (M.m l) v S)) := by
  show some (TM2.stepAux (liftP M (M.m l)) (v, none) (pmrStk M [] st [] S)) = _
  rw [stepAux_liftP]


lemma run_liftP (st : List Bool) (n : ℕ) : ∀ (c d : TM2.Cfg M.Γ M.Λ M.σ),
    (flip bind M.step)^[n] (some c) = some d →
      (flip bind (pmrTM M ei eo).step)^[n] (some (liftCfgP M st c)) = some (liftCfgP M st d) := by
  induction n with
  | zero => intro c d h; cases Option.some.inj h; rfl
  | succ n ih =>
    intro c d h
    rw [Function.iterate_succ_apply] at h ⊢
    change (flip bind M.step)^[n] (M.step c) = some d at h
    rcases c with ⟨_ | l, v, S⟩
    · change (flip bind M.step)^[n] none = some d at h
      rw [iterate_none] at h; exact absurd h (by simp)
    · change (flip bind M.step)^[n] (some (TM2.stepAux (M.m l) v S)) = some d at h
      change (flip bind (pmrTM M ei eo).step)^[n]
        ((pmrTM M ei eo).step (liftCfgP M st ⟨some l, v, S⟩)) = _
      rw [step_liftP]
      exact ih _ _ h

lemma step0_true (o : Option Bool) (x : Bool) (rest st b : List Bool) (S : ∀ k, List (M.Γ k)) :
    (pmrTM M ei eo).step (cfgP M 0 o (true :: x :: rest) st b S) =
      some (cfgP M 0 (some x) rest (x :: st) b S) := by
  change some (TM2.stepAux (pmr0 M) (M.initialState, o) (pmrStk M _ _ _ _)) = _
  simp [pmr0, TM2.stepAux, pmrStk, pmrStk_update_0, pmrStk_update_1, pmrStk_update_2,
    pmrStk_update_inr, cfgP, liftCfgP, Function.update_idem]

lemma step0_false (o : Option Bool) (rest st b : List Bool) (S : ∀ k, List (M.Γ k)) :
    (pmrTM M ei eo).step (cfgP M 0 o (false :: rest) st b S) =
      some (cfgP M 1 (some false) rest st b S) := by
  change some (TM2.stepAux (pmr0 M) (M.initialState, o) (pmrStk M _ _ _ _)) = _
  simp [pmr0, TM2.stepAux, pmrStk, pmrStk_update_0, pmrStk_update_1, pmrStk_update_2,
    pmrStk_update_inr, cfgP, liftCfgP, Function.update_idem]

lemma step1_cons (o : Option Bool) (x : Bool) (rest st b : List Bool) (S : ∀ k, List (M.Γ k)) :
    (pmrTM M ei eo).step (cfgP M 1 o (x :: rest) st b S) =
      some (cfgP M 1 (some x) rest st (x :: b) S) := by
  change some (TM2.stepAux (pmr1 M) (M.initialState, o) (pmrStk M _ _ _ _)) = _
  simp [pmr1, TM2.stepAux, pmrStk, pmrStk_update_0, pmrStk_update_1, pmrStk_update_2,
    pmrStk_update_inr, cfgP, liftCfgP, Function.update_idem]

lemma step1_nil (o : Option Bool) (st b : List Bool) (S : ∀ k, List (M.Γ k)) :
    (pmrTM M ei eo).step (cfgP M 1 o [] st b S) = some (cfgP M 2 none [] st b S) := by
  change some (TM2.stepAux (pmr1 M) (M.initialState, o) (pmrStk M _ _ _ _)) = _
  simp [pmr1, TM2.stepAux, pmrStk, pmrStk_update_0, pmrStk_update_1, pmrStk_update_2,
    pmrStk_update_inr, cfgP, liftCfgP, Function.update_idem]

lemma step2_cons (o : Option Bool) (x : Bool) (st b : List Bool) (S : ∀ k, List (M.Γ k)) :
    (pmrTM M ei eo).step (cfgP M 2 o [] st (x :: b) S) =
      some (cfgP M 2 (some x) [] st b (Function.update S M.k₀ (ei x :: S M.k₀))) := by
  change some (TM2.stepAux (pmr2 M ei) (M.initialState, o) (pmrStk M _ _ _ _)) = _
  simp [pmr2, TM2.stepAux, pmrStk, pmrStk_update_0, pmrStk_update_1, pmrStk_update_2,
    pmrStk_update_inr, cfgP, liftCfgP, Function.update_idem]

lemma step2_nil (o : Option Bool) (st : List Bool) (S : ∀ k, List (M.Γ k)) :
    (pmrTM M ei eo).step (cfgP M 2 o [] st [] S) =
      some (liftCfgP M st ⟨some M.main, M.initialState, S⟩) := by
  change some (TM2.stepAux (pmr2 M ei) (M.initialState, o) (pmrStk M _ _ _ _)) = _
  simp [pmr2, TM2.stepAux, pmrStk, pmrStk_update_0, pmrStk_update_1, pmrStk_update_2,
    pmrStk_update_inr, cfgP, liftCfgP, Function.update_idem]

lemma step3 (o : Option Bool) (st : List Bool) (S : ∀ k, List (M.Γ k)) :
    (pmrTM M ei eo).step (cfgP M 3 o [] st [] S) =
      some (cfgP M 4 o [] st [] (Function.update S M.k₁ (eo false :: S M.k₁))) := by
  change some (TM2.stepAux (pmr3 M eo) (M.initialState, o) (pmrStk M _ _ _ _)) = _
  simp only [pmr3, TM2.stepAux]
  rw [show pmrStk M [] st [] S (Sum.inr M.k₁) = S M.k₁ from rfl, pmrStk_update_inr]
  rfl

lemma step4_cons (o : Option Bool) (x : Bool) (st : List Bool) (S : ∀ k, List (M.Γ k)) :
    (pmrTM M ei eo).step (cfgP M 4 o [] (x :: st) [] S) =
      some (cfgP M 4 (some x) [] st [] (Function.update S M.k₁ (eo true :: eo x :: S M.k₁))) := by
  change some (TM2.stepAux (pmr4 M eo) (M.initialState, o) (pmrStk M _ _ _ _)) = _
  simp [pmr4, TM2.stepAux, pmrStk, pmrStk_update_0, pmrStk_update_1, pmrStk_update_2,
    pmrStk_update_inr, cfgP, liftCfgP, Function.update_idem]

lemma step4_nil (o : Option Bool) (S : ∀ k, List (M.Γ k)) :
    (pmrTM M ei eo).step (cfgP M 4 o [] [] [] S) =
      some ⟨none, (M.initialState, none), pmrStk M [] [] [] S⟩ := by
  change some (TM2.stepAux (pmr4 M eo) (M.initialState, o) (pmrStk M _ _ _ _)) = _
  simp [pmr4, TM2.stepAux, pmrStk, pmrStk_update_0, pmrStk_update_1, pmrStk_update_2,
    pmrStk_update_inr, cfgP, liftCfgP, Function.update_idem]
  rfl

end PMRLemmas


section PMRRuns

variable (M : FinTM2) (ei : Bool → M.Γ M.k₀) (eo : Bool → M.Γ M.k₁)

lemma parse_runP (b : List Bool) (S : ∀ k, List (M.Γ k)) (rest : List Bool) (A : List Bool) :
    ∀ (st : List Bool) (o : Option Bool),
      ∃ n ≤ A.length + 1, (flip bind (pmrTM M ei eo).step)^[n]
        (some (cfgP M 0 o (delimit A ++ rest) st b S)) =
        some (cfgP M 1 (some false) rest (A.reverse ++ st) b S) := by
  induction A with
  | nil => intro st o; exact rIn_single (step0_false M ei eo o rest st b S)
  | cons x A ih =>
    intro st o
    obtain ⟨n, hn, he⟩ := rIn_trans
      (rIn_single (step0_true M ei eo o x (delimit A ++ rest) st b S)) (ih (x :: st) (some x))
    refine ⟨n, by simp only [List.length_cons]; omega, he.trans ?_⟩
    simp

lemma move_runP (st : List Bool) (S : ∀ k, List (M.Γ k)) (B : List Bool) :
    ∀ (b : List Bool) (o : Option Bool),
      ∃ n ≤ B.length + 1, (flip bind (pmrTM M ei eo).step)^[n]
        (some (cfgP M 1 o B st b S)) = some (cfgP M 2 none [] st (B.reverse ++ b) S) := by
  induction B with
  | nil => intro b o; exact rIn_single (step1_nil M ei eo o st b S)
  | cons x B ih =>
    intro b o
    obtain ⟨n, hn, he⟩ := rIn_trans (rIn_single (step1_cons M ei eo o x B st b S)) (ih (x :: b) (some x))
    refine ⟨n, by simp only [List.length_cons]; omega, he.trans ?_⟩
    simp

lemma buf_runP (st : List Bool) (b : List Bool) :
    ∀ (S : ∀ k, List (M.Γ k)) (o : Option Bool),
      ∃ n ≤ b.length + 1, (flip bind (pmrTM M ei eo).step)^[n]
        (some (cfgP M 2 o [] st b S)) =
        some (liftCfgP M st ⟨some M.main, M.initialState,
          Function.update S M.k₀ ((b.map ei).reverse ++ S M.k₀)⟩) := by
  induction b with
  | nil =>
    intro S o
    simp only [List.map_nil, List.reverse_nil, List.nil_append, Function.update_eq_self]
    exact rIn_single (step2_nil M ei eo o st S)
  | cons x b ih =>
    intro S o
    obtain ⟨n, hn, he⟩ := rIn_trans (rIn_single (step2_cons M ei eo o x st b S))
      (ih (Function.update S M.k₀ (ei x :: S M.k₀)) (some x))
    refine ⟨n, by simp only [List.length_cons]; omega, he.trans ?_⟩
    congr 3
    rw [Function.update_idem, Function.update_self]
    simp

lemma out_runP (l : List Bool) :
    ∀ (S : ∀ k, List (M.Γ k)) (o : Option Bool),
      ∃ n ≤ l.length + 1, (flip bind (pmrTM M ei eo).step)^[n]
        (some (cfgP M 4 o [] l [] S)) =
        some ⟨none, (M.initialState, none), pmrStk M [] [] [] (Function.update S M.k₁
          ((l.reverse.flatMap fun x => [eo true, eo x]) ++ S M.k₁))⟩ := by
  induction l with
  | nil =>
    intro S o
    simp only [List.reverse_nil, List.flatMap_nil, List.nil_append, Function.update_eq_self]
    exact rIn_single (step4_nil M ei eo o S)
  | cons x l ih =>
    intro S o
    obtain ⟨n, hn, he⟩ := rIn_trans (rIn_single (step4_cons M ei eo o x l S))
      (ih (Function.update S M.k₁ (eo true :: eo x :: S M.k₁)) (some x))
    refine ⟨n, by simp only [List.length_cons]; omega, he.trans ?_⟩
    congr 3
    rw [Function.update_idem, Function.update_self]
    simp

lemma initList_pmr (l : List Bool) :
    initList (pmrTM M ei eo) l = cfgP M 0 none l [] [] (fun _ => []) := by
  simp only [initList, cfgP]
  congr 1
  funext k
  rcases k with j | k
  · fin_cases j <;> simp [pmrStk, pmrTM] <;> rfl
  · simp [pmrStk, pmrTM]

lemma haltList_pmr (S : ∀ k, List (M.Γ k)) (hS : ∀ k, k ≠ M.k₁ → S k = []) (Z : List (M.Γ M.k₁)) :
    (⟨none, (M.initialState, none), pmrStk M [] [] [] (Function.update S M.k₁ Z)⟩ :
      TM2.Cfg (pmrΓ M) (pmrΛ M) (pmrσ M)) = haltList (pmrTM M ei eo) Z := by
  simp only [haltList]
  congr 1
  funext k
  rcases k with j | k
  · fin_cases j <;> simp [pmrStk, pmrTM]
  · by_cases h : k = M.k₁
    · subst h; simp [pmrStk, pmrTM]; rfl
    · simp [pmrStk, pmrTM, h, hS k h]

end PMRRuns

lemma delimit_eq_flatMap (A : List Bool) :
    delimit A = (A.flatMap fun x => [true, x]) ++ [false] := by
  induction A with
  | nil => rfl
  | cons x A ih => simp [delimit, ih]

theorem isPolyTime_prodMap_right {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β]
    [BitstringEncoding γ] {g : β → γ} (hg : IsPolyTime g) :
    IsPolyTime (fun p : α × β => (p.1, g p.2)) := by
  classical
  obtain ⟨H⟩ := hg
  let M := H.tm
  let ei : Bool → M.Γ M.k₀ := H.inputAlphabet.symm
  let eo : Bool → M.Γ M.k₁ := H.outputAlphabet.symm
  let N := pmrTM M ei eo
  let T : Polynomial ℕ := 3 * Polynomial.X + 5 + H.time
  refine ⟨⟨⟨N, Equiv.refl Bool, H.outputAlphabet⟩, T, fun p => ?_⟩⟩
  set A := bitEncode p.1 with hA
  set B := bitEncode p.2 with hB
  have henc : (BitstringEncoding.toEncoding (α := α × β)).encode p = delimit A ++ B := rfl
  have hin : List.map ((Equiv.refl Bool : N.Γ N.k₀ ≃ Bool).invFun)
      ((BitstringEncoding.toEncoding (α := α × β)).encode p) = delimit A ++ B := by
    rw [henc]; exact List.map_id _
  set sB : List (M.Γ M.k₀) := List.map H.inputAlphabet.invFun B with hsB
  set outM : List (M.Γ M.k₁) :=
    List.map H.outputAlphabet.invFun ((BitstringEncoding.toEncoding (α := γ)).encode (g p.2))
    with houtM
  have hr : TM2OutputsInTime M sB (some outM) (H.time.eval B.length) := H.outputsFun p.2
  have h1 := parse_runP M ei eo [] (fun _ => []) B A [] none
  have h2 := move_runP M ei eo (A.reverse ++ []) (fun _ => []) B [] (some false)
  have h3 := buf_runP M ei eo (A.reverse ++ []) (B.reverse ++ []) (fun _ => []) none
  have hmid : Function.update (fun _ => []) M.k₀
      (((B.reverse ++ []).map ei).reverse ++ ([] : List (M.Γ M.k₀))) =
        Function.update (fun _ => []) M.k₀ sB := by
    congr 1
    simp [hsB, ei, List.map_reverse]
  rw [hmid, initList_eq_update] at h3
  have h4 : ∃ n ≤ H.time.eval B.length,
      (flip bind N.step)^[n] (some (liftCfgP M (A.reverse ++ []) (initList M sB))) =
      some (cfgP M 3 none [] (A.reverse ++ []) [] (haltList M outM).stk) := by
    obtain ⟨⟨nM, hnM⟩, hleM⟩ := hr
    exact ⟨nM, hleM, run_liftP M ei eo _ nM _ _ hnM⟩
  have h5 := rIn_single (step3 M ei eo none (A.reverse ++ []) (haltList M outM).stk)
  rw [haltList_stk_k₁] at h5
  have hS : ∀ k, k ≠ M.k₁ → (haltList M outM).stk k = [] := by
    intro k hk; simp [haltList, hk]
  have h6 : ∃ n ≤ (A.reverse ++ []).length + 1, (flip bind N.step)^[n]
      (some (cfgP M 4 none [] (A.reverse ++ []) []
        (Function.update (haltList M outM).stk M.k₁ (eo false :: outM)))) =
      some (haltList N (show List (M.Γ M.k₁) from
        ((A.reverse ++ []).reverse.flatMap fun x => [eo true, eo x]) ++ eo false :: outM)) := by
    obtain ⟨n6, hn6, he6⟩ := out_runP M ei eo (A.reverse ++ [])
      (Function.update (haltList M outM).stk M.k₁ (eo false :: outM)) none
    rw [Function.update_idem, Function.update_self] at he6
    exact ⟨n6, hn6, he6.trans (congrArg some (haltList_pmr M ei eo _ hS _))⟩
  have hall := rIn_trans (rIn_trans (rIn_trans (rIn_trans (rIn_trans h1 h2) h3) h4) h5) h6
  rw [← initList_pmr] at hall
  have hout : (((A.reverse ++ []).reverse.flatMap fun x => [eo true, eo x]) ++ eo false :: outM) =
      List.map H.outputAlphabet.invFun
        ((BitstringEncoding.toEncoding (α := α × γ)).encode (p.1, g p.2)) := by
    show _ = List.map H.outputAlphabet.invFun (delimit A ++ _)
    rw [delimit_eq_flatMap]
    simp [houtM, eo, List.map_flatMap]
    rfl
  rw [hout] at hall
  have hn : ((BitstringEncoding.toEncoding (α := α × β)).encode p).length =
      2 * A.length + 1 + B.length := by
    rw [henc]; simp [length_delimit]
  have hb : A.length + 1 + (B.length + 1) + ((B.reverse ++ []).length + 1) +
      H.time.eval B.length + 1 + ((A.reverse ++ []).length + 1) ≤
      T.eval ((BitstringEncoding.toEncoding (α := α × β)).encode p).length := by
    rw [hn]
    have hTm := eval_mono H.time (show B.length ≤ 2 * A.length + 1 + B.length by omega)
    simp only [T, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_ofNat, List.length_append, List.length_reverse, List.length_nil]
    omega
  have key : ∀ l : List Bool, l = delimit A ++ B →
      TM2OutputsInTime N l (some (List.map H.outputAlphabet.invFun
        ((BitstringEncoding.toEncoding (α := α × γ)).encode (p.1, g p.2))))
        (T.eval ((BitstringEncoding.toEncoding (α := α × β)).encode p).length) := by
    rintro l rfl
    exact Classical.choice (by
      obtain ⟨n, hle, he⟩ := rIn_mono hall hb
      exact ⟨⟨⟨n, he⟩, hle⟩⟩)
  exact key _ hin


/- ### Counted iteration -/

section IT

variable (M : FinTM2) (ei : Bool → M.Γ M.k₀) (eo : M.Γ M.k₁ → Bool)

/-- 0: parse the value into the stash (reversed). -/
def it0 : TM2.Stmt (pmrΓ M) (pmrΛ M) (pmrσ M) := pmr0 M

/-- 1: consume one unary tick (three bits), or finish. -/
def it1 : TM2.Stmt (pmrΓ M) (pmrΛ M) (pmrσ M) :=
  .pop (Sum.inl 0) (fun v o => (v.1, o)) <|
    .branch (fun v => v.2.isSome)
      (.pop (Sum.inl 0) (fun v o => (v.1, o)) <| .pop (Sum.inl 0) (fun v o => (v.1, o)) <|
        .goto fun _ => Sum.inr 2)
      (.goto fun _ => Sum.inr 4)

/-- 2: load the stash into `M`'s input, then run `M`. -/
def it2 : TM2.Stmt (pmrΓ M) (pmrΛ M) (pmrσ M) :=
  .pop (Sum.inl 1) (fun v o => (v.1, o)) <|
    .branch (fun v => v.2.isSome)
      (.push (Sum.inr M.k₀) (fun v => ei (v.2.getD false)) <| .goto fun _ => Sum.inr 2)
      (.goto fun _ => Sum.inl M.main)

/-- 3: unload `M`'s output into the stash (reversed), then the next tick. -/
def it3 : TM2.Stmt (pmrΓ M) (pmrΛ M) (pmrσ M) :=
  .pop (Sum.inr M.k₁) (fun v o => (v.1, o.map eo)) <|
    .branch (fun v => v.2.isSome)
      (.push (Sum.inl 1) (fun v => v.2.getD false) <| .goto fun _ => Sum.inr 3)
      (.goto fun _ => Sum.inr 1)

/-- 4: move the stash to the output stack. -/
def it4 : TM2.Stmt (pmrΓ M) (pmrΛ M) (pmrσ M) :=
  .pop (Sum.inl 1) (fun v o => (v.1, o)) <|
    .branch (fun v => v.2.isSome)
      (.push (Sum.inl 2) (fun v => v.2.getD false) <| .goto fun _ => Sum.inr 4)
      .halt

def itProg : pmrΛ M → TM2.Stmt (pmrΓ M) (pmrΛ M) (pmrσ M)
  | .inl l => liftP M (M.m l)
  | .inr p =>
    if p = 0 then it0 M else if p = 1 then it1 M else if p = 2 then it2 M ei
    else if p = 3 then it3 M eo else it4 M

def itTM : FinTM2 :=
  letI := M.kFin; letI := M.ΛFin; letI := M.σFin
  { K := Fin 3 ⊕ M.K
    k₀ := Sum.inl 0
    k₁ := Sum.inl 2
    Γ := pmrΓ M
    Λ := pmrΛ M
    main := Sum.inr 0
    σ := pmrσ M
    initialState := (M.initialState, none)
    Γk₀Fin := inferInstanceAs (Fintype Bool)
    m := itProg M ei eo }

def cfgI (p : Fin 5) (o : Option Bool) (i st out : List Bool) (S : ∀ k, List (M.Γ k)) :
    TM2.Cfg (pmrΓ M) (pmrΛ M) (pmrσ M) :=
  ⟨some (Sum.inr p), (M.initialState, o), pmrStk M i st out S⟩

def liftCfgI (i : List Bool) (c : TM2.Cfg M.Γ M.Λ M.σ) : TM2.Cfg (pmrΓ M) (pmrΛ M) (pmrσ M) :=
  ⟨c.l.elim (some (Sum.inr 3)) (fun l => some (Sum.inl l)), (c.var, none), pmrStk M i [] [] c.stk⟩

lemma stepAux_liftI (i : List Bool) (q : TM2.Stmt M.Γ M.Λ M.σ) (v : M.σ) (S : ∀ k, List (M.Γ k)) :
    TM2.stepAux (liftP M q) (v, none) (pmrStk M i [] [] S) = liftCfgI M i (TM2.stepAux q v S) := by
  induction q generalizing v S with
  | push k f q ih =>
    simp only [liftP, TM2.stepAux]
    rw [show pmrStk M i [] [] S (Sum.inr k) = S k from rfl, pmrStk_update_inr]
    exact ih _ _
  | peek k f q ih => simp only [liftP, TM2.stepAux]; exact ih _ _
  | pop k f q ih =>
    simp only [liftP, TM2.stepAux]
    rw [show pmrStk M i [] [] S (Sum.inr k) = S k from rfl, pmrStk_update_inr]
    exact ih _ _
  | load a q ih => simp only [liftP, TM2.stepAux]; exact ih _ _
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [liftP, TM2.stepAux, ih₁, ih₂]
    cases f v <;> rfl
  | goto f => rfl
  | halt => rfl

lemma step_liftI (i : List Bool) (l : M.Λ) (v : M.σ) (S : ∀ k, List (M.Γ k)) :
    (itTM M ei eo).step (liftCfgI M i ⟨some l, v, S⟩) =
      some (liftCfgI M i (TM2.stepAux (M.m l) v S)) := by
  show some (TM2.stepAux (liftP M (M.m l)) (v, none) (pmrStk M i [] [] S)) = _
  rw [stepAux_liftI]

lemma run_liftI (i : List Bool) (n : ℕ) : ∀ (c d : TM2.Cfg M.Γ M.Λ M.σ),
    (flip bind M.step)^[n] (some c) = some d →
      (flip bind (itTM M ei eo).step)^[n] (some (liftCfgI M i c)) = some (liftCfgI M i d) := by
  induction n with
  | zero => intro c d h; cases Option.some.inj h; rfl
  | succ n ih =>
    intro c d h
    rw [Function.iterate_succ_apply] at h ⊢
    change (flip bind M.step)^[n] (M.step c) = some d at h
    rcases c with ⟨_ | l, v, S⟩
    · change (flip bind M.step)^[n] none = some d at h
      rw [iterate_none] at h; exact absurd h (by simp)
    · change (flip bind M.step)^[n] (some (TM2.stepAux (M.m l) v S)) = some d at h
      change (flip bind (itTM M ei eo).step)^[n]
        ((itTM M ei eo).step (liftCfgI M i ⟨some l, v, S⟩)) = _
      rw [step_liftI]
      exact ih _ _ h

lemma it0_true (o : Option Bool) (x : Bool) (rest st out : List Bool) (S : ∀ k, List (M.Γ k)) :
    (itTM M ei eo).step (cfgI M 0 o (true :: x :: rest) st out S) =
      some (cfgI M 0 (some x) rest (x :: st) out S) := by
  change some (TM2.stepAux (pmr0 M) (M.initialState, o) (pmrStk M _ _ _ _)) = _
  simp [pmr0, TM2.stepAux, pmrStk, pmrStk_update_0, pmrStk_update_1, cfgI]

lemma it0_false (o : Option Bool) (rest st out : List Bool) (S : ∀ k, List (M.Γ k)) :
    (itTM M ei eo).step (cfgI M 0 o (false :: rest) st out S) =
      some (cfgI M 1 (some false) rest st out S) := by
  change some (TM2.stepAux (pmr0 M) (M.initialState, o) (pmrStk M _ _ _ _)) = _
  simp [pmr0, TM2.stepAux, pmrStk, pmrStk_update_0, cfgI]

lemma it1_tick (o : Option Bool) (b : Bool) (rest st : List Bool) (S : ∀ k, List (M.Γ k)) :
    (itTM M ei eo).step (cfgI M 1 o (true :: b :: false :: rest) st [] S) =
      some (cfgI M 2 (some false) rest st [] S) := by
  change some (TM2.stepAux (it1 M) (M.initialState, o) (pmrStk M _ _ _ _)) = _
  simp [it1, TM2.stepAux, pmrStk, pmrStk_update_0, cfgI]

lemma it1_nil (o : Option Bool) (st : List Bool) (S : ∀ k, List (M.Γ k)) :
    (itTM M ei eo).step (cfgI M 1 o [] st [] S) = some (cfgI M 4 none [] st [] S) := by
  change some (TM2.stepAux (it1 M) (M.initialState, o) (pmrStk M _ _ _ _)) = _
  simp [it1, TM2.stepAux, pmrStk, pmrStk_update_0, cfgI]

lemma it2_cons (o : Option Bool) (x : Bool) (i st : List Bool) (S : ∀ k, List (M.Γ k)) :
    (itTM M ei eo).step (cfgI M 2 o i (x :: st) [] S) =
      some (cfgI M 2 (some x) i st [] (Function.update S M.k₀ (ei x :: S M.k₀))) := by
  change some (TM2.stepAux (it2 M ei) (M.initialState, o) (pmrStk M _ _ _ _)) = _
  simp [it2, TM2.stepAux, pmrStk, pmrStk_update_1, pmrStk_update_inr, cfgI]

lemma it2_nil (o : Option Bool) (i : List Bool) (S : ∀ k, List (M.Γ k)) :
    (itTM M ei eo).step (cfgI M 2 o i [] [] S) =
      some (liftCfgI M i ⟨some M.main, M.initialState, S⟩) := by
  change some (TM2.stepAux (it2 M ei) (M.initialState, o) (pmrStk M _ _ _ _)) = _
  simp [it2, TM2.stepAux, pmrStk, pmrStk_update_1, liftCfgI]

lemma it3_cons (o : Option Bool) (i st : List Bool) (S : ∀ k, List (M.Γ k))
    (x : M.Γ M.k₁) (t : List (M.Γ M.k₁)) (h : S M.k₁ = x :: t) :
    (itTM M ei eo).step (cfgI M 3 o i st [] S) =
      some (cfgI M 3 (some (eo x)) i (eo x :: st) [] (Function.update S M.k₁ t)) := by
  change some (TM2.stepAux (it3 M eo) (M.initialState, o) (pmrStk M _ _ _ _)) = _
  simp only [it3, TM2.stepAux]
  rw [show pmrStk M i st [] S (Sum.inr M.k₁) = S M.k₁ from rfl, h, pmrStk_update_inr]
  simp [pmrStk, pmrStk_update_1, cfgI]

lemma it3_nil (o : Option Bool) (i st : List Bool) (S : ∀ k, List (M.Γ k)) (h : S M.k₁ = []) :
    (itTM M ei eo).step (cfgI M 3 o i st [] S) = some (cfgI M 1 none i st [] S) := by
  change some (TM2.stepAux (it3 M eo) (M.initialState, o) (pmrStk M _ _ _ _)) = _
  simp only [it3, TM2.stepAux]
  rw [show pmrStk M i st [] S (Sum.inr M.k₁) = S M.k₁ from rfl, h, pmrStk_update_inr]
  simp only [List.head?_nil, List.tail_nil, Option.map_none, Option.isSome_none, cond_false]
  rw [← h, Function.update_eq_self]
  rfl

lemma it4_cons (o : Option Bool) (x : Bool) (st out : List Bool) (S : ∀ k, List (M.Γ k)) :
    (itTM M ei eo).step (cfgI M 4 o [] (x :: st) out S) =
      some (cfgI M 4 (some x) [] st (x :: out) S) := by
  change some (TM2.stepAux (it4 M) (M.initialState, o) (pmrStk M _ _ _ _)) = _
  simp [it4, TM2.stepAux, pmrStk, pmrStk_update_1, pmrStk_update_2, cfgI]

lemma it4_nil (o : Option Bool) (out : List Bool) (S : ∀ k, List (M.Γ k)) :
    (itTM M ei eo).step (cfgI M 4 o [] [] out S) =
      some ⟨none, (M.initialState, none), pmrStk M [] [] out S⟩ := by
  change some (TM2.stepAux (it4 M) (M.initialState, o) (pmrStk M _ _ _ _)) = _
  simp [it4, TM2.stepAux, pmrStk, pmrStk_update_1]
  rfl

end IT


section ITRuns

variable (M : FinTM2) (ei : Bool → M.Γ M.k₀) (eo : M.Γ M.k₁ → Bool)

lemma parse_runI (S : ∀ k, List (M.Γ k)) (rest : List Bool) (A : List Bool) :
    ∀ (st : List Bool) (o : Option Bool),
      ∃ n ≤ A.length + 1, (flip bind (itTM M ei eo).step)^[n]
        (some (cfgI M 0 o (delimit A ++ rest) st [] S)) =
        some (cfgI M 1 (some false) rest (A.reverse ++ st) [] S) := by
  induction A with
  | nil => intro st o; exact rIn_single (it0_false M ei eo o rest st [] S)
  | cons x A ih =>
    intro st o
    obtain ⟨n, hn, he⟩ := rIn_trans
      (rIn_single (it0_true M ei eo o x (delimit A ++ rest) st [] S)) (ih (x :: st) (some x))
    refine ⟨n, by simp only [List.length_cons]; omega, he.trans ?_⟩
    simp

lemma load_runI (i : List Bool) (st : List Bool) :
    ∀ (S : ∀ k, List (M.Γ k)) (o : Option Bool),
      ∃ n ≤ st.length + 1, (flip bind (itTM M ei eo).step)^[n]
        (some (cfgI M 2 o i st [] S)) =
        some (liftCfgI M i ⟨some M.main, M.initialState,
          Function.update S M.k₀ ((st.map ei).reverse ++ S M.k₀)⟩) := by
  induction st with
  | nil =>
    intro S o
    simp only [List.map_nil, List.reverse_nil, List.nil_append, Function.update_eq_self]
    exact rIn_single (it2_nil M ei eo o i S)
  | cons x st ih =>
    intro S o
    obtain ⟨n, hn, he⟩ := rIn_trans (rIn_single (it2_cons M ei eo o x i st S))
      (ih (Function.update S M.k₀ (ei x :: S M.k₀)) (some x))
    refine ⟨n, by simp only [List.length_cons]; omega, he.trans ?_⟩
    congr 3
    rw [Function.update_idem, Function.update_self]
    simp

lemma unload_runI (i : List Bool) (out : List (M.Γ M.k₁)) :
    ∀ (o : Option Bool) (S : ∀ k, List (M.Γ k)) (st : List Bool), S M.k₁ = out →
      ∃ n ≤ out.length + 1, (flip bind (itTM M ei eo).step)^[n]
        (some (cfgI M 3 o i st [] S)) =
        some (cfgI M 1 none i ((out.map eo).reverse ++ st) [] (Function.update S M.k₁ [])) := by
  induction out with
  | nil =>
    intro o S st h
    have h' : Function.update S M.k₁ [] = S := by rw [← h, Function.update_eq_self]
    rw [h']
    exact rIn_single (it3_nil M ei eo o i st S h)
  | cons x t ih =>
    intro o S st h
    obtain ⟨n, hn, he⟩ := rIn_trans (rIn_single (it3_cons M ei eo o i st S x t h))
      (ih (some (eo x)) (Function.update S M.k₁ t) (eo x :: st) (by simp))
    refine ⟨n, by simp only [List.length_cons]; omega, he.trans ?_⟩
    congr 2
    · simp
    · exact Function.update_idem _ _ _

lemma finish_runI (S : ∀ k, List (M.Γ k)) (st : List Bool) :
    ∀ (o : Option Bool) (out : List Bool),
      ∃ n ≤ st.length + 1, (flip bind (itTM M ei eo).step)^[n]
        (some (cfgI M 4 o [] st out S)) =
        some ⟨none, (M.initialState, none), pmrStk M [] [] (st.reverse ++ out) S⟩ := by
  induction st with
  | nil => intro o out; exact rIn_single (it4_nil M ei eo o out S)
  | cons x st ih =>
    intro o out
    obtain ⟨n, hn, he⟩ := rIn_trans (rIn_single (it4_cons M ei eo o x st out S))
      (ih (some x) (x :: out))
    refine ⟨n, by simp only [List.length_cons]; omega, he.trans ?_⟩
    congr 3
    simp

lemma initList_it (l : List Bool) :
    initList (itTM M ei eo) l = cfgI M 0 none l [] [] (fun _ => []) := by
  simp only [initList, cfgI]
  congr 1
  funext k
  rcases k with j | k
  · fin_cases j <;> simp [pmrStk, itTM] <;> rfl
  · simp [pmrStk, itTM]

lemma haltList_it (out : List Bool) :
    (⟨none, (M.initialState, none), pmrStk M [] [] out (fun _ => [])⟩ :
      TM2.Cfg (pmrΓ M) (pmrΛ M) (pmrσ M)) = haltList (itTM M ei eo) out := by
  simp only [haltList]
  congr 1
  funext k
  rcases k with j | k
  · fin_cases j <;> simp [pmrStk, itTM] <;> rfl
  · simp [pmrStk, itTM]

end ITRuns

/-- The encoding of a unary counter. -/
lemma bitEncode_list_bool_cons (b : Bool) (u : List Bool) :
    bitEncode (b :: u) = true :: b :: false :: bitEncode u := rfl

theorem isPolyTime_iterate {α : Type} [BitstringEncoding α] (s : α → α) (hs : IsPolyTime s)
    (c : ℕ) (hc : ∀ a, (bitEncode (s a)).length ≤ (bitEncode a).length + c) :
    IsPolyTime (fun p : α × List Bool => s^[p.2.length] p.1) := by
  classical
  obtain ⟨H⟩ := hs
  let M := H.tm
  let ei : Bool → M.Γ M.k₀ := H.inputAlphabet.symm
  let eo : M.Γ M.k₁ → Bool := H.outputAlphabet
  let N := itTM M ei eo
  have hrunM : ∀ a : α, TM2OutputsInTime M (List.map H.inputAlphabet.invFun (bitEncode a))
      (some (List.map H.outputAlphabet.invFun (bitEncode (s a))))
      (H.time.eval (bitEncode a).length) := fun a => H.outputsFun a
  -- the main loop
  have loop : ∀ (u : List Bool) (a : α) (Lb : ℕ) (o : Option Bool),
      (bitEncode a).length + c * u.length ≤ Lb →
      ∃ n ≤ u.length * (2 * Lb + 3 + H.time.eval Lb) + (Lb + 2),
        (flip bind N.step)^[n] (some (cfgI M 1 o (bitEncode u) (bitEncode a).reverse [] fun _ => [])) =
        some (haltList N (bitEncode (s^[u.length] a))) := by
    intro u
    induction u with
    | nil =>
      intro a Lb o hL
      have h1 := rIn_single (it1_nil M ei eo o (bitEncode a).reverse (fun _ => []))
      have h2 := finish_runI M ei eo (fun _ => []) (bitEncode a).reverse none []
      obtain ⟨n, hn, he⟩ := rIn_trans h1 h2
      refine ⟨n, ?_, he.trans ?_⟩
      · simp only [List.length_nil, Nat.mul_zero, Nat.zero_mul, Nat.zero_add,
          List.length_reverse] at hn hL ⊢
        omega
      · refine Eq.trans ?_ (congrArg some (haltList_it M ei eo (bitEncode a)))
        congr 3
        simp
    | cons b u ih =>
      intro a Lb o hL
      have hcu : c * (b :: u).length = c * u.length + c := by simp [Nat.mul_succ]
      have hsa : (bitEncode (s a)).length + c * u.length ≤ Lb := by
        have := hc a; omega
      have h1 := rIn_single (it1_tick M ei eo o b (bitEncode u) (bitEncode a).reverse
        (fun _ => []))
      have h2 := load_runI M ei eo (bitEncode u) (bitEncode a).reverse (fun _ => []) (some false)
      have hmid : Function.update (fun _ => []) M.k₀
          (((bitEncode a).reverse.map ei).reverse ++ ([] : List (M.Γ M.k₀))) =
            Function.update (fun _ => []) M.k₀ (List.map H.inputAlphabet.invFun (bitEncode a)) := by
        congr 1; simp [ei, List.map_reverse]
      rw [hmid, initList_eq_update] at h2
      have h3 : ∃ n ≤ H.time.eval (bitEncode a).length,
          (flip bind N.step)^[n] (some (liftCfgI M (bitEncode u)
            (initList M (List.map H.inputAlphabet.invFun (bitEncode a))))) =
          some (cfgI M 3 none (bitEncode u) [] []
            (haltList M (List.map H.outputAlphabet.invFun (bitEncode (s a)))).stk) := by
        obtain ⟨⟨nM, hnM⟩, hleM⟩ := hrunM a
        exact ⟨nM, hleM, run_liftI M ei eo _ nM _ _ hnM⟩
      have h4 := unload_runI M ei eo (bitEncode u)
        (List.map H.outputAlphabet.invFun (bitEncode (s a))) none _ [] (haltList_stk_k₁ _ _)
      rw [haltList_update_k₁] at h4
      have hout : ((List.map H.outputAlphabet.invFun (bitEncode (s a))).map eo).reverse ++ [] =
          (bitEncode (s a)).reverse := by
        simp [eo, List.map_map]
      rw [hout] at h4
      have h5 := ih (s a) Lb none hsa
      rw [← Function.iterate_succ_apply] at h5
      have hall := rIn_trans (rIn_trans (rIn_trans (rIn_trans h1 h2) h3) h4) h5
      refine rIn_mono hall ?_
      have hTa : H.time.eval (bitEncode a).length ≤ H.time.eval Lb := eval_mono _ (by omega)
      have hsa' : (bitEncode (s a)).length ≤ Lb := by omega
      have ha' : (bitEncode a).length ≤ Lb := by omega
      have e1 : (bitEncode a).reverse.length = (bitEncode a).length := List.length_reverse
      have e2 : (List.map H.outputAlphabet.invFun (bitEncode (s a))).length =
          (bitEncode (s a)).length := List.length_map _
      have e4 : (u.length + 1) * (2 * Lb + 3 + H.time.eval Lb) =
          u.length * (2 * Lb + 3 + H.time.eval Lb) + (2 * Lb + 3 + H.time.eval Lb) := Nat.succ_mul _ _
      rw [List.length_cons, e4]
      omega
  refine ⟨⟨⟨N, Equiv.refl Bool, Equiv.refl Bool⟩, ?_, fun p => ?_⟩⟩
  · exact Polynomial.X + 1 + Polynomial.X * (2 * (Polynomial.C (1 + c) * Polynomial.X) + 3 +
      H.time.comp (Polynomial.C (1 + c) * Polynomial.X)) +
      Polynomial.C (1 + c) * Polynomial.X + 2
  · set A := bitEncode p.1 with hA
    set U := bitEncode p.2 with hU
    have henc : (BitstringEncoding.toEncoding (α := α × List Bool)).encode p = delimit A ++ U := rfl
    have hin : List.map ((Equiv.refl Bool : N.Γ N.k₀ ≃ Bool).invFun)
        ((BitstringEncoding.toEncoding (α := α × List Bool)).encode p) = delimit A ++ U := by
      rw [henc]; exact List.map_id _
    have hUlen : p.2.length ≤ U.length := by
      rw [hU]
      clear hU hin henc
      induction p.2 with
      | nil => simp
      | cons b u ih => rw [bitEncode_list_bool_cons]; simp only [List.length_cons]; omega
    set n := ((BitstringEncoding.toEncoding (α := α × List Bool)).encode p).length with hn
    have hn' : n = 2 * A.length + 1 + U.length := by rw [hn, henc]; simp [length_delimit]
    set Lb := (1 + c) * n with hLb
    have hL : A.length + c * p.2.length ≤ Lb := by
      rw [hLb, Nat.add_mul, Nat.one_mul]
      have : c * p.2.length ≤ c * n := Nat.mul_le_mul_left _ (by omega)
      omega
    have h1 := parse_runI M ei eo (fun _ => []) U A [] none
    have h2 := loop p.2 p.1 Lb (some false) hL
    simp only [List.append_nil] at h1
    have hall := rIn_trans h1 h2
    rw [← initList_it] at hall
    have hb : A.length + 1 + (p.2.length * (2 * Lb + 3 + H.time.eval Lb) + (Lb + 2)) ≤
        (Polynomial.X + 1 + Polynomial.X * (2 * (Polynomial.C (1 + c) * Polynomial.X) + 3 +
          H.time.comp (Polynomial.C (1 + c) * Polynomial.X)) +
          Polynomial.C (1 + c) * Polynomial.X + 2).eval n := by
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C,
        Polynomial.eval_ofNat, Polynomial.eval_one, Polynomial.eval_comp]
      rw [← hLb]
      have hk : p.2.length * (2 * Lb + 3 + H.time.eval Lb) ≤ n * (2 * Lb + 3 + H.time.eval Lb) :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    have key : ∀ l : List Bool, l = delimit A ++ U →
        TM2OutputsInTime N l (some (List.map (Equiv.refl Bool).invFun
          ((BitstringEncoding.toEncoding (α := α)).encode (s^[p.2.length] p.1))))
          ((Polynomial.X + 1 + Polynomial.X * (2 * (Polynomial.C (1 + c) * Polynomial.X) + 3 +
            H.time.comp (Polynomial.C (1 + c) * Polynomial.X)) +
            Polynomial.C (1 + c) * Polynomial.X + 2).eval n) := by
      rintro l rfl
      exact Classical.choice (by
        obtain ⟨m, hle, he⟩ := rIn_mono hall hb
        refine ⟨⟨⟨m, he.trans ?_⟩, hle⟩⟩
        rw [Option.map_some]
        congr 2
        exact (List.map_id _).symm)
    exact key _ hin

end OMA.PolyTimeLib

/- Proof of `isPolyTime_const` for the polynomial-time closure library. -/

namespace OMA.PolyTimeLib

open ComplexityTheory BitstringEncoding

variable {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]

open Turing OMA.R_ComplexityTheory_P_eq_BPP_R1 in
theorem isPolyTime_const (b : β) : IsPolyTime (fun _ : α => b) := by
  let pushRev : List Bool →
      TM2.Stmt (fun _ : Unit => Bool) Unit (Option Bool) →
      TM2.Stmt (fun _ : Unit => Bool) Unit (Option Bool) :=
    fun l q => l.foldr (fun x acc => .push () (fun _ => x) acc) q
  let target : List Bool := bitEncode b
  let prog : Unit → TM2.Stmt (fun _ : Unit => Bool) Unit (Option Bool) := fun _ =>
    .pop () (fun _ o => o) <|
      .branch (fun v => v.isSome)
        (.load (fun _ => none) <| .goto fun _ => ())
        (pushRev target.reverse (.load (fun _ => none) .halt))
  let N : FinTM2 :=
    { K := Unit
      k₀ := ()
      k₁ := ()
      Γ := fun _ => Bool
      Λ := Unit
      main := ()
      σ := Option Bool
      initialState := none
      m := prog }
  let cfg (l : Option Unit) (s : List Bool) : N.Cfg := ⟨l, none, fun _ => s⟩
  have stepAux_pushRev (l : List Bool)
      (q : TM2.Stmt (fun _ : Unit => Bool) Unit (Option Bool))
      (v : Option Bool) (st : List Bool) :
      TM2.stepAux (pushRev l q) v (fun _ => st) =
        TM2.stepAux q v (fun _ => l.reverse ++ st) := by
    induction l generalizing st with
    | nil => rfl
    | cons x xs ih =>
      show TM2.stepAux (.push () (fun _ => x) (pushRev xs q)) v (fun _ => st) = _
      simp only [TM2.stepAux]
      have hupd : Function.update (fun _ : Unit => st) () (x :: st) = (fun _ : Unit => x :: st) := by
        funext k; cases k; rfl
      rw [hupd, ih (x :: st)]
      simp [List.reverse_cons, List.append_assoc]
  have step_cons (c : Bool) (rest : List Bool) :
      N.step (cfg (some ()) (c :: rest)) = some (cfg (some ()) rest) := by
    show some (TM2.stepAux (prog ()) none (fun _ => c :: rest)) = _
    dsimp only [prog]
    simp only [TM2.stepAux, List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true]
    rfl
  have step_nil :
      N.step (cfg (some ()) []) = some (cfg none target) := by
    show some (TM2.stepAux (prog ()) none (fun _ => [])) = _
    dsimp only [prog]
    simp only [TM2.stepAux, List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false]
    have hupd : Function.update (fun _ : Unit => ([] : List Bool)) () [] = (fun _ : Unit => []) := by
      funext k; cases k; rfl
    rw [hupd, stepAux_pushRev]
    simp only [TM2.stepAux, List.reverse_reverse, List.append_nil, cfg]
    rfl
  have run_all (s : List Bool) :
      ∃ n ≤ s.length + 1, (flip bind N.step)^[n] (some (cfg (some ()) s)) =
        some (cfg none target) := by
    induction s with
    | nil => exact rIn_single step_nil
    | cons c s ih =>
      have h := rIn_trans (rIn_single (step_cons c s)) ih
      simpa [Nat.add_comm] using h
  have init_eq (l : List Bool) : initList N l = cfg (some ()) l := by
    simp only [initList, cfg, N]
    rfl
  have halt_eq (l : List Bool) : haltList N l = cfg none l := by
    simp only [haltList, cfg, N]
    rfl
  refine ⟨{ tm := N
            inputAlphabet := Equiv.refl Bool
            outputAlphabet := Equiv.refl Bool
            time := Polynomial.X + 1
            outputsFun := fun a => ?_ }⟩
  set s := bitEncode a
  have hin : List.map (Equiv.refl Bool).invFun ((toEncoding (α := α)).encode a) = s := by
    change List.map id s = s; simp
  have hout : List.map (Equiv.refl Bool).invFun ((toEncoding (α := β)).encode b) = target := by
    change List.map id target = target; simp
  have hb : s.length + 1 ≤
      (Polynomial.X + 1 : Polynomial ℕ).eval ((toEncoding (α := α)).encode a).length := by
    change s.length + 1 ≤ (Polynomial.X + 1 : Polynomial ℕ).eval s.length
    simp
  rw [hin, hout]
  exact Classical.choice (by
    obtain ⟨n, hle, he⟩ := rIn_mono (run_all s) hb
    rw [← init_eq, ← halt_eq] at he
    exact ⟨⟨⟨n, he⟩, hle⟩⟩)

end OMA.PolyTimeLib

/- Proof of `isPolyTime_snd` for the polynomial-time closure library. -/

namespace OMA.PolyTimeLib

open ComplexityTheory BitstringEncoding

variable {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]

open Turing OMA.R_ComplexityTheory_P_eq_BPP_R1 in
theorem isPolyTime_snd : IsPolyTime (Prod.snd : α × β → β) := by
  let prog : Unit → TM2.Stmt (fun _ : Unit => Bool) Unit (Option Bool) := fun _ =>
    .pop () (fun _ o => o) <|
      .branch (fun v => v == some true)
        (.pop () (fun _ _ => none) <| .goto fun _ => ())
        (.load (fun _ => none) .halt)
  let N : FinTM2 :=
    { K := Unit
      k₀ := ()
      k₁ := ()
      Γ := fun _ => Bool
      Λ := Unit
      main := ()
      σ := Option Bool
      initialState := none
      m := prog }
  let cfg (l : Option Unit) (s : List Bool) : N.Cfg := ⟨l, none, fun _ => s⟩
  have step_true (c : Bool) (rest : List Bool) :
      N.step (cfg (some ()) (true :: c :: rest)) = some (cfg (some ()) rest) := by
    show some (TM2.stepAux (prog ()) none (fun _ => true :: c :: rest)) = _
    dsimp only [prog]
    simp only [TM2.stepAux, List.head?_cons, List.tail_cons, Function.update_apply, beq_self_eq_true,
      Bool.cond_true]
    rfl
  have step_false (rest : List Bool) :
      N.step (cfg (some ()) (false :: rest)) = some (cfg none rest) := by
    show some (TM2.stepAux (prog ()) none (fun _ => false :: rest)) = _
    dsimp only [prog]
    simp only [TM2.stepAux, List.head?_cons, List.tail_cons, Function.update_apply]
    rfl
  have run_delimit (s t : List Bool) :
      ∃ n ≤ s.length + 1, (flip bind N.step)^[n] (some (cfg (some ()) (delimit s ++ t))) =
        some (cfg none t) := by
    induction s with
    | nil => exact rIn_single (step_false t)
    | cons c s ih =>
      have h1 := rIn_single (step_true c (delimit s ++ t))
      have h := rIn_trans h1 ih
      simpa [delimit, Nat.add_comm] using h
  have init_eq (l : List Bool) : initList N l = cfg (some ()) l := by
    simp only [initList, cfg, N]
    rfl
  have halt_eq (l : List Bool) : haltList N l = cfg none l := by
    simp only [haltList, cfg, N]
    rfl
  refine ⟨{ tm := N
            inputAlphabet := Equiv.refl Bool
            outputAlphabet := Equiv.refl Bool
            time := Polynomial.X
            outputsFun := fun p => ?_ }⟩
  set s := bitEncode p.1
  set t := bitEncode p.2
  have hin : List.map (Equiv.refl Bool).invFun
      ((toEncoding (α := α × β)).encode p) = delimit s ++ t := by
    change List.map id (delimit s ++ t) = _
    simp
  have hout : List.map (Equiv.refl Bool).invFun
      ((toEncoding (α := β)).encode p.2) = t := by
    change List.map id t = t
    simp
  have hlen : ((toEncoding (α := α × β)).encode p).length = 2 * s.length + 1 + t.length := by
    change (delimit s ++ t).length = _
    simp [length_delimit]
  have hb : s.length + 1 ≤
      (Polynomial.X : Polynomial ℕ).eval ((toEncoding (α := α × β)).encode p).length := by
    rw [hlen, Polynomial.eval_X]
    omega
  rw [hin, hout]
  exact Classical.choice (by
    obtain ⟨n, hle, he⟩ := rIn_mono (run_delimit s t) hb
    rw [← init_eq, ← halt_eq] at he
    exact ⟨⟨⟨n, he⟩, hle⟩⟩)

end OMA.PolyTimeLib

/- Proof of `isPolyTime_dup` for the polynomial-time closure library. -/

namespace OMA.PolyTimeLib

open ComplexityTheory BitstringEncoding

variable {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]

open Turing OMA.R_ComplexityTheory_P_eq_BPP_R1 in
theorem isPolyTime_dup : IsPolyTime (fun a : α => (a, a)) := by
  let prog : Fin 3 → TM2.Stmt (fun _ : Fin 3 => Bool) (Fin 3) (Option Bool) := fun q =>
    if q = 0 then
      .pop 0 (fun _ o => o) <|
        .branch (fun v => v.isSome)
          (.push 1 (fun v => v.getD false) <|
            .push 2 (fun v => v.getD false) <|
            .load (fun _ => none) <| .goto fun _ => 0)
          (.load (fun _ => none) <| .goto fun _ => 1)
    else if q = 1 then
      .pop 1 (fun _ o => o) <|
        .branch (fun v => v.isSome)
          (.push 0 (fun v => v.getD false) <|
            .load (fun _ => none) <| .goto fun _ => 1)
          (.push 0 (fun _ => false) <|
            .load (fun _ => none) <| .goto fun _ => 2)
    else
      .pop 2 (fun _ o => o) <|
        .branch (fun v => v.isSome)
          (.push 0 (fun v => v.getD false) <|
            .push 0 (fun _ => true) <|
            .load (fun _ => none) <| .goto fun _ => 2)
          (.load (fun _ => none) .halt)
  let N : FinTM2 :=
    { K := Fin 3
      k₀ := 0
      k₁ := 0
      Γ := fun _ => Bool
      Λ := Fin 3
      main := 0
      σ := Option Bool
      initialState := none
      m := prog }
  let mk (s0 s1 s2 : List Bool) : Fin 3 → List Bool :=
    fun k => if k = 0 then s0 else if k = 1 then s1 else s2
  have upd0 (s0 s1 s2 s0' : List Bool) :
      Function.update (mk s0 s1 s2) 0 s0' = mk s0' s1 s2 := by
    funext k; fin_cases k <;> rfl
  have upd1 (s0 s1 s2 s1' : List Bool) :
      Function.update (mk s0 s1 s2) 1 s1' = mk s0 s1' s2 := by
    funext k; fin_cases k <;> rfl
  have upd2 (s0 s1 s2 s2' : List Bool) :
      Function.update (mk s0 s1 s2) 2 s2' = mk s0 s1 s2' := by
    funext k; fin_cases k <;> rfl
  let cfg (l : Option (Fin 3)) (s0 s1 s2 : List Bool) : N.Cfg := ⟨l, none, mk s0 s1 s2⟩
  have step0_cons (c : Bool) (rest s1 s2 : List Bool) :
      N.step (cfg (some 0) (c :: rest) s1 s2) =
        some (cfg (some 0) rest (c :: s1) (c :: s2)) := by
    show some (TM2.stepAux (prog 0) none (mk (c :: rest) s1 s2)) = _
    simp [prog, TM2.stepAux, mk, upd0, upd1, upd2, cfg]; rfl
  have step0_nil (s1 s2 : List Bool) :
      N.step (cfg (some 0) [] s1 s2) = some (cfg (some 1) [] s1 s2) := by
    show some (TM2.stepAux (prog 0) none (mk [] s1 s2)) = _
    simp [prog, TM2.stepAux, mk, upd0, cfg]; rfl
  have step1_cons (s0 : List Bool) (c : Bool) (s1 s2 : List Bool) :
      N.step (cfg (some 1) s0 (c :: s1) s2) = some (cfg (some 1) (c :: s0) s1 s2) := by
    show some (TM2.stepAux (prog 1) none (mk s0 (c :: s1) s2)) = _
    simp [prog, TM2.stepAux, mk, upd0, upd1, cfg]; rfl
  have step1_nil (s0 s2 : List Bool) :
      N.step (cfg (some 1) s0 [] s2) = some (cfg (some 2) (false :: s0) [] s2) := by
    show some (TM2.stepAux (prog 1) none (mk s0 [] s2)) = _
    simp [prog, TM2.stepAux, mk, upd0, upd1, cfg]; rfl
  have step2_cons (s0 s1 : List Bool) (c : Bool) (s2 : List Bool) :
      N.step (cfg (some 2) s0 s1 (c :: s2)) =
        some (cfg (some 2) (true :: c :: s0) s1 s2) := by
    show some (TM2.stepAux (prog 2) none (mk s0 s1 (c :: s2))) = _
    simp [prog, TM2.stepAux, mk, upd0, upd2, cfg]; rfl
  have step2_nil (s0 s1 : List Bool) :
      N.step (cfg (some 2) s0 s1 []) = some (cfg none s0 s1 []) := by
    show some (TM2.stepAux (prog 2) none (mk s0 s1 [])) = _
    simp [prog, TM2.stepAux, mk, upd2, cfg]; rfl
  have run0 (a s1 s2 : List Bool) :
      ∃ n ≤ a.length + 1, (flip bind N.step)^[n] (some (cfg (some 0) a s1 s2)) =
        some (cfg (some 1) [] (a.reverse ++ s1) (a.reverse ++ s2)) := by
    induction a generalizing s1 s2 with
    | nil => exact rIn_single (step0_nil s1 s2)
    | cons c a ih =>
      have h := rIn_trans (rIn_single (step0_cons c a s1 s2)) (ih (c :: s1) (c :: s2))
      simpa [List.reverse_cons, List.append_assoc, Nat.add_comm] using h
  have run1 (s0 r s2 : List Bool) :
      ∃ n ≤ r.length + 1, (flip bind N.step)^[n] (some (cfg (some 1) s0 r s2)) =
        some (cfg (some 2) (false :: (r.reverse ++ s0)) [] s2) := by
    induction r generalizing s0 with
    | nil => exact rIn_single (step1_nil s0 s2)
    | cons c r ih =>
      have h := rIn_trans (rIn_single (step1_cons s0 c r s2)) (ih (c :: s0))
      simpa [List.reverse_cons, List.append_assoc, Nat.add_comm] using h
  have run2 (u a r : List Bool) :
      ∃ n ≤ r.length + 1, (flip bind N.step)^[n]
        (some (cfg (some 2) (delimit u ++ a) [] r)) =
        some (cfg none (delimit (r.reverse ++ u) ++ a) [] []) := by
    induction r generalizing u with
    | nil => exact rIn_single (step2_nil (delimit u ++ a) [])
    | cons c r ih =>
      have h := rIn_trans (rIn_single (step2_cons (delimit u ++ a) [] c r)) (ih (c :: u))
      simpa [delimit, List.reverse_cons, List.append_assoc, Nat.add_comm] using h
  have init_eq (l : List Bool) : initList N l = cfg (some 0) l [] [] := by
    simp only [initList, cfg, N]
    congr 1; funext k; fin_cases k <;> rfl
  have halt_eq (l : List Bool) : haltList N l = cfg none l [] [] := by
    simp only [haltList, cfg, N]
    congr 1; funext k; fin_cases k <;> rfl
  refine ⟨{ tm := N
            inputAlphabet := Equiv.refl Bool
            outputAlphabet := Equiv.refl Bool
            time := 3 * Polynomial.X + 3
            outputsFun := fun x => ?_ }⟩
  set a := bitEncode x
  have hin : List.map (Equiv.refl Bool).invFun ((toEncoding (α := α)).encode x) = a := by
    change List.map id a = a; simp
  have hout : List.map (Equiv.refl Bool).invFun
      ((toEncoding (α := α × α)).encode (x, x)) = delimit a ++ a := by
    change List.map id (delimit a ++ a) = _; simp
  have hrun : ∃ n ≤ (a.length + 1) + (a.length + 1) + (a.length + 1),
      (flip bind N.step)^[n] (some (cfg (some 0) a [] [])) =
        some (cfg none (delimit a ++ a) [] []) := by
    have h0 := run0 a [] []
    have h1 := run1 [] a.reverse a.reverse
    have h2 := run2 [] a a.reverse
    simp only [List.append_nil, List.reverse_reverse, List.length_reverse] at h0 h1 h2
    exact rIn_trans (rIn_trans h0 h1) h2
  have hb : (a.length + 1) + (a.length + 1) + (a.length + 1) ≤
      (3 * Polynomial.X + 3 : Polynomial ℕ).eval ((toEncoding (α := α)).encode x).length := by
    change _ ≤ (3 * Polynomial.X + 3 : Polynomial ℕ).eval a.length
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
    omega
  rw [hin, hout]
  exact Classical.choice (by
    obtain ⟨n, hle, he⟩ := rIn_mono hrun hb
    rw [← init_eq, ← halt_eq] at he
    exact ⟨⟨⟨n, he⟩, hle⟩⟩)

end OMA.PolyTimeLib

/- Proof of `isPolyTime_swap` for the polynomial-time closure library. -/

namespace OMA.PolyTimeLib

open ComplexityTheory BitstringEncoding

variable {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]

open Turing OMA.R_ComplexityTheory_P_eq_BPP_R1 in
theorem isPolyTime_swap : IsPolyTime (Prod.swap : α × β → β × α) := by
  let prog : Fin 4 → TM2.Stmt (fun _ : Fin 3 => Bool) (Fin 4) (Option Bool) := fun q =>
    if q = 0 then
      .pop 0 (fun _ o => o) <|
        .branch (fun v => v == some true)
          (.pop 0 (fun _ o => o) <|
            .push 1 (fun v => v.getD false) <|
            .load (fun _ => none) <| .goto fun _ => 0)
          (.load (fun _ => none) <| .goto fun _ => 1)
    else if q = 1 then
      .pop 0 (fun _ o => o) <|
        .branch (fun v => v.isSome)
          (.push 2 (fun v => v.getD false) <|
            .load (fun _ => none) <| .goto fun _ => 1)
          (.load (fun _ => none) <| .goto fun _ => 2)
    else if q = 2 then
      .pop 1 (fun _ o => o) <|
        .branch (fun v => v.isSome)
          (.push 0 (fun v => v.getD false) <|
            .load (fun _ => none) <| .goto fun _ => 2)
          (.push 0 (fun _ => false) <|
            .load (fun _ => none) <| .goto fun _ => 3)
    else
      .pop 2 (fun _ o => o) <|
        .branch (fun v => v.isSome)
          (.push 0 (fun v => v.getD false) <|
            .push 0 (fun _ => true) <|
            .load (fun _ => none) <| .goto fun _ => 3)
          (.load (fun _ => none) .halt)
  let N : FinTM2 :=
    { K := Fin 3
      k₀ := 0
      k₁ := 0
      Γ := fun _ => Bool
      Λ := Fin 4
      main := 0
      σ := Option Bool
      initialState := none
      m := prog }
  let mk (s0 s1 s2 : List Bool) : Fin 3 → List Bool :=
    fun k => if k = 0 then s0 else if k = 1 then s1 else s2
  have upd0 (s0 s1 s2 s0' : List Bool) :
      Function.update (mk s0 s1 s2) 0 s0' = mk s0' s1 s2 := by
    funext k; fin_cases k <;> rfl
  have upd1 (s0 s1 s2 s1' : List Bool) :
      Function.update (mk s0 s1 s2) 1 s1' = mk s0 s1' s2 := by
    funext k; fin_cases k <;> rfl
  have upd2 (s0 s1 s2 s2' : List Bool) :
      Function.update (mk s0 s1 s2) 2 s2' = mk s0 s1 s2' := by
    funext k; fin_cases k <;> rfl
  let cfg (l : Option (Fin 4)) (s0 s1 s2 : List Bool) : N.Cfg := ⟨l, none, mk s0 s1 s2⟩
  have step0_true (c : Bool) (rest s1 s2 : List Bool) :
      N.step (cfg (some 0) (true :: c :: rest) s1 s2) = some (cfg (some 0) rest (c :: s1) s2) := by
    show some (TM2.stepAux (prog 0) none (mk (true :: c :: rest) s1 s2)) = _
    simp [prog, TM2.stepAux, mk, upd0, upd1, cfg]; rfl
  have step0_false (rest s1 s2 : List Bool) :
      N.step (cfg (some 0) (false :: rest) s1 s2) = some (cfg (some 1) rest s1 s2) := by
    show some (TM2.stepAux (prog 0) none (mk (false :: rest) s1 s2)) = _
    simp [prog, TM2.stepAux, mk, upd0, cfg]; rfl
  have step1_cons (c : Bool) (rest s1 s2 : List Bool) :
      N.step (cfg (some 1) (c :: rest) s1 s2) = some (cfg (some 1) rest s1 (c :: s2)) := by
    show some (TM2.stepAux (prog 1) none (mk (c :: rest) s1 s2)) = _
    simp [prog, TM2.stepAux, mk, upd0, upd2, cfg]; rfl
  have step1_nil (s1 s2 : List Bool) :
      N.step (cfg (some 1) [] s1 s2) = some (cfg (some 2) [] s1 s2) := by
    show some (TM2.stepAux (prog 1) none (mk [] s1 s2)) = _
    simp [prog, TM2.stepAux, mk, upd0, cfg]; rfl
  have step2_cons (s0 : List Bool) (c : Bool) (s1 s2 : List Bool) :
      N.step (cfg (some 2) s0 (c :: s1) s2) = some (cfg (some 2) (c :: s0) s1 s2) := by
    show some (TM2.stepAux (prog 2) none (mk s0 (c :: s1) s2)) = _
    simp [prog, TM2.stepAux, mk, upd0, upd1, cfg]; rfl
  have step2_nil (s0 s2 : List Bool) :
      N.step (cfg (some 2) s0 [] s2) = some (cfg (some 3) (false :: s0) [] s2) := by
    show some (TM2.stepAux (prog 2) none (mk s0 [] s2)) = _
    simp [prog, TM2.stepAux, mk, upd0, upd1, cfg]; rfl
  have step3_cons (s0 s1 : List Bool) (c : Bool) (s2 : List Bool) :
      N.step (cfg (some 3) s0 s1 (c :: s2)) =
        some (cfg (some 3) (true :: c :: s0) s1 s2) := by
    show some (TM2.stepAux (prog 3) none (mk s0 s1 (c :: s2))) = _
    simp [prog, TM2.stepAux, mk, upd0, upd2, cfg]; rfl
  have step3_nil (s0 s1 : List Bool) :
      N.step (cfg (some 3) s0 s1 []) = some (cfg none s0 s1 []) := by
    show some (TM2.stepAux (prog 3) none (mk s0 s1 [])) = _
    simp [prog, TM2.stepAux, mk, upd2, cfg]; rfl
  have run0 (a rest s1 s2 : List Bool) :
      ∃ n ≤ a.length + 1, (flip bind N.step)^[n]
        (some (cfg (some 0) (delimit a ++ rest) s1 s2)) =
        some (cfg (some 1) rest (a.reverse ++ s1) s2) := by
    induction a generalizing s1 with
    | nil => exact rIn_single (step0_false rest s1 s2)
    | cons c a ih =>
      have h := rIn_trans (rIn_single (step0_true c (delimit a ++ rest) s1 s2)) (ih (c :: s1))
      simpa [delimit, List.reverse_cons, List.append_assoc, Nat.add_comm] using h
  have run1 (b s1 s2 : List Bool) :
      ∃ n ≤ b.length + 1, (flip bind N.step)^[n] (some (cfg (some 1) b s1 s2)) =
        some (cfg (some 2) [] s1 (b.reverse ++ s2)) := by
    induction b generalizing s2 with
    | nil => exact rIn_single (step1_nil s1 s2)
    | cons c b ih =>
      have h := rIn_trans (rIn_single (step1_cons c b s1 s2)) (ih (c :: s2))
      simpa [List.reverse_cons, List.append_assoc, Nat.add_comm] using h
  have run2 (s0 r s2 : List Bool) :
      ∃ n ≤ r.length + 1, (flip bind N.step)^[n] (some (cfg (some 2) s0 r s2)) =
        some (cfg (some 3) (false :: (r.reverse ++ s0)) [] s2) := by
    induction r generalizing s0 with
    | nil => exact rIn_single (step2_nil s0 s2)
    | cons c r ih =>
      have h := rIn_trans (rIn_single (step2_cons s0 c r s2)) (ih (c :: s0))
      simpa [List.reverse_cons, List.append_assoc, Nat.add_comm] using h
  have run3 (u a r : List Bool) :
      ∃ n ≤ r.length + 1, (flip bind N.step)^[n]
        (some (cfg (some 3) (delimit u ++ a) [] r)) =
        some (cfg none (delimit (r.reverse ++ u) ++ a) [] []) := by
    induction r generalizing u with
    | nil => exact rIn_single (step3_nil (delimit u ++ a) [])
    | cons c r ih =>
      have h1 := rIn_single (step3_cons (delimit u ++ a) [] c r)
      have h2 := ih (c :: u)
      have h := rIn_trans h1 h2
      simpa [delimit, List.reverse_cons, List.append_assoc, Nat.add_comm] using h
  have init_eq (l : List Bool) : initList N l = cfg (some 0) l [] [] := by
    simp only [initList, cfg, N]
    congr 1; funext k; fin_cases k <;> rfl
  have halt_eq (l : List Bool) : haltList N l = cfg none l [] [] := by
    simp only [haltList, cfg, N]
    congr 1; funext k; fin_cases k <;> rfl
  refine ⟨{ tm := N
            inputAlphabet := Equiv.refl Bool
            outputAlphabet := Equiv.refl Bool
            time := 2 * Polynomial.X + 4
            outputsFun := fun p => ?_ }⟩
  set a := bitEncode p.1
  set b := bitEncode p.2
  have hin : List.map (Equiv.refl Bool).invFun
      ((toEncoding (α := α × β)).encode p) = delimit a ++ b := by
    change List.map id (delimit a ++ b) = _; simp
  have hout : List.map (Equiv.refl Bool).invFun
      ((toEncoding (α := β × α)).encode p.swap) = delimit b ++ a := by
    change List.map id (delimit b ++ a) = _; simp
  have hrun : ∃ n ≤ (a.length + 1) + (b.length + 1) + (a.length + 1) + (b.length + 1),
      (flip bind N.step)^[n] (some (cfg (some 0) (delimit a ++ b) [] [])) =
        some (cfg none (delimit b ++ a) [] []) := by
    have h0 := run0 a b [] []
    have h1 := run1 b a.reverse []
    have h2 := run2 [] a.reverse b.reverse
    have h3 := run3 [] a b.reverse
    simp only [List.append_nil, List.reverse_reverse, List.length_reverse] at h0 h1 h2 h3
    exact rIn_trans (rIn_trans (rIn_trans h0 h1) h2) h3
  have hlen : ((toEncoding (α := α × β)).encode p).length = 2 * a.length + 1 + b.length := by
    change (delimit a ++ b).length = _; simp [length_delimit]
  have hb : (a.length + 1) + (b.length + 1) + (a.length + 1) + (b.length + 1) ≤
      (2 * Polynomial.X + 4 : Polynomial ℕ).eval ((toEncoding (α := α × β)).encode p).length := by
    rw [hlen]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
    omega
  rw [hin, hout]
  exact Classical.choice (by
    obtain ⟨n, hle, he⟩ := rIn_mono hrun hb
    rw [← init_eq, ← halt_eq] at he
    exact ⟨⟨⟨n, he⟩, hle⟩⟩)

end OMA.PolyTimeLib

/- Proof of `isPolyTime_select` for the polynomial-time closure library. -/

namespace OMA.PolyTimeLib

open ComplexityTheory BitstringEncoding

variable {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]

open Turing OMA.R_ComplexityTheory_P_eq_BPP_R1 in
theorem isPolyTime_select :
    IsPolyTime (fun p : Bool × (β × β) => if p.1 then p.2.1 else p.2.2) := by
  let prog : Fin 5 → TM2.Stmt (fun _ : Fin 2 => Bool) (Fin 5) (Option Bool) := fun q =>
    if q = 0 then
      .pop 0 (fun _ _ => none) <|
        .pop 0 (fun _ o => o) <|
        .pop 0 (fun v _ => v) <|
        .branch (fun v => v == some true)
          (.load (fun _ => none) <| .goto fun _ => 1)
          (.load (fun _ => none) <| .goto fun _ => 4)
    else if q = 1 then
      .pop 0 (fun _ o => o) <|
        .branch (fun v => v == some true)
          (.pop 0 (fun _ o => o) <|
            .push 1 (fun v => v.getD false) <|
            .load (fun _ => none) <| .goto fun _ => 1)
          (.load (fun _ => none) <| .goto fun _ => 2)
    else if q = 2 then
      .pop 0 (fun _ o => o) <|
        .branch (fun v => v.isSome)
          (.load (fun _ => none) <| .goto fun _ => 2)
          (.load (fun _ => none) <| .goto fun _ => 3)
    else if q = 3 then
      .pop 1 (fun _ o => o) <|
        .branch (fun v => v.isSome)
          (.push 0 (fun v => v.getD false) <|
            .load (fun _ => none) <| .goto fun _ => 3)
          (.load (fun _ => none) .halt)
    else
      .pop 0 (fun _ o => o) <|
        .branch (fun v => v == some true)
          (.pop 0 (fun _ _ => none) <| .goto fun _ => 4)
          (.load (fun _ => none) .halt)
  let N : FinTM2 :=
    { K := Fin 2
      k₀ := 0
      k₁ := 0
      Γ := fun _ => Bool
      Λ := Fin 5
      main := 0
      σ := Option Bool
      initialState := none
      m := prog }
  let mk (s0 s1 : List Bool) : Fin 2 → List Bool := fun k => if k = 0 then s0 else s1
  have upd0 (s0 s1 s0' : List Bool) :
      Function.update (mk s0 s1) 0 s0' = mk s0' s1 := by
    funext k; fin_cases k <;> rfl
  have upd1 (s0 s1 s1' : List Bool) :
      Function.update (mk s0 s1) 1 s1' = mk s0 s1' := by
    funext k; fin_cases k <;> rfl
  let cfg (l : Option (Fin 5)) (s0 s1 : List Bool) : N.Cfg := ⟨l, none, mk s0 s1⟩
  have step0_true (rest : List Bool) :
      N.step (cfg (some 0) (true :: true :: false :: rest) []) =
        some (cfg (some 1) rest []) := by
    show some (TM2.stepAux (prog 0) none (mk (true :: true :: false :: rest) [])) = _
    simp [prog, TM2.stepAux, mk, upd0, cfg]; rfl
  have step0_false (rest : List Bool) :
      N.step (cfg (some 0) (true :: false :: false :: rest) []) =
        some (cfg (some 4) rest []) := by
    show some (TM2.stepAux (prog 0) none (mk (true :: false :: false :: rest) [])) = _
    simp [prog, TM2.stepAux, mk, upd0, cfg]; rfl
  have step1_true (c : Bool) (rest s1 : List Bool) :
      N.step (cfg (some 1) (true :: c :: rest) s1) = some (cfg (some 1) rest (c :: s1)) := by
    show some (TM2.stepAux (prog 1) none (mk (true :: c :: rest) s1)) = _
    simp [prog, TM2.stepAux, mk, upd0, upd1, cfg]; rfl
  have step1_false (rest s1 : List Bool) :
      N.step (cfg (some 1) (false :: rest) s1) = some (cfg (some 2) rest s1) := by
    show some (TM2.stepAux (prog 1) none (mk (false :: rest) s1)) = _
    simp [prog, TM2.stepAux, mk, upd0, cfg]; rfl
  have step2_cons (c : Bool) (rest s1 : List Bool) :
      N.step (cfg (some 2) (c :: rest) s1) = some (cfg (some 2) rest s1) := by
    show some (TM2.stepAux (prog 2) none (mk (c :: rest) s1)) = _
    simp [prog, TM2.stepAux, mk, upd0, cfg]; rfl
  have step2_nil (s1 : List Bool) :
      N.step (cfg (some 2) [] s1) = some (cfg (some 3) [] s1) := by
    show some (TM2.stepAux (prog 2) none (mk [] s1)) = _
    simp [prog, TM2.stepAux, mk, upd0, cfg]; rfl
  have step3_cons (s0 : List Bool) (c : Bool) (s1 : List Bool) :
      N.step (cfg (some 3) s0 (c :: s1)) = some (cfg (some 3) (c :: s0) s1) := by
    show some (TM2.stepAux (prog 3) none (mk s0 (c :: s1))) = _
    simp [prog, TM2.stepAux, mk, upd0, upd1, cfg]; rfl
  have step3_nil (s0 : List Bool) :
      N.step (cfg (some 3) s0 []) = some (cfg none s0 []) := by
    show some (TM2.stepAux (prog 3) none (mk s0 [])) = _
    simp [prog, TM2.stepAux, mk, upd1, cfg]; rfl
  have step4_true (c : Bool) (rest : List Bool) :
      N.step (cfg (some 4) (true :: c :: rest) []) = some (cfg (some 4) rest []) := by
    show some (TM2.stepAux (prog 4) none (mk (true :: c :: rest) [])) = _
    simp [prog, TM2.stepAux, mk, upd0, cfg]; rfl
  have step4_false (rest : List Bool) :
      N.step (cfg (some 4) (false :: rest) []) = some (cfg none rest []) := by
    show some (TM2.stepAux (prog 4) none (mk (false :: rest) [])) = _
    simp [prog, TM2.stepAux, mk, upd0, cfg]; rfl
  have run1 (s rest s1 : List Bool) :
      ∃ n ≤ s.length + 1, (flip bind N.step)^[n]
        (some (cfg (some 1) (delimit s ++ rest) s1)) =
        some (cfg (some 2) rest (s.reverse ++ s1)) := by
    induction s generalizing s1 with
    | nil => exact rIn_single (step1_false rest s1)
    | cons c s ih =>
      have h := rIn_trans (rIn_single (step1_true c (delimit s ++ rest) s1)) (ih (c :: s1))
      simpa [delimit, List.reverse_cons, List.append_assoc, Nat.add_comm] using h
  have run2 (t s1 : List Bool) :
      ∃ n ≤ t.length + 1, (flip bind N.step)^[n] (some (cfg (some 2) t s1)) =
        some (cfg (some 3) [] s1) := by
    induction t with
    | nil => exact rIn_single (step2_nil s1)
    | cons c t ih =>
      have h := rIn_trans (rIn_single (step2_cons c t s1)) ih
      simpa [Nat.add_comm] using h
  have run3 (s0 r : List Bool) :
      ∃ n ≤ r.length + 1, (flip bind N.step)^[n] (some (cfg (some 3) s0 r)) =
        some (cfg none (r.reverse ++ s0) []) := by
    induction r generalizing s0 with
    | nil => exact rIn_single (step3_nil s0)
    | cons c r ih =>
      have h := rIn_trans (rIn_single (step3_cons s0 c r)) (ih (c :: s0))
      simpa [List.reverse_cons, List.append_assoc, Nat.add_comm] using h
  have run4 (s t : List Bool) :
      ∃ n ≤ s.length + 1, (flip bind N.step)^[n]
        (some (cfg (some 4) (delimit s ++ t) [])) =
        some (cfg none t []) := by
    induction s with
    | nil => exact rIn_single (step4_false t)
    | cons c s ih =>
      have h := rIn_trans (rIn_single (step4_true c (delimit s ++ t))) ih
      simpa [delimit, Nat.add_comm] using h
  have init_eq (l : List Bool) : initList N l = cfg (some 0) l [] := by
    simp only [initList, cfg, N]; rfl
  have halt_eq (l : List Bool) : haltList N l = cfg none l [] := by
    simp only [haltList, cfg, N]; rfl
  refine ⟨{ tm := N
            inputAlphabet := Equiv.refl Bool
            outputAlphabet := Equiv.refl Bool
            time := Polynomial.X
            outputsFun := fun p => ?_ }⟩
  rcases p with ⟨b, x, y⟩
  set s := bitEncode x
  set t := bitEncode y
  have hin : List.map (Equiv.refl Bool).invFun
      ((toEncoding (α := Bool × (β × β))).encode (b, (x, y))) =
      true :: b :: false :: (delimit s ++ t) := by
    change List.map id (true :: b :: false :: (delimit s ++ t)) = _
    simp
  have hlen : ((toEncoding (α := Bool × (β × β))).encode (b, (x, y))).length =
      2 * s.length + t.length + 4 := by
    change (true :: b :: false :: (delimit s ++ t)).length = _
    simp [length_delimit]; omega
  cases b with
  | true =>
    have hout : List.map (Equiv.refl Bool).invFun
        ((toEncoding (α := β)).encode (if true then x else y)) = s := by
      change List.map id s = s; simp
    have hrun : ∃ n ≤ 1 + (s.length + 1) + (t.length + 1) + (s.length + 1),
        (flip bind N.step)^[n]
          (some (cfg (some 0) (true :: true :: false :: (delimit s ++ t)) [])) =
          some (cfg none s []) := by
      have h0 := rIn_single (step0_true (delimit s ++ t))
      have h1 := run1 s t []
      have h2 := run2 t s.reverse
      have h3 := run3 [] s.reverse
      simp only [List.append_nil, List.reverse_reverse, List.length_reverse] at h1 h2 h3
      exact rIn_trans (rIn_trans (rIn_trans h0 h1) h2) h3
    have hb : 1 + (s.length + 1) + (t.length + 1) + (s.length + 1) ≤
        (Polynomial.X : Polynomial ℕ).eval
          ((toEncoding (α := Bool × (β × β))).encode (true, (x, y))).length := by
      rw [hlen, Polynomial.eval_X]; omega
    rw [hin, hout]
    exact Classical.choice (by
      obtain ⟨n, hle, he⟩ := rIn_mono hrun hb
      rw [← init_eq, ← halt_eq] at he
      exact ⟨⟨⟨n, he⟩, hle⟩⟩)
  | false =>
    have hout : List.map (Equiv.refl Bool).invFun
        ((toEncoding (α := β)).encode (if false then x else y)) = t := by
      change List.map id t = t; simp
    have hrun : ∃ n ≤ 1 + (s.length + 1),
        (flip bind N.step)^[n]
          (some (cfg (some 0) (true :: false :: false :: (delimit s ++ t)) [])) =
          some (cfg none t []) :=
      rIn_trans (rIn_single (step0_false (delimit s ++ t))) (run4 s t)
    have hb : 1 + (s.length + 1) ≤
        (Polynomial.X : Polynomial ℕ).eval
          ((toEncoding (α := Bool × (β × β))).encode (false, (x, y))).length := by
      rw [hlen, Polynomial.eval_X]; omega
    rw [hin, hout]
    exact Classical.choice (by
      obtain ⟨n, hle, he⟩ := rIn_mono hrun hb
      rw [← init_eq, ← halt_eq] at he
      exact ⟨⟨⟨n, he⟩, hle⟩⟩)

end OMA.PolyTimeLib

/- Proof of `isPolyTime_natSucc` for the polynomial-time closure library. -/

namespace OMA.PolyTimeLib

open ComplexityTheory BitstringEncoding

variable {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]

private def isPolyTime_natSucc_incBits : List Bool → List Bool
  | [] => [true]
  | false :: rest => true :: rest
  | true :: rest => false :: isPolyTime_natSucc_incBits rest

open Turing OMA.R_ComplexityTheory_P_eq_BPP_R1 in
theorem isPolyTime_natSucc : IsPolyTime Nat.succ := by
  have incBits_encodePosNum (p : PosNum) :
      isPolyTime_natSucc_incBits (Computability.encodePosNum p) =
        Computability.encodePosNum (PosNum.succ p) := by
    induction p with
    | one => rfl
    | bit0 p _ => rfl
    | bit1 p ih =>
      simp only [Computability.encodePosNum, PosNum.succ, isPolyTime_natSucc_incBits, ih]
  have incBits_encodeNat (n : ℕ) :
      isPolyTime_natSucc_incBits (Computability.encodeNat n) =
        Computability.encodeNat (Nat.succ n) := by
    unfold Computability.encodeNat
    have hsucc : ((Nat.succ n : ℕ) : Num) = Num.succ (n : Num) := by
      apply Num.to_nat_inj.1
      simp [Num.cast_succ]
    rw [hsucc]
    cases h : (n : Num) with
    | zero => rfl
    | pos p =>
      simp only [Computability.encodeNum, Num.succ, Num.succ']
      exact incBits_encodePosNum p
  let prog : Fin 2 → TM2.Stmt (fun _ : Fin 2 => Bool) (Fin 2) (Option Bool) := fun q =>
    if q = 0 then
      .pop 0 (fun _ o => o) <|
        .branch (fun v => v == some true)
          (.push 1 (fun _ => false) <| .load (fun _ => none) <| .goto fun _ => 0)
          (.push 0 (fun _ => true) <| .load (fun _ => none) <| .goto fun _ => 1)
    else
      .pop 1 (fun _ o => o) <|
        .branch (fun v => v.isSome)
          (.push 0 (fun v => v.getD false) <| .load (fun _ => none) <| .goto fun _ => 1)
          (.load (fun _ => none) .halt)
  let N : FinTM2 :=
    { K := Fin 2
      k₀ := 0
      k₁ := 0
      Γ := fun _ => Bool
      Λ := Fin 2
      main := 0
      σ := Option Bool
      initialState := none
      m := prog }
  let mk (s0 s1 : List Bool) : Fin 2 → List Bool := fun k => if k = 0 then s0 else s1
  have upd0 (s0 s1 s0' : List Bool) :
      Function.update (mk s0 s1) 0 s0' = mk s0' s1 := by
    funext k; fin_cases k <;> rfl
  have upd1 (s0 s1 s1' : List Bool) :
      Function.update (mk s0 s1) 1 s1' = mk s0 s1' := by
    funext k; fin_cases k <;> rfl
  let cfg (l : Option (Fin 2)) (s0 s1 : List Bool) : N.Cfg := ⟨l, none, mk s0 s1⟩
  have step0_true (rest s1 : List Bool) :
      N.step (cfg (some 0) (true :: rest) s1) = some (cfg (some 0) rest (false :: s1)) := by
    show some (TM2.stepAux (prog 0) none (mk (true :: rest) s1)) = _
    simp [prog, TM2.stepAux, mk, upd0, upd1, cfg]; rfl
  have step0_false (rest s1 : List Bool) :
      N.step (cfg (some 0) (false :: rest) s1) = some (cfg (some 1) (true :: rest) s1) := by
    show some (TM2.stepAux (prog 0) none (mk (false :: rest) s1)) = _
    simp [prog, TM2.stepAux, mk, upd0, cfg]; rfl
  have step0_nil (s1 : List Bool) :
      N.step (cfg (some 0) [] s1) = some (cfg (some 1) [true] s1) := by
    show some (TM2.stepAux (prog 0) none (mk [] s1)) = _
    simp [prog, TM2.stepAux, mk, upd0, cfg]; rfl
  have step1_cons (s0 : List Bool) (c : Bool) (s1 : List Bool) :
      N.step (cfg (some 1) s0 (c :: s1)) = some (cfg (some 1) (c :: s0) s1) := by
    show some (TM2.stepAux (prog 1) none (mk s0 (c :: s1))) = _
    simp [prog, TM2.stepAux, mk, upd0, upd1, cfg]; rfl
  have step1_nil (s0 : List Bool) :
      N.step (cfg (some 1) s0 []) = some (cfg none s0 []) := by
    show some (TM2.stepAux (prog 1) none (mk s0 [])) = _
    simp [prog, TM2.stepAux, mk, upd1, cfg]; rfl
  have run1 (s0 r : List Bool) :
      ∃ n ≤ r.length + 1, (flip bind N.step)^[n] (some (cfg (some 1) s0 r)) =
        some (cfg none (r.reverse ++ s0) []) := by
    induction r generalizing s0 with
    | nil => exact rIn_single (step1_nil s0)
    | cons c r ih =>
      have h := rIn_trans (rIn_single (step1_cons s0 c r)) (ih (c :: s0))
      simpa [List.reverse_cons, List.append_assoc, Nat.add_comm] using h
  have run0 (s s1 : List Bool) :
      ∃ n ≤ 2 * s.length + s1.length + 2, (flip bind N.step)^[n] (some (cfg (some 0) s s1)) =
        some (cfg none (s1.reverse ++ isPolyTime_natSucc_incBits s) []) := by
    induction s generalizing s1 with
    | nil =>
      have h := rIn_trans (rIn_single (step0_nil s1)) (run1 [true] s1)
      exact rIn_mono h (by simp; omega)
    | cons c rest ih =>
      cases c with
      | false =>
        have h := rIn_trans (rIn_single (step0_false rest s1)) (run1 (true :: rest) s1)
        exact rIn_mono h (by simp; omega)
      | true =>
        have h := rIn_trans (rIn_single (step0_true rest s1)) (ih (false :: s1))
        have h' : (false :: s1).reverse ++ isPolyTime_natSucc_incBits rest =
            s1.reverse ++ isPolyTime_natSucc_incBits (true :: rest) := by
          simp [isPolyTime_natSucc_incBits, List.reverse_cons, List.append_assoc]
        rw [h'] at h
        exact rIn_mono h (by simp; omega)
  have init_eq (l : List Bool) : initList N l = cfg (some 0) l [] := by
    simp only [initList, cfg, N]; rfl
  have halt_eq (l : List Bool) : haltList N l = cfg none l [] := by
    simp only [haltList, cfg, N]; rfl
  refine ⟨{ tm := N
            inputAlphabet := Equiv.refl Bool
            outputAlphabet := Equiv.refl Bool
            time := 2 * Polynomial.X + 2
            outputsFun := fun n => ?_ }⟩
  set s := Computability.encodeNat n
  have hin : List.map (Equiv.refl Bool).invFun ((toEncoding (α := ℕ)).encode n) = s := by
    change List.map id s = s; simp
  have hout : List.map (Equiv.refl Bool).invFun
      ((toEncoding (α := ℕ)).encode (Nat.succ n)) = isPolyTime_natSucc_incBits s := by
    change List.map id (Computability.encodeNat (Nat.succ n)) = _
    rw [List.map_id, incBits_encodeNat]
  have hrun := run0 s []
  simp only [List.length_nil, List.reverse_nil, List.nil_append, add_zero] at hrun
  have hb : 2 * s.length + 2 ≤
      (2 * Polynomial.X + 2 : Polynomial ℕ).eval ((toEncoding (α := ℕ)).encode n).length := by
    change 2 * s.length + 2 ≤ (2 * Polynomial.X + 2 : Polynomial ℕ).eval s.length
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
    omega
  rw [hin, hout]
  exact Classical.choice (by
    obtain ⟨m, hle, he⟩ := rIn_mono hrun hb
    rw [← init_eq, ← halt_eq] at he
    exact ⟨⟨⟨m, he⟩, hle⟩⟩)

end OMA.PolyTimeLib

/- Proof of `isPolyTime_natDouble` for the polynomial-time closure library. -/

namespace OMA.PolyTimeLib

open ComplexityTheory BitstringEncoding

variable {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]

private def isPolyTime_natDouble_bits : List Bool → List Bool
  | [] => []
  | c :: rest => false :: c :: rest

open Turing OMA.R_ComplexityTheory_P_eq_BPP_R1 in
theorem isPolyTime_natDouble : IsPolyTime (fun n : ℕ => 2 * n) := by
  let prog : Unit → TM2.Stmt (fun _ : Unit => Bool) Unit (Option Bool) := fun _ =>
    .peek () (fun _ o => o) <|
      .branch (fun v => v.isSome)
        (.push () (fun _ => false) <| .load (fun _ => none) .halt)
        (.load (fun _ => none) .halt)
  let N : FinTM2 :=
    { K := Unit
      k₀ := ()
      k₁ := ()
      Γ := fun _ => Bool
      Λ := Unit
      main := ()
      σ := Option Bool
      initialState := none
      m := prog }
  let cfg (l : Option Unit) (s : List Bool) : N.Cfg := ⟨l, none, fun _ => s⟩
  have step_nil : N.step (cfg (some ()) []) = some (cfg none []) := by
    show some (TM2.stepAux (prog ()) none (fun _ => [])) = _
    simp [prog, TM2.stepAux, cfg]; rfl
  have step_cons (c : Bool) (rest : List Bool) :
      N.step (cfg (some ()) (c :: rest)) = some (cfg none (false :: c :: rest)) := by
    show some (TM2.stepAux (prog ()) none (fun _ => c :: rest)) = _
    simp [prog, TM2.stepAux, cfg]; rfl
  have init_eq (l : List Bool) : initList N l = cfg (some ()) l := by
    simp only [initList, cfg, N]; rfl
  have halt_eq (l : List Bool) : haltList N l = cfg none l := by
    simp only [haltList, cfg, N]; rfl
  have encodeNat_double (n : ℕ) :
      Computability.encodeNat (2 * n) =
        isPolyTime_natDouble_bits (Computability.encodeNat n) := by
    unfold Computability.encodeNat
    cases h : (n : Num) with
    | zero =>
      have hn : n = 0 := by
        have := congrArg ((↑) : Num → ℕ) h
        simpa using this
      subst hn
      rfl
    | pos p =>
      have hn : (n : ℕ) = (p : ℕ) := by
        have := congrArg ((↑) : Num → ℕ) h
        simpa using this
      have h2 : ((2 * n : ℕ) : Num) = Num.pos (PosNum.bit0 p) := by
        apply Num.to_nat_inj.1
        simp only [Num.to_of_nat, Num.cast_pos, PosNum.cast_bit0, hn]
        omega
      rw [h2]
      simp only [Computability.encodeNum]
      cases hp : Computability.encodePosNum p with
      | nil => exact absurd hp (Computability.encodePosNum_nonempty p)
      | cons c rest =>
        simp only [Computability.encodePosNum, hp, isPolyTime_natDouble_bits]
  have run_bits (s : List Bool) :
      ∃ m ≤ 1, (flip bind N.step)^[m] (some (cfg (some ()) s)) =
        some (cfg none (isPolyTime_natDouble_bits s)) := by
    cases s with
    | nil => exact rIn_single step_nil
    | cons c rest => exact rIn_single (step_cons c rest)
  refine ⟨{ tm := N
            inputAlphabet := Equiv.refl Bool
            outputAlphabet := Equiv.refl Bool
            time := 1
            outputsFun := fun n => ?_ }⟩
  set s := Computability.encodeNat n
  have hin : List.map (Equiv.refl Bool).invFun ((toEncoding (α := ℕ)).encode n) = s := by
    change List.map id s = s; simp
  have hout : List.map (Equiv.refl Bool).invFun
      ((toEncoding (α := ℕ)).encode (2 * n)) = isPolyTime_natDouble_bits s := by
    change List.map id (Computability.encodeNat (2 * n)) = _
    rw [List.map_id, encodeNat_double n]
  have hb : 1 ≤ (1 : Polynomial ℕ).eval ((toEncoding (α := ℕ)).encode n).length := by
    simp
  rw [hin, hout]
  exact Classical.choice (by
    obtain ⟨m, hle, he⟩ := rIn_mono (run_bits s) hb
    rw [← init_eq, ← halt_eq] at he
    exact ⟨⟨⟨m, he⟩, hle⟩⟩)

end OMA.PolyTimeLib

/- Proof of `isPolyTime_unaryLen` for the polynomial-time closure library. -/

namespace OMA.PolyTimeLib

open ComplexityTheory BitstringEncoding

variable {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]

private def isPolyTime_unaryLen_uEnc : ℕ → List Bool
  | 0 => []
  | k + 1 => true :: false :: false :: isPolyTime_unaryLen_uEnc k

open Turing OMA.R_ComplexityTheory_P_eq_BPP_R1 in
theorem isPolyTime_unaryLen :
    IsPolyTime (fun x : List Bool => List.replicate x.length false) := by
  have uEnc_succ_append (k : ℕ) (s : List Bool) :
      isPolyTime_unaryLen_uEnc k ++ true :: false :: false :: s =
        isPolyTime_unaryLen_uEnc (k + 1) ++ s := by
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [isPolyTime_unaryLen_uEnc, List.cons_append, ih]
  have bitEncode_rep (k : ℕ) :
      bitEncode (List.replicate k false) = isPolyTime_unaryLen_uEnc k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      change true :: false :: false :: bitEncode (List.replicate k false) = _
      rw [ih]; rfl
  have bitEncode_len (x : List Bool) : (bitEncode x).length = 3 * x.length := by
    induction x with
    | nil => rfl
    | cons b xs ih =>
      change (true :: b :: false :: bitEncode xs).length = _
      simp only [List.length_cons, ih]; omega
  let prog : Fin 2 → TM2.Stmt (fun _ : Fin 2 => Bool) (Fin 2) (Option Bool) := fun q =>
    if q = 0 then
      .pop 0 (fun _ o => o) <|
        .branch (fun v => v.isSome)
          (.pop 0 (fun _ _ => none) <|
            .pop 0 (fun _ _ => none) <|
            .push 1 (fun _ => false) <|
            .load (fun _ => none) <| .goto fun _ => 0)
          (.load (fun _ => none) <| .goto fun _ => 1)
    else
      .pop 1 (fun _ o => o) <|
        .branch (fun v => v.isSome)
          (.push 0 (fun _ => false) <|
            .push 0 (fun _ => false) <|
            .push 0 (fun _ => true) <|
            .load (fun _ => none) <| .goto fun _ => 1)
          (.load (fun _ => none) .halt)
  let N : FinTM2 :=
    { K := Fin 2
      k₀ := 0
      k₁ := 0
      Γ := fun _ => Bool
      Λ := Fin 2
      main := 0
      σ := Option Bool
      initialState := none
      m := prog }
  let mk (s0 s1 : List Bool) : Fin 2 → List Bool := fun k => if k = 0 then s0 else s1
  have upd0 (s0 s1 s0' : List Bool) :
      Function.update (mk s0 s1) 0 s0' = mk s0' s1 := by
    funext k; fin_cases k <;> rfl
  have upd1 (s0 s1 s1' : List Bool) :
      Function.update (mk s0 s1) 1 s1' = mk s0 s1' := by
    funext k; fin_cases k <;> rfl
  let cfg (l : Option (Fin 2)) (s0 s1 : List Bool) : N.Cfg := ⟨l, none, mk s0 s1⟩
  have step0_cons (a b c : Bool) (rest s1 : List Bool) :
      N.step (cfg (some 0) (a :: b :: c :: rest) s1) = some (cfg (some 0) rest (false :: s1)) := by
    show some (TM2.stepAux (prog 0) none (mk (a :: b :: c :: rest) s1)) = _
    simp [prog, TM2.stepAux, mk, upd0, upd1, cfg]; rfl
  have step0_nil (s1 : List Bool) :
      N.step (cfg (some 0) [] s1) = some (cfg (some 1) [] s1) := by
    show some (TM2.stepAux (prog 0) none (mk [] s1)) = _
    simp [prog, TM2.stepAux, mk, upd0, cfg]; rfl
  have step1_cons (s0 : List Bool) (c : Bool) (s1 : List Bool) :
      N.step (cfg (some 1) s0 (c :: s1)) =
        some (cfg (some 1) (true :: false :: false :: s0) s1) := by
    show some (TM2.stepAux (prog 1) none (mk s0 (c :: s1))) = _
    simp [prog, TM2.stepAux, mk, upd0, upd1, cfg]; rfl
  have step1_nil (s0 : List Bool) :
      N.step (cfg (some 1) s0 []) = some (cfg none s0 []) := by
    show some (TM2.stepAux (prog 1) none (mk s0 [])) = _
    simp [prog, TM2.stepAux, mk, upd1, cfg]; rfl
  have run0 (x : List Bool) (k : ℕ) :
      ∃ n ≤ x.length + 1, (flip bind N.step)^[n]
        (some (cfg (some 0) (bitEncode x) (List.replicate k false))) =
        some (cfg (some 1) [] (List.replicate (x.length + k) false)) := by
    induction x generalizing k with
    | nil =>
      change ∃ n ≤ 0 + 1, (flip bind N.step)^[n] (some (cfg (some 0) [] _)) = _
      simpa using rIn_single (step0_nil (List.replicate k false))
    | cons b xs ih =>
      have h1 : N.step (cfg (some 0) (bitEncode (b :: xs)) (List.replicate k false)) =
          some (cfg (some 0) (bitEncode xs) (List.replicate (k + 1) false)) :=
        step0_cons true b false (bitEncode xs) (List.replicate k false)
      have h := rIn_trans (rIn_single h1) (ih (k + 1))
      have hlen : xs.length + (k + 1) = (b :: xs).length + k := by simp; omega
      rw [hlen] at h
      exact rIn_mono h (by simp; omega)
  have run1 (s0 : List Bool) (k : ℕ) :
      ∃ n ≤ k + 1, (flip bind N.step)^[n]
        (some (cfg (some 1) s0 (List.replicate k false))) =
        some (cfg none (isPolyTime_unaryLen_uEnc k ++ s0) []) := by
    induction k generalizing s0 with
    | zero => exact rIn_single (step1_nil s0)
    | succ k ih =>
      have h := rIn_trans (rIn_single (step1_cons s0 false (List.replicate k false)))
        (ih (true :: false :: false :: s0))
      rw [uEnc_succ_append] at h
      exact rIn_mono h (by omega)
  have init_eq (l : List Bool) : initList N l = cfg (some 0) l [] := by
    simp only [initList, cfg, N]; rfl
  have halt_eq (l : List Bool) : haltList N l = cfg none l [] := by
    simp only [haltList, cfg, N]; rfl
  refine ⟨{ tm := N
            inputAlphabet := Equiv.refl Bool
            outputAlphabet := Equiv.refl Bool
            time := Polynomial.X + 2
            outputsFun := fun x => ?_ }⟩
  have hin : List.map (Equiv.refl Bool).invFun
      ((toEncoding (α := List Bool)).encode x) = bitEncode x := by
    change List.map id (bitEncode x) = _; simp
  have hout : List.map (Equiv.refl Bool).invFun
      ((toEncoding (α := List Bool)).encode (List.replicate x.length false)) =
      isPolyTime_unaryLen_uEnc x.length := by
    change List.map id (bitEncode (List.replicate x.length false)) = _
    rw [List.map_id, bitEncode_rep]
  have hrun : ∃ n ≤ (x.length + 1) + (x.length + 1),
      (flip bind N.step)^[n] (some (cfg (some 0) (bitEncode x) [])) =
        some (cfg none (isPolyTime_unaryLen_uEnc x.length) []) := by
    have h0 := run0 x 0
    have h1 := run1 [] x.length
    simp only [List.replicate_zero, add_zero, List.append_nil] at h0 h1
    exact rIn_trans h0 h1
  have hb : (x.length + 1) + (x.length + 1) ≤
      (Polynomial.X + 2 : Polynomial ℕ).eval ((toEncoding (α := List Bool)).encode x).length := by
    change _ ≤ (Polynomial.X + 2 : Polynomial ℕ).eval (bitEncode x).length
    rw [bitEncode_len]
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_ofNat]
    omega
  rw [hin, hout]
  exact Classical.choice (by
    obtain ⟨n, hle, he⟩ := rIn_mono hrun hb
    rw [← init_eq, ← halt_eq] at he
    exact ⟨⟨⟨n, he⟩, hle⟩⟩)

end OMA.PolyTimeLib

/- Proof of `isPolyTime_unaryAdd` for the polynomial-time closure library. -/

namespace OMA.PolyTimeLib

open ComplexityTheory BitstringEncoding

variable {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]

private def isPolyTime_unaryAdd_uEnc : ℕ → List Bool
  | 0 => []
  | k + 1 => true :: false :: false :: isPolyTime_unaryAdd_uEnc k

open Turing OMA.R_ComplexityTheory_P_eq_BPP_R1 in
theorem isPolyTime_unaryAdd :
    IsPolyTime (fun p : List Bool × List Bool =>
      List.replicate (p.1.length + p.2.length) false) := by
  have uEnc_succ_append (k : ℕ) (s : List Bool) :
      isPolyTime_unaryAdd_uEnc k ++ true :: false :: false :: s =
        isPolyTime_unaryAdd_uEnc (k + 1) ++ s := by
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [isPolyTime_unaryAdd_uEnc, List.cons_append, ih]
  have bitEncode_rep (k : ℕ) :
      bitEncode (List.replicate k false) = isPolyTime_unaryAdd_uEnc k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      change true :: false :: false :: bitEncode (List.replicate k false) = _
      rw [ih]; rfl
  have bitEncode_len (x : List Bool) : (bitEncode x).length = 3 * x.length := by
    induction x with
    | nil => rfl
    | cons b xs ih =>
      change (true :: b :: false :: bitEncode xs).length = _
      simp only [List.length_cons, ih]; omega
  let prog : Fin 3 → TM2.Stmt (fun _ : Fin 2 => Bool) (Fin 3) (Option Bool) := fun q =>
    if q = 0 then
      .pop 0 (fun _ o => o) <|
        .branch (fun v => v == some true)
          (.pop 0 (fun _ _ => none) <|
            .pop 0 (fun _ _ => none) <|
            .pop 0 (fun _ _ => none) <|
            .pop 0 (fun _ _ => none) <|
            .pop 0 (fun _ _ => none) <|
            .push 1 (fun _ => false) <|
            .load (fun _ => none) <| .goto fun _ => 0)
          (.load (fun _ => none) <| .goto fun _ => 1)
    else if q = 1 then
      .pop 0 (fun _ o => o) <|
        .branch (fun v => v.isSome)
          (.pop 0 (fun _ _ => none) <|
            .pop 0 (fun _ _ => none) <|
            .push 1 (fun _ => false) <|
            .load (fun _ => none) <| .goto fun _ => 1)
          (.load (fun _ => none) <| .goto fun _ => 2)
    else
      .pop 1 (fun _ o => o) <|
        .branch (fun v => v.isSome)
          (.push 0 (fun _ => false) <|
            .push 0 (fun _ => false) <|
            .push 0 (fun _ => true) <|
            .load (fun _ => none) <| .goto fun _ => 2)
          (.load (fun _ => none) .halt)
  let N : FinTM2 :=
    { K := Fin 2
      k₀ := 0
      k₁ := 0
      Γ := fun _ => Bool
      Λ := Fin 3
      main := 0
      σ := Option Bool
      initialState := none
      m := prog }
  let mk (s0 s1 : List Bool) : Fin 2 → List Bool := fun k => if k = 0 then s0 else s1
  have upd0 (s0 s1 s0' : List Bool) :
      Function.update (mk s0 s1) 0 s0' = mk s0' s1 := by
    funext k; fin_cases k <;> rfl
  have upd1 (s0 s1 s1' : List Bool) :
      Function.update (mk s0 s1) 1 s1' = mk s0 s1' := by
    funext k; fin_cases k <;> rfl
  let cfg (l : Option (Fin 3)) (s0 s1 : List Bool) : N.Cfg := ⟨l, none, mk s0 s1⟩
  have step0_true (b1 b2 b3 b4 b5 : Bool) (rest s1 : List Bool) :
      N.step (cfg (some 0) (true :: b1 :: b2 :: b3 :: b4 :: b5 :: rest) s1) =
        some (cfg (some 0) rest (false :: s1)) := by
    show some (TM2.stepAux (prog 0) none
      (mk (true :: b1 :: b2 :: b3 :: b4 :: b5 :: rest) s1)) = _
    simp [prog, TM2.stepAux, mk, upd0, upd1, cfg]; rfl
  have step0_false (rest s1 : List Bool) :
      N.step (cfg (some 0) (false :: rest) s1) = some (cfg (some 1) rest s1) := by
    show some (TM2.stepAux (prog 0) none (mk (false :: rest) s1)) = _
    simp [prog, TM2.stepAux, mk, upd0, cfg]; rfl
  have step1_cons (a b c : Bool) (rest s1 : List Bool) :
      N.step (cfg (some 1) (a :: b :: c :: rest) s1) = some (cfg (some 1) rest (false :: s1)) := by
    show some (TM2.stepAux (prog 1) none (mk (a :: b :: c :: rest) s1)) = _
    simp [prog, TM2.stepAux, mk, upd0, upd1, cfg]; rfl
  have step1_nil (s1 : List Bool) :
      N.step (cfg (some 1) [] s1) = some (cfg (some 2) [] s1) := by
    show some (TM2.stepAux (prog 1) none (mk [] s1)) = _
    simp [prog, TM2.stepAux, mk, upd0, cfg]; rfl
  have step2_cons (s0 : List Bool) (c : Bool) (s1 : List Bool) :
      N.step (cfg (some 2) s0 (c :: s1)) =
        some (cfg (some 2) (true :: false :: false :: s0) s1) := by
    show some (TM2.stepAux (prog 2) none (mk s0 (c :: s1))) = _
    simp [prog, TM2.stepAux, mk, upd0, upd1, cfg]; rfl
  have step2_nil (s0 : List Bool) :
      N.step (cfg (some 2) s0 []) = some (cfg none s0 []) := by
    show some (TM2.stepAux (prog 2) none (mk s0 [])) = _
    simp [prog, TM2.stepAux, mk, upd1, cfg]; rfl
  have run0 (x rest : List Bool) (k : ℕ) :
      ∃ n ≤ x.length + 1, (flip bind N.step)^[n]
        (some (cfg (some 0) (delimit (bitEncode x) ++ rest) (List.replicate k false))) =
        some (cfg (some 1) rest (List.replicate (x.length + k) false)) := by
    induction x generalizing k with
    | nil =>
      change ∃ n ≤ 0 + 1, (flip bind N.step)^[n] (some (cfg (some 0) (false :: rest) _)) = _
      simpa using rIn_single (step0_false rest (List.replicate k false))
    | cons b xs ih =>
      have h1 : N.step (cfg (some 0) (delimit (bitEncode (b :: xs)) ++ rest)
            (List.replicate k false)) =
          some (cfg (some 0) (delimit (bitEncode xs) ++ rest) (List.replicate (k + 1) false)) :=
        step0_true true true b true false (delimit (bitEncode xs) ++ rest) (List.replicate k false)
      have h := rIn_trans (rIn_single h1) (ih (k + 1))
      have hlen : xs.length + (k + 1) = (b :: xs).length + k := by simp; omega
      rw [hlen] at h
      exact rIn_mono h (by simp; omega)
  have run1 (y : List Bool) (k : ℕ) :
      ∃ n ≤ y.length + 1, (flip bind N.step)^[n]
        (some (cfg (some 1) (bitEncode y) (List.replicate k false))) =
        some (cfg (some 2) [] (List.replicate (y.length + k) false)) := by
    induction y generalizing k with
    | nil =>
      change ∃ n ≤ 0 + 1, (flip bind N.step)^[n] (some (cfg (some 1) [] _)) = _
      simpa using rIn_single (step1_nil (List.replicate k false))
    | cons b ys ih =>
      have h1 : N.step (cfg (some 1) (bitEncode (b :: ys)) (List.replicate k false)) =
          some (cfg (some 1) (bitEncode ys) (List.replicate (k + 1) false)) :=
        step1_cons true b false (bitEncode ys) (List.replicate k false)
      have h := rIn_trans (rIn_single h1) (ih (k + 1))
      have hlen : ys.length + (k + 1) = (b :: ys).length + k := by simp; omega
      rw [hlen] at h
      exact rIn_mono h (by simp; omega)
  have run2 (s0 : List Bool) (k : ℕ) :
      ∃ n ≤ k + 1, (flip bind N.step)^[n]
        (some (cfg (some 2) s0 (List.replicate k false))) =
        some (cfg none (isPolyTime_unaryAdd_uEnc k ++ s0) []) := by
    induction k generalizing s0 with
    | zero => exact rIn_single (step2_nil s0)
    | succ k ih =>
      have h := rIn_trans (rIn_single (step2_cons s0 false (List.replicate k false)))
        (ih (true :: false :: false :: s0))
      rw [uEnc_succ_append] at h
      exact rIn_mono h (by omega)
  have init_eq (l : List Bool) : initList N l = cfg (some 0) l [] := by
    simp only [initList, cfg, N]; rfl
  have halt_eq (l : List Bool) : haltList N l = cfg none l [] := by
    simp only [haltList, cfg, N]; rfl
  refine ⟨{ tm := N
            inputAlphabet := Equiv.refl Bool
            outputAlphabet := Equiv.refl Bool
            time := Polynomial.X + 3
            outputsFun := fun p => ?_ }⟩
  rcases p with ⟨x, y⟩
  have hin : List.map (Equiv.refl Bool).invFun
      ((toEncoding (α := List Bool × List Bool)).encode (x, y)) =
      delimit (bitEncode x) ++ bitEncode y := by
    change List.map id (delimit (bitEncode x) ++ bitEncode y) = _; simp
  have hout : List.map (Equiv.refl Bool).invFun
      ((toEncoding (α := List Bool)).encode (List.replicate (x.length + y.length) false)) =
      isPolyTime_unaryAdd_uEnc (x.length + y.length) := by
    change List.map id (bitEncode (List.replicate (x.length + y.length) false)) = _
    rw [List.map_id, bitEncode_rep]
  have hrun : ∃ n ≤ (x.length + 1) + (y.length + 1) + (x.length + y.length + 1),
      (flip bind N.step)^[n]
        (some (cfg (some 0) (delimit (bitEncode x) ++ bitEncode y) [])) =
        some (cfg none (isPolyTime_unaryAdd_uEnc (x.length + y.length)) []) := by
    have h0 := run0 x (bitEncode y) 0
    have h1 := run1 y x.length
    have h2 := run2 [] (x.length + y.length)
    simp only [List.replicate_zero, add_zero, List.append_nil] at h0 h1 h2
    rw [Nat.add_comm y.length x.length] at h1
    exact rIn_trans (rIn_trans h0 h1) h2
  have hlen : ((toEncoding (α := List Bool × List Bool)).encode (x, y)).length =
      6 * x.length + 3 * y.length + 1 := by
    change (delimit (bitEncode x) ++ bitEncode y).length = _
    simp only [List.length_append, length_delimit, bitEncode_len]
    omega
  have hb : (x.length + 1) + (y.length + 1) + (x.length + y.length + 1) ≤
      (Polynomial.X + 3 : Polynomial ℕ).eval
        ((toEncoding (α := List Bool × List Bool)).encode (x, y)).length := by
    rw [hlen]
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_ofNat]
    omega
  rw [hin, hout]
  exact Classical.choice (by
    obtain ⟨n, hle, he⟩ := rIn_mono hrun hb
    rw [← init_eq, ← halt_eq] at he
    exact ⟨⟨⟨n, he⟩, hle⟩⟩)

end OMA.PolyTimeLib

/- Proof of `isPolyTime_unaryMul` for the polynomial-time closure library. -/

namespace OMA.PolyTimeLib

open ComplexityTheory BitstringEncoding

variable {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]

private def isPolyTime_unaryMul_uEnc : ℕ → List Bool
  | 0 => []
  | k + 1 => true :: false :: false :: isPolyTime_unaryMul_uEnc k

open Turing OMA.R_ComplexityTheory_P_eq_BPP_R1 in
theorem isPolyTime_unaryMul :
    IsPolyTime (fun p : List Bool × List Bool =>
      List.replicate (p.1.length * p.2.length) false) := by
  have uEnc_succ_append (k : ℕ) (s : List Bool) :
      isPolyTime_unaryMul_uEnc k ++ true :: false :: false :: s =
        isPolyTime_unaryMul_uEnc (k + 1) ++ s := by
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [isPolyTime_unaryMul_uEnc, List.cons_append, ih]
  have uEnc_add (a b : ℕ) :
      isPolyTime_unaryMul_uEnc a ++ isPolyTime_unaryMul_uEnc b =
        isPolyTime_unaryMul_uEnc (a + b) := by
    induction a with
    | zero => simp [isPolyTime_unaryMul_uEnc]
    | succ a ih =>
      simp only [isPolyTime_unaryMul_uEnc, List.cons_append, ih, Nat.succ_add]
  have bitEncode_rep (k : ℕ) :
      bitEncode (List.replicate k false) = isPolyTime_unaryMul_uEnc k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      change true :: false :: false :: bitEncode (List.replicate k false) = _
      rw [ih]; rfl
  have bitEncode_len (x : List Bool) : (bitEncode x).length = 3 * x.length := by
    induction x with
    | nil => rfl
    | cons b xs ih =>
      change (true :: b :: false :: bitEncode xs).length = _
      simp only [List.length_cons, ih]; omega
  let prog : Fin 6 → TM2.Stmt (fun _ : Fin 4 => Bool) (Fin 6) (Option Bool) := fun q =>
    if q = 0 then
      .pop 0 (fun _ o => o) <|
        .branch (fun v => v == some true)
          (.pop 0 (fun _ _ => none) <|
            .pop 0 (fun _ _ => none) <|
            .pop 0 (fun _ _ => none) <|
            .pop 0 (fun _ _ => none) <|
            .pop 0 (fun _ _ => none) <|
            .push 1 (fun _ => false) <|
            .load (fun _ => none) <| .goto fun _ => 0)
          (.load (fun _ => none) <| .goto fun _ => 1)
    else if q = 1 then
      .pop 0 (fun _ o => o) <|
        .branch (fun v => v.isSome)
          (.pop 0 (fun _ _ => none) <|
            .pop 0 (fun _ _ => none) <|
            .push 2 (fun _ => false) <|
            .load (fun _ => none) <| .goto fun _ => 1)
          (.load (fun _ => none) <| .goto fun _ => 2)
    else if q = 2 then
      .pop 1 (fun _ o => o) <|
        .branch (fun v => v.isSome)
          (.load (fun _ => none) <| .goto fun _ => 3)
          (.load (fun _ => none) <| .goto fun _ => 5)
    else if q = 3 then
      .pop 2 (fun _ o => o) <|
        .branch (fun v => v.isSome)
          (.push 3 (fun _ => false) <|
            .push 0 (fun _ => false) <|
            .push 0 (fun _ => false) <|
            .push 0 (fun _ => true) <|
            .load (fun _ => none) <| .goto fun _ => 3)
          (.load (fun _ => none) <| .goto fun _ => 4)
    else if q = 4 then
      .pop 3 (fun _ o => o) <|
        .branch (fun v => v.isSome)
          (.push 2 (fun _ => false) <|
            .load (fun _ => none) <| .goto fun _ => 4)
          (.load (fun _ => none) <| .goto fun _ => 2)
    else
      .pop 2 (fun _ o => o) <|
        .branch (fun v => v.isSome)
          (.load (fun _ => none) <| .goto fun _ => 5)
          (.load (fun _ => none) .halt)
  let N : FinTM2 :=
    { K := Fin 4
      k₀ := 0
      k₁ := 0
      Γ := fun _ => Bool
      Λ := Fin 6
      main := 0
      σ := Option Bool
      initialState := none
      m := prog }
  let mk (s0 s1 s2 s3 : List Bool) : Fin 4 → List Bool :=
    fun k => if k = 0 then s0 else if k = 1 then s1 else if k = 2 then s2 else s3
  have upd0 (s0 s1 s2 s3 s0' : List Bool) :
      Function.update (mk s0 s1 s2 s3) 0 s0' = mk s0' s1 s2 s3 := by
    funext k; fin_cases k <;> rfl
  have upd1 (s0 s1 s2 s3 s1' : List Bool) :
      Function.update (mk s0 s1 s2 s3) 1 s1' = mk s0 s1' s2 s3 := by
    funext k; fin_cases k <;> rfl
  have upd2 (s0 s1 s2 s3 s2' : List Bool) :
      Function.update (mk s0 s1 s2 s3) 2 s2' = mk s0 s1 s2' s3 := by
    funext k; fin_cases k <;> rfl
  have upd3 (s0 s1 s2 s3 s3' : List Bool) :
      Function.update (mk s0 s1 s2 s3) 3 s3' = mk s0 s1 s2 s3' := by
    funext k; fin_cases k <;> rfl
  let cfg (l : Option (Fin 6)) (s0 s1 s2 s3 : List Bool) : N.Cfg := ⟨l, none, mk s0 s1 s2 s3⟩
  have step0_true (b1 b2 b3 b4 b5 : Bool) (rest s1 s2 s3 : List Bool) :
      N.step (cfg (some 0) (true :: b1 :: b2 :: b3 :: b4 :: b5 :: rest) s1 s2 s3) =
        some (cfg (some 0) rest (false :: s1) s2 s3) := by
    show some (TM2.stepAux (prog 0) none
      (mk (true :: b1 :: b2 :: b3 :: b4 :: b5 :: rest) s1 s2 s3)) = _
    simp [prog, TM2.stepAux, mk, upd0, upd1, cfg]; rfl
  have step0_false (rest s1 s2 s3 : List Bool) :
      N.step (cfg (some 0) (false :: rest) s1 s2 s3) = some (cfg (some 1) rest s1 s2 s3) := by
    show some (TM2.stepAux (prog 0) none (mk (false :: rest) s1 s2 s3)) = _
    simp [prog, TM2.stepAux, mk, upd0, cfg]; rfl
  have step1_cons (a b c : Bool) (rest s1 s2 s3 : List Bool) :
      N.step (cfg (some 1) (a :: b :: c :: rest) s1 s2 s3) =
        some (cfg (some 1) rest s1 (false :: s2) s3) := by
    show some (TM2.stepAux (prog 1) none (mk (a :: b :: c :: rest) s1 s2 s3)) = _
    simp [prog, TM2.stepAux, mk, upd0, upd2, cfg]; rfl
  have step1_nil (s1 s2 s3 : List Bool) :
      N.step (cfg (some 1) [] s1 s2 s3) = some (cfg (some 2) [] s1 s2 s3) := by
    show some (TM2.stepAux (prog 1) none (mk [] s1 s2 s3)) = _
    simp [prog, TM2.stepAux, mk, upd0, cfg]; rfl
  have step2_cons (s0 : List Bool) (c : Bool) (s1 s2 s3 : List Bool) :
      N.step (cfg (some 2) s0 (c :: s1) s2 s3) = some (cfg (some 3) s0 s1 s2 s3) := by
    show some (TM2.stepAux (prog 2) none (mk s0 (c :: s1) s2 s3)) = _
    simp [prog, TM2.stepAux, mk, upd1, cfg]; rfl
  have step2_nil (s0 s2 s3 : List Bool) :
      N.step (cfg (some 2) s0 [] s2 s3) = some (cfg (some 5) s0 [] s2 s3) := by
    show some (TM2.stepAux (prog 2) none (mk s0 [] s2 s3)) = _
    simp [prog, TM2.stepAux, mk, upd1, cfg]; rfl
  have step3_cons (s0 s1 : List Bool) (c : Bool) (s2 s3 : List Bool) :
      N.step (cfg (some 3) s0 s1 (c :: s2) s3) =
        some (cfg (some 3) (true :: false :: false :: s0) s1 s2 (false :: s3)) := by
    show some (TM2.stepAux (prog 3) none (mk s0 s1 (c :: s2) s3)) = _
    simp [prog, TM2.stepAux, mk, upd0, upd2, upd3, cfg]; rfl
  have step3_nil (s0 s1 s3 : List Bool) :
      N.step (cfg (some 3) s0 s1 [] s3) = some (cfg (some 4) s0 s1 [] s3) := by
    show some (TM2.stepAux (prog 3) none (mk s0 s1 [] s3)) = _
    simp [prog, TM2.stepAux, mk, upd2, cfg]; rfl
  have step4_cons (s0 s1 s2 : List Bool) (c : Bool) (s3 : List Bool) :
      N.step (cfg (some 4) s0 s1 s2 (c :: s3)) =
        some (cfg (some 4) s0 s1 (false :: s2) s3) := by
    show some (TM2.stepAux (prog 4) none (mk s0 s1 s2 (c :: s3))) = _
    simp [prog, TM2.stepAux, mk, upd2, upd3, cfg]; rfl
  have step4_nil (s0 s1 s2 : List Bool) :
      N.step (cfg (some 4) s0 s1 s2 []) = some (cfg (some 2) s0 s1 s2 []) := by
    show some (TM2.stepAux (prog 4) none (mk s0 s1 s2 [])) = _
    simp [prog, TM2.stepAux, mk, upd3, cfg]; rfl
  have step5_cons (s0 : List Bool) (c : Bool) (s2 : List Bool) :
      N.step (cfg (some 5) s0 [] (c :: s2) []) = some (cfg (some 5) s0 [] s2 []) := by
    show some (TM2.stepAux (prog 5) none (mk s0 [] (c :: s2) [])) = _
    simp [prog, TM2.stepAux, mk, upd2, cfg]; rfl
  have step5_nil (s0 : List Bool) :
      N.step (cfg (some 5) s0 [] [] []) = some (cfg none s0 [] [] []) := by
    show some (TM2.stepAux (prog 5) none (mk s0 [] [] [])) = _
    simp [prog, TM2.stepAux, mk, cfg]
    congr 2; funext k; fin_cases k <;> rfl
  have run0 (x rest : List Bool) (k : ℕ) :
      ∃ n ≤ x.length + 1, (flip bind N.step)^[n]
        (some (cfg (some 0) (delimit (bitEncode x) ++ rest) (List.replicate k false) [] [])) =
        some (cfg (some 1) rest (List.replicate (x.length + k) false) [] []) := by
    induction x generalizing k with
    | nil =>
      change ∃ n ≤ 0 + 1, (flip bind N.step)^[n] (some (cfg (some 0) (false :: rest) _ [] [])) = _
      simpa using rIn_single (step0_false rest (List.replicate k false) [] [])
    | cons b xs ih =>
      have h1 : N.step (cfg (some 0) (delimit (bitEncode (b :: xs)) ++ rest)
            (List.replicate k false) [] []) =
          some (cfg (some 0) (delimit (bitEncode xs) ++ rest)
            (List.replicate (k + 1) false) [] []) :=
        step0_true true true b true false (delimit (bitEncode xs) ++ rest)
          (List.replicate k false) [] []
      have h := rIn_trans (rIn_single h1) (ih (k + 1))
      have hlen : xs.length + (k + 1) = (b :: xs).length + k := by simp; omega
      rw [hlen] at h
      exact rIn_mono h (by simp; omega)
  have run1 (y : List Bool) (m k : ℕ) :
      ∃ n ≤ y.length + 1, (flip bind N.step)^[n]
        (some (cfg (some 1) (bitEncode y) (List.replicate m false) (List.replicate k false) [])) =
        some (cfg (some 2) [] (List.replicate m false) (List.replicate (y.length + k) false) []) := by
    induction y generalizing k with
    | nil =>
      change ∃ n ≤ 0 + 1, (flip bind N.step)^[n] (some (cfg (some 1) [] _ _ [])) = _
      simpa using rIn_single (step1_nil (List.replicate m false) (List.replicate k false) [])
    | cons b ys ih =>
      have h1 : N.step (cfg (some 1) (bitEncode (b :: ys))
            (List.replicate m false) (List.replicate k false) []) =
          some (cfg (some 1) (bitEncode ys)
            (List.replicate m false) (List.replicate (k + 1) false) []) :=
        step1_cons true b false (bitEncode ys) (List.replicate m false) (List.replicate k false) []
      have h := rIn_trans (rIn_single h1) (ih (k + 1))
      have hlen : ys.length + (k + 1) = (b :: ys).length + k := by simp; omega
      rw [hlen] at h
      exact rIn_mono h (by simp; omega)
  have run5 (s0 : List Bool) (r : ℕ) :
      ∃ n ≤ r + 1, (flip bind N.step)^[n]
        (some (cfg (some 5) s0 [] (List.replicate r false) [])) =
        some (cfg none s0 [] [] []) := by
    induction r with
    | zero => exact rIn_single (step5_nil s0)
    | succ r ih =>
      have h := rIn_trans (rIn_single (step5_cons s0 false (List.replicate r false))) ih
      exact rIn_mono h (by omega)
  have run3 (s0 s1 : List Bool) (r t : ℕ) :
      ∃ n ≤ r + 1, (flip bind N.step)^[n]
        (some (cfg (some 3) s0 s1 (List.replicate r false) (List.replicate t false))) =
        some (cfg (some 4) (isPolyTime_unaryMul_uEnc r ++ s0) s1 []
          (List.replicate (r + t) false)) := by
    induction r generalizing s0 t with
    | zero =>
      simp only [List.replicate_zero, isPolyTime_unaryMul_uEnc, List.nil_append, zero_add]
      exact rIn_single (step3_nil s0 s1 (List.replicate t false))
    | succ r ih =>
      have h1 : N.step (cfg (some 3) s0 s1 (List.replicate (r + 1) false)
            (List.replicate t false)) =
          some (cfg (some 3) (true :: false :: false :: s0) s1 (List.replicate r false)
            (List.replicate (t + 1) false)) :=
        step3_cons s0 s1 false (List.replicate r false) (List.replicate t false)
      have h := rIn_trans (rIn_single h1) (ih (true :: false :: false :: s0) (t + 1))
      rw [uEnc_succ_append] at h
      have hlen : r + (t + 1) = r + 1 + t := by omega
      rw [hlen] at h
      exact rIn_mono h (by omega)
  have run4 (s0 s1 : List Bool) (r t : ℕ) :
      ∃ n ≤ t + 1, (flip bind N.step)^[n]
        (some (cfg (some 4) s0 s1 (List.replicate r false) (List.replicate t false))) =
        some (cfg (some 2) s0 s1 (List.replicate (t + r) false) []) := by
    induction t generalizing r with
    | zero =>
      simp only [List.replicate_zero, zero_add]
      exact rIn_single (step4_nil s0 s1 (List.replicate r false))
    | succ t ih =>
      have h1 : N.step (cfg (some 4) s0 s1 (List.replicate r false)
            (List.replicate (t + 1) false)) =
          some (cfg (some 4) s0 s1 (List.replicate (r + 1) false)
            (List.replicate t false)) :=
        step4_cons s0 s1 (List.replicate r false) false (List.replicate t false)
      have h := rIn_trans (rIn_single h1) (ih (r + 1))
      have hlen : t + (r + 1) = t + 1 + r := by omega
      rw [hlen] at h
      exact rIn_mono h (by omega)
  have run2 (s0 : List Bool) (m r : ℕ) :
      ∃ n ≤ m * (2 * r + 3) + (r + 2), (flip bind N.step)^[n]
        (some (cfg (some 2) s0 (List.replicate m false) (List.replicate r false) [])) =
        some (cfg none (isPolyTime_unaryMul_uEnc (m * r) ++ s0) [] [] []) := by
    induction m generalizing s0 with
    | zero =>
      simp only [List.replicate_zero, zero_mul, isPolyTime_unaryMul_uEnc, List.nil_append, zero_add]
      have h := rIn_trans (rIn_single (step2_nil s0 (List.replicate r false) [])) (run5 s0 r)
      exact rIn_mono h (by omega)
    | succ m ih =>
      have h1 := rIn_single (step2_cons s0 false (List.replicate m false)
        (List.replicate r false) [])
      have h3 := run3 s0 (List.replicate m false) r 0
      have h4 := run4 (isPolyTime_unaryMul_uEnc r ++ s0) (List.replicate m false) 0 r
      have hrest := ih (isPolyTime_unaryMul_uEnc r ++ s0)
      simp only [List.replicate_zero, add_zero] at h3 h4
      have h := rIn_trans (rIn_trans (rIn_trans h1 h3) h4) hrest
      have hcat : isPolyTime_unaryMul_uEnc (m * r) ++ (isPolyTime_unaryMul_uEnc r ++ s0) =
          isPolyTime_unaryMul_uEnc ((m + 1) * r) ++ s0 := by
        rw [← List.append_assoc, uEnc_add, Nat.add_mul, one_mul]
      rw [hcat] at h
      exact rIn_mono h (by
        have : (m + 1) * (2 * r + 3) = m * (2 * r + 3) + (2 * r + 3) := by ring
        omega)
  have init_eq (l : List Bool) : initList N l = cfg (some 0) l [] [] [] := by
    simp only [initList, cfg, N]
    congr 1; funext k; fin_cases k <;> rfl
  have halt_eq (l : List Bool) : haltList N l = cfg none l [] [] [] := by
    simp only [haltList, cfg, N]
    congr 1; funext k; fin_cases k <;> rfl
  refine ⟨{ tm := N
            inputAlphabet := Equiv.refl Bool
            outputAlphabet := Equiv.refl Bool
            time := 2 * Polynomial.X ^ 2 + 6 * Polynomial.X + 4
            outputsFun := fun p => ?_ }⟩
  rcases p with ⟨x, y⟩
  have hin : List.map (Equiv.refl Bool).invFun
      ((toEncoding (α := List Bool × List Bool)).encode (x, y)) =
      delimit (bitEncode x) ++ bitEncode y := by
    change List.map id (delimit (bitEncode x) ++ bitEncode y) = _; simp
  have hout : List.map (Equiv.refl Bool).invFun
      ((toEncoding (α := List Bool)).encode (List.replicate (x.length * y.length) false)) =
      isPolyTime_unaryMul_uEnc (x.length * y.length) := by
    change List.map id (bitEncode (List.replicate (x.length * y.length) false)) = _
    rw [List.map_id, bitEncode_rep]
  have hrun : ∃ n ≤ (x.length + 1) + (y.length + 1) +
        (x.length * (2 * y.length + 3) + (y.length + 2)),
      (flip bind N.step)^[n]
        (some (cfg (some 0) (delimit (bitEncode x) ++ bitEncode y) [] [] [])) =
        some (cfg none (isPolyTime_unaryMul_uEnc (x.length * y.length)) [] [] []) := by
    have h0 := run0 x (bitEncode y) 0
    have h1 := run1 y x.length 0
    have h2 := run2 [] x.length y.length
    simp only [List.replicate_zero, add_zero, List.append_nil] at h0 h1 h2
    exact rIn_trans (rIn_trans h0 h1) h2
  have hlen : ((toEncoding (α := List Bool × List Bool)).encode (x, y)).length =
      6 * x.length + 3 * y.length + 1 := by
    change (delimit (bitEncode x) ++ bitEncode y).length = _
    simp only [List.length_append, length_delimit, bitEncode_len]
    omega
  have hb : (x.length + 1) + (y.length + 1) +
        (x.length * (2 * y.length + 3) + (y.length + 2)) ≤
      (2 * Polynomial.X ^ 2 + 6 * Polynomial.X + 4 : Polynomial ℕ).eval
        ((toEncoding (α := List Bool × List Bool)).encode (x, y)).length := by
    rw [hlen]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_ofNat, Polynomial.eval_X]
    nlinarith
  rw [hin, hout]
  exact Classical.choice (by
    obtain ⟨n, hle, he⟩ := rIn_mono hrun hb
    rw [← init_eq, ← halt_eq] at he
    exact ⟨⟨⟨n, he⟩, hle⟩⟩)

end OMA.PolyTimeLib

/- Proof of `isPolyTime_natLt` for the polynomial-time closure library. -/

namespace OMA.PolyTimeLib

open ComplexityTheory BitstringEncoding

variable {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]

private def isPolyTime_natLt_cmpBits (acc : Bool) : List Bool → List Bool → Bool
  | [], [] => acc
  | [], _ :: _ => true
  | _ :: _, [] => false
  | ba :: sa, bb :: sb =>
      isPolyTime_natLt_cmpBits (if ba == bb then acc else bb) sa sb

open Turing OMA.R_ComplexityTheory_P_eq_BPP_R1 in
theorem isPolyTime_natLt : IsPolyTime (fun p : ℕ × ℕ => decide (p.1 < p.2)) := by
  have hone : ((PosNum.one : PosNum) : ℕ) = 1 := rfl
  have pos_pos : ∀ p : PosNum, 0 < (p : ℕ) := by
    intro p
    induction p with
    | one => decide
    | bit0 p ih => simp only [PosNum.cast_bit0]; omega
    | bit1 p ih => simp only [PosNum.cast_bit1]; omega
  have cmp_pos (p q : PosNum) (acc : Bool) :
      isPolyTime_natLt_cmpBits acc (Computability.encodePosNum p) (Computability.encodePosNum q) =
        if (p : ℕ) < (q : ℕ) then true else if (p : ℕ) = (q : ℕ) then acc else false := by
    induction p generalizing q acc with
    | one =>
      cases q with
      | one => simp [Computability.encodePosNum, isPolyTime_natLt_cmpBits]
      | bit0 q' =>
        have hq := pos_pos q'
        simp only [Computability.encodePosNum, isPolyTime_natLt_cmpBits]
        cases h : Computability.encodePosNum q' with
        | nil => exact absurd h (Computability.encodePosNum_nonempty q')
        | cons c cs =>
          simp only [isPolyTime_natLt_cmpBits, hone, PosNum.cast_bit0]
          split_ifs <;> first | rfl | omega
      | bit1 q' =>
        have hq := pos_pos q'
        simp only [Computability.encodePosNum, isPolyTime_natLt_cmpBits]
        cases h : Computability.encodePosNum q' with
        | nil => exact absurd h (Computability.encodePosNum_nonempty q')
        | cons c cs =>
          simp only [isPolyTime_natLt_cmpBits, hone, PosNum.cast_bit1]
          split_ifs <;> first | rfl | omega
    | bit0 p' ih =>
      cases q with
      | one =>
        have hp := pos_pos p'
        simp only [Computability.encodePosNum, isPolyTime_natLt_cmpBits]
        cases h : Computability.encodePosNum p' with
        | nil => exact absurd h (Computability.encodePosNum_nonempty p')
        | cons c cs =>
          simp only [isPolyTime_natLt_cmpBits, hone, PosNum.cast_bit0]
          split_ifs <;> first | rfl | omega
      | bit0 q' =>
        have hstep : isPolyTime_natLt_cmpBits acc
            (Computability.encodePosNum (PosNum.bit0 p'))
            (Computability.encodePosNum (PosNum.bit0 q')) =
            isPolyTime_natLt_cmpBits acc (Computability.encodePosNum p')
              (Computability.encodePosNum q') := rfl
        rw [hstep, ih q' acc]
        simp only [PosNum.cast_bit0]
        rcases lt_trichotomy (p' : ℕ) (q' : ℕ) with h | h | h
        · simp [h, show (p' : ℕ) + p' < q' + q' by omega]
        · simp [h]
        · simp [show ¬(p' : ℕ) < q' by omega, show (p' : ℕ) ≠ q' by omega,
            show ¬((p' : ℕ) + p' < q' + q') by omega,
            show (p' : ℕ) + p' ≠ q' + q' by omega]
      | bit1 q' =>
        have hstep : isPolyTime_natLt_cmpBits acc
            (Computability.encodePosNum (PosNum.bit0 p'))
            (Computability.encodePosNum (PosNum.bit1 q')) =
            isPolyTime_natLt_cmpBits true (Computability.encodePosNum p')
              (Computability.encodePosNum q') := rfl
        rw [hstep, ih q' true]
        simp only [PosNum.cast_bit0, PosNum.cast_bit1]
        rcases lt_trichotomy (p' : ℕ) (q' : ℕ) with h | h | h
        · simp [h, show (p' : ℕ) + p' < q' + q' + 1 by omega]
        · simp [h]
        · simp [show ¬(p' : ℕ) < q' by omega, show (p' : ℕ) ≠ q' by omega,
            show ¬((p' : ℕ) + p' < q' + q' + 1) by omega,
            show (p' : ℕ) + p' ≠ q' + q' + 1 by omega]
    | bit1 p' ih =>
      cases q with
      | one =>
        have hp := pos_pos p'
        simp only [Computability.encodePosNum, isPolyTime_natLt_cmpBits]
        cases h : Computability.encodePosNum p' with
        | nil => exact absurd h (Computability.encodePosNum_nonempty p')
        | cons c cs =>
          simp only [isPolyTime_natLt_cmpBits, hone, PosNum.cast_bit1]
          split_ifs <;> first | rfl | omega
      | bit0 q' =>
        have hstep : isPolyTime_natLt_cmpBits acc
            (Computability.encodePosNum (PosNum.bit1 p'))
            (Computability.encodePosNum (PosNum.bit0 q')) =
            isPolyTime_natLt_cmpBits false (Computability.encodePosNum p')
              (Computability.encodePosNum q') := rfl
        rw [hstep, ih q' false]
        simp only [PosNum.cast_bit1, PosNum.cast_bit0]
        rcases lt_trichotomy (p' : ℕ) (q' : ℕ) with h | h | h
        · simp [h, show (p' : ℕ) + p' + 1 < q' + q' by omega]
        · simp [h, show ¬((q' : ℕ) + q' + 1 < q' + q') by omega]
        · simp [show ¬(p' : ℕ) < q' by omega, show (p' : ℕ) ≠ q' by omega,
            show ¬((p' : ℕ) + p' + 1 < q' + q') by omega,
            show (p' : ℕ) + p' + 1 ≠ q' + q' by omega]
      | bit1 q' =>
        have hstep : isPolyTime_natLt_cmpBits acc
            (Computability.encodePosNum (PosNum.bit1 p'))
            (Computability.encodePosNum (PosNum.bit1 q')) =
            isPolyTime_natLt_cmpBits acc (Computability.encodePosNum p')
              (Computability.encodePosNum q') := rfl
        rw [hstep, ih q' acc]
        simp only [PosNum.cast_bit1]
        rcases lt_trichotomy (p' : ℕ) (q' : ℕ) with h | h | h
        · simp [h, show (p' : ℕ) + p' + 1 < q' + q' + 1 by omega]
        · simp [h]
        · simp [show ¬(p' : ℕ) < q' by omega, show (p' : ℕ) ≠ q' by omega,
            show ¬((p' : ℕ) + p' + 1 < q' + q' + 1) by omega,
            show (p' : ℕ) + p' ≠ q' + q' by omega]
  have cmp_nat (m n : ℕ) :
      isPolyTime_natLt_cmpBits false (Computability.encodeNat m) (Computability.encodeNat n) =
        decide (m < n) := by
    unfold Computability.encodeNat
    cases hm : (m : Num) with
    | zero =>
      have hm0 : m = 0 := by have := congrArg ((↑) : Num → ℕ) hm; simpa using this
      cases hn : (n : Num) with
      | zero =>
        have hn0 : n = 0 := by have := congrArg ((↑) : Num → ℕ) hn; simpa using this
        subst hm0; subst hn0; rfl
      | pos q =>
        have hnq : n = (q : ℕ) := by have := congrArg ((↑) : Num → ℕ) hn; simpa using this
        have hq := pos_pos q
        simp only [Computability.encodeNum]
        cases h : Computability.encodePosNum q with
        | nil => exact absurd h (Computability.encodePosNum_nonempty q)
        | cons c cs =>
          simp only [isPolyTime_natLt_cmpBits, hm0, hnq]
          exact (decide_eq_true hq).symm
    | pos p =>
      have hmp : m = (p : ℕ) := by have := congrArg ((↑) : Num → ℕ) hm; simpa using this
      have hp := pos_pos p
      cases hn : (n : Num) with
      | zero =>
        have hn0 : n = 0 := by have := congrArg ((↑) : Num → ℕ) hn; simpa using this
        simp only [Computability.encodeNum]
        cases h : Computability.encodePosNum p with
        | nil => exact absurd h (Computability.encodePosNum_nonempty p)
        | cons c cs =>
          simp only [isPolyTime_natLt_cmpBits, hmp, hn0]
          exact (decide_eq_false (by omega)).symm
      | pos q =>
        have hnq : n = (q : ℕ) := by have := congrArg ((↑) : Num → ℕ) hn; simpa using this
        simp only [Computability.encodeNum, cmp_pos p q false, hmp, hnq]
        by_cases hlt : (p : ℕ) < (q : ℕ)
        · simp [hlt]
        · simp [hlt]
  let cmpStmt (acc : Bool) :
      TM2.Stmt (fun _ : Fin 3 => Bool) (Fin 6) (Option Bool × Option Bool) :=
    .pop 2 (fun _ o => (o, none)) <|
      .pop 0 (fun v o => (v.1, o)) <|
      .branch (fun v => v.1.isSome)
        (.branch (fun v => v.2.isSome)
          (.branch (fun v => if v.1 == v.2 then acc else v.2.getD false)
            (.load (fun _ => (none, none)) <| .goto fun _ => 3)
            (.load (fun _ => (none, none)) <| .goto fun _ => 2))
          (.load (fun _ => (none, none)) <| .goto fun _ => 4))
        (.branch (fun v => v.2.isSome)
          (.load (fun _ => (none, none)) <| .goto fun _ => 5)
          (.push 0 (fun _ => acc) <| .load (fun _ => (none, none)) .halt))
  let prog : Fin 6 →
      TM2.Stmt (fun _ : Fin 3 => Bool) (Fin 6) (Option Bool × Option Bool) := fun q =>
    if q = 0 then
      .pop 0 (fun _ o => (o, none)) <|
        .branch (fun v => v.1 == some true)
          (.pop 0 (fun _ o => (o, none)) <|
            .push 1 (fun v => v.1.getD false) <|
            .load (fun _ => (none, none)) <| .goto fun _ => 0)
          (.load (fun _ => (none, none)) <| .goto fun _ => 1)
    else if q = 1 then
      .pop 1 (fun _ o => (o, none)) <|
        .branch (fun v => v.1.isSome)
          (.push 2 (fun v => v.1.getD false) <|
            .load (fun _ => (none, none)) <| .goto fun _ => 1)
          (.load (fun _ => (none, none)) <| .goto fun _ => 2)
    else if q = 2 then
      cmpStmt false
    else if q = 3 then
      cmpStmt true
    else if q = 4 then
      .pop 2 (fun _ o => (o, none)) <|
        .branch (fun v => v.1.isSome)
          (.load (fun _ => (none, none)) <| .goto fun _ => 4)
          (.push 0 (fun _ => false) <| .load (fun _ => (none, none)) .halt)
    else
      .pop 0 (fun _ o => (o, none)) <|
        .branch (fun v => v.1.isSome)
          (.load (fun _ => (none, none)) <| .goto fun _ => 5)
          (.push 0 (fun _ => true) <| .load (fun _ => (none, none)) .halt)
  let N : FinTM2 :=
    { K := Fin 3
      k₀ := 0
      k₁ := 0
      Γ := fun _ => Bool
      Λ := Fin 6
      main := 0
      σ := Option Bool × Option Bool
      initialState := (none, none)
      m := prog }
  let mk (s0 s1 s2 : List Bool) : Fin 3 → List Bool :=
    fun k => if k = 0 then s0 else if k = 1 then s1 else s2
  have upd0 (s0 s1 s2 s0' : List Bool) :
      Function.update (mk s0 s1 s2) 0 s0' = mk s0' s1 s2 := by
    funext k; fin_cases k <;> rfl
  have upd1 (s0 s1 s2 s1' : List Bool) :
      Function.update (mk s0 s1 s2) 1 s1' = mk s0 s1' s2 := by
    funext k; fin_cases k <;> rfl
  have upd2 (s0 s1 s2 s2' : List Bool) :
      Function.update (mk s0 s1 s2) 2 s2' = mk s0 s1 s2' := by
    funext k; fin_cases k <;> rfl
  let cfg (l : Option (Fin 6)) (s0 s1 s2 : List Bool) : N.Cfg := ⟨l, (none, none), mk s0 s1 s2⟩
  let accLab (acc : Bool) : Fin 6 := if acc then 3 else 2
  have step0_true (c : Bool) (rest s1 s2 : List Bool) :
      N.step (cfg (some 0) (true :: c :: rest) s1 s2) = some (cfg (some 0) rest (c :: s1) s2) := by
    show some (TM2.stepAux (prog 0) (none, none) (mk (true :: c :: rest) s1 s2)) = _
    simp [prog, TM2.stepAux, mk, upd0, upd1, cfg]; rfl
  have step0_false (rest s1 s2 : List Bool) :
      N.step (cfg (some 0) (false :: rest) s1 s2) = some (cfg (some 1) rest s1 s2) := by
    show some (TM2.stepAux (prog 0) (none, none) (mk (false :: rest) s1 s2)) = _
    simp [prog, TM2.stepAux, mk, upd0, cfg]; rfl
  have step1_cons (s0 : List Bool) (c : Bool) (s1 s2 : List Bool) :
      N.step (cfg (some 1) s0 (c :: s1) s2) = some (cfg (some 1) s0 s1 (c :: s2)) := by
    show some (TM2.stepAux (prog 1) (none, none) (mk s0 (c :: s1) s2)) = _
    simp [prog, TM2.stepAux, mk, upd1, upd2, cfg]; rfl
  have step1_nil (s0 s2 : List Bool) :
      N.step (cfg (some 1) s0 [] s2) = some (cfg (some 2) s0 [] s2) := by
    show some (TM2.stepAux (prog 1) (none, none) (mk s0 [] s2)) = _
    simp [prog, TM2.stepAux, mk, upd1, cfg]; rfl
  have step4_cons (c : Bool) (sa : List Bool) :
      N.step (cfg (some 4) [] [] (c :: sa)) = some (cfg (some 4) [] [] sa) := by
    show some (TM2.stepAux (prog 4) (none, none) (mk [] [] (c :: sa))) = _
    simp [prog, TM2.stepAux, mk, upd2, cfg]; rfl
  have step4_nil :
      N.step (cfg (some 4) [] [] []) = some (cfg none [false] [] []) := by
    show some (TM2.stepAux (prog 4) (none, none) (mk [] [] [])) = _
    simp [prog, TM2.stepAux, mk, cfg]
    congr 2; funext k; fin_cases k <;> rfl
  have step5_cons (c : Bool) (sb : List Bool) :
      N.step (cfg (some 5) (c :: sb) [] []) = some (cfg (some 5) sb [] []) := by
    show some (TM2.stepAux (prog 5) (none, none) (mk (c :: sb) [] [])) = _
    simp [prog, TM2.stepAux, mk, cfg]
    congr 2; funext k; fin_cases k <;> rfl
  have step5_nil :
      N.step (cfg (some 5) [] [] []) = some (cfg none [true] [] []) := by
    show some (TM2.stepAux (prog 5) (none, none) (mk [] [] [])) = _
    simp [prog, TM2.stepAux, mk, cfg]
    congr 2; funext k; fin_cases k <;> rfl
  have step_cmp_nil_nil (acc : Bool) :
      N.step (cfg (some (accLab acc)) [] [] []) = some (cfg none [acc] [] []) := by
    cases acc
    · show some (TM2.stepAux (prog 2) (none, none) (mk [] [] [])) = _
      simp [prog, cmpStmt, TM2.stepAux, mk, cfg]
      congr 2; funext k; fin_cases k <;> rfl
    · show some (TM2.stepAux (prog 3) (none, none) (mk [] [] [])) = _
      simp [prog, cmpStmt, TM2.stepAux, mk, cfg]
      congr 2; funext k; fin_cases k <;> rfl
  have step_cmp_nil_cons (acc bb : Bool) (sb : List Bool) :
      N.step (cfg (some (accLab acc)) (bb :: sb) [] []) = some (cfg (some 5) sb [] []) := by
    cases acc
    · show some (TM2.stepAux (prog 2) (none, none) (mk (bb :: sb) [] [])) = _
      simp [prog, cmpStmt, TM2.stepAux, mk, cfg]
      congr 2; funext k; fin_cases k <;> rfl
    · show some (TM2.stepAux (prog 3) (none, none) (mk (bb :: sb) [] [])) = _
      simp [prog, cmpStmt, TM2.stepAux, mk, cfg]
      congr 2; funext k; fin_cases k <;> rfl
  have step_cmp_cons_nil (acc ba : Bool) (sa : List Bool) :
      N.step (cfg (some (accLab acc)) [] [] (ba :: sa)) = some (cfg (some 4) [] [] sa) := by
    cases acc
    · show some (TM2.stepAux (prog 2) (none, none) (mk [] [] (ba :: sa))) = _
      simp [prog, cmpStmt, TM2.stepAux, mk, cfg]
      congr 2; funext k; fin_cases k <;> rfl
    · show some (TM2.stepAux (prog 3) (none, none) (mk [] [] (ba :: sa))) = _
      simp [prog, cmpStmt, TM2.stepAux, mk, cfg]
      congr 2; funext k; fin_cases k <;> rfl
  have step_cmp_cons_cons (acc ba bb : Bool) (sa sb : List Bool) :
      N.step (cfg (some (accLab acc)) (bb :: sb) [] (ba :: sa)) =
        some (cfg (some (accLab (if ba == bb then acc else bb))) sb [] sa) := by
    cases acc <;> cases ba <;> cases bb <;> (
      dsimp only [accLab, cfg]
      simp [N, FinTM2.step, TM2.step, prog, cmpStmt, TM2.stepAux, mk]
      congr 2; funext k; fin_cases k <;> rfl)
  have run0 (a rest s1 s2 : List Bool) :
      ∃ n ≤ a.length + 1, (flip bind N.step)^[n]
        (some (cfg (some 0) (delimit a ++ rest) s1 s2)) =
        some (cfg (some 1) rest (a.reverse ++ s1) s2) := by
    induction a generalizing s1 with
    | nil => exact rIn_single (step0_false rest s1 s2)
    | cons c a ih =>
      have h := rIn_trans (rIn_single (step0_true c (delimit a ++ rest) s1 s2)) (ih (c :: s1))
      simpa [delimit, List.reverse_cons, List.append_assoc, Nat.add_comm] using h
  have run1 (s0 r s2 : List Bool) :
      ∃ n ≤ r.length + 1, (flip bind N.step)^[n] (some (cfg (some 1) s0 r s2)) =
        some (cfg (some 2) s0 [] (r.reverse ++ s2)) := by
    induction r generalizing s2 with
    | nil => exact rIn_single (step1_nil s0 s2)
    | cons c r ih =>
      have h := rIn_trans (rIn_single (step1_cons s0 c r s2)) (ih (c :: s2))
      simpa [List.reverse_cons, List.append_assoc, Nat.add_comm] using h
  have run4 (sa : List Bool) :
      ∃ n ≤ sa.length + 1, (flip bind N.step)^[n] (some (cfg (some 4) [] [] sa)) =
        some (cfg none [false] [] []) := by
    induction sa with
    | nil => exact rIn_single step4_nil
    | cons c sa ih =>
      have h := rIn_trans (rIn_single (step4_cons c sa)) ih
      simpa [Nat.add_comm] using h
  have run5 (sb : List Bool) :
      ∃ n ≤ sb.length + 1, (flip bind N.step)^[n] (some (cfg (some 5) sb [] [])) =
        some (cfg none [true] [] []) := by
    induction sb with
    | nil => exact rIn_single step5_nil
    | cons c sb ih =>
      have h := rIn_trans (rIn_single (step5_cons c sb)) ih
      simpa [Nat.add_comm] using h
  have run_cmp (sa sb : List Bool) (acc : Bool) :
      ∃ n ≤ sa.length + sb.length + 2,
        (flip bind N.step)^[n] (some (cfg (some (accLab acc)) sb [] sa)) =
          some (cfg none [isPolyTime_natLt_cmpBits acc sa sb] [] []) := by
    induction sa generalizing sb acc with
    | nil =>
      cases sb with
      | nil => exact rIn_mono (rIn_single (step_cmp_nil_nil acc)) (by omega)
      | cons bb sb =>
        have h := rIn_trans (rIn_single (step_cmp_nil_cons acc bb sb)) (run5 sb)
        exact rIn_mono h (by simp; omega)
    | cons ba sa ih =>
      cases sb with
      | nil =>
        have h := rIn_trans (rIn_single (step_cmp_cons_nil acc ba sa)) (run4 sa)
        exact rIn_mono h (by simp; omega)
      | cons bb sb =>
        have h := rIn_trans (rIn_single (step_cmp_cons_cons acc ba bb sa sb))
          (ih sb (if ba == bb then acc else bb))
        exact rIn_mono h (by simp; omega)
  have init_eq (l : List Bool) : initList N l = cfg (some 0) l [] [] := by
    simp only [initList, cfg, N]
    congr 1; funext k; fin_cases k <;> rfl
  have halt_eq (l : List Bool) : haltList N l = cfg none l [] [] := by
    simp only [haltList, cfg, N]
    congr 1; funext k; fin_cases k <;> rfl
  refine ⟨{ tm := N
            inputAlphabet := Equiv.refl Bool
            outputAlphabet := Equiv.refl Bool
            time := 2 * Polynomial.X + 4
            outputsFun := fun p => ?_ }⟩
  rcases p with ⟨m, n⟩
  set a := Computability.encodeNat m
  set b := Computability.encodeNat n
  have hin : List.map (Equiv.refl Bool).invFun
      ((toEncoding (α := ℕ × ℕ)).encode (m, n)) = delimit a ++ b := by
    change List.map id (delimit a ++ b) = _; simp
  have hout : List.map (Equiv.refl Bool).invFun
      ((toEncoding (α := Bool)).encode (decide (m < n))) =
      [isPolyTime_natLt_cmpBits false a b] := by
    change List.map id [decide (m < n)] = _
    rw [List.map_id, cmp_nat m n]
  have hrun : ∃ k ≤ (a.length + 1) + (a.length + 1) + (a.length + b.length + 2),
      (flip bind N.step)^[k] (some (cfg (some 0) (delimit a ++ b) [] [])) =
        some (cfg none [isPolyTime_natLt_cmpBits false a b] [] []) := by
    have h0 := run0 a b [] []
    have h1 := run1 b a.reverse []
    have h2 := run_cmp a b false
    simp only [List.append_nil, List.reverse_reverse, List.length_reverse] at h0 h1 h2
    exact rIn_trans (rIn_trans h0 h1) h2
  have hlen : ((toEncoding (α := ℕ × ℕ)).encode (m, n)).length = 2 * a.length + 1 + b.length := by
    change (delimit a ++ b).length = _; simp [length_delimit]
  have hb : (a.length + 1) + (a.length + 1) + (a.length + b.length + 2) ≤
      (2 * Polynomial.X + 4 : Polynomial ℕ).eval ((toEncoding (α := ℕ × ℕ)).encode (m, n)).length := by
    rw [hlen]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
    omega
  rw [hin, hout]
  exact Classical.choice (by
    obtain ⟨k, hle, he⟩ := rIn_mono hrun hb
    rw [← init_eq, ← halt_eq] at he
    exact ⟨⟨⟨k, he⟩, hle⟩⟩)

end OMA.PolyTimeLib

namespace OMA.PolyTimeLib

open ComplexityTheory BitstringEncoding

variable {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]

theorem isPolyTime_fst : IsPolyTime (Prod.fst : α × β → α) :=
  OMA.R_ComplexityTheory_P_eq_BPP_R1.comp_fst (γ := β) id isPolyTime_id

theorem isPolyTime_comp' {f : α → β} {g : β → γ} (hg : IsPolyTime g) (hf : IsPolyTime f) :
    IsPolyTime (fun x => g (f x)) := isPolyTime_comp hf hg

theorem isPolyTime_prodMap_left {f : α → γ} (hf : IsPolyTime f) :
    IsPolyTime (fun p : α × β => (f p.1, p.2)) := by
  have h := isPolyTime_comp' (isPolyTime_swap (α := β) (β := γ))
    (isPolyTime_comp' (isPolyTime_prodMap_right (α := β) hf) (isPolyTime_swap (α := α) (β := β)))
  exact h

theorem isPolyTime_pair {f : α → β} {g : α → γ} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun x => (f x, g x)) := by
  have h := isPolyTime_comp' (isPolyTime_prodMap_left (β := γ) hf)
    (isPolyTime_comp' (isPolyTime_prodMap_right (α := α) hg) (isPolyTime_dup (α := α)))
  exact h

theorem isPolyTime_ite {c : α → Bool} {f g : α → β} (hc : IsPolyTime c) (hf : IsPolyTime f)
    (hg : IsPolyTime g) : IsPolyTime (fun x => if c x then f x else g x) :=
  isPolyTime_comp' (isPolyTime_select (β := β)) (isPolyTime_pair hc (isPolyTime_pair hf hg))

theorem isPolyTime_unaryPoly (q : Polynomial ℕ) :
    IsPolyTime (fun x : List Bool => List.replicate (q.eval x.length) false) := by
  induction q using Polynomial.induction_on' with
  | add p r hp hr =>
    simp only [Polynomial.eval_add]
    simpa using isPolyTime_comp' isPolyTime_unaryAdd (isPolyTime_pair hp hr)
  | monomial k a =>
    simp only [Polynomial.eval_monomial]
    induction k with
    | zero => simpa using isPolyTime_const (α := List Bool) (List.replicate a false)
    | succ k ih =>
      have h := isPolyTime_comp' isPolyTime_unaryMul (isPolyTime_pair ih isPolyTime_unaryLen)
      simpa [pow_succ, mul_assoc] using h

/- ## Assembly of H2 -/

lemma length_encodePosNum_succ (p : PosNum) :
    (Computability.encodePosNum (PosNum.succ p)).length ≤
      (Computability.encodePosNum p).length + 1 := by
  induction p with
  | one => simp [PosNum.succ, Computability.encodePosNum]
  | bit0 p _ => simp [PosNum.succ, Computability.encodePosNum]
  | bit1 p ih => simp [PosNum.succ, Computability.encodePosNum]; omega

lemma length_encodeNat_succ (n : ℕ) :
    (Computability.encodeNat (n + 1)).length ≤ (Computability.encodeNat n).length + 1 := by
  unfold Computability.encodeNat
  have : ((n + 1 : ℕ) : Num) = Num.succ (n : Num) := by
    apply Num.to_nat_inj.1; simp [Num.cast_succ]
  rw [this]
  cases h : (n : Num) with
  | zero => simp [Num.succ, Num.succ', Computability.encodeNum, Computability.encodePosNum]
  | pos p =>
    simpa [Num.succ, Num.succ', Computability.encodeNum] using length_encodePosNum_succ p

end OMA.PolyTimeLib


namespace BoundedWitness

open ComplexityTheory BitstringEncoding OMA.PolyTimeLib Turing

theorem isPolyTime_not : IsPolyTime Bool.not := by
  obtain ⟨M⟩ := isPolyTime_id (α := Bool)
  refine ⟨{ M with
    outputAlphabet := M.outputAlphabet.trans Equiv.boolNot
    outputsFun := fun a => ?_ }⟩
  convert M.outputsFun a using 1
  cases a <;> simp [Equiv.boolNot, BitstringEncoding.toEncoding]

private theorem iterate_succ_zero (n : ℕ) : Nat.succ^[n] 0 = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih]

/-- Compute a bit-list length as a binary natural via a counted loop. -/
theorem time_length : IsPolyTime (List.length : List Bool → ℕ) := by
  have size (n : ℕ) : (bitEncode n.succ).length ≤ (bitEncode n).length + 1 :=
    length_encodeNat_succ n
  have iterate := isPolyTime_iterate Nat.succ isPolyTime_natSucc 1 size
  have length : IsPolyTime (fun xs : List Bool => Nat.succ^[xs.length] 0) :=
    isPolyTime_comp' iterate (isPolyTime_pair (isPolyTime_const (0 : ℕ)) isPolyTime_id)
  simpa only [iterate_succ_zero] using length

end BoundedWitness
namespace StreamingNumbers

open ComplexityTheory BitstringEncoding OMA.PolyTimeLib

theorem time_length : IsPolyTime (List.length : List Bool → ℕ) := BoundedWitness.time_length

theorem time_not : IsPolyTime Bool.not := BoundedWitness.isPolyTime_not

theorem time_and : IsPolyTime (fun p : Bool × Bool => p.1 && p.2) := by
  have time := isPolyTime_ite (isPolyTime_fst : IsPolyTime (Prod.fst : Bool × Bool → Bool))
    isPolyTime_snd (isPolyTime_const false)
  convert time using 1
  funext p
  rcases p with ⟨a, b⟩
  cases a <;> rfl

theorem time_bool_eq : IsPolyTime (fun p : Bool × Bool => p.1 == p.2) := by
  have time := isPolyTime_ite (isPolyTime_fst : IsPolyTime (Prod.fst : Bool × Bool → Bool))
    isPolyTime_snd (isPolyTime_comp' time_not isPolyTime_snd)
  convert time using 1
  funext p
  rcases p with ⟨a, b⟩
  cases a <;> cases b <;> rfl

theorem time_nat_eq : IsPolyTime (fun p : ℕ × ℕ => decide (p.1 = p.2)) := by
  have notLess : IsPolyTime (fun p : ℕ × ℕ => !decide (p.1 < p.2)) :=
    isPolyTime_comp' time_not isPolyTime_natLt
  have notGreater : IsPolyTime (fun p : ℕ × ℕ => !decide (p.2 < p.1)) :=
    isPolyTime_comp' (f := Prod.swap) (g := fun p : ℕ × ℕ => !decide (p.1 < p.2))
      notLess isPolyTime_swap
  have both := isPolyTime_comp' time_and (isPolyTime_pair notLess notGreater)
  convert both using 1
  funext p
  rcases p with ⟨a, b⟩
  rcases lt_trichotomy a b with left | equal | right
  · simp [left, left.ne]
  · subst b
    simp
  · simp [right, right.ne.symm]

end StreamingNumbers

/-! ## Modified verifier using R5H1 primitives -/

namespace R6MCSPH1Candidate

open ComplexityTheory BitstringEncoding Polynomial

/-- Sqrt bound check: `uS.length ≤ 2 ^ Nat.sqrt uN.length`.
Uses `R5H1.ltThreshNatSqrt` which decides `buf.length < 2 ^ Nat.sqrt n`.
The disjunction with `uS.tail` handles the equality edge case. -/
def sqrtBoundCheck (uN uS : List Bool) : Bool :=
  R5H1.ltThreshNatSqrt (uN.length, uS) || R5H1.ltThreshNatSqrt (uN.length, uS.tail)

lemma sqrtBoundCheck_iff (uN uS : List Bool) :
    sqrtBoundCheck uN uS = true ↔ uS.length ≤ 2 ^ Nat.sqrt uN.length := by
  unfold sqrtBoundCheck
  rw [Bool.or_eq_true]
  simp only [R5H1.ltThreshNatSqrt_eq, decide_eq_true_eq]
  set T := 2 ^ Nat.sqrt uN.length
  have hTpos : 0 < T := Nat.one_le_two_pow
  have htail : uS.tail.length = uS.length - 1 := List.length_tail
  constructor
  · rintro (h | h)
    · omega
    · rw [htail] at h
      omega
  · intro h
    by_cases hlt : uS.length < T
    · left; exact hlt
    · right
      rw [htail]
      have heq : uS.length = T := by omega
      rw [heq]
      omega

lemma isPolyTime_ltThreshNatSqrt_direct : IsPolyTime R5H1.ltThreshNatSqrt := by
  have heq : R5H1.ltThreshNatSqrt = (fun p : ℕ × List Bool => decide (p.2.length < 2 ^ Nat.sqrt p.1)) := by
    funext p; exact (R5H1.ltThreshNatSqrt_eq p)
  rw [heq]
  exact R5H1.isPolyTime_ltThreshNatSqrt

lemma isPolyTime_sqrtBoundCheck : IsPolyTime (fun p : List Bool × List Bool => sqrtBoundCheck p.1 p.2) := by
  unfold sqrtBoundCheck
  have hLen1 : IsPolyTime (fun p : List Bool × List Bool => p.1.length) :=
    R5H1.isPolyTime_comp' R5H1.isPolyTime_fst BoundedWitness.time_length
  have hSnd : IsPolyTime (fun p : List Bool × List Bool => p.2) := R5H1.isPolyTime_snd
  have hTail : IsPolyTime (fun p : List Bool × List Bool => p.2.tail) :=
    R5H1.isPolyTime_comp' R5H1.isPolyTime_snd R5H1.isPolyTime_list_tail
  have hPair1 : IsPolyTime (fun p : List Bool × List Bool => (p.1.length, p.2)) :=
    R5H1.isPolyTime_pair hLen1 hSnd
  have hPair2 : IsPolyTime (fun p : List Bool × List Bool => (p.1.length, p.2.tail)) :=
    R5H1.isPolyTime_pair hLen1 hTail
  have hLT1 : IsPolyTime (fun p : List Bool × List Bool => R5H1.ltThreshNatSqrt (p.1.length, p.2)) :=
    R5H1.isPolyTime_comp' hPair1 isPolyTime_ltThreshNatSqrt_direct
  have hLT2 : IsPolyTime (fun p : List Bool × List Bool => R5H1.ltThreshNatSqrt (p.1.length, p.2.tail)) :=
    R5H1.isPolyTime_comp' hPair2 isPolyTime_ltThreshNatSqrt_direct
  exact R5H1.isPolyTime_or hLT1 hLT2


end R6MCSPH1Candidate

/-! ## Power-of-2 computation using R4 PolyTimeLib -/

namespace R6MCSPH1Candidate

open ComplexityTheory BitstringEncoding Polynomial

/-- Length bound for doubling: `(encodeNat (2*n)).length ≤ (encodeNat n).length + 1`. -/
lemma length_encodeNat_double (n : ℕ) :
    (Computability.encodeNat (2 * n)).length ≤ (Computability.encodeNat n).length + 1 := by
  unfold Computability.encodeNat
  cases h : (n : Num) with
  | zero =>
    have hn : n = 0 := by
      have := congrArg ((↑) : Num → ℕ) h
      simpa using this
    subst hn
    simp [Computability.encodeNum]
  | pos p =>
    have hn : (n : ℕ) = (p : ℕ) := by
      have := congrArg ((↑) : Num → ℕ) h
      simpa using this
    have h2 : ((2 * n : ℕ) : Num) = Num.pos (PosNum.bit0 p) := by
      apply Num.to_nat_inj.1
      simp only [Num.to_of_nat, Num.cast_pos, PosNum.cast_bit0, hn]
      omega
    rw [h2]
    simp [Computability.encodeNum, Computability.encodePosNum]

/-- Compute `2 ^ uN.length` as a ℕ by iterated doubling. -/
def pow2Nat (uN : List Bool) : ℕ :=
  (fun n : ℕ => 2 * n)^[uN.length] 1

lemma pow2Nat_value (uN : List Bool) : pow2Nat uN = 2 ^ uN.length := by
  unfold pow2Nat
  induction uN with
  | nil => simp
  | cons _ uN ih =>
    simp [Function.iterate_succ_apply', ih, pow_succ, mul_comm]

lemma isPolyTime_pow2Nat : IsPolyTime pow2Nat := by
  have size (n : ℕ) : (bitEncode (2 * n)).length ≤ (bitEncode n).length + 1 :=
    length_encodeNat_double n
  have iterate := OMA.PolyTimeLib.isPolyTime_iterate (fun n : ℕ => 2 * n)
    OMA.PolyTimeLib.isPolyTime_natDouble 1 size
  have h : IsPolyTime (fun uN : List Bool => (fun n : ℕ => 2 * n)^[uN.length] 1) :=
    OMA.PolyTimeLib.isPolyTime_comp' iterate
      (OMA.PolyTimeLib.isPolyTime_pair (OMA.PolyTimeLib.isPolyTime_const (1 : ℕ))
        ComplexityTheory.isPolyTime_id)
  unfold pow2Nat
  exact h


end R6MCSPH1Candidate

/-! ## Full modified MCSP verifier using R5H1+R4 PolyTimeLib primitives -/

namespace R6MCSPH1Candidate

open ComplexityTheory BitstringEncoding Polynomial

abbrev Ctx := (List Bool × List Bool) × List Bool
abbrev FoldState := List Bool × Bool

def verifyStep (p : Ctx × FoldState × Bool) : FoldState :=
  let uN := p.1.1.1
  let uS := p.1.1.2
  let c := p.1.2
  let j := p.2.1.1
  let ok := p.2.1.2
  let b := p.2.2
  (R5H1.incBits j, ok && (b == R5H1.evalCirc ((uN, uS), (c, j))))

def verifyFold (ctx : Ctx) (tt : List Bool) : FoldState :=
  R5H1.listFold verifyStep
    (ctx, (R5H1.mapConstList false ctx.1.1, true), tt)

lemma mapConstList_false_eq_natToBits_zero (uN : List Bool) :
    R5H1.mapConstList false uN = R5H1.natToBits uN.length 0 := by
  rw [R5H1.mapConstList_eq]
  simp [R5H1.natToBits]

lemma listFold_verifyStep_fst_length (ctx : Ctx) (st : FoldState) (bs : List Bool) :
    (R5H1.listFold verifyStep (ctx, st, bs)).1.length = st.1.length := by
  induction bs generalizing st with
  | nil => rfl
  | cons b bs ih =>
      rw [R5H1.listFold_cons, ih]
      exact R5H1.length_incBits _

lemma isPolyTime_verifyStep : IsPolyTime verifyStep := by
  have hCtx : IsPolyTime (fun p : Ctx × FoldState × Bool => p.1) := R5H1.isPolyTime_fst
  have hSt : IsPolyTime (fun p : Ctx × FoldState × Bool => p.2.1) :=
    R5H1.isPolyTime_fst_of R5H1.isPolyTime_snd
  have hJ : IsPolyTime (fun p : Ctx × FoldState × Bool => p.2.1.1) :=
    R5H1.isPolyTime_fst_of hSt
  have hOK : IsPolyTime (fun p : Ctx × FoldState × Bool => p.2.1.2) :=
    R5H1.isPolyTime_snd_of hSt
  have hB : IsPolyTime (fun p : Ctx × FoldState × Bool => p.2.2) :=
    R5H1.isPolyTime_snd_of R5H1.isPolyTime_snd
  have hNS : IsPolyTime (fun p : Ctx × FoldState × Bool => p.1.1) :=
    R5H1.isPolyTime_fst_of hCtx
  have hUN : IsPolyTime (fun p : Ctx × FoldState × Bool => p.1.1.1) :=
    R5H1.isPolyTime_fst_of hNS
  have hUS : IsPolyTime (fun p : Ctx × FoldState × Bool => p.1.1.2) :=
    R5H1.isPolyTime_snd_of hNS
  have hC : IsPolyTime (fun p : Ctx × FoldState × Bool => p.1.2) :=
    R5H1.isPolyTime_snd_of hCtx
  have hEval : IsPolyTime (fun p : Ctx × FoldState × Bool =>
      R5H1.evalCirc ((p.1.1.1, p.1.1.2), (p.1.2, p.2.1.1))) :=
    R5H1.isPolyTime_comp'
      (R5H1.isPolyTime_pair (R5H1.isPolyTime_pair hUN hUS) (R5H1.isPolyTime_pair hC hJ))
      R5H1.isPolyTime_evalCirc
  have hCheck : IsPolyTime (fun p : Ctx × FoldState × Bool =>
      p.2.1.2 && (p.2.2 == R5H1.evalCirc ((p.1.1.1, p.1.1.2), (p.1.2, p.2.1.1)))) :=
    R5H1.isPolyTime_and hOK (R5H1.isPolyTime_beq_bool hB hEval)
  exact R5H1.isPolyTime_pair (R5H1.isPolyTime_comp' hJ R5H1.isPolyTime_incBits) hCheck

lemma isPolyTime_listFold_verifyStep : IsPolyTime (R5H1.listFold verifyStep) := by
  refine R5H1.isPolyTime_listFold verifyStep isPolyTime_verifyStep Polynomial.X ?_
  rintro ctx ⟨j, ok⟩ bs pref hp
  rcases hres : R5H1.listFold verifyStep (ctx, (j, ok), pref) with ⟨j', ok'⟩
  have hlen : j'.length = j.length := by
    have h := listFold_verifyStep_fst_length ctx (j, ok) pref
    rw [hres] at h
    exact h
  simp only [R5H1.length_bitEncode_pair, R5H1.length_bitEncode_bool,
    R5H1.length_bitEncode_listBool, hlen, Polynomial.eval_X]
  omega

lemma isPolyTime_verifyFold : IsPolyTime (fun p : Ctx × List Bool => verifyFold p.1 p.2) := by
  have hCtx : IsPolyTime (fun p : Ctx × List Bool => p.1) := R5H1.isPolyTime_fst
  have hNS : IsPolyTime (fun p : Ctx × List Bool => p.1.1) :=
    R5H1.isPolyTime_fst_of hCtx
  have hUN : IsPolyTime (fun p : Ctx × List Bool => p.1.1.1) :=
    R5H1.isPolyTime_fst_of hNS
  have hJ : IsPolyTime (fun p : Ctx × List Bool => R5H1.mapConstList false p.1.1.1) :=
    R5H1.isPolyTime_comp' hUN (R5H1.isPolyTime_mapConstList false)
  have hTT : IsPolyTime (fun p : Ctx × List Bool => p.2) := R5H1.isPolyTime_snd
  have hSetup : IsPolyTime (fun p : Ctx × List Bool =>
      (p.1, (R5H1.mapConstList false p.1.1.1, true), p.2)) :=
    R5H1.isPolyTime_pair hCtx
      (R5H1.isPolyTime_pair (R5H1.isPolyTime_pair hJ (R5H1.isPolyTime_const true)) hTT)
  simpa [verifyFold] using R5H1.isPolyTime_comp' hSetup isPolyTime_listFold_verifyStep

lemma verifyFold_append (uN uS c tt : List Bool) (b : Bool) :
    verifyFold ((uN, uS), c) (tt ++ [b]) =
      verifyStep (((uN, uS), c), verifyFold ((uN, uS), c) tt, b) := by
  unfold verifyFold
  rw [R5H1.listFold_append, R5H1.listFold_cons, R5H1.listFold_nil]

lemma verifyFold_fst_eq (uN uS c : List Bool) (tt : List Bool)
    (hlen : tt.length < 2 ^ uN.length) :
    (verifyFold ((uN, uS), c) tt).1 = R5H1.natToBits uN.length tt.length := by
  induction tt using List.reverseRecOn with
  | nil => exact mapConstList_false_eq_natToBits_zero uN
  | append_singleton tt b ih =>
      have hpre : tt.length < 2 ^ uN.length := by
        simp only [List.length_append, List.length_singleton] at hlen
        omega
      have hnext : tt.length + 1 < 2 ^ uN.length := by
        simp only [List.length_append, List.length_singleton] at hlen
        omega
      have hcurrent := ih (by omega)
      rw [verifyFold_append]
      change R5H1.incBits (verifyFold ((uN, uS), c) tt).1 = _
      rw [hcurrent]
      let j := R5H1.natToBits uN.length tt.length
      have hjlen : j.length = uN.length := R5H1.length_natToBits _ _
      have hbits : R5H1.bitsToNat j = tt.length := R5H1.bitsToNat_natToBits hpre
      have hincLen : (R5H1.incBits j).length = uN.length := by
        rw [R5H1.length_incBits, hjlen]
      have hincBits : R5H1.bitsToNat (R5H1.incBits j) = tt.length + 1 := by
        rw [R5H1.bitsToNat_incBits (by rw [hbits, hjlen]; exact hnext), hbits]
      calc
        R5H1.incBits j = R5H1.natToBits (R5H1.incBits j).length
            (R5H1.bitsToNat (R5H1.incBits j)) := (R5H1.natToBits_bitsToNat _).symm
        _ = R5H1.natToBits uN.length (tt.length + 1) := by rw [hincLen, hincBits]
        _ = R5H1.natToBits uN.length (tt ++ [b]).length := by simp

lemma verifyFold_snd_iff (uN uS c : List Bool) (tt : List Bool)
    (hlen : tt.length ≤ 2 ^ uN.length) :
    (verifyFold ((uN, uS), c) tt).2 = true ↔
      ∀ j < tt.length, tt.getD j false =
        R5H1.evalCirc ((uN, uS), (c, R5H1.natToBits uN.length j)) := by
  induction tt using List.reverseRecOn with
  | nil =>
      rw [verifyFold, R5H1.listFold_nil]
      simp
  | append_singleton tt b ih =>
      have hpre : tt.length < 2 ^ uN.length := by
        simp only [List.length_append, List.length_singleton] at hlen
        omega
      have hcurrent := verifyFold_fst_eq uN uS c tt hpre
      have hprev := ih (by omega)
      rw [verifyFold_append]
      change ((verifyFold ((uN, uS), c) tt).2 &&
        (b == R5H1.evalCirc ((uN, uS), (c, (verifyFold ((uN, uS), c) tt).1)))) = true ↔ _
      rw [hcurrent, Bool.and_eq_true, hprev]
      simp only [beq_iff_eq, List.length_append, List.length_singleton]
      constructor
      · rintro ⟨hprev, hb⟩ j hj
        by_cases hjt : j < tt.length
        · rw [List.getD_append _ _ _ _ hjt]
          exact hprev j hjt
        · have heq : j = tt.length := by omega
          subst j
          rw [List.getD_append_right _ _ _ _ (le_refl _)]
          simpa using hb
      · intro hall
        constructor
        · intro j hj
          have hjt : j < tt.length := by omega
          have h := hall j (by omega)
          rw [List.getD_append _ _ _ _ hjt] at h
          exact h
        · have hb := hall tt.length (by omega)
          rw [List.getD_append_right _ _ _ _ (le_refl _)] at hb
          simpa using hb

end R6MCSPH1Candidate

/-! ## Verifier relation and NP membership -/

namespace R6MCSPH1Candidate

open ComplexityTheory BitstringEncoding Polynomial

def verifyRelation (p : List Bool × List Bool) : Bool :=
  let u := R5H1.unpack5 p.2
  let uN := u.2.1.1
  let uS := u.2.1.2
  let c := u.2.2.1
  u.1 && decide (p.1.length = pow2Nat uN) && sqrtBoundCheck uN uS &&
    R5H1.listLenEq (c, R5H1.uCircLen (uN, uS)) && (verifyFold ((uN, uS), c) p.1).2

def relationFoldInput (p : List Bool × List Bool) : Ctx × List Bool :=
  let u := R5H1.unpack5 p.2
  (((u.2.1.1, u.2.1.2), u.2.2.1), p.1)

lemma isPolyTime_verifyRelation : IsPolyTime verifyRelation := by
  have hTT : IsPolyTime (fun p : List Bool × List Bool => p.1) := R5H1.isPolyTime_fst
  have hU : IsPolyTime (fun p : List Bool × List Bool => R5H1.unpack5 p.2) :=
    R5H1.isPolyTime_comp' R5H1.isPolyTime_snd R5H1.isPolyTime_unpack5
  have hOk : IsPolyTime (fun p : List Bool × List Bool => (R5H1.unpack5 p.2).1) :=
    R5H1.isPolyTime_fst_of hU
  have hPay : IsPolyTime (fun p : List Bool × List Bool => (R5H1.unpack5 p.2).2) :=
    R5H1.isPolyTime_snd_of hU
  have hNS : IsPolyTime (fun p : List Bool × List Bool => (R5H1.unpack5 p.2).2.1) :=
    R5H1.isPolyTime_fst_of hPay
  have hUN : IsPolyTime (fun p : List Bool × List Bool => (R5H1.unpack5 p.2).2.1.1) :=
    R5H1.isPolyTime_fst_of hNS
  have hUS : IsPolyTime (fun p : List Bool × List Bool => (R5H1.unpack5 p.2).2.1.2) :=
    R5H1.isPolyTime_snd_of hNS
  have hRest : IsPolyTime (fun p : List Bool × List Bool => (R5H1.unpack5 p.2).2.2) :=
    R5H1.isPolyTime_snd_of hPay
  have hC : IsPolyTime (fun p : List Bool × List Bool => (R5H1.unpack5 p.2).2.2.1) :=
    R5H1.isPolyTime_fst_of hRest
  have hTTLen : IsPolyTime (fun p : List Bool × List Bool => p.1.length) :=
    R5H1.isPolyTime_comp' hTT BoundedWitness.time_length
  have hPow2 : IsPolyTime (fun p : List Bool × List Bool => pow2Nat (R5H1.unpack5 p.2).2.1.1) :=
    R5H1.isPolyTime_comp' hUN isPolyTime_pow2Nat
  have hLength : IsPolyTime (fun p : List Bool × List Bool =>
      decide (p.1.length = pow2Nat (R5H1.unpack5 p.2).2.1.1)) :=
    R5H1.isPolyTime_comp' (R5H1.isPolyTime_pair hTTLen hPow2) StreamingNumbers.time_nat_eq
  have hSqrtPair : IsPolyTime (fun p : List Bool × List Bool =>
      ((R5H1.unpack5 p.2).2.1.1, (R5H1.unpack5 p.2).2.1.2)) :=
    R5H1.isPolyTime_pair hUN hUS
  have hSqrt : IsPolyTime (fun p : List Bool × List Bool =>
      sqrtBoundCheck (R5H1.unpack5 p.2).2.1.1 (R5H1.unpack5 p.2).2.1.2) :=
    R5H1.isPolyTime_comp' hSqrtPair isPolyTime_sqrtBoundCheck
  have hCL : IsPolyTime (fun p : List Bool × List Bool =>
      R5H1.uCircLen ((R5H1.unpack5 p.2).2.1.1, (R5H1.unpack5 p.2).2.1.2)) :=
    R5H1.isPolyTime_comp' hNS R5H1.isPolyTime_uCircLen
  have hCirc : IsPolyTime (fun p : List Bool × List Bool =>
      R5H1.listLenEq ((R5H1.unpack5 p.2).2.2.1,
        R5H1.uCircLen ((R5H1.unpack5 p.2).2.1.1, (R5H1.unpack5 p.2).2.1.2))) :=
    R5H1.isPolyTime_comp' (R5H1.isPolyTime_pair hC hCL) R5H1.isPolyTime_listLenEq
  have hFoldInput : IsPolyTime relationFoldInput := by
    unfold relationFoldInput
    exact R5H1.isPolyTime_pair (R5H1.isPolyTime_pair hNS hC) hTT
  have hFold : IsPolyTime (fun p : List Bool × List Bool =>
      (verifyFold (((R5H1.unpack5 p.2).2.1.1, (R5H1.unpack5 p.2).2.1.2),
        (R5H1.unpack5 p.2).2.2.1) p.1).2) := by
    simpa [relationFoldInput] using R5H1.isPolyTime_snd_of (R5H1.isPolyTime_comp'
      (f := relationFoldInput) (g := fun q : Ctx × List Bool => verifyFold q.1 q.2)
      hFoldInput isPolyTime_verifyFold)
  exact R5H1.isPolyTime_and
    (R5H1.isPolyTime_and
      (R5H1.isPolyTime_and (R5H1.isPolyTime_and hOk hLength) hSqrt) hCirc) hFold

lemma verifyRelation_iff (tt w : List Bool) :
    let u := R5H1.unpack5 w
    let uN := u.2.1.1
    let uS := u.2.1.2
    let c := u.2.2.1
    verifyRelation (tt, w) = true ↔
      u.1 = true ∧ tt.length = 2 ^ uN.length ∧ uS.length ≤ 2 ^ Nat.sqrt uN.length ∧
        c.length = R5H1.circLen uN.length uS.length ∧
        ∀ j < tt.length, tt.getD j false =
          R5H1.evalCirc ((uN, uS), (c, R5H1.natToBits uN.length j)) := by
  intro u uN uS c
  unfold verifyRelation
  simp only [Bool.and_eq_true, decide_eq_true_eq, pow2Nat_value, sqrtBoundCheck_iff,
    R5H1.listLenEq_iff, R5H1.length_uCircLen]
  constructor
  · rintro ⟨⟨⟨⟨hu, hlen⟩, hsqrt⟩, hcirc⟩, hfold⟩
    refine ⟨hu, hlen, hsqrt, hcirc, ?_⟩
    exact (verifyFold_snd_iff uN uS c tt (by rw [hlen])).mp hfold
  · rintro ⟨hu, hlen, hsqrt, hcirc, htable⟩
    refine ⟨⟨⟨⟨hu, hlen⟩, hsqrt⟩, hcirc⟩, ?_⟩
    exact (verifyFold_snd_iff uN uS c tt (by rw [hlen])).mpr htable


end R6MCSPH1Candidate

/-! ## Soundness, completeness, and NP membership -/

namespace R6MCSPH1Candidate

open ComplexityTheory BitstringEncoding Polynomial

def isMCSP (tt : List Bool) : Prop :=
  ∃ n : ℕ, tt.length = 2 ^ n ∧ ∃ (g : List (ℕ × ℕ)) (o : ℕ),
    g.length ≤ 2 ^ Nat.sqrt n ∧ ∀ j < 2 ^ n,
      tt.getD j false = (g.foldl (fun w p => w ++ [!(w.getD p.1 false && w.getD p.2 false)])
        (false :: true :: List.ofFn fun k : Fin n => Nat.testBit j k.val)).getD o false

lemma verifyRelation_sound {tt w : List Bool} (h : verifyRelation (tt, w) = true) :
    isMCSP tt := by
  have h' := (verifyRelation_iff tt w).mp h
  rcases h' with ⟨hu, hlen, hcap, hcirc, htable⟩
  let uN := (R5H1.unpack5 w).2.1.1
  let uS := (R5H1.unpack5 w).2.1.2
  let c := (R5H1.unpack5 w).2.2.1
  change tt.length = 2 ^ uN.length at hlen
  change uS.length ≤ 2 ^ Nat.sqrt uN.length at hcap
  change c.length = R5H1.circLen uN.length uS.length at hcirc
  change ∀ j < tt.length, tt.getD j false =
    R5H1.evalCirc ((uN, uS), (c, R5H1.natToBits uN.length j)) at htable
  have hnand := (R5H1.exists_nand_iff_exists_circ (uN := uN) (uS := uS)
    (k := tt.length) (P := fun j b => tt.getD j false = b) rfl rfl (le_of_eq hlen)).mpr
      ⟨c, hcirc, htable⟩
  rcases hnand with ⟨g, o, hg, heval⟩
  refine ⟨uN.length, hlen, g, o, le_trans hg hcap, ?_⟩
  intro j hj
  have hj' : j < tt.length := by rwa [hlen]
  simpa [R5H1.evalNAND] using heval j hj'

lemma pack5_length (a b c d e : List Bool) :
    (R5H1.pack5 ((a, b), (c, (d, e)))).length =
      2 * a.length + 2 * b.length + 2 * c.length + 2 * d.length + e.length + 4 := by
  simp only [R5H1.pack5, List.length_append, length_delimit]
  omega

lemma succ_le_two_pow_local (n : ℕ) : n + 1 ≤ 2 ^ n := by
  exact Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := n))

lemma circLen_le_six_mul_sq {n S : ℕ} (hS : S ≤ 2 ^ n) :
    R5H1.circLen n S ≤ 6 * (2 ^ n) ^ 2 := by
  have hn : n + 1 ≤ 2 ^ n := succ_le_two_pow_local n
  have hN : 1 ≤ 2 ^ n := Nat.one_le_two_pow (n := n)
  have h1 : 2 * S + 1 ≤ 3 * 2 ^ n := by omega
  have h2 : 1 + n + S ≤ 2 * 2 ^ n := by omega
  rw [R5H1.circLen]
  calc
    (2 * S + 1) * (1 + n + S) ≤ (3 * 2 ^ n) * (2 * 2 ^ n) := Nat.mul_le_mul h1 h2
    _ = 6 * (2 ^ n) ^ 2 := by ring

def mcspWitness (n S : ℕ) (g : List (ℕ × ℕ)) (o : ℕ) : List Bool :=
  R5H1.pack5 ((List.replicate n true, List.replicate S true),
    (R5H1.encodeCirc n S g o, ([], [])))

lemma mcspWitness_length (n S : ℕ) {g : List (ℕ × ℕ)} (hg : g.length ≤ S) (o : ℕ) :
    (mcspWitness n S g o).length = 2 * n + 2 * S + 2 * R5H1.circLen n S + 4 := by
  rw [mcspWitness, pack5_length]
  simp only [List.length_replicate, List.length_nil]
  rw [R5H1.length_encodeCirc hg o]

lemma mcspWitness_length_le {n S : ℕ} {g : List (ℕ × ℕ)}
    (hg : g.length ≤ S) (hS : S ≤ 2 ^ n) (o : ℕ) :
    (mcspWitness n S g o).length ≤ 32 * (2 ^ n) ^ 2 := by
  rw [mcspWitness_length n S hg o]
  have hc := circLen_le_six_mul_sq hS
  have hn : n + 1 ≤ 2 ^ n := succ_le_two_pow_local n
  have hN : 1 ≤ 2 ^ n := Nat.one_le_two_pow (n := n)
  have hsq : 2 ^ n ≤ (2 ^ n) ^ 2 := by nlinarith
  nlinarith

lemma verifyRelation_pack5_iff (tt uN uS c d e : List Bool) :
    verifyRelation (tt, R5H1.pack5 ((uN, uS), (c, (d, e)))) = true ↔
      tt.length = 2 ^ uN.length ∧ uS.length ≤ 2 ^ Nat.sqrt uN.length ∧
        c.length = R5H1.circLen uN.length uS.length ∧
        ∀ j < tt.length, tt.getD j false =
          R5H1.evalCirc ((uN, uS), (c, R5H1.natToBits uN.length j)) := by
  have h := verifyRelation_iff tt (R5H1.pack5 ((uN, uS), (c, (d, e))))
  simpa [R5H1.unpack5_pack5] using h

lemma verifyRelation_mcspWitness {tt : List Bool} {n S : ℕ} {g : List (ℕ × ℕ)} {o : ℕ}
    (hlen : tt.length = 2 ^ n) (hg : g.length ≤ S)
    (hcap : S ≤ 2 ^ Nat.sqrt n)
    (hval : ∀ j < 2 ^ n, tt.getD j false = R5H1.evalNAND n g o j) :
    verifyRelation (tt, mcspWitness n S g o) = true := by
  rw [mcspWitness, verifyRelation_pack5_iff]
  simp only [List.length_replicate]
  refine ⟨by simpa using hlen, by simpa using hcap, ?_, ?_⟩
  · rw [R5H1.length_encodeCirc hg o]
  · intro j hj
    have hjn : j < 2 ^ n := by rwa [hlen] at hj
    have h := hval j hjn
    rw [R5H1.evalCirc_encodeCirc (by simp) (by simp)
      (by simp [R5H1.length_natToBits]) hg o]
    rw [R5H1.bitsToNat_natToBits hjn]
    exact h

lemma verifyRelation_complete {tt : List Bool} (h : isMCSP tt) :
    ∃ w : List Bool, w.length ≤ 32 * tt.length ^ 2 ∧ verifyRelation (tt, w) = true := by
  rcases h with ⟨n, hlen, g, o, hg, htable⟩
  let S := 2 ^ Nat.sqrt n
  have hgS : g.length ≤ S := by simpa [S] using hg
  have hS : S ≤ 2 ^ n := by
    dsimp [S]
    exact Nat.pow_le_pow_right (by decide) (Nat.sqrt_le_self n)
  have hval : ∀ j < 2 ^ n, tt.getD j false = R5H1.evalNAND n g o j := by
    intro j hj
    simpa [R5H1.evalNAND] using htable j hj
  refine ⟨mcspWitness n S g o, ?_, verifyRelation_mcspWitness hlen hgS (by simp [S]) hval⟩
  have hw := mcspWitness_length_le (n := n) (S := S) hgS hS o
  rwa [hlen]

noncomputable def mcspBudget : Polynomial ℕ := 32 * Polynomial.X ^ 2

noncomputable def mcspDecision : DecisionProblem := by
  classical
  exact fun tt => decide (isMCSP tt)

lemma mcspDecision_iff (tt : List Bool) : mcspDecision tt = true ↔ isMCSP tt := by
  classical
  simp [mcspDecision]

lemma mcspDecision_mem_NP : mcspDecision ∈ NP := by
  classical
  refine ⟨mcspBudget, verifyRelation, isPolyTime_verifyRelation, fun tt => ?_⟩
  rw [mcspDecision_iff]
  constructor
  · intro h
    rcases verifyRelation_complete h with ⟨w, hwlen, hw⟩
    refine ⟨w, ?_, hw⟩
    simpa [mcspBudget, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X] using hwlen
  · rintro ⟨w, _, hw⟩
    exact verifyRelation_sound hw


end R6MCSPH1Candidate

/-! ## OMA.solution theorem -/

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R6_H2_R2.H1 := by
  refine ⟨R6MCSPH1Candidate.mcspDecision, R6MCSPH1Candidate.mcspDecision_mem_NP, ?_⟩
  intro tt
  exact R6MCSPH1Candidate.mcspDecision_iff tt
