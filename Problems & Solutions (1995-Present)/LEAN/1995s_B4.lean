/-
Putnam 1995, Problem B-4
========================

Problem (`Problems & Solutions (1995-Present)/TeX/1995.tex`, B--4):
  Evaluate
    (2207 - 1/(2207 - 1/(2207 - ...)))^(1/8).
  Express your answer in the form (a + b√c)/d, where a, b, c, d are integers.

Solution (`Problems & Solutions (1995-Present)/TeX/1995s.tex`, B--4):
  Define L₀ = 2207 and L_{n+1} = 2207 - 1/Lₙ. By induction Lₙ is strictly
  decreasing and bounded below (e.g., > 2206), so Lₙ → L with L² - 2207L + 1 = 0
  and L > 1. Letting x = (3 + √5)/2, we have
    x² - 3x + 1 = 0  ⇒  x⁴ - 7x² + 1 = 0  ⇒  x⁸ - 47x⁴ + 1 = 0  ⇒  x¹⁶ - 2207x⁸ + 1 = 0.
  Since x⁸ > 1 and L > 1 are both greater roots of t² - 2207t + 1 = 0, L = x⁸,
  so L^(1/8) = (3 + √5)/2.
-/

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Set

namespace Putnam1995B4

/-- Continued fraction approximants `L₀ = 2207`, `L_{n+1} = 2207 - 1 / Lₙ`. -/
noncomputable def L : ℕ → ℝ
  | 0 => 2207
  | n + 1 => 2207 - 1 / L n

lemma L_gt_2206 : ∀ n : ℕ, 2206 < L n := by
  intro n
  induction n with
  | zero => norm_num [L]
  | succ n ih =>
    rw [L]
    have hpos : 0 < L n := by linarith
    have hlt1 : 1 / L n < 1 := by
      rw [div_lt_one hpos]
      linarith
    linarith

lemma L_strictAnti : StrictAnti L := by
  refine strictAnti_nat_of_succ_lt fun n => ?_
  induction n with
  | zero =>
    norm_num [L]
  | succ n ih =>
    rw [L, L]
    have hpos1 : 0 < L (n + 1) := by linarith [L_gt_2206 (n + 1)]
    have hpos0 : 0 < L n := by linarith [L_gt_2206 n]
    have hdiv : 1 / L n < 1 / L (n + 1) := one_div_lt_one_div_of_lt hpos1 ih
    linarith

lemma L_antitone : Antitone L := L_strictAnti.antitone

/-- **Putnam 1995 B-4**: The continued fraction sequence `Lₙ` converges to a limit `L_lim`,
    and `L_lim ^ (1 / 8 : ℝ) = (3 + Real.sqrt 5) / 2`. -/
theorem putnam_1995_B4 :
    ∃ L_lim : ℝ,
      Filter.Tendsto L Filter.atTop (nhds L_lim) ∧
      L_lim ^ (1 / 8 : ℝ) = (3 + Real.sqrt 5) / 2 := by
  have hbdd : BddBelow (Set.range L) := ⟨2206, by rintro _ ⟨n, rfl⟩; exact (L_gt_2206 n).le⟩
  refine ⟨⨅ n, L n, tendsto_atTop_ciInf L_antitone hbdd, ?_⟩
  set L_lim := ⨅ n, L n
  have htend : Filter.Tendsto L Filter.atTop (nhds L_lim) := tendsto_atTop_ciInf L_antitone hbdd
  have hL_ge : 2206 ≤ L_lim := le_ciInf fun n => (L_gt_2206 n).le
  have hL_ne : L_lim ≠ 0 := by linarith
  have hrec : Filter.Tendsto (fun n => L (n + 1)) Filter.atTop (nhds L_lim) :=
    (Filter.tendsto_add_atTop_iff_nat 1).mpr htend
  have hrhs : Filter.Tendsto (fun n => 2207 - 1 / L n) Filter.atTop (nhds (2207 - 1 / L_lim)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.div htend hL_ne)
  have heq_rec : L_lim = 2207 - 1 / L_lim := by
    have hfun : (fun n => L (n + 1)) = (fun n => 2207 - 1 / L n) := funext fun n => rfl
    rw [hfun] at hrec
    exact tendsto_nhds_unique hrec hrhs
  have hL_quad : L_lim ^ 2 - 2207 * L_lim + 1 = 0 := by
    field_simp [hL_ne] at heq_rec
    linarith
  let x : ℝ := (3 + Real.sqrt 5) / 2
  have hx_pos : 0 < x := by
    have hsqrt : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
    dsimp only [x]
    linarith
  have hx_gt1 : 1 < x := by
    have hsqrt : 2 < Real.sqrt 5 := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    dsimp only [x]
    linarith
  have hx2 : x ^ 2 - 3 * x + 1 = 0 := by
    dsimp only [x]
    have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    ring_nf
    rw [h5]
    norm_num
  have hx4 : x ^ 4 - 7 * x ^ 2 + 1 = 0 := by
    have h := congrArg (fun t => t * (x ^ 2 + 3 * x + 1)) hx2
    dsimp only at h
    ring_nf at h ⊢
    linarith
  have hx8 : x ^ 8 - 47 * x ^ 4 + 1 = 0 := by
    have h := congrArg (fun t => t * (x ^ 4 + 7 * x ^ 2 + 1)) hx4
    dsimp only at h
    ring_nf at h ⊢
    linarith
  have hx16 : (x ^ 8) ^ 2 - 2207 * x ^ 8 + 1 = 0 := by
    have h := congrArg (fun t => t * (x ^ 8 + 47 * x ^ 4 + 1)) hx8
    dsimp only at h
    ring_nf at h ⊢
    linarith
  have hx8_gt1 : 1 < x ^ 8 := one_lt_pow₀ hx_gt1 (by norm_num)
  have hL_gt1 : 1 < L_lim := by linarith
  have hdiff : (L_lim - x ^ 8) * (L_lim + x ^ 8 - 2207) = 0 := by
    linarith [hL_quad, hx16]
  have hL_eq : L_lim = x ^ 8 := by
    rcases mul_eq_zero.mp hdiff with h1 | h2
    · linarith
    · exfalso
      -- If L_lim + x^8 = 2207, then L_lim * x^8 = 1 (since both satisfy t^2 - 2207 t + 1 = 0)
      have hprod : L_lim * x ^ 8 = 1 := by
        have : L_lim ^ 2 - (L_lim + x ^ 8) * L_lim + 1 = 0 := by linarith
        linarith
      have hgt1 : 1 < L_lim * x ^ 8 := one_lt_mul₀ hL_gt1 hx8_gt1
      linarith
  rw [hL_eq]
  calc
    (x ^ 8) ^ (1 / 8 : ℝ) = ((x ^ (8 : ℕ)) ^ ((8 : ℝ)⁻¹)) := by norm_num
    _ = (x ^ (8 : ℝ)) ^ ((8 : ℝ)⁻¹) := by norm_cast
    _ = x ^ ((8 : ℝ) * (8 : ℝ)⁻¹) := by rw [← Real.rpow_mul hx_pos.le]
    _ = x ^ (1 : ℝ) := by norm_num
    _ = x := Real.rpow_one x

end Putnam1995B4
