/-
Putnam 1995, Problem A-2
========================

Problem (`Problems & Solutions (1995-Present)/TeX/1995.tex`, A--2):
  For what pairs (a, b) of positive real numbers does the improper integral
    ∫_b^∞ ( √(√(x + a) - √x) - √(√x - √(x - b)) ) dx
  converge?

Solution (`Problems & Solutions (1995-Present)/TeX/1995s.tex`, A--2):
  The integral converges if and only if a = b.
  Rationalizing the inner square roots gives
    √(x + a) - √x = a / (√(x + a) + √x) = a / (2√x) + O(x^(-3/2)),
    √x - √(x - b) = b / (√x + √(x - b)) = b / (2√x) + O(x^(-3/2)).
  Taking outer square roots yields
    √(√(x + a) - √x) - √(√x - √(x - b))
      = ((√a - √b) / √2) · x^(-1/4) + O(x^(-5/4)).
  Since -5/4 < -1, the O(x^(-5/4)) remainder is integrable on [M, ∞).
  Since -1/4 > -1, ∫_M^∞ x^(-1/4) dx diverges, so the improper integral
  converges if and only if √a - √b = 0, i.e., a = b.
-/

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

namespace Putnam1995A2

open Real MeasureTheory intervalIntegral Filter Set

/-- Integrand of Putnam 1995 A-2: `√(√(x + a) - √x) - √(√x - √(x - b))`. -/
noncomputable def integrand (a b x : ℝ) : ℝ :=
  √(√(x + a) - √x) - √(√x - √(x - b))

private lemma continuousOn_integrand {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ContinuousOn (integrand a b) (Ici b) := by
  unfold integrand
  refine ContinuousOn.sub ?_ ?_
  · refine ContinuousOn.sqrt (ContinuousOn.sub ?_ ?_)
    · exact ContinuousOn.sqrt (continuous_id.add continuous_const).continuousOn
    · exact ContinuousOn.sqrt continuousOn_id
  · refine ContinuousOn.sqrt (ContinuousOn.sub ?_ ?_)
    · exact ContinuousOn.sqrt continuousOn_id
    · exact ContinuousOn.sqrt (continuous_id.sub continuous_const).continuousOn

private lemma approx_left_bound {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    |√(√(x + a) - √x) - √(a / 2) * x ^ (-(1 / 4 : ℝ))| ≤
      (a ^ 2 / (8 * √(a / 2))) * x ^ (-(5 / 4 : ℝ)) := by
  have hx_nonneg : 0 ≤ x := hx.le
  have hxa_pos : 0 < x + a := by linarith
  have hsq_lt : √x < √(x + a) := Real.sqrt_lt_sqrt hx_nonneg (by linarith)
  have hsum_pos : 0 < √(x + a) + √x := by positivity
  have hA_eq : √(x + a) - √x = a / (√(x + a) + √x) := by
    have hmul : (√(x + a) - √x) * (√(x + a) + √x) = a := by
      have h1 : √(x + a) ^ 2 = x + a := Real.sq_sqrt hxa_pos.le
      have h2 : √x ^ 2 = x := Real.sq_sqrt hx_nonneg
      linarith [show (√(x + a) - √x) * (√(x + a) + √x) = √(x + a) ^ 2 - √x ^ 2 by ring]
    exact eq_div_of_mul_eq hsum_pos.ne' hmul
  have hA_pos : 0 < √(x + a) - √x := sub_pos.mpr hsq_lt
  have hmain_pos : 0 < a / (2 * √x) := by positivity
  have hdiff_eq : a / (2 * √x) - (√(x + a) - √x) =
      a ^ 2 / (2 * √x * (√(x + a) + √x) ^ 2) := by
    rw [hA_eq]
    have h1 : √(x + a) - √x = a / (√(x + a) + √x) := hA_eq
    have hs : √(x + a) + √x - 2 * √x = √(x + a) - √x := by ring
    calc
      a / (2 * √x) - a / (√(x + a) + √x)
        = a * (√(x + a) + √x - 2 * √x) / (2 * √x * (√(x + a) + √x)) := by
            field_simp [hx.ne', hsum_pos.ne']
            ring
      _ = a * (√(x + a) - √x) / (2 * √x * (√(x + a) + √x)) := by rw [hs]
      _ = a * (a / (√(x + a) + √x)) / (2 * √x * (√(x + a) + √x)) := by rw [h1]
      _ = a ^ 2 / (2 * √x * (√(x + a) + √x) ^ 2) := by
            field_simp [hx.ne', hsum_pos.ne']
  have hdiff_nonneg : 0 ≤ a / (2 * √x) - (√(x + a) - √x) := by
    rw [hdiff_eq]
    positivity
  have hdiff_le : a / (2 * √x) - (√(x + a) - √x) ≤ a ^ 2 / (8 * x * √x) := by
    rw [hdiff_eq]
    have hden : 8 * x * √x ≤ 2 * √x * (√(x + a) + √x) ^ 2 := by
      have h2x : 2 * √x ≤ √(x + a) + √x := by linarith
      have h4x : 4 * x ≤ (√(x + a) + √x) ^ 2 := by
        calc
          4 * x = (2 * √x) ^ 2 := by rw [mul_pow, Real.sq_sqrt hx_nonneg]; norm_num
          _ ≤ (√(x + a) + √x) ^ 2 := sq_le_sq' (by linarith) h2x
      have hmul := mul_le_mul_of_nonneg_left h4x (by positivity : 0 ≤ 2 * √x)
      linarith
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hden
  have hsqrt_main : √(a / (2 * √x)) = √(a / 2) * x ^ (-(1 / 4 : ℝ)) := by
    have hrewrite : a / (2 * √x) = (a / 2) * (x ^ (-(1 / 2 : ℝ))) := by
      rw [Real.sqrt_eq_rpow, Real.rpow_neg hx_nonneg]
      ring
    rw [hrewrite, Real.sqrt_mul (by positivity)]
    congr 1
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx_nonneg]
    norm_num
  rw [← hsqrt_main]
  have houter_sum_pos : 0 < √(√(x + a) - √x) + √(a / (2 * √x)) := by positivity
  have hrat : √(√(x + a) - √x) - √(a / (2 * √x)) =
      ((√(x + a) - √x) - a / (2 * √x)) / (√(√(x + a) - √x) + √(a / (2 * √x))) := by
    have hmul : (√(√(x + a) - √x) - √(a / (2 * √x))) *
        (√(√(x + a) - √x) + √(a / (2 * √x))) = (√(x + a) - √x) - a / (2 * √x) := by
      rw [show (√(√(x + a) - √x) - √(a / (2 * √x))) *
          (√(√(x + a) - √x) + √(a / (2 * √x))) =
          √(√(x + a) - √x) ^ 2 - √(a / (2 * √x)) ^ 2 by ring,
        Real.sq_sqrt hA_pos.le, Real.sq_sqrt hmain_pos.le]
    exact eq_div_of_mul_eq houter_sum_pos.ne' hmul
  rw [hrat, abs_div, abs_of_pos houter_sum_pos]
  have habs_num : |(√(x + a) - √x) - a / (2 * √x)| ≤ a ^ 2 / (8 * x * √x) := by
    rw [abs_sub_comm, abs_of_nonneg hdiff_nonneg]
    exact hdiff_le
  have hden_ge : √(a / 2) * x ^ (-(1 / 4 : ℝ)) ≤ √(√(x + a) - √x) + √(a / (2 * √x)) := by
    rw [← hsqrt_main]
    linarith [Real.sqrt_nonneg (√(x + a) - √x)]
  have hnum_le : |(√(x + a) - √x) - a / (2 * √x)| / (√(√(x + a) - √x) + √(a / (2 * √x))) ≤
      (a ^ 2 / (8 * x * √x)) / (√(a / 2) * x ^ (-(1 / 4 : ℝ))) := by
    have hpos1 : 0 < √(a / 2) * x ^ (-(1 / 4 : ℝ)) := by positivity
    calc
      |(√(x + a) - √x) - a / (2 * √x)| / (√(√(x + a) - √x) + √(a / (2 * √x)))
        ≤ (a ^ 2 / (8 * x * √x)) / (√(√(x + a) - √x) + √(a / (2 * √x))) :=
            div_le_div_of_nonneg_right habs_num houter_sum_pos.le
      _ ≤ (a ^ 2 / (8 * x * √x)) / (√(a / 2) * x ^ (-(1 / 4 : ℝ))) :=
            div_le_div_of_nonneg_left (by positivity) hpos1 hden_ge
  refine hnum_le.trans_eq ?_
  have hpow : (x * √x)⁻¹ / x ^ (-(1 / 4 : ℝ)) = x ^ (-(5 / 4 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hx_nonneg (by norm_num), ← Real.rpow_neg hx_nonneg,
      ← Real.rpow_sub hx]
    norm_num
  calc
    (a ^ 2 / (8 * x * √x)) / (√(a / 2) * x ^ (-(1 / 4 : ℝ)))
      = (a ^ 2 / (8 * √(a / 2))) * ((x * √x)⁻¹ / x ^ (-(1 / 4 : ℝ))) := by ring
    _ = (a ^ 2 / (8 * √(a / 2))) * x ^ (-(5 / 4 : ℝ)) := by rw [hpow]

private lemma approx_right_bound {b x : ℝ} (hb : 0 < b) (hx : b < x) :
    |√(√x - √(x - b)) - √(b / 2) * x ^ (-(1 / 4 : ℝ))| ≤
      (b ^ 2 / (2 * √(b / 2))) * x ^ (-(5 / 4 : ℝ)) := by
  have hx_pos : 0 < x := by linarith
  have hxb_pos : 0 < x - b := by linarith
  have hsq_lt : √(x - b) < √x := Real.sqrt_lt_sqrt hxb_pos.le (by linarith)
  have hsum_pos : 0 < √x + √(x - b) := by positivity
  have hB_eq : √x - √(x - b) = b / (√x + √(x - b)) := by
    have hmul : (√x - √(x - b)) * (√x + √(x - b)) = b := by
      have h1 : √x ^ 2 = x := Real.sq_sqrt hx_pos.le
      have h2 : √(x - b) ^ 2 = x - b := Real.sq_sqrt hxb_pos.le
      linarith [show (√x - √(x - b)) * (√x + √(x - b)) = √x ^ 2 - √(x - b) ^ 2 by ring]
    exact eq_div_of_mul_eq hsum_pos.ne' hmul
  have hB_pos : 0 < √x - √(x - b) := sub_pos.mpr hsq_lt
  have hmain_pos : 0 < b / (2 * √x) := by positivity
  have hdiff_eq : (√x - √(x - b)) - b / (2 * √x) =
      b ^ 2 / (2 * √x * (√x + √(x - b)) ^ 2) := by
    rw [hB_eq]
    have hs : 2 * √x - (√x + √(x - b)) = √x - √(x - b) := by ring
    calc
      b / (√x + √(x - b)) - b / (2 * √x)
        = b * (2 * √x - (√x + √(x - b))) / (2 * √x * (√x + √(x - b))) := by
            field_simp [hx_pos.ne', hsum_pos.ne']
            ring
      _ = b * (√x - √(x - b)) / (2 * √x * (√x + √(x - b))) := by rw [hs]
      _ = b * (b / (√x + √(x - b))) / (2 * √x * (√x + √(x - b))) := by rw [hB_eq]
      _ = b ^ 2 / (2 * √x * (√x + √(x - b)) ^ 2) := by
            field_simp [hx_pos.ne', hsum_pos.ne']
  have hdiff_nonneg : 0 ≤ (√x - √(x - b)) - b / (2 * √x) := by
    rw [hdiff_eq]
    positivity
  have hdiff_le : (√x - √(x - b)) - b / (2 * √x) ≤ b ^ 2 / (2 * x * √x) := by
    rw [hdiff_eq]
    have hden : 2 * x * √x ≤ 2 * √x * (√x + √(x - b)) ^ 2 := by
      have h1x : √x ≤ √x + √(x - b) := by linarith [Real.sqrt_nonneg (x - b)]
      have hsq : x ≤ (√x + √(x - b)) ^ 2 := by
        calc
          x = √x ^ 2 := (Real.sq_sqrt hx_pos.le).symm
          _ ≤ (√x + √(x - b)) ^ 2 := sq_le_sq' (by linarith [Real.sqrt_nonneg x, Real.sqrt_nonneg (x - b)]) h1x
      have hmul := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ 2 * √x)
      linarith
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hden
  have hsqrt_main : √(b / (2 * √x)) = √(b / 2) * x ^ (-(1 / 4 : ℝ)) := by
    have hrewrite : b / (2 * √x) = (b / 2) * (x ^ (-(1 / 2 : ℝ))) := by
      rw [Real.sqrt_eq_rpow, Real.rpow_neg hx_pos.le]
      ring
    rw [hrewrite, Real.sqrt_mul (by positivity)]
    congr 1
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx_pos.le]
    norm_num
  rw [← hsqrt_main]
  have houter_sum_pos : 0 < √(√x - √(x - b)) + √(b / (2 * √x)) := by positivity
  have hrat : √(√x - √(x - b)) - √(b / (2 * √x)) =
      ((√x - √(x - b)) - b / (2 * √x)) / (√(√x - √(x - b)) + √(b / (2 * √x))) := by
    have hmul : (√(√x - √(x - b)) - √(b / (2 * √x))) *
        (√(√x - √(x - b)) + √(b / (2 * √x))) = (√x - √(x - b)) - b / (2 * √x) := by
      rw [show (√(√x - √(x - b)) - √(b / (2 * √x))) *
          (√(√x - √(x - b)) + √(b / (2 * √x))) =
          √(√x - √(x - b)) ^ 2 - √(b / (2 * √x)) ^ 2 by ring,
        Real.sq_sqrt hB_pos.le, Real.sq_sqrt hmain_pos.le]
    exact eq_div_of_mul_eq houter_sum_pos.ne' hmul
  rw [hrat, abs_div, abs_of_pos houter_sum_pos]
  have habs_num : |(√x - √(x - b)) - b / (2 * √x)| ≤ b ^ 2 / (2 * x * √x) := by
    rw [abs_of_nonneg hdiff_nonneg]
    exact hdiff_le
  have hden_ge : √(b / 2) * x ^ (-(1 / 4 : ℝ)) ≤ √(√x - √(x - b)) + √(b / (2 * √x)) := by
    rw [← hsqrt_main]
    linarith [Real.sqrt_nonneg (√x - √(x - b))]
  have hnum_le : |(√x - √(x - b)) - b / (2 * √x)| / (√(√x - √(x - b)) + √(b / (2 * √x))) ≤
      (b ^ 2 / (2 * x * √x)) / (√(b / 2) * x ^ (-(1 / 4 : ℝ))) := by
    have hpos1 : 0 < √(b / 2) * x ^ (-(1 / 4 : ℝ)) := by positivity
    calc
      |(√x - √(x - b)) - b / (2 * √x)| / (√(√x - √(x - b)) + √(b / (2 * √x)))
        ≤ (b ^ 2 / (2 * x * √x)) / (√(√x - √(x - b)) + √(b / (2 * √x))) :=
            div_le_div_of_nonneg_right habs_num houter_sum_pos.le
      _ ≤ (b ^ 2 / (2 * x * √x)) / (√(b / 2) * x ^ (-(1 / 4 : ℝ))) :=
            div_le_div_of_nonneg_left (by positivity) hpos1 hden_ge
  refine hnum_le.trans_eq ?_
  have hpow : (x * √x)⁻¹ / x ^ (-(1 / 4 : ℝ)) = x ^ (-(5 / 4 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hx_pos.le (by norm_num), ← Real.rpow_neg hx_pos.le,
      ← Real.rpow_sub hx_pos]
    norm_num
  calc
    (b ^ 2 / (2 * x * √x)) / (√(b / 2) * x ^ (-(1 / 4 : ℝ)))
      = (b ^ 2 / (2 * √(b / 2))) * ((x * √x)⁻¹ / x ^ (-(1 / 4 : ℝ))) := by ring
    _ = (b ^ 2 / (2 * √(b / 2))) * x ^ (-(5 / 4 : ℝ)) := by rw [hpow]

/-- **Putnam 1995 A-2**: For `a, b > 0`, the improper integral
    `∫ x in b..∞, (√(√(x + a) - √x) - √(√x - √(x - b)))` converges iff `a = b`. -/
theorem putnam_1995_A2 {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∃ L : ℝ, Tendsto (fun B => ∫ x in b..B, integrand a b x) atTop (nhds L)) ↔ a = b := by
  let M : ℝ := b + 1
  have hM_gt : b < M := by linarith
  have hM_pos : 0 < M := by linarith
  let c : ℝ := √(a / 2) - √(b / 2)
  let C : ℝ := a ^ 2 / (8 * √(a / 2)) + b ^ 2 / (2 * √(b / 2))
  let rem : ℝ → ℝ := fun x => integrand a b x - c * x ^ (-(1 / 4 : ℝ))
  have hrem_bound : ∀ x ∈ Ioi M, ‖rem x‖ ≤ C * x ^ (-(5 / 4 : ℝ)) := by
    intro x hx
    have hx_gt : M < x := mem_Ioi.mp hx
    have hx_pos : 0 < x := lt_trans hM_pos hx_gt
    have hx_b : b < x := lt_trans hM_gt hx_gt
    have hL := approx_left_bound ha hx_pos
    have hR := approx_right_bound hb hx_b
    rw [Real.norm_eq_abs]
    have hsplit : rem x =
        (√(√(x + a) - √x) - √(a / 2) * x ^ (-(1 / 4 : ℝ))) -
        (√(√x - √(x - b)) - √(b / 2) * x ^ (-(1 / 4 : ℝ))) := by
      dsimp only [rem, integrand, c]
      ring
    rw [hsplit]
    calc
      |(√(√(x + a) - √x) - √(a / 2) * x ^ (-(1 / 4 : ℝ))) -
          (√(√x - √(x - b)) - √(b / 2) * x ^ (-(1 / 4 : ℝ)))|
        ≤ |√(√(x + a) - √x) - √(a / 2) * x ^ (-(1 / 4 : ℝ))| +
          |√(√x - √(x - b)) - √(b / 2) * x ^ (-(1 / 4 : ℝ))| := abs_sub _ _
      _ ≤ (a ^ 2 / (8 * √(a / 2))) * x ^ (-(5 / 4 : ℝ)) +
          (b ^ 2 / (2 * √(b / 2))) * x ^ (-(5 / 4 : ℝ)) := add_le_add hL hR
      _ = C * x ^ (-(5 / 4 : ℝ)) := by dsimp only [C]; ring
  have hrem_cont : ContinuousOn rem (Ioi M) := by
    refine (continuousOn_integrand ha hb).mono (fun x hx => by
      have : M < x := mem_Ioi.mp hx
      exact mem_Ici.mpr (by linarith)) |>.sub ?_
    refine continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id fun x hx => ?_)
    left
    have : M < x := mem_Ioi.mp hx
    linarith
  have hrem_int : IntegrableOn rem (Ioi M) := by
    have hdom : IntegrableOn (fun x => C * x ^ (-(5 / 4 : ℝ))) (Ioi M) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num : -(5 / 4 : ℝ) < -1) hM_pos).const_mul C
    exact hdom.mono' hrem_cont.aestronglyMeasurable (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      exact hrem_bound x hx)
  have hrem_tend : Tendsto (fun B => ∫ x in M..B, rem x) atTop (nhds (∫ x in Ioi M, rem x)) :=
    intervalIntegral_tendsto_integral_Ioi M hrem_int tendsto_id
  have hint_bM : IntervalIntegrable (integrand a b) volume b M :=
    (continuousOn_integrand ha hb).intervalIntegrable_of_Icc hM_gt.le
  constructor
  · rintro ⟨L, hL⟩
    by_contra hab
    have hc_ne : c ≠ 0 := by
      intro hc0
      have hsq : √(a / 2) = √(b / 2) := sub_eq_zero.mp hc0
      have hdiv : a / 2 = b / 2 := (Real.sqrt_inj (by positivity) (by positivity)).mp hsq
      exact hab (by linarith)
    have hMB_tend : Tendsto (fun B => ∫ x in M..B, integrand a b x) atTop
        (nhds (L - ∫ x in b..M, integrand a b x)) := by
      have hsub : ∀ᶠ B in atTop, ∫ x in M..B, integrand a b x =
          (∫ x in b..B, integrand a b x) - ∫ x in b..M, integrand a b x := by
        filter_upwards [eventually_ge_atTop M] with B hB
        have hMB : IntervalIntegrable (integrand a b) volume M B :=
          (continuousOn_integrand ha hb).intervalIntegrable_of_Icc (by linarith)
        have := integral_add_adjacent_intervals hint_bM hMB
        linarith
      exact (hL.sub tendsto_const_nhds).congr' (by filter_upwards [hsub] with B hB; exact hB.symm)
    have hlead_tend : Tendsto (fun B => ∫ x in M..B, c * x ^ (-(1 / 4 : ℝ))) atTop
        (nhds ((L - ∫ x in b..M, integrand a b x) - ∫ x in Ioi M, rem x)) := by
      have hsub : ∀ᶠ B in atTop, ∫ x in M..B, c * x ^ (-(1 / 4 : ℝ)) =
          (∫ x in M..B, integrand a b x) - ∫ x in M..B, rem x := by
        filter_upwards [eventually_ge_atTop M] with B hB
        have hI1 : IntervalIntegrable (integrand a b) volume M B :=
          (continuousOn_integrand ha hb).intervalIntegrable_of_Icc hB
        have hI2 : IntervalIntegrable (fun x => c * x ^ (-(1 / 4 : ℝ))) volume M B := by
          refine ContinuousOn.intervalIntegrable_of_Icc hB ?_
          refine continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id fun x hx => ?_)
          left
          have : M ≤ x := (mem_Icc.mp hx).1
          linarith
        have hsub_int : ∫ x in M..B, rem x =
            (∫ x in M..B, integrand a b x) - ∫ x in M..B, c * x ^ (-(1 / 4 : ℝ)) :=
          integral_sub hI1 hI2
        linarith
      exact (hMB_tend.sub hrem_tend).congr' (by filter_upwards [hsub] with B hB; exact hB.symm)
    have hlead_eval : ∀ᶠ B in atTop,
        ∫ x in M..B, c * x ^ (-(1 / 4 : ℝ)) =
          (4 / 3 : ℝ) * c * (B ^ (3 / 4 : ℝ) - M ^ (3 / 4 : ℝ)) := by
      filter_upwards [eventually_ge_atTop M] with B hB
      rw [integral_const_mul, integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(1 / 4 : ℝ)))]
      norm_num
      ring
    have hnorm_lim : Tendsto (fun B => ‖(4 / 3 : ℝ) * c * (B ^ (3 / 4 : ℝ) - M ^ (3 / 4 : ℝ))‖)
        atTop (nhds ‖(L - ∫ x in b..M, integrand a b x) - ∫ x in Ioi M, rem x‖) :=
      (hlead_tend.congr' hlead_eval).norm
    have htop : Tendsto (fun B => ‖(4 / 3 : ℝ) * c * (B ^ (3 / 4 : ℝ) - M ^ (3 / 4 : ℝ))‖)
        atTop atTop := by
      have hB_top : Tendsto (fun B : ℝ => B ^ (3 / 4 : ℝ) - M ^ (3 / 4 : ℝ)) atTop atTop :=
        (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 4)).atTop_add tendsto_const_nhds
      have hpos_c : 0 < ‖(4 / 3 : ℝ) * c‖ := by
        rw [norm_pos_iff]
        exact mul_ne_zero (by norm_num) hc_ne
      have hmul_top := (hB_top.const_mul_atTop hpos_c)
      refine hmul_top.congr' ?_
      filter_upwards [eventually_ge_atTop M] with B hB
      have hle : M ^ (3 / 4 : ℝ) ≤ B ^ (3 / 4 : ℝ) :=
        Real.rpow_le_rpow hM_pos.le hB (by norm_num)
      rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hle)]
    exact not_tendsto_atTop_of_tendsto_nhds hnorm_lim htop
  · rintro rfl
    have hc0 : c = 0 := sub_self _
    have hrem_eq : rem = integrand a a := by
      ext x
      simp [rem, hc0]
    rw [hrem_eq] at hrem_tend
    refine ⟨(∫ x in b..M, integrand a a x) + ∫ x in Ioi M, integrand a a x, ?_⟩
    have hev : ∀ᶠ B in atTop, ∫ x in b..B, integrand a a x =
        (∫ x in b..M, integrand a a x) + ∫ x in M..B, integrand a a x := by
      filter_upwards [eventually_ge_atTop M] with B hB
      have hMB : IntervalIntegrable (integrand a a) volume M B :=
        (continuousOn_integrand ha ha).intervalIntegrable_of_Icc hB
      exact (integral_add_adjacent_intervals hint_bM hMB).symm
    exact (tendsto_const_nhds.add hrem_tend).congr' (by filter_upwards [hev] with B hB; exact hB.symm)

end Putnam1995A2
