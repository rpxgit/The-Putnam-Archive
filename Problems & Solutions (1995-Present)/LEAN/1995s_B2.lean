/-
Putnam 1995, Problem B-2
========================

Problem (`Problems & Solutions (1995-Present)/TeX/1995.tex`, B--2):
  An ellipse, whose semi-axes have lengths a and b, rolls without slipping on
  the curve y = c sin(x/a). How are a, b, c related, given that the ellipse
  completes one revolution when it traverses one period of the curve?

Solution (`Problems & Solutions (1995-Present)/TeX/1995s.tex`, B--2):
  Rolling without slipping over one revolution means the perimeter of the
  ellipse equals the arc length of one period of y = c sin(x/a):
    ∫₀^{2π} √((-a sin θ)² + (b cos θ)²) dθ = ∫₀^{2πa} √(1 + (c/a cos(x/a))²) dx.
  Substituting θ = x/a and using 1 = sin² θ + cos² θ turns the right-hand side
  into
    ∫₀^{2π} √(a² sin² θ + (a² + c²) cos² θ) dθ.
  Since the left-hand side is strictly increasing in b > 0, equality holds if
  and only if b² = a² + c².
-/

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

namespace Putnam1995B2

open Real intervalIntegral

/-- Perimeter of the ellipse with semi-axes `a, b`. -/
noncomputable def ellipsePerimeter (a b : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..(2 * π), √((-a * sin θ) ^ 2 + (b * cos θ) ^ 2)

/-- Arc length of one period `[0, 2πa]` of `y = c * sin(x / a)`. -/
noncomputable def sineArcLength (a c : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..(2 * π * a), √(1 + ((c / a) * cos (x / a)) ^ 2)

lemma ellipsePerimeter_strictMono_right {a b₁ b₂ : ℝ} (hb₁ : 0 < b₁) (h : b₁ < b₂) :
    ellipsePerimeter a b₁ < ellipsePerimeter a b₂ := by
  unfold ellipsePerimeter
  have hpi : (0 : ℝ) < 2 * π := by positivity
  have hcont : ∀ b : ℝ, Continuous (fun θ => √((-a * sin θ) ^ 2 + (b * cos θ) ^ 2)) := by
    intro b
    fun_prop
  refine integral_lt_integral_of_continuousOn_of_le_of_exists_lt hpi
    (hcont b₁).continuousOn (hcont b₂).continuousOn ?_ ?_
  · intro θ _
    refine Real.sqrt_le_sqrt ?_
    have hsq : (b₁ * cos θ) ^ 2 ≤ (b₂ * cos θ) ^ 2 := by
      have hb2 : b₁ ^ 2 ≤ b₂ ^ 2 := sq_le_sq' (by linarith) h.le
      nlinarith [sq_nonneg (cos θ)]
    linarith
  · refine ⟨0, ⟨le_rfl, hpi.le⟩, ?_⟩
    simp only [sin_zero, mul_zero, neg_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, cos_zero, mul_one, zero_add]
    rw [Real.sqrt_sq hb₁.le, Real.sqrt_sq (by linarith)]
    exact h

lemma sineArcLength_eq_ellipsePerimeter {a c : ℝ} (ha : 0 < a) :
    sineArcLength a c = ellipsePerimeter a (√(a ^ 2 + c ^ 2)) := by
  unfold sineArcLength ellipsePerimeter
  let f : ℝ → ℝ := fun θ => √(1 + ((c / a) * cos θ) ^ 2)
  have hsub : (∫ x in (0 : ℝ)..(2 * π * a), f (x / a)) =
      a • ∫ θ in (0 / a)..((2 * π * a) / a), f θ :=
    integral_comp_div ha.ne'
  have hdiv0 : (0 : ℝ) / a = 0 := zero_div a
  have hdiv2 : (2 * π * a) / a = 2 * π := mul_div_cancel_right₀ (2 * π) ha.ne'
  rw [hdiv0, hdiv2] at hsub
  change (∫ x in (0 : ℝ)..(2 * π * a), f (x / a)) = _
  rw [hsub, smul_eq_mul, ← integral_const_mul]
  refine integral_congr fun θ _ => ?_
  have hmul : a * √(1 + ((c / a) * cos θ) ^ 2) = √(a ^ 2 * (1 + ((c / a) * cos θ) ^ 2)) := by
    rw [← Real.sqrt_sq ha.le, ← Real.sqrt_mul (sq_nonneg a)]
  rw [hmul]
  congr 1
  have hid : a ^ 2 * (1 + ((c / a) * cos θ) ^ 2) =
      a ^ 2 * (sin θ ^ 2 + cos θ ^ 2) + c ^ 2 * cos θ ^ 2 := by
    rw [sin_sq_add_cos_sq]
    field_simp [ha.ne']
    ring
  rw [hid, Real.sq_sqrt (by positivity)]
  ring

/-- **Putnam 1995 B-2**: For `a > 0, b > 0`, the ellipse perimeter equals the
    arc length of one period of `y = c sin(x / a)` if and only if `b² = a² + c²`. -/
theorem putnam_1995_B2 {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ellipsePerimeter a b = sineArcLength a c ↔ b ^ 2 = a ^ 2 + c ^ 2 := by
  rw [sineArcLength_eq_ellipsePerimeter ha]
  let b' := √(a ^ 2 + c ^ 2)
  have hb' : 0 < b' := Real.sqrt_pos.mpr (by positivity)
  have hb'_sq : b' ^ 2 = a ^ 2 + c ^ 2 := Real.sq_sqrt (by positivity)
  constructor
  · intro heq
    have hbb' : b = b' := by
      rcases lt_trichotomy b b' with hlt | he | hgt
      · exact False.elim ((ellipsePerimeter_strictMono_right hb hlt).ne heq)
      · exact he
      · exact False.elim ((ellipsePerimeter_strictMono_right hb' hgt).ne' heq)
    rw [hbb', hb'_sq]
  · intro hsq
    have hbb' : b = b' := by
      rw [← Real.sqrt_sq hb.le, hsq]
    rw [hbb']

end Putnam1995B2
