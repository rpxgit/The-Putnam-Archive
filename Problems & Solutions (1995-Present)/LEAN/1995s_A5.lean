/-
Putnam 1995, Problem A-5
========================

Problem (`Problems & Solutions (1995-Present)/TeX/1995.tex`, A--5):
  Let x₁, x₂, ..., xₙ be differentiable real-valued functions of t satisfying
    dxᵢ/dt = ∑_{j=1}^n aᵢⱼ xⱼ(t)
  for some constants aᵢⱼ > 0. Suppose that xᵢ(t) → 0 as t → ∞ for all i.
  Are the functions x₁, ..., xₙ necessarily linearly dependent?

Solution (`Problems & Solutions (1995-Present)/TeX/1995s.tex`, A--5):
  Yes (for n ≥ 1). The trace of A = (aᵢⱼ) is ∑ aᵢᵢ > 0, and since the trace of A
  equals the sum of its complex eigenvalues (roots of its characteristic
  polynomial over ℂ), A has an eigenvalue λ with Re(λ) > 0.
  Let v ≠ 0 be a left eigenvector of A for λ (i.e., Aᵀ v = λ v). Then
  φ(t) = ∑ vᵢ xᵢ(t) satisfies φ'(t) = λ φ(t), so φ(t) = φ(0) e^{λ t}.
  Since xᵢ(t) → 0 as t → ∞, φ(t) → 0, whereas Re(λ) > 0 forces |e^{λ t}| → ∞,
  so φ(0) = 0 and hence φ(t) = 0 for all t. Taking the real or imaginary part
  of v (at least one of which is nonzero) yields a nontrivial real linear
  relation ∑ cᵢ xᵢ = 0.
-/

import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Putnam1995A5

open Filter

/-- **Putnam 1995 A-5**: For `n ≥ 1`, any solution `x : Fin n → ℝ → ℝ` of
    `x' = A x` with positive entries `A i j > 0` satisfying `x i t → 0` as `t → ∞`
    is linearly dependent over `ℝ`. -/
theorem putnam_1995_A5 (n : ℕ) (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : ∀ i j, 0 < A i j)
    (x : Fin n → ℝ → ℝ)
    (hx_deriv : ∀ i t, HasDerivAt (x i) (∑ j, A i j * x j t) t)
    (hx_lim : ∀ i, Tendsto (x i) atTop (nhds 0)) :
    ¬ LinearIndependent ℝ x := by
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have htr_pos : 0 < A.trace := by
    rw [Matrix.trace]
    exact Finset.sum_pos (fun i _ => hA i i) Finset.univ_nonempty
  let AC : Matrix (Fin n) (Fin n) ℂ := A.map Complex.ofReal
  have htrC : AC.trace = (A.trace : ℂ) := by
    simp [AC, Matrix.trace, Matrix.diag]
  have hsum_roots : (AC.charpoly.roots.map Complex.re).sum = A.trace := by
    have h1 : AC.trace = AC.charpoly.roots.sum := Matrix.trace_eq_sum_roots_charpoly AC
    have h2 := congrArg Complex.re h1
    rw [htrC, Complex.ofReal_re] at h2
    simpa [AddMonoidHom.map_multiset_sum Complex.reAddGroupHom] using h2
  have hex_eig : ∃ lam ∈ AC.charpoly.roots, 0 < lam.re := by
    by_contra hno
    have hle : ∀ r ∈ AC.charpoly.roots.map Complex.re, r ≤ 0 := by
      intro r hr
      obtain ⟨lam, hlam, rfl⟩ := Multiset.mem_map.mp hr
      by_contra hgt
      exact hno ⟨lam, hlam, lt_of_not_ge hgt⟩
    have hsum_le : (AC.charpoly.roots.map Complex.re).sum ≤ 0 :=
      Multiset.sum_nonpos hle
    linarith
  rcases hex_eig with ⟨lam, hlam_mem, hlam_re⟩
  have hroot : Polynomial.IsRoot AC.charpoly lam := (Polynomial.mem_roots AC.charpoly_monic.ne_zero).mp hlam_mem
  have hspec : lam ∈ spectrum ℂ AC := Matrix.mem_spectrum_iff_isRoot_charpoly.mpr hroot
  have hspecT : lam ∈ spectrum ℂ ACᵀ := by rwa [Matrix.spectrum_transpose]
  have hrootT : Polynomial.IsRoot ACᵀ.charpoly lam := Matrix.mem_spectrum_iff_isRoot_charpoly.mp hspecT
  have hdet0 : (Matrix.scalar (Fin n) lam - ACᵀ).det = 0 := by
    rw [← Matrix.eval_charpoly]
    exact hrootT
  obtain ⟨v, hv_ne, hv_eq⟩ := (Matrix.exists_mulVec_eq_zero_iff).mpr hdet0
  have hv_eig : ∀ j : Fin n, ∑ i : Fin n, (A i j : ℂ) * v i = lam * v j := by
    intro j
    have hj := congrFun hv_eq j
    simp only [Matrix.sub_mulVec, Matrix.scalar_apply, Matrix.diagonal_mulVec_single,
      Pi.zero_apply, sub_eq_zero] at hj
    have hj' : lam * v j = (ACᵀ *ᵥ v) j := by
      simpa [Matrix.mulVec_diagonal] using hj
    rw [hj']
    simp [Matrix.mulVec, dotProduct, AC, Matrix.transpose_apply, mul_comm]
  let g : ℝ → ℂ := fun t => ∑ i : Fin n, v i * (x i t : ℂ)
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (lam * g t) t := by
    intro t
    have hterm : ∀ i : Fin n, HasDerivAt (fun s : ℝ => v i * (x i s : ℂ))
        (v i * ((∑ j, A i j * x j t : ℝ) : ℂ)) t := by
      intro i
      have hxc : HasDerivAt (fun s : ℝ => (x i s : ℂ)) ((∑ j, A i j * x j t : ℝ) : ℂ) t := by
        simpa using Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hx_deriv i t)
      exact hxc.const_mul (v i)
    have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun i _ => hterm i
    convert hsum using 1
    · ext s; rfl
    · calc
        lam * g t = ∑ j : Fin n, (lam * v j) * (x j t : ℂ) := by
              simp only [g, Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => by ring
        _ = ∑ j : Fin n, (∑ i : Fin n, (A i j : ℂ) * v i) * (x j t : ℂ) := by
              refine Finset.sum_congr rfl fun j _ => by rw [hv_eig j]
        _ = ∑ j : Fin n, ∑ i : Fin n, v i * ((A i j : ℂ) * (x j t : ℂ)) := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun i _ => by ring
        _ = ∑ i : Fin n, ∑ j : Fin n, v i * ((A i j : ℂ) * (x j t : ℂ)) := Finset.sum_comm
        _ = ∑ i : Fin n, v i * ((∑ j : Fin n, A i j * x j t : ℝ) : ℂ) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [← Finset.mul_sum]
              push_cast
              rfl
  let psi : ℝ → ℂ := fun t => Complex.exp (-lam * (t : ℂ)) * g t
  have hpsi_deriv : ∀ t : ℝ, HasDerivAt psi 0 t := by
    intro t
    have hlin : HasDerivAt (fun s : ℝ => -lam * (s : ℂ)) (-lam) t := by
      have hof : HasDerivAt (fun s : ℝ => (s : ℂ)) (1 : ℂ) t := by
        simpa using Complex.ofRealCLM.hasFDerivAt.hasDerivAt (x := t)
      simpa using hof.const_mul (-lam)
    have hexp : HasDerivAt (fun s : ℝ => Complex.exp (-lam * (s : ℂ)))
        (Complex.exp (-lam * (t : ℂ)) * (-lam)) t :=
      (Complex.hasDerivAt_exp (-lam * (t : ℂ))).comp t hlin
    have hmul := hexp.mul (hg_deriv t)
    convert hmul using 1
    ring
  have hpsi_const : ∀ t : ℝ, psi t = psi 0 := fun t =>
    is_const_of_deriv_eq_zero (fun s => (hpsi_deriv s).differentiableAt)
      (fun s => (hpsi_deriv s).deriv) t 0
  have hg_eq : ∀ t : ℝ, g t = g 0 * Complex.exp (lam * (t : ℂ)) := by
    intro t
    have h0 := hpsi_const t
    dsimp only [psi] at h0
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul] at h0
    calc
      g t = Complex.exp (lam * (t : ℂ)) * (Complex.exp (-lam * (t : ℂ)) * g t) := by
            rw [← mul_assoc, ← Complex.exp_add]
            have hz : lam * (t : ℂ) + -lam * (t : ℂ) = 0 := by ring
            rw [hz, Complex.exp_zero, one_mul]
      _ = Complex.exp (lam * (t : ℂ)) * g 0 := by rw [h0]
      _ = g 0 * Complex.exp (lam * (t : ℂ)) := mul_comm _ _
  have hg_lim : Tendsto g atTop (nhds 0) := by
    have hzero : (0 : ℂ) = ∑ i : Fin n, v i * ((0 : ℝ) : ℂ) := by simp
    rw [hzero]
    refine tendsto_finset_sum Finset.univ fun i _ => ?_
    have hxi : Tendsto (fun t => (x i t : ℂ)) atTop (nhds ((0 : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.continuousAt.tendsto.comp (hx_lim i)
    exact tendsto_const_nhds.mul hxi
  have hg0 : g 0 = 0 := by
    by_contra hne
    have hnorm_lim : Tendsto (fun t => ‖g t‖) atTop (nhds 0) := by
      simpa using hg_lim.norm
    have hnorm_eq : ∀ t : ℝ, ‖g t‖ = ‖g 0‖ * Real.exp (lam.re * t) := by
      intro t
      rw [hg_eq t, norm_mul, Complex.norm_exp]
      congr 2
      simp [Complex.mul_re]
    have htop : Tendsto (fun t : ℝ => ‖g t‖) atTop atTop := by
      simp_rw [hnorm_eq]
      have hpos0 : 0 < ‖g 0‖ := norm_pos_iff.mpr hne
      have hexp : Tendsto (fun t : ℝ => Real.exp (lam.re * t)) atTop atTop :=
        Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hlam_re)
      exact hexp.const_mul_atTop hpos0
    exact not_tendsto_atTop_of_tendsto_nhds hnorm_lim htop
  have hg_zero : ∀ t : ℝ, g t = 0 := by
    intro t
    rw [hg_eq t, hg0, zero_mul]
  rw [Fintype.linearIndependent_iff]
  intro hli
  by_cases hre_zero : (fun i => (v i).re) = 0
  · have him_ne : (fun i => (v i).im) ≠ 0 := by
      intro him_zero
      apply hv_ne
      ext i
      · exact congrFun hre_zero i
      · exact congrFun him_zero i
    have hcomb : ∑ i : Fin n, (v i).im • x i = 0 := by
      ext t
      have hgt := congrArg Complex.im (hg_zero t)
      simpa [g, Complex.mul_im] using hgt
    have him_all : ∀ i, (v i).im = 0 := hli (fun i => (v i).im) hcomb
    exact him_ne (funext him_all)
  · have hcomb : ∑ i : Fin n, (v i).re • x i = 0 := by
      ext t
      have hgt := congrArg Complex.re (hg_zero t)
      simpa [g, Complex.mul_re] using hgt
    have hre_all : ∀ i, (v i).re = 0 := hli (fun i => (v i).re) hcomb
    exact hre_zero (funext hre_all)

end Putnam1995A5
