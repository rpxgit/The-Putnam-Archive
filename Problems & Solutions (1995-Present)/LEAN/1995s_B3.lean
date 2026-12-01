/-
Putnam 1995, Problem B-3
========================

Problem (`Problems & Solutions (1995-Present)/TeX/1995.tex`, B--3):
  To each positive integer with n² decimal digits, we associate the determinant
  of the matrix obtained by writing the digits in order across the rows.
  Find, as a function of n, the sum of all the determinants associated with
  n²-digit integers (leading digits assumed nonzero).

Solution (`Problems & Solutions (1995-Present)/TeX/1995s.tex`, B--3):
  • For n = 1, the sum is 1 + 2 + ... + 9 = 45.
  • For n = 2, summing row-wise gives first-row sum (450, 405) and second-row
    sum (450, 450), so the sum of determinants is 450·450 - 405·450 = 20250.
  • For n ≥ 3, swapping rows 2 and 3 (indices 1 and 2) is an involution on the
    set of valid digit matrices that negates every determinant, so the sum is 0.
-/

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace Putnam1995B3

/-- Allowed digits at position `(i, j)` of an `n × n` digit matrix
    (entry `(0, 0)` is `1..9`, all other entries are `0..9`). -/
def validEntry (n : ℕ) (i j : Fin n) : Finset ℤ :=
  if i.val = 0 ∧ j.val = 0 then Finset.Icc 1 9 else Finset.Icc 0 9

/-- Valid `i`-th rows for an `n × n` digit matrix. -/
def validRow (n : ℕ) (i : Fin n) : Finset (Fin n → ℤ) :=
  Fintype.piFinset (fun j => validEntry n i j)

/-- Set of all valid `n × n` digit matrices (corresponding to `n²`-digit positive integers). -/
def validMatrices (n : ℕ) : Finset (Matrix (Fin n) (Fin n) ℤ) :=
  Fintype.piFinset (validRow n)

/-- Expected answer as a function of `n ≥ 1`:
    `45` for `n = 1`, `20250` for `n = 2`, and `0` for `n ≥ 3`. -/
def detSumAnswer : ℕ → ℤ
  | 1 => 45
  | 2 => 20250
  | _ => 0

private lemma sum_validMatrices_one :
    ∑ M ∈ validMatrices 1, M.det = 45 := by
  have hbij :
      ∑ M ∈ validMatrices 1, M.det =
        ∑ d ∈ Finset.Icc (1 : ℤ) 9, d := by
    refine Finset.sum_bij (fun M _ => M 0 0) ?_ ?_ ?_ ?_
    · intro M hM
      rw [validMatrices, Fintype.mem_piFinset] at hM
      have h0 := hM 0
      rw [validRow, Fintype.mem_piFinset] at h0
      simpa [validEntry] using h0 0
    · intro M₁ _ M₂ _ h
      ext i j
      fin_cases i; fin_cases j
      exact h
    · intro d hd
      refine ⟨Matrix.of (fun _ _ => d), ?_, rfl⟩
      rw [validMatrices, Fintype.mem_piFinset]
      intro i
      rw [validRow, Fintype.mem_piFinset]
      intro j
      fin_cases i; fin_cases j
      simpa [validEntry] using hd
    · intro M _
      simp [Matrix.det_unique]
  rw [hbij]
  decide

private lemma sum_Icc_1_9 : ∑ x ∈ Finset.Icc (1 : ℤ) 9, x = 45 := by decide
private lemma sum_Icc_0_9 : ∑ x ∈ Finset.Icc (0 : ℤ) 9, x = 45 := by decide
private lemma card_Icc_1_9 : #(Finset.Icc (1 : ℤ) 9) = 9 := by decide
private lemma card_Icc_0_9 : #(Finset.Icc (0 : ℤ) 9) = 10 := by decide

private lemma sum_validRow_two (i : Fin 2) (f : (Fin 2 → ℤ) → ℤ) :
    ∑ r ∈ validRow 2 i, f r =
      ∑ a ∈ validEntry 2 i 0, ∑ b ∈ validEntry 2 i 1, f ![a, b] := by
  have hbij :
      ∑ r ∈ validRow 2 i, f r =
        ∑ p ∈ validEntry 2 i 0 ×ˢ validEntry 2 i 1, f ![p.1, p.2] := by
    refine Finset.sum_bij (fun r _ => (r 0, r 1)) ?_ ?_ ?_ ?_
    · intro r hr
      rw [validRow, Fintype.mem_piFinset] at hr
      exact Finset.mem_product.mpr ⟨hr 0, hr 1⟩
    · intro r₁ _ r₂ _ h
      have hp := Prod.ext_iff.mp h
      ext j
      fin_cases j
      · exact hp.1
      · exact hp.2
    · intro p hp
      rw [Finset.mem_product] at hp
      refine ⟨![p.1, p.2], ?_, rfl⟩
      rw [validRow, Fintype.mem_piFinset]
      intro j
      fin_cases j
      · exact hp.1
      · exact hp.2
    · intro r _
      have hr : ![r 0, r 1] = r := by
        ext j
        fin_cases j <;> rfl
      rw [hr]
  rw [hbij, Finset.sum_product]

private lemma sum_validMatrices_two :
    ∑ M ∈ validMatrices 2, M.det = 20250 := by
  have hbij :
      ∑ M ∈ validMatrices 2, M.det =
        ∑ r₀ ∈ validRow 2 0, ∑ r₁ ∈ validRow 2 1, (Matrix.of ![r₀, r₁]).det := by
    have hprod :
        ∑ M ∈ validMatrices 2, M.det =
          ∑ p ∈ validRow 2 0 ×ˢ validRow 2 1, (Matrix.of ![p.1, p.2]).det := by
      refine Finset.sum_bij (fun M _ => (M 0, M 1)) ?_ ?_ ?_ ?_
      · intro M hM
        rw [validMatrices, Fintype.mem_piFinset] at hM
        exact Finset.mem_product.mpr ⟨hM 0, hM 1⟩
      · intro M₁ _ M₂ _ h
        have hp := Prod.ext_iff.mp h
        ext i j
        fin_cases i
        · exact congrFun hp.1 j
        · exact congrFun hp.2 j
      · intro p hp
        rw [Finset.mem_product] at hp
        refine ⟨Matrix.of ![p.1, p.2], ?_, rfl⟩
        rw [validMatrices, Fintype.mem_piFinset]
        intro i
        fin_cases i
        · exact hp.1
        · exact hp.2
      · intro M _
        have hM : Matrix.of ![M 0, M 1] = M := by
          ext i j
          fin_cases i <;> rfl
        rw [hM]
    rw [hprod, Finset.sum_product]
  rw [hbij]
  have hdet : ∀ r₀ r₁ : Fin 2 → ℤ, (Matrix.of ![r₀, r₁]).det = r₀ 0 * r₁ 1 - r₀ 1 * r₁ 0 := by
    intro r₀ r₁
    simp [Matrix.det_fin_two]
  simp_rw [hdet, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  have hr₀0 : ∑ r₀ ∈ validRow 2 0, r₀ 0 = 450 := by
    rw [sum_validRow_two]
    simp [validEntry, sum_Icc_1_9, card_Icc_0_9]
  have hr₀1 : ∑ r₀ ∈ validRow 2 0, r₀ 1 = 405 := by
    rw [sum_validRow_two]
    simp [validEntry, sum_Icc_0_9, card_Icc_1_9]
  have hr₁0 : ∑ r₁ ∈ validRow 2 1, r₁ 0 = 450 := by
    rw [sum_validRow_two]
    simp [validEntry, sum_Icc_0_9, card_Icc_0_9]
  have hr₁1 : ∑ r₁ ∈ validRow 2 1, r₁ 1 = 450 := by
    rw [sum_validRow_two]
    simp [validEntry, sum_Icc_0_9, card_Icc_0_9]
  rw [hr₀0, hr₀1, hr₁0, hr₁1]
  norm_num

private lemma sum_validMatrices_ge_three (n : ℕ) (hn : 3 ≤ n) :
    ∑ M ∈ validMatrices n, M.det = 0 := by
  let i₁ : Fin n := ⟨1, by omega⟩
  let i₂ : Fin n := ⟨2, by omega⟩
  have h12 : i₁ ≠ i₂ := by
    intro h
    have := congrArg Fin.val h
    omega
  have h10 : i₁.val ≠ 0 := by decide
  have h20 : i₂.val ≠ 0 := by decide
  let σ : Equiv.Perm (Fin n) := Equiv.swap i₁ i₂
  have hσ_valid : ∀ i j : Fin n, validEntry n (σ i) j = validEntry n i j := by
    intro i j
    dsimp only [validEntry]
    have h0 : (σ i).val = 0 ↔ i.val = 0 := by
      by_cases hi1 : i = i₁
      · subst hi1
        simp [σ, h10, h20]
      · by_cases hi2 : i = i₂
        · subst hi2
          simp [σ, h10, h20]
        · have hfix : σ i = i := Equiv.swap_apply_of_ne_of_ne hi1 hi2
          rw [hfix]
    simp [h0]
  let swapRows : Matrix (Fin n) (Fin n) ℤ → Matrix (Fin n) (Fin n) ℤ :=
    fun M => M.submatrix σ id
  have hswap_mem : ∀ M ∈ validMatrices n, swapRows M ∈ validMatrices n := by
    intro M hM
    rw [validMatrices, Fintype.mem_piFinset] at hM ⊢
    intro i
    rw [validRow, Fintype.mem_piFinset]
    intro j
    have hMi := hM (σ i)
    rw [validRow, Fintype.mem_piFinset] at hMi
    simpa [swapRows, hσ_valid] using hMi j
  have hswap_inj : ∀ M₁ ∈ validMatrices n, ∀ M₂ ∈ validMatrices n,
      swapRows M₁ = swapRows M₂ → M₁ = M₂ := by
    intro M₁ _ M₂ _ h
    ext i j
    have hij := congrFun (congrFun h (σ i)) j
    simpa [swapRows, σ] using hij
  have hswap_surj : ∀ M ∈ validMatrices n, ∃ M' ∈ validMatrices n, swapRows M' = M := by
    intro M hM
    refine ⟨swapRows M, hswap_mem M hM, ?_⟩
    ext i j
    simp [swapRows, σ]
  have hsum_neg :
      ∑ M ∈ validMatrices n, M.det = ∑ M ∈ validMatrices n, (-M.det) := by
    refine Finset.sum_bij (fun M _ => swapRows M) hswap_mem hswap_inj hswap_surj ?_
    intro M _
    have hdet : (swapRows M).det = (Equiv.Perm.sign σ : ℤ) * M.det :=
      Matrix.det_permute σ M
    have hsign : Equiv.Perm.sign σ = -1 := Equiv.Perm.sign_swap h12
    rw [hdet, hsign]
    ring
  rw [Finset.sum_neg_distrib] at hsum_neg
  omega

/-- **Putnam 1995 B-3**: For every `n ≥ 1`, the sum of determinants of all
    `n × n` digit matrices corresponding to `n²`-digit positive integers is
    `45` for `n = 1`, `20250` for `n = 2`, and `0` for `n ≥ 3`. -/
theorem putnam_1995_B3 (n : ℕ) (hn : 1 ≤ n) :
    ∑ M ∈ validMatrices n, M.det = detSumAnswer n := by
  match n with
  | 0 => omega
  | 1 => exact sum_validMatrices_one
  | 2 => exact sum_validMatrices_two
  | n + 3 => exact sum_validMatrices_ge_three (n + 3) (by omega)

end Putnam1995B3
