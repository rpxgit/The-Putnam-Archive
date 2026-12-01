/-
Putnam 1995, Problem A-4
========================

Problem (`Problems & Solutions (1995-Present)/TeX/1995.tex`, A--4):
  Suppose we have a necklace of n beads. Each bead is labeled with an integer
  and the sum of all these labels is n - 1. Prove that we can cut the necklace
  to form a string whose consecutive labels x₁, x₂, ..., xₙ satisfy
    ∑_{i=1}^k xᵢ ≤ k - 1   for k = 1, 2, ..., n.

Solution (`Problems & Solutions (1995-Present)/TeX/1995s.tex`, A--4):
  Let s_k = x₁ + ... + x_k - k(n - 1)/n, so that s_n = s_0 = 0. Choosing an
  index i₀ maximizing s_{i₀} and cutting after bead i₀ makes every prefix sum
  of the shifted sequence satisfy s' ≤ 0, i.e., x'₁ + ... + x'_k ≤ k(n - 1)/n.
  Since the left-hand side is an integer and k(n - 1)/n < k for 1 ≤ k ≤ n
  (or rather n * sum ≤ k*(n-1) < k*n, Wait: when k=n, sum = n-1 ≤ n-1; for any
  1 ≤ k ≤ n, sum ≤ k - 1 because n * sum ≤ k*(n-1) ≤ k*n - 1, wait: for k=n
  n*(n-1) = n*n - n < n*n! In fact for 1 ≤ k ≤ n, k*(n-1) = k*n - k ≤ k*n - 1,
  so n * sum < k * n, hence sum < k, i.e., sum ≤ k - 1!).
-/

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push

namespace Putnam1995A4

/-- **Putnam 1995 A-4**: Given `n ≥ 1` integers on a cycle summing to `n - 1`,
    there is a starting index `r : Fin n` such that every non-empty cyclic
    prefix of length `k ≤ n` has sum at most `k - 1`. -/
theorem putnam_1995_A4 (n : ℕ) (hn : 0 < n) (x : Fin n → ℤ)
    (hsum : ∑ i : Fin n, x i = (n : ℤ) - 1) :
    ∃ r : Fin n, ∀ k : ℕ, 1 ≤ k → k ≤ n →
      ∑ j ∈ Finset.range k, x ⟨(r.val + j) % n, Nat.mod_lt _ hn⟩ ≤ (k : ℤ) - 1 := by
  let y : Fin n → ℤ := fun i => (n : ℤ) * x i - ((n : ℤ) - 1)
  have hy_sum : ∑ i : Fin n, y i = 0 := by
    simp only [y, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  let pref : ℕ → ℤ := fun t =>
    ∑ j ∈ Finset.range t, y ⟨j % n, Nat.mod_lt _ hn⟩
  have hpref_n : pref n = 0 := by
    have hbij : pref n = ∑ i : Fin n, y i := by
      dsimp only [pref]
      rw [← Fin.sum_univ_eq_sum_range (fun i : Fin n => y i)]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [Nat.mod_eq_of_lt i.isLt]
    rw [hbij, hy_sum]
  have hpref_add_n : ∀ t : ℕ, pref (t + n) = pref t := by
    intro t
    dsimp only [pref]
    rw [Finset.sum_range_add]
    have hshift :
        ∑ j ∈ Finset.range n, y ⟨(t + j) % n, Nat.mod_lt _ hn⟩ = ∑ i : Fin n, y i := by
      let f : Fin n → Fin n := fun j => ⟨(t + j.val) % n, Nat.mod_lt _ hn⟩
      have hf_inj : Function.Injective f := by
        intro a b hab
        have hmod : (t + a.val) % n = (t + b.val) % n := congrArg Fin.val hab
        have hmod2 : (t % n + a.val) % n = (t % n + b.val) % n := by
          simpa [Nat.add_mod, Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt] using hmod
        ext
        omega
      have hf_bij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, rfl⟩
      rw [← Fin.sum_univ_eq_sum_range (fun j : Fin n => y ⟨(t + j.val) % n, Nat.mod_lt _ hn⟩)]
      exact Fintype.sum_bijective f hf_bij _ _ fun j => rfl
    rw [hshift, hy_sum, add_zero]
  obtain ⟨r, _, hr_max⟩ :=
    Finset.exists_max_image Finset.univ (fun i : Fin n => pref i.val) Finset.univ_nonempty
  refine ⟨r, fun k hk1 hkn => ?_⟩
  have hdiff : pref (r.val + k) ≤ pref r.val := by
    by_cases hlt : r.val + k < n
    · exact hr_max ⟨r.val + k, hlt⟩ (Finset.mem_univ _)
    · have hge : n ≤ r.val + k := Nat.le_of_not_lt hlt
      have hm_lt : r.val + k - n < n := by omega
      have heq : r.val + k = (r.val + k - n) + n := by omega
      rw [heq, hpref_add_n]
      exact hr_max ⟨r.val + k - n, hm_lt⟩ (Finset.mem_univ _)
  have hsplit :
      pref (r.val + k) - pref r.val =
        ∑ j ∈ Finset.range k, y ⟨(r.val + j) % n, Nat.mod_lt _ hn⟩ := by
    dsimp only [pref]
    rw [Finset.sum_range_add]
    ring
  have hsum_y_le :
      ∑ j ∈ Finset.range k, y ⟨(r.val + j) % n, Nat.mod_lt _ hn⟩ ≤ 0 := by
    linarith [hdiff, hsplit]
  have hexpand :
      ∑ j ∈ Finset.range k, y ⟨(r.val + j) % n, Nat.mod_lt _ hn⟩ =
        (n : ℤ) * (∑ j ∈ Finset.range k, x ⟨(r.val + j) % n, Nat.mod_lt _ hn⟩) -
          (k : ℤ) * ((n : ℤ) - 1) := by
    simp only [y, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul]
    ring
  rw [hexpand] at hsum_y_le
  have hn_pos : (0 : ℤ) < n := Int.natCast_pos.mpr hn
  have hlt_kn :
      (n : ℤ) * (∑ j ∈ Finset.range k, x ⟨(r.val + j) % n, Nat.mod_lt _ hn⟩) <
        (n : ℤ) * (k : ℤ) := by
    have hk_pos : (1 : ℤ) ≤ k := by exact_mod_cast hk1
    nlinarith
  have hlt_sum :
      ∑ j ∈ Finset.range k, x ⟨(r.val + j) % n, Nat.mod_lt _ hn⟩ < (k : ℤ) := by
    nlinarith
  omega

end Putnam1995A4
