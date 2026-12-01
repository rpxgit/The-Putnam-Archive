/-
Putnam 1995, Problem A-1
========================

Problem (`Problems & Solutions (1995-Present)/TeX/1995.tex`, A--1):
  Let S be a set of real numbers which is closed under multiplication (that is,
  if a and b are in S, then so is ab). Let T and U be disjoint subsets of S
  whose union is S. Given that the product of any three (not necessarily
  distinct) elements of T is in T and that the product of any three elements of
  U is in U, show that at least one of the two subsets T, U is closed under
  multiplication.

Solution (`Problems & Solutions (1995-Present)/TeX/1995s.tex`, A--1):
  Suppose on the contrary that there exist t₁, t₂ ∈ T with t₁ * t₂ ∈ U and
  u₁, u₂ ∈ U with u₁ * u₂ ∈ T. Then (t₁ * t₂) * u₁ * u₂ ∈ U (product of three
  elements of U) while t₁ * t₂ * (u₁ * u₂) ∈ T (product of three elements of T),
  contradiction.
-/

import Mathlib.Basic.Real.Basic

namespace Putnam1995A1

/-- **Putnam 1995 A-1**: Under the given hypotheses on `S, T, U ⊆ ℝ`,
    at least one of `T` or `U` is closed under multiplication. -/
theorem putnam_1995_A1
    (S T U : Set ℝ)
    (hS_mul : ∀ a ∈ S, ∀ b ∈ S, a * b ∈ S)
    (h_disj : Disjoint T U)
    (h_union : T ∪ U = S)
    (hT3 : ∀ a ∈ T, ∀ b ∈ T, ∀ c ∈ T, a * b * c ∈ T)
    (hU3 : ∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, a * b * c ∈ U) :
    (∀ a ∈ T, ∀ b ∈ T, a * b ∈ T) ∨ (∀ a ∈ U, ∀ b ∈ U, a * b ∈ U) := by
  by_contra h
  push Not at h
  rcases h with ⟨⟨t₁, ht₁, t₂, ht₂, ht_not⟩, ⟨u₁, hu₁, u₂, hu₂, hu_not⟩⟩
  have hT_sub : T ⊆ S := h_union ▸ Set.subset_union_left
  have hU_sub : U ⊆ S := h_union ▸ Set.subset_union_right
  have ht₁₂_S : t₁ * t₂ ∈ S := hS_mul t₁ (hT_sub ht₁) t₂ (hT_sub ht₂)
  have hu₁₂_S : u₁ * u₂ ∈ S := hS_mul u₁ (hU_sub hu₁) u₂ (hU_sub hu₂)
  have ht₁₂_U : t₁ * t₂ ∈ U := by
    rw [← h_union] at ht₁₂_S
    exact ht₁₂_S.resolve_left ht_not
  have hu₁₂_T : u₁ * u₂ ∈ T := by
    rw [← h_union] at hu₁₂_S
    exact hu₁₂_S.resolve_right hu_not
  have h_in_U : (t₁ * t₂) * u₁ * u₂ ∈ U := hU3 (t₁ * t₂) ht₁₂_U u₁ hu₁ u₂ hu₂
  have h_in_T : (t₁ * t₂) * u₁ * u₂ ∈ T := by
    rw [mul_assoc (t₁ * t₂) u₁ u₂]
    exact hT3 t₁ ht₁ t₂ ht₂ (u₁ * u₂) hu₁₂_T
  exact Set.disjoint_left.mp h_disj h_in_T h_in_U

end Putnam1995A1
