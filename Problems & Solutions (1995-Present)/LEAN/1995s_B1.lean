/-
Putnam 1995, Problem B-1
========================

Problem (`Problems & Solutions (1995-Present)/TeX/1995.tex`, B--1):
  For a partition π of {1, 2, 3, 4, 5, 6, 7, 8, 9}, let π(x) be the number
  of elements in the part containing x. Prove that for any two partitions π
  and π', there are two distinct numbers x and y in {1, ..., 9} such that
  π(x) = π(y) and π'(x) = π'(y).

Solution (`Problems & Solutions (1995-Present)/TeX/1995s.tex`, B--1):
  For any partition π of a 9-element set, at most 3 distinct values of π(x)
  can occur (4 distinct part sizes would require total size at least
  1 + 2 + 3 + 4 = 10 > 9). If no distinct x, y had equal pairs (π(x), π'(x)),
  then x ↦ (π(x), π'(x)) would be injective on a 9-element set into a product
  of size at most 3 × 3 = 9, forcing π to take exactly 3 distinct values, each
  3 times. However, any value k occurs a multiple of k times (k * (# of parts
  of size k)), so k ∣ 3, giving k ∈ {1, 3} — at most 2 values, contradiction.
-/

import Mathlib.Order.Partition.Finpartition
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Push
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Choose

namespace Putnam1995B1

/-- Size of the part containing `x` in a partition `P` of `Finset.univ : Finset (Fin 9)`. -/
def partSize (P : Finpartition (Finset.univ : Finset (Fin 9))) (x : Fin 9) : ℕ :=
  (P.part x).card

lemma partSize_pos (P : Finpartition (Finset.univ : Finset (Fin 9))) (x : Fin 9) :
    0 < partSize P x :=
  Finset.card_pos.mpr ⟨x, P.mem_part (Finset.mem_univ x)⟩

lemma partSize_image_eq (P : Finpartition (Finset.univ : Finset (Fin 9))) :
    Finset.univ.image (partSize P) = P.parts.image Finset.card := by
  ext k
  simp only [Finset.mem_image, Finset.mem_univ, true_and, partSize]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨P.part x, P.part_mem.mpr (Finset.mem_univ x), rfl⟩
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨x, hx⟩ := P.nonempty_of_mem_parts hp
    exact ⟨x, congrArg Finset.card (P.part_eq_of_mem hp hx)⟩

lemma card_partSize_image_le_three (P : Finpartition (Finset.univ : Finset (Fin 9))) :
    (Finset.univ.image (partSize P)).card ≤ 3 := by
  by_contra hlt
  have hge4 : 4 ≤ (Finset.univ.image (partSize P)).card := by omega
  obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hge4
  have hS_pos : ∀ k ∈ S, 0 < k := by
    intro k hk
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp (hS_sub hk)
    exact partSize_pos P x
  have hsum_parts : ∑ p ∈ P.parts, p.card = 9 := by
    simpa using P.sum_card_parts
  have hS_parts_le : ∑ k ∈ S, k ≤ ∑ p ∈ P.parts, p.card := by
    have hinj : ∀ k ∈ S, ∃ p ∈ P.parts, p.card = k := by
      intro k hk
      have hk_img : k ∈ P.parts.image Finset.card := by
        rw [← partSize_image_eq]
        exact hS_sub hk
      exact Finset.mem_image.mp hk_img
    choose f hf_mem hf_card using hinj
    have hmap_sub : S.attach.image (fun k => f k.1 k.2) ⊆ P.parts := by
      intro p hp
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hp
      exact hf_mem k.1 k.2
    have hsum_le := Finset.sum_le_sum_of_subset (f := Finset.card) hmap_sub
    have hfinj : Function.Injective (fun k : {k // k ∈ S} => f k.1 k.2) := by
      intro a b hab
      have hcard : (f a.1 a.2).card = (f b.1 b.2).card := congrArg Finset.card hab
      rw [hf_card a.1 a.2, hf_card b.1 b.2] at hcard
      exact Subtype.ext hcard
    rw [Finset.sum_image (fun a _ b _ hab => hfinj hab)] at hsum_le
    have hsum_eq : ∑ k ∈ S.attach, (f k.1 k.2).card = ∑ k ∈ S, k := by
      calc
        ∑ k ∈ S.attach, (f k.1 k.2).card
          = ∑ k ∈ S.attach, k.1 := Finset.sum_congr rfl fun k _ => hf_card k.1 k.2
        _ = ∑ k ∈ S, k := Finset.sum_attach S (fun k => k)
    omega
  have hsum_ge10 : 10 ≤ ∑ k ∈ S, k := by
    obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, rfl⟩ := Finset.card_eq_four.mp hS_card
    have ha : 1 ≤ a := hS_pos a (by simp)
    have hb : 1 ≤ b := hS_pos b (by simp)
    have hc : 1 ≤ c := hS_pos c (by simp)
    have hd : 1 ≤ d := hS_pos d (by simp)
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, hab, hac, had, hbc, hbd,
      hcd, or_self, not_false_eq_true, Finset.sum_singleton]
    omega
  omega

lemma partSize_dvd_fiber_card (P : Finpartition (Finset.univ : Finset (Fin 9))) (k : ℕ) :
    k ∣ (Finset.univ.filter (fun x : Fin 9 => partSize P x = k)).card := by
  let Q : Finset (Finset (Fin 9)) := P.parts.filter (fun p => p.card = k)
  have hfiber : Finset.univ.filter (fun x : Fin 9 => partSize P x = k) = Q.biUnion id := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, id_eq, Q,
      partSize]
    constructor
    · intro hcard
      refine ⟨P.part x, ⟨P.part_mem.mpr (Finset.mem_univ x), hcard⟩,
        P.mem_part (Finset.mem_univ x)⟩
    · rintro ⟨p, ⟨hp, hcard⟩, hxp⟩
      rw [P.part_eq_of_mem hp hxp]
      exact hcard
  rw [hfiber, Finset.card_biUnion]
  · calc
      ∑ p ∈ Q, (id p).card = ∑ _p ∈ Q, k := by
        refine Finset.sum_congr rfl fun p hp => ?_
        exact (Finset.mem_filter.mp hp).2
      _ = Q.card * k := by simp
    exact dvd_mul_left k Q.card
  · intro p hp q hq hpq
    exact P.supIndep.pairwiseDisjoint (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hq).1 hpq

/-- **Putnam 1995 B-1**: For any two partitions `P₁, P₂` of `{0, ..., 8}` (a 9-element set),
    there exist distinct `x ≠ y` in the same part sizes under both partitions. -/
theorem putnam_1995_B1
    (P₁ P₂ : Finpartition (Finset.univ : Finset (Fin 9))) :
    ∃ x y : Fin 9, x ≠ y ∧ partSize P₁ x = partSize P₁ y ∧ partSize P₂ x = partSize P₂ y := by
  by_contra h
  push Not at h
  let f : Fin 9 → ℕ × ℕ := fun x => (partSize P₁ x, partSize P₂ x)
  have hf_inj : Function.Injective f := by
    intro x y hxy
    by_contra hne
    have hp := Prod.ext_iff.mp hxy
    exact h x y hne hp.1 hp.2
  let S₁ := Finset.univ.image (partSize P₁)
  let S₂ := Finset.univ.image (partSize P₂)
  have hS₁_le : S₁.card ≤ 3 := card_partSize_image_le_three P₁
  have hS₂_le : S₂.card ≤ 3 := card_partSize_image_le_three P₂
  have himg_sub : Finset.univ.image f ⊆ S₁ ×ˢ S₂ := by
    intro p hp
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hp
    exact Finset.mem_product.mpr
      ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _),
       Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  have hcard_img : (Finset.univ.image f).card = 9 := by
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
  have hcard_prod : (S₁ ×ˢ S₂).card ≤ 9 := by
    rw [Finset.card_product]
    nlinarith
  have hle_prod : (Finset.univ.image f).card ≤ (S₁ ×ˢ S₂).card := Finset.card_le_card himg_sub
  have hS₁_eq3 : S₁.card = 3 := by
    rw [Finset.card_product] at hcard_prod
    omega
  have hS₂_eq3 : S₂.card = 3 := by
    rw [Finset.card_product] at hcard_prod
    omega
  have himg_eq : Finset.univ.image f = S₁ ×ˢ S₂ :=
    Finset.eq_of_subset_of_card_le himg_sub (by omega)
  have hS₁_dvd3 : ∀ k ∈ S₁, k ∣ 3 := by
    intro k hk
    have hsum_fibers : ∑ m ∈ S₁, (Finset.univ.filter (fun x : Fin 9 => partSize P₁ x = m)).card = 9 := by
      have hcard_univ : (Finset.univ : Finset (Fin 9)).card = 9 := by simp
      rw [← hcard_univ]
      symm
      exact Finset.card_eq_sum_card_fiberwise fun x _ => Finset.mem_image_of_mem _ (Finset.mem_univ x)
    have hge_all : ∀ m ∈ S₁, 3 ≤ (Finset.univ.filter (fun x : Fin 9 => partSize P₁ x = m)).card := by
      intro m hm
      have hmap_sub : S₂.image (fun k' => (m, k')) ⊆ Finset.univ.image f := by
        intro p hp
        obtain ⟨k', hk', rfl⟩ := Finset.mem_image.mp hp
        rw [himg_eq]
        exact Finset.mem_product.mpr ⟨hm, hk'⟩
      have hinj2 : Function.Injective (fun k' : ℕ => (m, k')) := fun a b hab => (Prod.ext_iff.mp hab).2
      have hcard_pair : (S₂.image (fun k' => (m, k'))).card = 3 := by
        rw [Finset.card_image_of_injective _ hinj2, hS₂_eq3]
      have hfib_sub :
          (S₂.image (fun k' => (m, k'))) ⊆
            (Finset.univ.filter (fun x : Fin 9 => partSize P₁ x = m)).image f := by
        intro p hp
        have hp_img := hmap_sub hp
        obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hp_img
        obtain ⟨k', _, hmk'⟩ := Finset.mem_image.mp hp
        have hm1 : partSize P₁ x = m := (Prod.ext_iff.mp hmk').1.symm
        exact Finset.mem_image_of_mem f (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hm1⟩)
      have hle := Finset.card_le_card hfib_sub
      rw [Finset.card_image_of_injective _ hf_inj] at hle
      omega
    have hfib_eq3 : (Finset.univ.filter (fun x : Fin 9 => partSize P₁ x = k)).card = 3 := by
      have h1 := Finset.sum_le_sum (fun m hm => hge_all m (Finset.mem_of_mem_erase hm))
      rw [← Finset.add_sum_erase S₁ (fun m => (Finset.univ.filter (fun x : Fin 9 => partSize P₁ x = m)).card) hk] at hsum_fibers
      have herase : (S₁.erase k).card = 2 := by
        rw [Finset.card_erase_of_mem hk, hS₁_eq3]
      have h2 : ∑ _m ∈ S₁.erase k, 3 = 6 := by simp [herase]
      have hge_k := hge_all k hk
      omega
    rw [← hfib_eq3]
    exact partSize_dvd_fiber_card P₁ k
  have hS₁_sub13 : S₁ ⊆ {1, 3} := by
    intro k hk
    have hdvd := hS₁_dvd3 k hk
    have hle3 : k ≤ 3 := Nat.le_of_dvd (by decide) hdvd
    have hpos : 0 < k := by
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hk
      exact partSize_pos P₁ x
    have hcases : k = 1 ∨ k = 3 := by
      rcases (by omega : k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl
      · left; rfl
      · exfalso; revert hdvd; decide
      · right; rfl
    simpa [Finset.mem_insert, Finset.mem_singleton] using hcases
  have hle2 : S₁.card ≤ 2 := (Finset.card_le_card hS₁_sub13).trans (by decide)
  omega

end Putnam1995B1
