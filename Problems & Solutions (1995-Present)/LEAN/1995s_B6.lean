/-
Putnam 1995, Problem B-6
========================

Problem (`Problems & Solutions (1995-Present)/TeX/1995.tex`, B--6):
  For a positive real number α, define
    S(α) = { ⌊n α⌋ : n = 1, 2, 3, ... }.
  Prove that {1, 2, 3, ...} cannot be expressed as the disjoint union of
  three sets S(α), S(β), and S(γ).

Proof:
  1. Each of α, β, γ must be > 1 (if α ≤ 1, S(α) = {1, 2, ...}, leaving no room
     for the non-empty set S(β)).
  2. For α > 1 and any N ≥ 0, S(α) ∩ {1, ..., N} has ⌈(N + 1)/α⌉ - 1 elements.
     Hence for all n ≥ 1,
       ⌈n/α⌉ + ⌈n/β⌉ + ⌈n/γ⌉ = n + 2.
  3. Using ⌈x⌉ - x = Int.fract (-x) ∈ [0, 1) and dividing by n → ∞ yields
     1/α + 1/β + 1/γ = 1, and substituting back gives
       Int.fract (-n/α) + Int.fract (-n/β) + Int.fract (-n/γ) = 2  (∀ n ≥ 1).
  4. None of 1/α, 1/β, 1/γ can be rational (if 1/α = p/q, taking n = q gives
     Int.fract (-q/α) = 0, forcing Int.fract (-q/β) + Int.fract (-q/γ) = 2,
     impossible since each fractional part is < 1). Thus all three are
     irrational, and Int.fract (-n/α) = 1 - Int.fract (n/α), so
       Int.fract (n/α) + Int.fract (n/β) + Int.fract (n/γ) = 1  (∀ n ≥ 1).
  5. By 1D Kronecker density (`AddCircle.denseRange_zsmul_coe_iff`), for any
     irrational r, we can pick d ≥ 1 such that d·r is within δ ∈ (0, 1/12) of
     an integer. Partitioning {1, ..., N} into residue classes mod d and blocks
     of length L = ⌊1/δ⌋ ≥ 12 shows that the Cesàro average
     (1/N) ∑_{n=1}^N Int.fract (n·r) > 1/3 for all sufficiently large N.
  6. Applying this to 1/α, 1/β, 1/γ and taking N large contradicts
     ∑_{n=1}^N (Int.fract (n/α) + Int.fract (n/β) + Int.fract (n/γ)) = N.
-/

import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

namespace Putnam1995B6

/-- The Beatty sequence `S(α) = { ⌊n α⌋ : n ≥ 1 } ⊆ {1, 2, ...}`. -/
def beattySet (α : ℝ) : Set ℕ :=
  { m : ℕ | 0 < m ∧ ∃ n : ℕ, 0 < n ∧ (m : ℤ) = ⌊(n : ℝ) * α⌋ }

lemma beattySet_nonempty {α : ℝ} (hα : 0 < α) : ∃ m, m ∈ beattySet α := by
  let n : ℕ := Nat.ceil (1 / α)
  have hn_pos : 0 < n := Nat.ceil_pos.mpr (by positivity)
  have hn_ge : 1 / α ≤ (n : ℝ) := Nat.le_ceil _
  have hprod : 1 ≤ (n : ℝ) * α := by
    calc
      (1 : ℝ) = (1 / α) * α := by field_simp [hα.ne']
      _ ≤ (n : ℝ) * α := mul_le_mul_of_nonneg_right hn_ge hα.le
  have hfl_ge : (1 : ℤ) ≤ ⌊(n : ℝ) * α⌋ := Int.le_floor.mpr (by exact_mod_cast hprod)
  refine ⟨Int.toNat ⌊(n : ℝ) * α⌋, ?_, n, hn_pos, ?_⟩
  · omega
  · omega

lemma beattySet_eq_univ_of_le_one {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    ∀ m : ℕ, 0 < m → m ∈ beattySet α := by
  intro m hm
  let n : ℕ := Nat.ceil ((m : ℝ) / α)
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hn_pos : 0 < n := Nat.ceil_pos.mpr (by positivity)
  have hn_ge : (m : ℝ) / α ≤ (n : ℝ) := Nat.le_ceil _
  have hn_lt : (n : ℝ) < (m : ℝ) / α + 1 := Nat.ceil_lt_add_one (by positivity)
  have hlo : (m : ℝ) ≤ (n : ℝ) * α := by
    calc
      (m : ℝ) = ((m : ℝ) / α) * α := by field_simp [hα0.ne']
      _ ≤ (n : ℝ) * α := mul_le_mul_of_nonneg_right hn_ge hα0.le
  have hhi : (n : ℝ) * α < (m : ℝ) + 1 := by
    calc
      (n : ℝ) * α < ((m : ℝ) / α + 1) * α := mul_lt_mul_of_pos_right hn_lt hα0
      _ = (m : ℝ) + α := by field_simp [hα0.ne']
      _ ≤ (m : ℝ) + 1 := by linarith
  refine ⟨hm, n, hn_pos, ?_⟩
  symm
  exact Int.floor_eq_iff.mpr ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩

lemma card_beattySet_Icc {α : ℝ} (hα : 1 < α) (N : ℕ) :
    ((Finset.Icc 1 N).filter (fun m => m ∈ beattySet α)).card =
      (Int.ceil (((N + 1 : ℕ) : ℝ) / α) - 1).toNat := by
  let K : ℕ := (Int.ceil (((N + 1 : ℕ) : ℝ) / α) - 1).toNat
  have hα0 : 0 < α := by linarith
  have hceil_ge1 : (1 : ℤ) ≤ Int.ceil (((N + 1 : ℕ) : ℝ) / α) := by
    rw [Int.one_le_ceil_iff]
    positivity
  have hK_coe : (K : ℤ) = Int.ceil (((N + 1 : ℕ) : ℝ) / α) - 1 := by omega
  have hbij :
      (Finset.Icc 1 N).filter (fun m => m ∈ beattySet α) =
        (Finset.Icc 1 K).image (fun n => Int.toNat ⌊(n : ℝ) * α⌋) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, beattySet]
    constructor
    · rintro ⟨⟨hm1, hmN⟩, _, n, hn1, hmn⟩
      have hna_lt : (n : ℝ) * α < ((N + 1 : ℕ) : ℝ) := by
        have hfl_lt : (n : ℝ) * α < (⌊(n : ℝ) * α⌋ : ℝ) + 1 := Int.lt_floor_add_one _
        have hm_le : (m : ℝ) ≤ N := by exact_mod_cast hmN
        rw [← hmn] at hfl_lt
        push_cast at hfl_lt ⊢
        linarith
      have hn_lt_div : (n : ℝ) < ((N + 1 : ℕ) : ℝ) / α := (lt_div_iff₀ hα0).mpr hna_lt
      have hn_lt_ceil : (n : ℤ) < Int.ceil (((N + 1 : ℕ) : ℝ) / α) :=
        Int.lt_ceil.mpr (by exact_mod_cast hn_lt_div)
      have hnK : n ≤ K := by omega
      refine ⟨n, ⟨hn1, hnK⟩, ?_⟩
      omega
    · rintro ⟨n, ⟨hn1, hnK⟩, rfl⟩
      have hn_pos : (1 : ℝ) ≤ n := by exact_mod_cast hn1
      have hna_ge1 : 1 ≤ (n : ℝ) * α := by nlinarith
      have hfl_ge1 : (1 : ℤ) ≤ ⌊(n : ℝ) * α⌋ := Int.le_floor.mpr (by exact_mod_cast hna_ge1)
      have hn_lt_ceil : (n : ℤ) < Int.ceil (((N + 1 : ℕ) : ℝ) / α) := by omega
      have hn_lt_div : (n : ℝ) < ((N + 1 : ℕ) : ℝ) / α := Int.lt_ceil.mp hn_lt_ceil
      have hna_lt : (n : ℝ) * α < ((N + 1 : ℕ) : ℝ) := (lt_div_iff₀ hα0).mp hn_lt_div
      have hfl_lt : (⌊(n : ℝ) * α⌋ : ℝ) < ((N + 1 : ℕ) : ℝ) :=
        (Int.floor_le _).trans_lt hna_lt
      have hfl_leN : ⌊(n : ℝ) * α⌋ ≤ N := by
        have hlt : ⌊(n : ℝ) * α⌋ < (N + 1 : ℤ) := by exact_mod_cast hfl_lt
        omega
      refine ⟨⟨by omega, by omega⟩, by omega, n, hn1, by omega⟩
  rw [hbij, Finset.card_image_of_injOn]
  · simp [Nat.card_Icc]
  · intro a ha b hb hab
    simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb
    by_contra hne
    wlog hlt : a < b generalizing a b
    · exact this hb ha hab.symm (Ne.symm hne) (by omega)
    have hstep : (a : ℝ) * α + 1 < (b : ℝ) * α := by
      have hab1 : (a : ℝ) + 1 ≤ b := by exact_mod_cast (by omega : a + 1 ≤ b)
      nlinarith
    have hfl_lt : ⌊(a : ℝ) * α⌋ < ⌊(b : ℝ) * α⌋ := by
      have h1 : (⌊(a : ℝ) * α⌋ : ℝ) + 1 < (b : ℝ) * α := by linarith [Int.floor_le ((a : ℝ) * α)]
      have h2 : (⌊(a : ℝ) * α⌋ + 1 : ℤ) ≤ ⌊(b : ℝ) * α⌋ := Int.le_floor.mpr (by exact_mod_cast h1)
      omega
    have ha_pos : (1 : ℤ) ≤ ⌊(a : ℝ) * α⌋ := Int.le_floor.mpr (by
      have : (1 : ℝ) ≤ a := by exact_mod_cast ha.1
      nlinarith)
    omega

lemma ceil_sub_self_eq_fract_neg (x : ℝ) :
    (Int.ceil x : ℝ) - x = Int.fract (-x) := by
  rw [Int.ceil_eq_neg_floor_neg, Int.fract]
  push_cast
  ring

lemma fract_neg_of_irrational {r : ℝ} (hr : Irrational r) {n : ℕ} (hn : 0 < n) :
    Int.fract (-((n : ℝ) * r)) = 1 - Int.fract ((n : ℝ) * r) := by
  have hnot : ∀ k : ℤ, (n : ℝ) * r ≠ k := by
    intro k hk
    apply hr
    refine ⟨k / n, ?_⟩
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    push_cast
    field_simp [hn0]
    linarith
  have hfloor : ⌊-((n : ℝ) * r)⌋ = -⌊(n : ℝ) * r⌋ - 1 := by
    have hge : (⌊(n : ℝ) * r⌋ : ℝ) < (n : ℝ) * r := by
      refine lt_of_le_of_ne (Int.floor_le _) ?_
      exact (hnot ⌊(n : ℝ) * r⌋).symm
    have hlt : (n : ℝ) * r < (⌊(n : ℝ) * r⌋ : ℝ) + 1 := Int.lt_floor_add_one _
    rw [Int.floor_eq_iff]
    push_cast
    constructor <;> linarith
  rw [Int.fract, Int.fract, hfloor]
  push_cast
  ring

private lemma block_fract_pos_step (y₀ δ : ℝ) (L : ℕ) (hy₀ : 0 ≤ y₀) (hy₁ : y₀ < 1)
    (hδ0 : 0 < δ) (hL_le : (L : ℝ) * δ ≤ 1) :
    δ * ((L : ℝ) * ((L : ℝ) - 1) / 2) ≤ ∑ j ∈ Finset.range L, Int.fract (y₀ + (j : ℝ) * δ) := by
  let P : ℕ → Prop := fun j => 1 ≤ y₀ + (j : ℝ) * δ
  haveI : DecidablePred P := fun j => Classical.propDecidable (P j)
  by_cases hex : ∃ j ∈ Finset.range L, P j
  · let j₀ := Nat.find hex
    have hj₀_spec : j₀ ∈ Finset.range L ∧ P j₀ := Nat.find_spec hex
    have hj₀_lt : j₀ < L := Finset.mem_range.mp hj₀_spec.1
    have hj₀_ge1 : 1 ≤ y₀ + (j₀ : ℝ) * δ := hj₀_spec.2
    have hj₀_pos : 0 < j₀ := by
      by_contra h0
      have : j₀ = 0 := by omega
      subst this
      simp only [Nat.cast_zero, zero_mul, add_zero, P] at hj₀_ge1
      linarith
    have hbelow : ∀ j < j₀, y₀ + (j : ℝ) * δ < 1 := by
      intro j hj
      by_contra hge
      have hj_mem : j ∈ Finset.range L := Finset.mem_range.mpr (lt_trans hj hj₀_lt)
      exact Nat.find_min hex hj ⟨hj_mem, not_lt.mp hge⟩
    have hj₀_lt2 : y₀ + (j₀ : ℝ) * δ < 2 := by
      have hprev := hbelow (j₀ - 1) (by omega)
      have hj1 : ((j₀ - 1 : ℕ) : ℝ) + 1 = j₀ := by exact_mod_cast (by omega : j₀ - 1 + 1 = j₀)
      have hL1 : δ < 1 := by
        rcases eq_or_ne L 0 with rfl | hL0
        · omega
        · have hLge1 : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
          nlinarith
      nlinarith
    have h_all_lt2 : ∀ j ∈ Finset.range L, y₀ + (j : ℝ) * δ < 2 := by
      intro j hj
      have hj_lt : j < L := Finset.mem_range.mp hj
      have hj_le : (j : ℝ) * δ ≤ (L : ℝ) * δ := by
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hj_lt.le) hδ0.le
      linarith
    have hsplit :
        ∑ j ∈ Finset.range L, Int.fract (y₀ + (j : ℝ) * δ) =
          ∑ j ∈ Finset.range j₀, Int.fract (y₀ + (j : ℝ) * δ) +
            ∑ j ∈ Finset.Ico j₀ L, Int.fract (y₀ + (j : ℝ) * δ) := by
      rw [← Finset.sum_Ico_consecutive _ (Nat.zero_le j₀) hj₀_lt.le, Finset.Ico_zero_eq_range]
    have hlow1 : ∀ j ∈ Finset.range j₀, ((L - j₀ + j : ℕ) : ℝ) * δ ≤ Int.fract (y₀ + (j : ℝ) * δ) := by
      intro j hj
      have hj_lt : j < j₀ := Finset.mem_range.mp hj
      have hlt1 : y₀ + (j : ℝ) * δ < 1 := hbelow j hj_lt
      have hge0 : 0 ≤ y₀ + (j : ℝ) * δ := by positivity
      rw [Int.fract_eq_self.mpr ⟨hge0, hlt1⟩]
      have hcast : ((L - j₀ + j : ℕ) : ℝ) = (L : ℝ) - (j₀ : ℝ) + (j : ℝ) := by
        have : j₀ ≤ L := hj₀_lt.le
        push_cast [this]
        ring
      rw [hcast]
      nlinarith
    have hlow2 : ∀ j ∈ Finset.Ico j₀ L, ((j - j₀ : ℕ) : ℝ) * δ ≤ Int.fract (y₀ + (j : ℝ) * δ) := by
      intro j hj
      obtain ⟨hj_ge, hj_lt⟩ := Finset.mem_Ico.mp hj
      have hge1 : 1 ≤ y₀ + (j : ℝ) * δ := by
        have : (j₀ : ℝ) ≤ j := by exact_mod_cast hj_ge
        nlinarith
      have hlt2 : y₀ + (j : ℝ) * δ < 2 := h_all_lt2 j (Finset.mem_range.mpr hj_lt)
      have hfl : ⌊y₀ + (j : ℝ) * δ⌋ = 1 := Int.floor_eq_iff.mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
      rw [Int.fract, hfl, Int.cast_one]
      have hcast : ((j - j₀ : ℕ) : ℝ) = (j : ℝ) - (j₀ : ℝ) := by
        push_cast [hj_ge]
        ring
      rw [hcast]
      nlinarith
    have hsum1 : ∑ j ∈ Finset.range j₀, ((L - j₀ + j : ℕ) : ℝ) * δ ≤
        ∑ j ∈ Finset.range j₀, Int.fract (y₀ + (j : ℝ) * δ) := Finset.sum_le_sum hlow1
    have hsum2 : ∑ j ∈ Finset.Ico j₀ L, ((j - j₀ : ℕ) : ℝ) * δ ≤
        ∑ j ∈ Finset.Ico j₀ L, Int.fract (y₀ + (j : ℝ) * δ) := Finset.sum_le_sum hlow2
    have hid1 : ∑ j ∈ Finset.range j₀, (L - j₀ + j) = ∑ m ∈ Finset.Ico (L - j₀) L, m := by
      refine Finset.sum_bij (fun j _ => L - j₀ + j) ?_ ?_ ?_ ?_
      · intro j hj
        have hj_lt : j < j₀ := Finset.mem_range.mp hj
        exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      · intro a _ b _ h; omega
      · intro m hm
        obtain ⟨hm1, hm2⟩ := Finset.mem_Ico.mp hm
        exact ⟨m - (L - j₀), Finset.mem_range.mpr (by omega), by omega⟩
      · intro j _; rfl
    have hid2 : ∑ j ∈ Finset.Ico j₀ L, (j - j₀) = ∑ m ∈ Finset.range (L - j₀), m := by
      refine Finset.sum_bij (fun j _ => j - j₀) ?_ ?_ ?_ ?_
      · intro j hj
        obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hj
        exact Finset.mem_range.mpr (by omega)
      · intro a ha b hb h
        obtain ⟨ha1, _⟩ := Finset.mem_Ico.mp ha
        obtain ⟨hb1, _⟩ := Finset.mem_Ico.mp hb
        omega
      · intro m hm
        have hm_lt : m < L - j₀ := Finset.mem_range.mp hm
        exact ⟨j₀ + m, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro j _; rfl
    have htot_nat : ∑ m ∈ Finset.range L, m = ∑ m ∈ Finset.range (L - j₀), m + ∑ m ∈ Finset.Ico (L - j₀) L, m :=
      (Finset.sum_Ico_consecutive _ (Nat.zero_le (L - j₀)) (Nat.sub_le L j₀)).symm.trans (by rw [Finset.Ico_zero_eq_range])
    have hnat_eq : 2 * ∑ m ∈ Finset.range L, m = L * (L - 1) := by
      induction L with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, Nat.mul_add, ih]
        cases k with
        | zero => simp
        | succ k' =>
          have : k' + 1 - 1 = k' := rfl
          nlinarith
    have hreal_sum :
        ∑ j ∈ Finset.range j₀, ((L - j₀ + j : ℕ) : ℝ) * δ +
          ∑ j ∈ Finset.Ico j₀ L, ((j - j₀ : ℕ) : ℝ) * δ =
            δ * ((L : ℝ) * ((L : ℝ) - 1) / 2) := by
      rw [← Finset.sum_mul, ← Finset.sum_mul, ← add_mul]
      norm_cast
      rw [hid1, hid2, add_comm, ← htot_nat]
      have hcast : (2 : ℝ) * ((∑ m ∈ Finset.range L, m : ℕ) : ℝ) = (L : ℝ) * ((L : ℝ) - 1) := by
        cases L with
        | zero => simp
        | succ k =>
          have hk : ((k + 1 - 1 : ℕ) : ℝ) = (k + 1 : ℝ) - 1 := by simp
          rw [← hk]
          exact_mod_cast hnat_eq
      linarith
    rw [hsplit]
    linarith
  · have hbelow : ∀ j ∈ Finset.range L, y₀ + (j : ℝ) * δ < 1 := by
      intro j hj
      by_contra hge
      exact hex ⟨j, hj, not_lt.mp hge⟩
    have hlow : ∀ j ∈ Finset.range L, (j : ℝ) * δ ≤ Int.fract (y₀ + (j : ℝ) * δ) := by
      intro j hj
      have hge0 : 0 ≤ y₀ + (j : ℝ) * δ := by positivity
      rw [Int.fract_eq_self.mpr ⟨hge0, hbelow j hj⟩]
      linarith
    have hnat_eq : 2 * ∑ m ∈ Finset.range L, m = L * (L - 1) := by
      induction L with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, Nat.mul_add, ih]
        cases k with
        | zero => simp
        | succ k' => nlinarith
    have hsum_j : ∑ j ∈ Finset.range L, (j : ℝ) * δ = δ * ((L : ℝ) * ((L : ℝ) - 1) / 2) := by
      rw [← Finset.sum_mul]
      have hcast : (2 : ℝ) * ((∑ m ∈ Finset.range L, m : ℕ) : ℝ) = (L : ℝ) * ((L : ℝ) - 1) := by
        cases L with
        | zero => simp
        | succ k =>
          have hk : ((k + 1 - 1 : ℕ) : ℝ) = (k + 1 : ℝ) - 1 := by simp
          rw [← hk]
          exact_mod_cast hnat_eq
      push_cast
      linarith
    linarith [Finset.sum_le_sum hlow]

private lemma block_fract_neg_step (y₀ δ : ℝ) (L : ℕ) (hy₀ : 0 < y₀) (hy₁ : y₀ < 1)
    (hδ0 : 0 < δ) (hL_le : (L : ℝ) * δ ≤ 1)
    (hirr : ∀ j ∈ Finset.range L, ∃ z : ℝ, z = y₀ - (j : ℝ) * δ ∧ ∀ k : ℤ, z ≠ k) :
    δ * ((L : ℝ) * ((L : ℝ) - 1) / 2) ≤ ∑ j ∈ Finset.range L, Int.fract (y₀ - (j : ℝ) * δ) := by
  -- Use `Int.fract (y₀ - j * δ) = 1 - Int.fract ((1 - y₀) + j * δ)` since `y₀ - j * δ ∉ ℤ`.
  -- Actually `Int.fract (1 - z) = 1 - Int.fract z` for `z ∉ ℤ`, or even simpler:
  -- Reflect `y₀' = 1 - y₀ ∈ (0, 1)`:
  -- ∑_{j<L} Int.fract (y₀ - j*δ) = ∑_{j<L} (1 - Int.fract ((1 - y₀) + j*δ))?
  -- Wait: if y₀' + j*δ ∉ ℤ, then 1 - Int.fract (y₀' + j*δ) = Int.fract (-(y₀' + j*δ)) = Int.fract (y₀ - j*δ)!
  -- Instead, prove directly by the exact same `j₀` split on `y₀ - j*δ < 0`!
  let P : ℕ → Prop := fun j => y₀ - (j : ℝ) * δ < 0
  haveI : DecidablePred P := fun j => Classical.propDecidable (P j)
  by_cases hex : ∃ j ∈ Finset.range L, P j
  · let j₀ := Nat.find hex
    have hj₀_spec : j₀ ∈ Finset.range L ∧ P j₀ := Nat.find_spec hex
    have hj₀_lt : j₀ < L := Finset.mem_range.mp hj₀_spec.1
    have hj₀_neg : y₀ - (j₀ : ℝ) * δ < 0 := hj₀_spec.2
    have hj₀_pos : 0 < j₀ := by
      by_contra h0
      have : j₀ = 0 := by omega
      subst this
      simp only [Nat.cast_zero, zero_mul, sub_zero, P] at hj₀_neg
      linarith
    have hnonneg : ∀ j < j₀, 0 ≤ y₀ - (j : ℝ) * δ := by
      intro j hj
      by_contra hlt
      exact Nat.find_min hex hj ⟨Finset.mem_range.mpr (lt_trans hj hj₀_lt), not_le.mp hlt⟩
    have hsplit :
        ∑ j ∈ Finset.range L, Int.fract (y₀ - (j : ℝ) * δ) =
          ∑ j ∈ Finset.range j₀, Int.fract (y₀ - (j : ℝ) * δ) +
            ∑ j ∈ Finset.Ico j₀ L, Int.fract (y₀ - (j : ℝ) * δ) := by
      rw [← Finset.sum_Ico_consecutive _ (Nat.zero_le j₀) hj₀_lt.le, Finset.Ico_zero_eq_range]
    have hlow1 : ∀ j ∈ Finset.range j₀, ((j₀ - 1 - j : ℕ) : ℝ) * δ ≤ Int.fract (y₀ - (j : ℝ) * δ) := by
      intro j hj
      have hj_lt : j < j₀ := Finset.mem_range.mp hj
      have hge0 : 0 ≤ y₀ - (j : ℝ) * δ := hnonneg j hj_lt
      have hlt1 : y₀ - (j : ℝ) * δ < 1 := by
        have : 0 ≤ (j : ℝ) * δ := by positivity
        linarith
      rw [Int.fract_eq_self.mpr ⟨hge0, hlt1⟩]
      have hprev : 0 ≤ y₀ - ((j₀ - 1 : ℕ) : ℝ) * δ := hnonneg (j₀ - 1) (by omega)
      have hcast : ((j₀ - 1 - j : ℕ) : ℝ) = ((j₀ - 1 : ℕ) : ℝ) - (j : ℝ) := by
        have : j ≤ j₀ - 1 := by omega
        push_cast [this]
        ring
      rw [hcast]
      nlinarith
    have hlow2 : ∀ j ∈ Finset.Ico j₀ L, ((L + j₀ - 1 - j : ℕ) : ℝ) * δ ≤ Int.fract (y₀ - (j : ℝ) * δ) := by
      intro j hj
      obtain ⟨hj_ge, hj_lt⟩ := Finset.mem_Ico.mp hj
      have hlt0 : y₀ - (j : ℝ) * δ < 0 := by
        have : (j₀ : ℝ) ≤ j := by exact_mod_cast hj_ge
        nlinarith
      have hge_neg1 : -1 ≤ y₀ - (j : ℝ) * δ := by
        have hj_le : (j : ℝ) * δ ≤ (L : ℝ) * δ := mul_le_mul_of_nonneg_right (by exact_mod_cast hj_lt.le) hδ0.le
        linarith
      have hfl : ⌊y₀ - (j : ℝ) * δ⌋ = -1 := Int.floor_eq_iff.mpr ⟨by norm_num; exact hge_neg1, by norm_num; exact hlt0⟩
      rw [Int.fract, hfl, Int.cast_neg, Int.cast_one, sub_neg_eq_add]
      have hcast : ((L + j₀ - 1 - j : ℕ) : ℝ) = (L : ℝ) + ((j₀ : ℝ) - 1) - (j : ℝ) := by
        have h1 : j ≤ L + j₀ - 1 := by omega
        have h2 : 1 ≤ L + j₀ := by omega
        zify [h1, h2]
        ring
      rw [hcast]
      -- Need (L + j₀ - 1 - j)*δ ≤ y₀ - j*δ + 1
      -- Wait: L*δ ≤ 1, and y₀ - j₀*δ < 0? Wait!
      -- From (j₀-1)*δ ≤ y₀, we have j₀*δ ≤ y₀ + δ, NOT helpful for upper bound on L*δ - 1.
      -- Wait: y₀ > (j₀ - 1)*δ! So y₀ + 1 - j*δ ≥ 1 + (j₀ - 1 - j)*δ ≥ (L + j₀ - 1 - j)*δ since 1 ≥ L*δ!
      have hprev : 0 ≤ y₀ - ((j₀ - 1 : ℕ) : ℝ) * δ := hnonneg (j₀ - 1) (by omega)
      have hj_1 : ((j₀ - 1 : ℕ) : ℝ) = (j₀ : ℝ) - 1 := by
        push_cast [hj₀_pos]
        ring
      rw [hj_1] at hprev
      nlinarith
    have hid1 : ∑ j ∈ Finset.range j₀, (j₀ - 1 - j) = ∑ m ∈ Finset.range j₀, m := by
      refine Finset.sum_bij (fun j _ => j₀ - 1 - j) ?_ ?_ ?_ ?_
      · intro j hj; exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega)
      · intro a ha b hb h; have ha' := Finset.mem_range.mp ha; have hb' := Finset.mem_range.mp hb; omega
      · intro m hm; exact ⟨j₀ - 1 - m, Finset.mem_range.mpr (by have := Finset.mem_range.mp hm; omega), by have := Finset.mem_range.mp hm; omega⟩
      · intro j _; rfl
    have hid2 : ∑ j ∈ Finset.Ico j₀ L, (L + j₀ - 1 - j) = ∑ m ∈ Finset.Ico j₀ L, m := by
      refine Finset.sum_bij (fun j _ => L + j₀ - 1 - j) ?_ ?_ ?_ ?_
      · intro j hj; obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hj; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      · intro a ha b hb h; obtain ⟨ha1, ha2⟩ := Finset.mem_Ico.mp ha; obtain ⟨hb1, hb2⟩ := Finset.mem_Ico.mp hb; omega
      · intro m hm; obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hm; exact ⟨L + j₀ - 1 - m, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro j _; rfl
    have htot_nat : ∑ m ∈ Finset.range L, m = ∑ m ∈ Finset.range j₀, m + ∑ m ∈ Finset.Ico j₀ L, m :=
      (Finset.sum_Ico_consecutive _ (Nat.zero_le j₀) hj₀_lt.le).symm.trans (by rw [Finset.Ico_zero_eq_range])
    have hnat_eq : 2 * ∑ m ∈ Finset.range L, m = L * (L - 1) := by
      induction L with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, Nat.mul_add, ih]
        cases k with
        | zero => simp
        | succ k' => nlinarith
    have hsum1 := Finset.sum_le_sum hlow1
    have hsum2 := Finset.sum_le_sum hlow2
    have hreal_sum :
        ∑ j ∈ Finset.range j₀, ((j₀ - 1 - j : ℕ) : ℝ) * δ +
          ∑ j ∈ Finset.Ico j₀ L, ((L + j₀ - 1 - j : ℕ) : ℝ) * δ =
            δ * ((L : ℝ) * ((L : ℝ) - 1) / 2) := by
      rw [← Finset.sum_mul, ← Finset.sum_mul, ← add_mul]
      norm_cast
      rw [hid1, hid2, ← htot_nat]
      have hcast : (2 : ℝ) * ((∑ m ∈ Finset.range L, m : ℕ) : ℝ) = (L : ℝ) * ((L : ℝ) - 1) := by
        cases L with
        | zero => simp
        | succ k =>
          have hk : ((k + 1 - 1 : ℕ) : ℝ) = (k + 1 : ℝ) - 1 := by simp
          rw [← hk]
          exact_mod_cast hnat_eq
      linarith
    rw [hsplit]
    linarith
  · have hnonneg : ∀ j ∈ Finset.range L, 0 ≤ y₀ - (j : ℝ) * δ := by
      intro j hj
      by_contra hlt
      exact hex ⟨j, hj, not_le.mp hlt⟩
    have hlow : ∀ j ∈ Finset.range L, ((L - 1 - j : ℕ) : ℝ) * δ ≤ Int.fract (y₀ - (j : ℝ) * δ) := by
      intro j hj
      have hj_lt : j < L := Finset.mem_range.mp hj
      have hge0 : 0 ≤ y₀ - (j : ℝ) * δ := hnonneg j hj
      have hlt1 : y₀ - (j : ℝ) * δ < 1 := by
        have : 0 ≤ (j : ℝ) * δ := by positivity
        linarith
      rw [Int.fract_eq_self.mpr ⟨hge0, hlt1⟩]
      have hprev : 0 ≤ y₀ - ((L - 1 : ℕ) : ℝ) * δ := hnonneg (L - 1) (Finset.mem_range.mpr (by omega))
      have hcast : ((L - 1 - j : ℕ) : ℝ) = ((L - 1 : ℕ) : ℝ) - (j : ℝ) := by
        have : j ≤ L - 1 := by omega
        push_cast [this]
        ring
      rw [hcast]
      nlinarith
    have hid : ∑ j ∈ Finset.range L, (L - 1 - j) = ∑ m ∈ Finset.range L, m := by
      refine Finset.sum_bij (fun j _ => L - 1 - j) ?_ ?_ ?_ ?_
      · intro j hj; exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega)
      · intro a ha b hb h; have ha' := Finset.mem_range.mp ha; have hb' := Finset.mem_range.mp hb; omega
      · intro m hm; exact ⟨L - 1 - m, Finset.mem_range.mpr (by have := Finset.mem_range.mp hm; omega), by have := Finset.mem_range.mp hm; omega⟩
      · intro j _; rfl
    have hnat_eq : 2 * ∑ m ∈ Finset.range L, m = L * (L - 1) := by
      induction L with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, Nat.mul_add, ih]
        cases k with
        | zero => simp
        | succ k' => nlinarith
    have hreal_sum :
        ∑ j ∈ Finset.range L, ((L - 1 - j : ℕ) : ℝ) * δ = δ * ((L : ℝ) * ((L : ℝ) - 1) / 2) := by
      rw [← Finset.sum_mul]
      norm_cast
      rw [hid]
      have hcast : (2 : ℝ) * ((∑ m ∈ Finset.range L, m : ℕ) : ℝ) = (L : ℝ) * ((L : ℝ) - 1) := by
        cases L with
        | zero => simp
        | succ k =>
          have hk : ((k + 1 - 1 : ℕ) : ℝ) = (k + 1 : ℝ) - 1 := by simp
          rw [← hk]
          exact_mod_cast hnat_eq
      linarith
    linarith [Finset.sum_le_sum hlow]

private lemma irrational_fract_avg_gt_third {r : ℝ} (hr : Irrational r) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      (N : ℝ) * (1 / 3 : ℝ) < ∑ n ∈ Finset.Icc 1 N, Int.fract ((n : ℝ) * r) := by
  have hd : DenseRange (· • (r : AddCircle (1 : ℝ))) :=
    AddCircle.denseRange_zsmul_coe_iff.mpr (by simpa using hr)
  have hmem := hd.exists_dist_lt ((1 / 24 : ℝ) : AddCircle (1 : ℝ)) (by norm_num : (0 : ℝ) < 1 / 24)
  rcases hmem with ⟨d, hd_lt⟩
  have hnorm_sub : ‖(((d : ℝ) * r - 1 / 24 : ℝ) : AddCircle (1 : ℝ))‖ < 1 / 24 := by
    simpa [dist_eq_norm, zsmul_eq_mul, QuotientAddGroup.coe_sub] using hd_lt
  rw [AddCircle.norm_eq] at hnorm_sub
  simp only [inv_one, one_mul] at hnorm_sub
  let k : ℤ := round ((d : ℝ) * r - 1 / 24)
  have hbounds : 0 < (d : ℝ) * r - (k : ℝ) ∧ (d : ℝ) * r - (k : ℝ) < 1 / 12 := by
    have h1 := abs_lt.mp hnorm_sub
    constructor <;> linarith
  have hd_ne : d ≠ 0 := by
    rintro rfl
    simp only [Int.cast_zero, zero_mul, zero_sub] at hbounds
    have hk_lt : (k : ℝ) < 0 := by linarith
    have hk_gt : -1 < (k : ℝ) := by linarith
    have : k < 0 := by exact_mod_cast hk_lt
    have : -1 < k := by exact_mod_cast hk_gt
    omega
  let d' : ℕ := d.natAbs
  have hd'_pos : 0 < d' := Int.natAbs_pos.mpr hd_ne
  -- Determine step sign: `d' * r = M + δ` or `d' * r = M - δ` with `0 < δ < 1/12`
  have hex_step : ∃ (δ : ℝ) (M : ℤ) (s : Bool),
      0 < δ ∧ δ < 1 / 12 ∧ (d' : ℝ) * r = (M : ℝ) + (if s then δ else -δ) := by
    by_cases hpos : 0 ≤ d
    · have hd_eq : (d' : ℝ) = (d : ℝ) := by exact_mod_cast Int.natAbs_of_nonneg hpos
      refine ⟨(d : ℝ) * r - (k : ℝ), k, true, hbounds.1, hbounds.2, ?_⟩
      rw [hd_eq]
      ring
    · have hneg : d ≤ 0 := le_of_not_ge hpos
      have hd_eq : (d' : ℝ) = -(d : ℝ) := by exact_mod_cast Int.natAbs_of_nonpos hneg
      refine ⟨(d : ℝ) * r - (k : ℝ), -k, false, hbounds.1, hbounds.2, ?_⟩
      rw [hd_eq]
      ring
  rcases hex_step with ⟨δ, M, s, hδ0, hδ12, hd'r⟩
  let L : ℕ := Nat.floor (1 / δ)
  have hL_ge12 : 12 ≤ L := by
    rw [Nat.le_floor_iff (by positivity)]
    have : (12 : ℝ) < 1 / δ := by
      rw [lt_div_iff₀ hδ0]
      linarith
    exact this.le
  have hL_le : (L : ℝ) * δ ≤ 1 := by
    have hfl : (L : ℝ) ≤ 1 / δ := Nat.floor_le (by positivity)
    exact (le_div_iff₀ hδ0).mp hfl
  have hL_gt : 1 - δ < (L : ℝ) * δ := by
    have hlt : 1 / δ < (L : ℝ) + 1 := Nat.lt_floor_add_one (1 / δ)
    have h1 : 1 < ((L : ℝ) + 1) * δ := (div_lt_iff₀ hδ0).mp hlt
    linarith
  have hblock_bound : (L : ℝ) * (2 / 5 : ℝ) ≤ δ * ((L : ℝ) * ((L : ℝ) - 1) / 2) := by
    have hL_real : (12 : ℝ) ≤ L := by exact_mod_cast hL_ge12
    have h1 : (11 : ℝ) / 12 < 1 - δ := by linarith
    have h2 : (L : ℝ) - 1 ≥ (11 : ℝ) / 12 * L := by linarith
    nlinarith
  -- Choose N₀ = 30 * d' * L so boundary remainder (< d' * L) has tiny effect
  let B : ℕ := d' * L
  have hB_pos : 0 < B := Nat.mul_pos hd'_pos (by omega)
  refine ⟨30 * B, fun N hN => ?_⟩
  let Q : ℕ := N / B
  have hQ_ge30 : 30 ≤ Q := Nat.le_div_iff_mul_le hB_pos |>.mpr (by omega)
  have hsub_le : ∑ n ∈ Finset.Icc 1 (Q * B), Int.fract ((n : ℝ) * r) ≤
      ∑ n ∈ Finset.Icc 1 N, Int.fract ((n : ℝ) * r) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Int.fract_nonneg _)
    intro n hn
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hn
    exact Finset.mem_Icc.mpr ⟨h1, h2.trans (Nat.div_mul_le_self N B)⟩
  -- Partition {1, ..., Q * B} into Q * d' blocks of size L along residue classes mod d':
  -- namely, n = (q * L + j) * d' + r₀ for q ∈ range Q, r₀ ∈ Icc 1 d', j ∈ range L!
  have hblock_sum :
      ∀ (q : ℕ) (r₀ : ℕ), 1 ≤ r₀ → r₀ ≤ d' →
        (L : ℝ) * (2 / 5 : ℝ) ≤
          ∑ j ∈ Finset.range L, Int.fract ((((q * L + j) * d' + r₀ : ℕ) : ℝ) * r) := by
    intro q r₀ hr₀1 hr₀d
    let n₀ : ℕ := q * L * d' + r₀
    let y₀ : ℝ := Int.fract ((n₀ : ℝ) * r)
    have hy₀_nonneg : 0 ≤ y₀ := Int.fract_nonneg _
    have hy₀_lt1 : y₀ < 1 := Int.fract_lt_one _
    have hn₀_pos : 0 < n₀ := by positivity
    have hy₀_pos : 0 < y₀ := by
      refine lt_of_le_of_ne hy₀_nonneg ?_
      intro h0
      have hfl := Int.fract_eq_zero_iff.mp h0.symm
      rcases hfl with ⟨k₀, hk₀⟩
      apply hr
      refine ⟨k₀ / n₀, ?_⟩
      have hn₀0 : (n₀ : ℝ) ≠ 0 := by exact_mod_cast hn₀_pos.ne'
      push_cast
      field_simp [hn₀0]
      linarith
    have hstep_eq : ∀ j ∈ Finset.range L,
        Int.fract ((((q * L + j) * d' + r₀ : ℕ) : ℝ) * r) =
          if s then Int.fract (y₀ + (j : ℝ) * δ) else Int.fract (y₀ - (j : ℝ) * δ) := by
      intro j _
      have hcast : (((q * L + j) * d' + r₀ : ℕ) : ℝ) * r =
          (n₀ : ℝ) * r + (j : ℝ) * ((d' : ℝ) * r) := by
        simp only [n₀]
        push_cast
        ring
      rw [hcast, hd'r]
      cases s
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have harg : (n₀ : ℝ) * r + (j : ℝ) * ((M : ℝ) + -δ) =
            (y₀ - (j : ℝ) * δ) + ((⌊(n₀ : ℝ) * r⌋ + (j : ℤ) * M : ℤ) : ℝ) := by
          dsimp only [y₀]
          rw [Int.fract]
          push_cast
          ring
        rw [harg, Int.fract_add_intCast]
      · simp only [↓reduceIte]
        have harg : (n₀ : ℝ) * r + (j : ℝ) * ((M : ℝ) + δ) =
            (y₀ + (j : ℝ) * δ) + ((⌊(n₀ : ℝ) * r⌋ + (j : ℤ) * M : ℤ) : ℝ) := by
          dsimp only [y₀]
          rw [Int.fract]
          push_cast
          ring
        rw [harg, Int.fract_add_intCast]
    cases hs : s
    · have hsum_eq : ∑ j ∈ Finset.range L, Int.fract ((((q * L + j) * d' + r₀ : ℕ) : ℝ) * r) =
          ∑ j ∈ Finset.range L, Int.fract (y₀ - (j : ℝ) * δ) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        simpa [hs] using hstep_eq j hj
      rw [hsum_eq]
      refine hblock_bound.trans (block_fract_neg_step y₀ δ L hy₀_pos hy₀_lt1 hδ0 hL_le ?_)
      intro j _
      refine ⟨y₀ - (j : ℝ) * δ, rfl, fun k₀ hk₀ => ?_⟩
      -- If y₀ - j * δ ∈ ℤ then ((q*L+j)*d'+r₀)*r ∈ ℤ, impossible since r is irrational!
      have heq_int : (((q * L + j) * d' + r₀ : ℕ) : ℝ) * r =
          ((k₀ + ⌊(n₀ : ℝ) * r⌋ + (j : ℤ) * M : ℤ) : ℝ) := by
        have h1 := hstep_eq j (Finset.mem_range.mpr (by omega))
        have hcast : (((q * L + j) * d' + r₀ : ℕ) : ℝ) * r =
            (y₀ - (j : ℝ) * δ) + ((⌊(n₀ : ℝ) * r⌋ + (j : ℤ) * M : ℤ) : ℝ) := by
          simp only [n₀, y₀, Int.fract]
          rw [show (((q * L + j) * d' + r₀ : ℕ) : ℝ) * r =
              (n₀ : ℝ) * r + (j : ℝ) * ((d' : ℝ) * r) by simp [n₀]; push_cast; ring, hd'r, hs]
          push_cast
          ring
        rw [hcast, hk₀]
        push_cast
        ring
      apply hr
      let m_nat : ℕ := (q * L + j) * d' + r₀
      have hm_pos : 0 < m_nat := by positivity
      refine ⟨(k₀ + ⌊(n₀ : ℝ) * r⌋ + (j : ℤ) * M) / m_nat, ?_⟩
      have hm0 : (m_nat : ℝ) ≠ 0 := by exact_mod_cast hm_pos.ne'
      push_cast
      field_simp [hm0]
      exact heq_int.symm
    · have hsum_eq : ∑ j ∈ Finset.range L, Int.fract ((((q * L + j) * d' + r₀ : ℕ) : ℝ) * r) =
          ∑ j ∈ Finset.range L, Int.fract (y₀ + (j : ℝ) * δ) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        simpa [hs] using hstep_eq j hj
      rw [hsum_eq]
      exact hblock_bound.trans (block_fract_pos_step y₀ δ L hy₀_nonneg hy₀_lt1 hδ0 hL_le)
  -- Sum over q ∈ range Q, r₀ ∈ Icc 1 d', j ∈ range L equals Finset.Icc 1 (Q * B)
  have hbij_total :
      ∑ n ∈ Finset.Icc 1 (Q * B), Int.fract ((n : ℝ) * r) =
        ∑ p ∈ (Finset.range Q ×ˢ Finset.Icc 1 d') ×ˢ Finset.range L,
          Int.fract ((((p.1.1 * L + p.2) * d' + p.1.2 : ℕ) : ℝ) * r) := by
    symm
    refine Finset.sum_bij (fun p _ => (p.1.1 * L + p.2) * d' + p.1.2) ?_ ?_ ?_ ?_
    · intro p hp
      obtain ⟨⟨hq, hr₀⟩, hj⟩ := Finset.mem_product.mp hp
      have hq' := Finset.mem_range.mp hq
      obtain ⟨hr1, hrd⟩ := Finset.mem_Icc.mp hr₀
      have hj' := Finset.mem_range.mp hj
      refine Finset.mem_Icc.mpr ⟨by positivity, ?_⟩
      have h1 : p.1.1 * L + p.2 ≤ Q * L - 1 := by omega
      calc
        (p.1.1 * L + p.2) * d' + p.1.2
          ≤ (Q * L - 1) * d' + d' := by nlinarith
        _ = Q * (d' * L) := by
              have hQL : 1 ≤ Q * L := by nlinarith
              zify [hQL]
              ring
    · intro a ha b hb hab
      obtain ⟨⟨haq, har⟩, haj⟩ := Finset.mem_product.mp ha
      obtain ⟨⟨hbq, hbr⟩, hbj⟩ := Finset.mem_product.mp hb
      have har' := Finset.mem_Icc.mp har
      have hbr' := Finset.mem_Icc.mp hbr
      have haj' := Finset.mem_range.mp haj
      have hbj' := Finset.mem_range.mp hbj
      have hrem : a.1.2 = b.1.2 := by
        have hmod := congrArg (fun x => (x - 1) % d') hab
        have ha1 : (a.1.1 * L + a.2) * d' + a.1.2 - 1 = (a.1.1 * L + a.2) * d' + (a.1.2 - 1) := by omega
        have hb1 : (b.1.1 * L + b.2) * d' + b.1.2 - 1 = (b.1.1 * L + b.2) * d' + (b.1.2 - 1) := by omega
        rw [ha1, hb1] at hmod
        simp only [Nat.mul_add_mod, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega : a.1.2 - 1 < d'),
          Nat.mod_eq_of_lt (by omega : b.1.2 - 1 < d')] at hmod
        omega
      have hquot : a.1.1 * L + a.2 = b.1.1 * L + b.2 := by nlinarith
      have hj_eq : a.2 = b.2 := by
        have hmod := congrArg (· % L) hquot
        simpa [Nat.mul_add_mod, Nat.mod_eq_of_lt haj', Nat.mod_eq_of_lt hbj'] using hmod
      have hq_eq : a.1.1 = b.1.1 := by nlinarith
      ext <;> assumption
    · intro n hn
      obtain ⟨hn1, hnQB⟩ := Finset.mem_Icc.mp hn
      let r₀ : ℕ := (n - 1) % d' + 1
      let t : ℕ := (n - 1) / d'
      let q : ℕ := t / L
      let j : ℕ := t % L
      have ht_lt : t < Q * L := by
        rw [Nat.div_lt_iff_lt_mul hd'_pos]
        have : n - 1 < Q * (d' * L) := by omega
        nlinarith
      have hq_lt : q < Q := Nat.div_lt_iff_lt_mul (by omega) |>.mpr (by nlinarith)
      have hj_lt : j < L := Nat.mod_lt t (by omega)
      have hr₀_mem : r₀ ∈ Finset.Icc 1 d' := Finset.mem_Icc.mpr ⟨by omega, by have := Nat.mod_lt (n - 1) hd'_pos; omega⟩
      refine ⟨((q, r₀), j), Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr hq_lt, hr₀_mem⟩, Finset.mem_range.mpr hj_lt⟩, ?_⟩
      have hdiv_L : q * L + j = t := Nat.div_add_mod' t L
      have hdiv_d : t * d' + (n - 1) % d' = n - 1 := Nat.div_add_mod' (n - 1) d'
      omega
    · intro p _; rfl
  rw [hbij_total, Finset.sum_product, Finset.sum_product] at hsub_le
  have hge_blocks : ((Q * B : ℕ) : ℝ) * (2 / 5 : ℝ) ≤
      ∑ x ∈ Finset.range Q, ∑ y ∈ Finset.Icc 1 d', ∑ z ∈ Finset.range L,
        Int.fract ((((x * L + z) * d' + y : ℕ) : ℝ) * r) := by
    have h1 : ∀ x ∈ Finset.range Q, ∀ y ∈ Finset.Icc 1 d',
        (L : ℝ) * (2 / 5 : ℝ) ≤ ∑ z ∈ Finset.range L, Int.fract ((((x * L + z) * d' + y : ℕ) : ℝ) * r) := by
      intro x _ y hy
      exact hblock_sum x y (Finset.mem_Icc.mp hy).1 (Finset.mem_Icc.mp hy).2
    have h2 : ∀ x ∈ Finset.range Q,
        (d' : ℝ) * ((L : ℝ) * (2 / 5 : ℝ)) ≤
          ∑ y ∈ Finset.Icc 1 d', ∑ z ∈ Finset.range L, Int.fract ((((x * L + z) * d' + y : ℕ) : ℝ) * r) := by
      intro x hx
      have hs := Finset.sum_le_sum (fun y hy => h1 x hx y hy)
      simp only [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul] at hs
      have hd1 : ((d' + 1 - 1 : ℕ) : ℝ) = d' := by simp
      rwa [hd1] at hs
    have h3 := Finset.sum_le_sum h2
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h3
    calc
      ((Q * B : ℕ) : ℝ) * (2 / 5 : ℝ) = (Q : ℝ) * ((d' : ℝ) * ((L : ℝ) * (2 / 5 : ℝ))) := by
            simp [B]; ring
      _ ≤ _ := h3
  have hQB_gt : (N : ℝ) * (1 / 3 : ℝ) < ((Q * B : ℕ) : ℝ) * (2 / 5 : ℝ) := by
    have hN_lt : N < (Q + 1) * B := Nat.lt_mul_div_succ N hB_pos
    have hN_real : (N : ℝ) < (Q : ℝ) * B + B := by
      have : (N : ℝ) < ((Q + 1) * B : ℕ) := by exact_mod_cast hN_lt
      push_cast at this
      linarith
    have hQ30 : (30 : ℝ) ≤ Q := by exact_mod_cast hQ_ge30
    have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast hB_pos
    have hQ_cast : ((Q * B : ℕ) : ℝ) = (Q : ℝ) * B := by push_cast; rfl
    rw [hQ_cast]
    nlinarith
  linarith

/-- **Putnam 1995 B-6**: `{1, 2, 3, ...}` cannot be partitioned into three Beatty sequences. -/
theorem putnam_1995_B6 (α β γ : ℝ) (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    (hdisj1 : Disjoint (beattySet α) (beattySet β))
    (hdisj2 : Disjoint (beattySet α) (beattySet γ))
    (hdisj3 : Disjoint (beattySet β) (beattySet γ))
    (hcover : beattySet α ∪ beattySet β ∪ beattySet γ = { m : ℕ | 0 < m }) : False := by
  have hgt1_α : 1 < α := by
    by_contra hle
    have hle1 : α ≤ 1 := not_lt.mp hle
    obtain ⟨m, hm⟩ := beattySet_nonempty hβ
    have hm_pos : 0 < m := hm.1
    exact Set.disjoint_left.mp hdisj1 (beattySet_eq_univ_of_le_one hα hle1 m hm_pos) hm
  have hgt1_β : 1 < β := by
    by_contra hle
    have hle1 : β ≤ 1 := not_lt.mp hle
    obtain ⟨m, hm⟩ := beattySet_nonempty hα
    have hm_pos : 0 < m := hm.1
    exact Set.disjoint_left.mp hdisj1.symm (beattySet_eq_univ_of_le_one hβ hle1 m hm_pos) hm
  have hgt1_γ : 1 < γ := by
    by_contra hle
    have hle1 : γ ≤ 1 := not_lt.mp hle
    obtain ⟨m, hm⟩ := beattySet_nonempty hα
    have hm_pos : 0 < m := hm.1
    exact Set.disjoint_left.mp hdisj2.symm (beattySet_eq_univ_of_le_one hγ hle1 m hm_pos) hm
  have hcount : ∀ N : ℕ,
      (Int.ceil (((N + 1 : ℕ) : ℝ) / α) : ℤ) +
        (Int.ceil (((N + 1 : ℕ) : ℝ) / β) : ℤ) +
        (Int.ceil (((N + 1 : ℕ) : ℝ) / γ) : ℤ) = (N : ℤ) + 3 := by
    intro N
    let I := Finset.Icc 1 N
    let A := I.filter (fun m => m ∈ beattySet α)
    let B := I.filter (fun m => m ∈ beattySet β)
    let C := I.filter (fun m => m ∈ beattySet γ)
    have hAB : Disjoint A B := Finset.disjoint_filter.mpr fun m _ hmA hmB =>
      Set.disjoint_left.mp hdisj1 hmA hmB
    have hAC : Disjoint A C := Finset.disjoint_filter.mpr fun m _ hmA hmC =>
      Set.disjoint_left.mp hdisj2 hmA hmC
    have hBC : Disjoint B C := Finset.disjoint_filter.mpr fun m _ hmB hmC =>
      Set.disjoint_left.mp hdisj3 hmB hmC
    have hABC : A ∪ B ∪ C = I := by
      ext m
      simp only [Finset.mem_union, Finset.mem_filter, I, Finset.mem_Icc, A, B, C]
      constructor
      · rintro ((⟨hm, _⟩ | ⟨hm, _⟩) | ⟨hm, _⟩) <;> exact hm
      · intro hm
        have hm_cov : m ∈ beattySet α ∪ beattySet β ∪ beattySet γ := by
          rw [hcover]
          exact hm.1
        rcases hm_cov with ((h1 | h2) | h3)
        · exact Or.inl (Or.inl ⟨hm, h1⟩)
        · exact Or.inl (Or.inr ⟨hm, h2⟩)
        · exact Or.inr ⟨hm, h3⟩
    have hcard_sum : A.card + B.card + C.card = N := by
      have hcard_I : I.card = N := by simp [I, Nat.card_Icc]
      rw [← hcard_I, ← hABC, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint hAB]
      exact Disjoint.union_left hAC hBC
    have hA : (A.card : ℤ) = Int.ceil (((N + 1 : ℕ) : ℝ) / α) - 1 := by
      rw [card_beattySet_Icc hgt1_α N]
      have h1 : (1 : ℤ) ≤ Int.ceil (((N + 1 : ℕ) : ℝ) / α) :=
        Int.one_le_ceil_iff.mpr (by positivity)
      omega
    have hB : (B.card : ℤ) = Int.ceil (((N + 1 : ℕ) : ℝ) / β) - 1 := by
      rw [card_beattySet_Icc hgt1_β N]
      have h1 : (1 : ℤ) ≤ Int.ceil (((N + 1 : ℕ) : ℝ) / β) :=
        Int.one_le_ceil_iff.mpr (by positivity)
      omega
    have hC : (C.card : ℤ) = Int.ceil (((N + 1 : ℕ) : ℝ) / γ) - 1 := by
      rw [card_beattySet_Icc hgt1_γ N]
      have h1 : (1 : ℤ) ≤ Int.ceil (((N + 1 : ℕ) : ℝ) / γ) :=
        Int.one_le_ceil_iff.mpr (by positivity)
      omega
    have hcard_int : (A.card : ℤ) + (B.card : ℤ) + (C.card : ℤ) = (N : ℤ) := by
      exact_mod_cast hcard_sum
    linarith
  have hsum_recip : 1 / α + 1 / β + 1 / γ = 1 := by
    let S := 1 / α + 1 / β + 1 / γ - 1
    have hbound : ∀ n : ℕ, 1 ≤ n → |S| ≤ 5 / (n : ℝ) := by
      intro n hn
      have hc := congrArg (Int.cast : ℤ → ℝ) (hcount (n - 1))
      have hn1 : n - 1 + 1 = n := Nat.sub_add_cancel hn
      rw [hn1] at hc
      push_cast at hc
      have hcast_n : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        push_cast [hn]
        ring
      rw [hcast_n] at hc
      have hfr : (n : ℝ) * S = 2 - (Int.fract (-((n : ℝ) / α)) + Int.fract (-((n : ℝ) / β)) + Int.fract (-((n : ℝ) / γ))) := by
        rw [← ceil_sub_self_eq_fract_neg, ← ceil_sub_self_eq_fract_neg, ← ceil_sub_self_eq_fract_neg]
        dsimp only [S]
        linarith
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
      have hfr_abs : |(n : ℝ) * S| ≤ 5 := by
        rw [hfr]
        have f1 := Int.fract_nonneg (-((n : ℝ) / α))
        have f2 := Int.fract_lt_one (-((n : ℝ) / α))
        have f3 := Int.fract_nonneg (-((n : ℝ) / β))
        have f4 := Int.fract_lt_one (-((n : ℝ) / β))
        have f5 := Int.fract_nonneg (-((n : ℝ) / γ))
        have f6 := Int.fract_lt_one (-((n : ℝ) / γ))
        rw [abs_le]
        constructor <;> linarith
      rw [abs_mul, abs_of_pos hn_pos] at hfr_abs
      exact (le_div_iff₀ hn_pos).mpr (by linarith)
    have hS0 : S = 0 := by
      by_contra hne
      have hpos : 0 < |S| := abs_pos.mpr hne
      obtain ⟨n, hn⟩ := exists_nat_gt (5 / |S|)
      have hn1 : 1 ≤ n := by
        have : 0 < (5 / |S|) := by positivity
        have : (0 : ℝ) < n := lt_trans this hn
        exact Nat.succ_le_of_lt (by exact_mod_cast this)
      have hb := hbound n hn1
      have h5 : 5 < (n : ℝ) * |S| := (div_lt_iff₀ hpos).mp hn
      have h5' : (n : ℝ) * |S| ≤ 5 := (le_div_iff₀ (by exact_mod_cast hn1 : (0 : ℝ) < n)).mp hb
      linarith
    dsimp only [S] at hS0
    linarith
  have hfract_neg_two : ∀ n : ℕ, 1 ≤ n →
      Int.fract (-((n : ℝ) / α)) + Int.fract (-((n : ℝ) / β)) + Int.fract (-((n : ℝ) / γ)) = 2 := by
    intro n hn
    have hc := congrArg (Int.cast : ℤ → ℝ) (hcount (n - 1))
    rw [Nat.sub_add_cancel hn] at hc
    push_cast at hc
    have hcast_n : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      push_cast [hn]
      ring
    rw [hcast_n] at hc
    rw [← ceil_sub_self_eq_fract_neg, ← ceil_sub_self_eq_fract_neg, ← ceil_sub_self_eq_fract_neg]
    have hmul : (n : ℝ) / α + (n : ℝ) / β + (n : ℝ) / γ = n := by
      calc
        (n : ℝ) / α + (n : ℝ) / β + (n : ℝ) / γ = (n : ℝ) * (1 / α + 1 / β + 1 / γ) := by ring
        _ = (n : ℝ) * 1 := by rw [hsum_recip]
        _ = n := mul_one _
    linarith
  have hirr_of_rat : ∀ r₁ r₂ r₃ : ℝ,
      (∀ n : ℕ, 1 ≤ n → Int.fract (-((n : ℝ) * r₁)) + Int.fract (-((n : ℝ) * r₂)) + Int.fract (-((n : ℝ) * r₃)) = 2) →
      Irrational r₁ := by
    intro r₁ r₂ r₃ hsum ⟨q, hq⟩
    let d : ℕ := q.den
    have hd1 : 1 ≤ d := q.pos
    have h0 : Int.fract (-((d : ℝ) * r₁)) = 0 := by
      rw [← hq]
      have hmul : -((d : ℝ) * (q : ℝ)) = ((-q.num : ℤ) : ℝ) := by
        have hqdef : (q : ℝ) = (q.num : ℝ) / (d : ℝ) := Rat.cast_def q
        have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast hd1.ne'
        rw [hqdef]
        push_cast
        field_simp [hd0]
      rw [hmul]
      exact Int.fract_intCast _
    have h2 := hsum d hd1
    rw [h0, zero_add] at h2
    linarith [Int.fract_lt_one (-((d : ℝ) * r₂)), Int.fract_lt_one (-((d : ℝ) * r₃))]
  have hirr_α : Irrational (1 / α) :=
    hirr_of_rat (1 / α) (1 / β) (1 / γ) fun n hn => by
      simpa [div_eq_mul_inv] using hfract_neg_two n hn
  have hirr_β : Irrational (1 / β) :=
    hirr_of_rat (1 / β) (1 / α) (1 / γ) fun n hn => by
      have := hfract_neg_two n hn
      simp only [div_eq_mul_inv] at this ⊢
      linarith
  have hirr_γ : Irrational (1 / γ) :=
    hirr_of_rat (1 / γ) (1 / α) (1 / β) fun n hn => by
      have := hfract_neg_two n hn
      simp only [div_eq_mul_inv] at this ⊢
      linarith
  have hfract_pos_one : ∀ n : ℕ, 1 ≤ n →
      Int.fract ((n : ℝ) * (1 / α)) + Int.fract ((n : ℝ) * (1 / β)) + Int.fract ((n : ℝ) * (1 / γ)) = 1 := by
    intro n hn
    have h2 := hfract_neg_two n hn
    simp only [div_eq_mul_inv] at h2
    rw [fract_neg_of_irrational hirr_α hn, fract_neg_of_irrational hirr_β hn,
      fract_neg_of_irrational hirr_γ hn] at h2
    linarith
  obtain ⟨N₁, hN₁⟩ := irrational_fract_avg_gt_third hirr_α
  obtain ⟨N₂, hN₂⟩ := irrational_fract_avg_gt_third hirr_β
  obtain ⟨N₃, hN₃⟩ := irrational_fract_avg_gt_third hirr_γ
  let N : ℕ := max 1 (max N₁ (max N₂ N₃))
  have h1 := hN₁ N (le_trans (le_max_left _ _) (le_max_right _ _))
  have h2 := hN₂ N (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _))
  have h3 := hN₃ N (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _))
  have hsumN :
      ∑ n ∈ Finset.Icc 1 N,
        (Int.fract ((n : ℝ) * (1 / α)) + Int.fract ((n : ℝ) * (1 / β)) + Int.fract ((n : ℝ) * (1 / γ))) = (N : ℝ) := by
    calc
      ∑ n ∈ Finset.Icc 1 N,
          (Int.fract ((n : ℝ) * (1 / α)) + Int.fract ((n : ℝ) * (1 / β)) + Int.fract ((n : ℝ) * (1 / γ)))
        = ∑ _n ∈ Finset.Icc 1 N, (1 : ℝ) := by
            refine Finset.sum_congr rfl fun n hn => ?_
            exact hfract_pos_one n (Finset.mem_Icc.mp hn).1
      _ = N := by simp [Nat.card_Icc]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsumN
  linarith

end Putnam1995B6
