/-
Putnam 1995, Problem A-6
========================

Problem (`Problems & Solutions (1995-Present)/TeX/1995.tex`, A--6):
  Each of n people writes down 1, 2, 3 in random order in one column of a
  3 × n matrix, all 6^n choices equally likely. Let the row sums a ≤ b ≤ c
  be rearranged in nondecreasing order. Show that for some n ≥ 1995, it is at
  least four times as likely that (b = a + 1 ∧ c = a + 2) as that (a = b = c).

Solution (`Problems & Solutions (1995-Present)/TeX/1995s.tex`, A--6):
  Let cₙ be the number of 3 × n matrices with equal row sums (deviation (0,0,0)
  from 2n), let sₙ be the number whose sorted row sums form (a, a+1, a+2), and
  let aₙ be the number with row-sum deviation (-1, 0, 1) from 2n.
  By S₃ symmetry, 6 aₙ ≤ sₙ and c_{n+1} = 6 aₙ.
  Thus 4 c_{n+1} ≤ s_{n+1} holds whenever 4 aₙ ≤ a_{n+1}.
  If 4 aₙ > a_{n+1} for all n ≥ 1995, then a_{1995 + k} ≤ 4^k · 6^{1995}.
  Yet for n = 6m + 1, picking the identity permutation (m+1) times and each of
  the other five permutations m times gives
    a_{6m+1} ≥ (6m + 1)! / ((m + 1)! · (m!)^5),
  and for m ≥ 4 the central multinomial factor grows by at least 5^6 = 15625
  per increment of m, outpacing 4^6 = 4096 and yielding a contradiction at
  m = 10000 (n = 60001 ≥ 1995).
-/

import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace Putnam1995A6

open scoped Nat

/-- A `3 × n` matrix whose columns are permutations of `{1, 2, 3}` (modeled as `Equiv.Perm (Fin 3)`). -/
abbrev DigitMat (n : ℕ) := Fin n → Equiv.Perm (Fin 3)

/-- `r`-th row sum of `M`. -/
def rowSum {n : ℕ} (M : DigitMat n) (r : Fin 3) : ℤ :=
  ∑ j : Fin n, (((M j r).val : ℤ) + 1)

/-- Deviation of `r`-th row sum from the mean `2n`. -/
def dev {n : ℕ} (M : DigitMat n) (r : Fin 3) : ℤ :=
  rowSum M r - 2 * n

lemma dev_eq_sum {n : ℕ} (M : DigitMat n) (r : Fin 3) :
    dev M r = ∑ j : Fin n, (((M j r).val : ℤ) - 1) := by
  dsimp only [dev, rowSum]
  have hconst : (2 : ℤ) * n = ∑ _j : Fin n, (2 : ℤ) := by simp
  rw [hconst, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => by ring

/-- Target deviation `(-1, 0, 1)`. -/
def targetDev (r : Fin 3) : ℤ := (r.val : ℤ) - 1

lemma targetDev_injective : Function.Injective targetDev := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> simp [targetDev] at hab <;> rfl

/-- Row sums are all equal (`a = b = c`). -/
def isEqualSums {n : ℕ} (M : DigitMat n) : Prop :=
  rowSum M 0 = rowSum M 1 ∧ rowSum M 1 = rowSum M 2

/-- Sorted row sums form `(a, a + 1, a + 2)`. -/
def isStepSums {n : ℕ} (M : DigitMat n) : Prop :=
  ∃ τ : Equiv.Perm (Fin 3),
    rowSum M (τ 1) = rowSum M (τ 0) + 1 ∧
    rowSum M (τ 2) = rowSum M (τ 0) + 2

/-- Count of `3 × n` permutation matrices with equal row sums. -/
noncomputable def countEqual (n : ℕ) : ℕ :=
  letI : DecidablePred (isEqualSums (n := n)) := Classical.decPred _
  (Finset.univ.filter (isEqualSums (n := n))).card

/-- Count of `3 × n` permutation matrices with step row sums `(a, a+1, a+2)`. -/
noncomputable def countStep (n : ℕ) : ℕ :=
  letI : DecidablePred (isStepSums (n := n)) := Classical.decPred _
  (Finset.univ.filter (isStepSums (n := n))).card

/-- Count of `3 × n` permutation matrices with deviation `targetDev` (`(-1, 0, 1)`). -/
noncomputable def countTarget (n : ℕ) : ℕ :=
  letI : DecidablePred (fun M : DigitMat n => dev M = targetDev) := Classical.decPred _
  (Finset.univ.filter (fun M : DigitMat n => dev M = targetDev)).card

private lemma card_perm_fin3 : Fintype.card (Equiv.Perm (Fin 3)) = 6 := by
  rw [Fintype.card_perm, Fintype.card_fin]
  decide

lemma countTarget_le_six_pow (n : ℕ) : countTarget n ≤ 6 ^ n := by
  classical
  dsimp only [countTarget]
  refine (Finset.card_filter_le _ _).trans_eq ?_
  rw [Finset.card_univ, Fintype.card_fun, card_perm_fin3, Fintype.card_fin]

lemma dev_sum_zero {n : ℕ} (M : DigitMat n) :
    dev M 0 + dev M 1 + dev M 2 = 0 := by
  simp only [dev_eq_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun j _ => ?_
  have hcol : ∑ r : Fin 3, (((M j r).val : ℤ) - 1) = 0 := by
    have hbij : ∑ r : Fin 3, (((M j r).val : ℤ) - 1) = ∑ r : Fin 3, ((r.val : ℤ) - 1) :=
      Fintype.sum_bijective (M j) (M j).bijective _ _ fun r => rfl
    rw [hbij]
    decide
  simpa [Fin.sum_univ_three] using hcol

lemma isEqualSums_iff_dev_zero {n : ℕ} (M : DigitMat n) :
    isEqualSums M ↔ dev M = 0 := by
  constructor
  · rintro ⟨h01, h12⟩
    have hd01 : dev M 0 = dev M 1 := by simp only [dev]; linarith
    have hd12 : dev M 1 = dev M 2 := by simp only [dev]; linarith
    have hsum := dev_sum_zero M
    have h0 : dev M 0 = 0 := by linarith
    have h1 : dev M 1 = 0 := by linarith
    have h2 : dev M 2 = 0 := by linarith
    ext r
    fin_cases r <;> simp [h0, h1, h2]
  · intro h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    have h2 := congrFun h 2
    simp only [Pi.zero_apply, dev] at h0 h1 h2
    constructor <;> linarith

lemma count_perm_target_eq (n : ℕ) (τ : Equiv.Perm (Fin 3)) :
    letI : DecidablePred (fun M : DigitMat n => dev M = fun r => targetDev (τ r)) := Classical.decPred _
    (Finset.univ.filter (fun M : DigitMat n => dev M = fun r => targetDev (τ r))).card =
      countTarget n := by
  classical
  dsimp only [countTarget]
  refine Finset.card_bij (fun M _ j => τ.symm * M j) ?_ ?_ ?_
  · intro M hM
    rw [Finset.mem_filter] at hM ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    ext r
    have hr := congrFun hM.2 (τ.symm r)
    rw [dev_eq_sum, dev_eq_sum] at hr ⊢
    simpa [Equiv.Perm.mul_apply, Equiv.apply_symm_apply] using hr
  · intro M₁ _ M₂ _ h
    ext j r
    have hj := congrFun h j
    have := congrArg (fun p => (τ * p) r) hj
    simpa [Equiv.Perm.mul_apply, Equiv.apply_symm_apply] using this
  · intro M hM
    rw [Finset.mem_filter] at hM
    refine ⟨fun j => τ * M j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · ext r
      have hr := congrFun hM.2 (τ r)
      rw [dev_eq_sum, dev_eq_sum] at hr ⊢
      simpa [Equiv.Perm.mul_apply, targetDev] using hr
    · ext j r
      simp [Equiv.Perm.mul_apply, Equiv.symm_apply_apply]

lemma six_mul_countTarget_le_countStep (n : ℕ) :
    6 * countTarget n ≤ countStep n := by
  classical
  let f : Equiv.Perm (Fin 3) → Finset (DigitMat n) :=
    fun τ => Finset.univ.filter (fun M : DigitMat n => dev M = fun r => targetDev (τ r))
  have hsub : (Finset.univ : Finset (Equiv.Perm (Fin 3))).biUnion f ⊆
      Finset.univ.filter (isStepSums (n := n)) := by
    intro M hM
    rw [Finset.mem_biUnion] at hM
    rcases hM with ⟨τ, _, hMτ⟩
    rw [Finset.mem_filter] at hMτ ⊢
    refine ⟨Finset.mem_univ _, τ.symm, ?_⟩
    have h0 := congrFun hMτ.2 (τ.symm 0)
    have h1 := congrFun hMτ.2 (τ.symm 1)
    have h2 := congrFun hMτ.2 (τ.symm 2)
    simp only [Equiv.apply_symm_apply, targetDev, dev] at h0 h1 h2
    norm_num at h0 h1 h2
    constructor <;> linarith
  have hdisj : (Finset.univ : Set (Equiv.Perm (Fin 3))).PairwiseDisjoint f := by
    intro τ₁ _ τ₂ _ hne
    rw [Finset.disjoint_left]
    intro M hM1 hM2
    rw [Finset.mem_filter] at hM1 hM2
    apply hne
    ext r
    have h1 := congrFun hM1.2 r
    have h2 := congrFun hM2.2 r
    exact targetDev_injective (h1.symm.trans h2)
  have hcard_union : ((Finset.univ : Finset (Equiv.Perm (Fin 3))).biUnion f).card =
      ∑ τ : Equiv.Perm (Fin 3), (f τ).card :=
    Finset.card_biUnion (fun a ha b hb hab => hdisj ha hb hab)
  have hcard_each : ∀ τ : Equiv.Perm (Fin 3), (f τ).card = countTarget n :=
    count_perm_target_eq n
  have hsum_eq : ∑ τ : Equiv.Perm (Fin 3), (f τ).card = 6 * countTarget n := by
    simp only [hcard_each, Finset.sum_const, Finset.card_univ, card_perm_fin3, smul_eq_mul]
  rw [← hsum_eq, ← hcard_union]
  exact Finset.card_le_card hsub

lemma countEqual_succ_eq (n : ℕ) :
    countEqual (n + 1) = 6 * countTarget n := by
  classical
  let rev : Equiv.Perm (Fin 3) := Equiv.swap 0 2
  have hrev : ∀ r : Fin 3, targetDev (rev r) = -targetDev r := by
    intro r
    fin_cases r <;> decide
  let S : Equiv.Perm (Fin 3) → Finset (DigitMat (n + 1)) :=
    fun σ => Finset.univ.filter (fun M : DigitMat (n + 1) =>
      isEqualSums M ∧ M (Fin.last n) = σ)
  have hunion : Finset.univ.filter (isEqualSums (n := n + 1)) =
      (Finset.univ : Finset (Equiv.Perm (Fin 3))).biUnion S := by
    ext M
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, S]
    constructor
    · intro h
      exact ⟨M (Fin.last n), h, rfl⟩
    · rintro ⟨σ, h, _⟩
      exact h
  have hdisj : (Finset.univ : Set (Equiv.Perm (Fin 3))).PairwiseDisjoint S := by
    intro σ₁ _ σ₂ _ hne
    rw [Finset.disjoint_left]
    intro M h1 h2
    rw [Finset.mem_filter] at h1 h2
    exact hne (h1.2.2.symm.trans h2.2.2)
  have hS_card : ∀ σ : Equiv.Perm (Fin 3), (S σ).card = countTarget n := by
    intro σ
    rw [← count_perm_target_eq n (rev * σ)]
    refine Finset.card_bij (fun M _ => Fin.init M) ?_ ?_ ?_
    · intro M hM
      rw [Finset.mem_filter] at hM ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      have hdev0 : dev M = 0 := (isEqualSums_iff_dev_zero M).mp hM.2.1
      have hsnoc : Fin.snoc (Fin.init M) σ = M := by
        rw [← hM.2.2]
        exact Fin.snoc_init_self M
      ext r
      have hr := congrFun hdev0 r
      rw [← hsnoc] at hr
      rw [dev_eq_sum, Fin.sum_univ_castSucc] at hr
      simp only [Fin.snoc_castSucc, Fin.snoc_last, Pi.zero_apply] at hr
      have hinit : dev (Fin.init M) r = ∑ j : Fin n, (((Fin.init M j r).val : ℤ) - 1) :=
        dev_eq_sum (Fin.init M) r
      rw [← hinit] at hr
      have hneg : targetDev ((rev * σ) r) = -(((σ r).val : ℤ) - 1) := by
        simpa [Equiv.Perm.mul_apply, targetDev] using hrev (σ r)
      linarith
    · intro M₁ hM₁ M₂ hM₂ hinit
      rw [Finset.mem_filter] at hM₁ hM₂
      rw [← Fin.snoc_init_self M₁, ← Fin.snoc_init_self M₂, hinit, hM₁.2.2, hM₂.2.2]
    · intro M' hM'
      rw [Finset.mem_filter] at hM'
      refine ⟨Fin.snoc M' σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
      · rw [isEqualSums_iff_dev_zero]
        ext r
        rw [dev_eq_sum, Fin.sum_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last, Pi.zero_apply]
        have hinit := congrFun hM'.2 r
        rw [dev_eq_sum] at hinit
        have hneg : targetDev ((rev * σ) r) = -(((σ r).val : ℤ) - 1) := by
          simpa [Equiv.Perm.mul_apply, targetDev] using hrev (σ r)
        linarith
      · simp
      · ext j r
        simp [Fin.init_snoc]
  rw [hunion, Finset.card_biUnion (fun a ha b hb hab => hdisj ha hb hab)]
  simp [hS_card, card_perm_fin3]

private lemma card_filter_last_split {N : ℕ} (f : Fin (N + 1) → Equiv.Perm (Fin 3))
    (i : Equiv.Perm (Fin 3)) :
    (Finset.univ.filter (fun j : Fin (N + 1) => f j = i)).card =
      (Finset.univ.filter (fun j : Fin N => Fin.init f j = i)).card +
        (if f (Fin.last N) = i then 1 else 0) := by
  classical
  simp only [Finset.card_filter, Fin.sum_univ_castSucc]
  rfl

private lemma card_fiber_eq_mul_factorial :
    ∀ (N : ℕ) (c : Equiv.Perm (Fin 3) → ℕ), ∑ i : Equiv.Perm (Fin 3), c i = N →
      (Finset.univ.filter (fun f : Fin N → Equiv.Perm (Fin 3) =>
        ∀ i : Equiv.Perm (Fin 3),
          (Finset.univ.filter (fun j : Fin N => f j = i)).card = c i)).card *
          (∏ i : Equiv.Perm (Fin 3), (c i)!) = N ! := by
  classical
  intro N
  induction N with
  | zero =>
    intro c hc
    have hc0 : ∀ i : Equiv.Perm (Fin 3), c i = 0 := by
      intro i
      have hle : c i ≤ ∑ j : Equiv.Perm (Fin 3), c j :=
        Finset.single_le_sum (fun j _ => Nat.zero_le (c j)) (Finset.mem_univ i)
      omega
    have hcard1 :
        (Finset.univ.filter (fun f : Fin 0 → Equiv.Perm (Fin 3) =>
          ∀ i : Equiv.Perm (Fin 3),
            (Finset.univ.filter (fun j : Fin 0 => f j = i)).card = c i)).card = 1 := by
      have hsub :
          Finset.univ.filter (fun f : Fin 0 → Equiv.Perm (Fin 3) =>
            ∀ i : Equiv.Perm (Fin 3),
              (Finset.univ.filter (fun j : Fin 0 => f j = i)).card = c i) =
            Finset.univ := by
        ext f
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        intro i
        simp [hc0 i]
      rw [hsub, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, pow_zero]
    have hprod1 : ∏ i : Equiv.Perm (Fin 3), (c i)! = 1 := by simp [hc0]
    rw [hcard1, hprod1]
    decide
  | succ N ih =>
    intro c hc
    let F := Finset.univ.filter (fun f : Fin (N + 1) → Equiv.Perm (Fin 3) =>
      ∀ i : Equiv.Perm (Fin 3), (Finset.univ.filter (fun j : Fin (N + 1) => f j = i)).card = c i)
    let S : Equiv.Perm (Fin 3) → Finset (Fin (N + 1) → Equiv.Perm (Fin 3)) :=
      fun x => F.filter (fun f => f (Fin.last N) = x)
    have hunion : F = Finset.univ.biUnion S := by
      ext f
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter, S]
      constructor
      · intro hf
        exact ⟨f (Fin.last N), hf, rfl⟩
      · rintro ⟨x, hf, _⟩
        exact hf
    have hdisj : (Finset.univ : Set (Equiv.Perm (Fin 3))).PairwiseDisjoint S := by
      intro x _ y _ hxy
      rw [Finset.disjoint_left]
      intro f hf1 hf2
      rw [Finset.mem_filter] at hf1 hf2
      exact hxy (hf1.2.symm.trans hf2.2)
    have hSx : ∀ x : Equiv.Perm (Fin 3),
        (S x).card * (∏ i : Equiv.Perm (Fin 3), (c i)!) = c x * N ! := by
      intro x
      by_cases hcx : c x = 0
      · have hzero : S x = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro f hf
          rw [Finset.mem_filter] at hf
          have hfx := (Finset.mem_filter.mp hf.1).2 x
          have hmem : Fin.last N ∈ Finset.univ.filter (fun j : Fin (N + 1) => f j = x) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf.2⟩
          have hpos : 0 < (Finset.univ.filter (fun j : Fin (N + 1) => f j = x)).card :=
            Finset.card_pos.mpr ⟨_, hmem⟩
          omega
        simp [hzero, hcx]
      · let c' : Equiv.Perm (Fin 3) → ℕ := Function.update c x (c x - 1)
        have hc' : ∑ i : Equiv.Perm (Fin 3), c' i = N := by
          have hsum_upd : ∑ i : Equiv.Perm (Fin 3), c' i + c x =
              ∑ i : Equiv.Perm (Fin 3), c i + (c x - 1) := by
            rw [← Finset.add_sum_erase Finset.univ c' (Finset.mem_univ x),
                ← Finset.add_sum_erase Finset.univ c (Finset.mem_univ x)]
            have herase : ∑ i ∈ Finset.univ.erase x, c' i =
                ∑ i ∈ Finset.univ.erase x, c i :=
              Finset.sum_congr rfl fun i hi => Function.update_of_ne (Finset.ne_of_mem_erase hi) _ c
            rw [herase, Function.update_self]
            ring
          omega
        have hbij : (S x).card = (Finset.univ.filter (fun f : Fin N → Equiv.Perm (Fin 3) =>
            ∀ i : Equiv.Perm (Fin 3),
              (Finset.univ.filter (fun j : Fin N => f j = i)).card = c' i)).card := by
          refine Finset.card_bij (fun f _ => Fin.init f) ?_ ?_ ?_
          · intro f hf
            rw [Finset.mem_filter] at hf
            have hfc := (Finset.mem_filter.mp hf.1).2
            rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ _, fun i => ?_⟩
            have hsp := card_filter_last_split f i
            rw [hf.2, hfc i] at hsp
            by_cases hxi : x = i
            · subst hxi
              simp only [↓reduceIte, c', Function.update_self] at hsp ⊢
              omega
            · have hne : i ≠ x := Ne.symm hxi
              simp only [hxi, ↓reduceIte, add_zero, c', Function.update_of_ne hne] at hsp ⊢
              omega
          · intro f₁ hf₁ f₂ hf₂ hinit
            rw [Finset.mem_filter] at hf₁ hf₂
            rw [← Fin.snoc_init_self f₁, ← Fin.snoc_init_self f₂, hinit, hf₁.2, hf₂.2]
          · intro f' hf'
            rw [Finset.mem_filter] at hf'
            refine ⟨Fin.snoc f' x, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩, ?_⟩
            · intro i
              rw [card_filter_last_split, Fin.snoc_last]
              have hinit_eq : Fin.init (Fin.snoc f' x) = f' := by ext j r; simp [Fin.init_snoc]
              rw [hinit_eq, hf'.2 i]
              by_cases hxi : x = i
              · subst hxi
                simp only [↓reduceIte, c', Function.update_self]
                omega
              · have hne : i ≠ x := Ne.symm hxi
                simp only [hxi, ↓reduceIte, add_zero, c', Function.update_of_ne hne]
            · simp
            · ext j r; simp [Fin.init_snoc]
        have hprod_eq : ∏ i : Equiv.Perm (Fin 3), (c i)! =
            c x * ∏ i : Equiv.Perm (Fin 3), (c' i)! := by
          rw [← Finset.mul_prod_erase Finset.univ (fun i => (c i)!) (Finset.mem_univ x),
              ← Finset.mul_prod_erase Finset.univ (fun i => (c' i)!) (Finset.mem_univ x)]
          have herase : ∏ i ∈ Finset.univ.erase x, (c' i)! =
              ∏ i ∈ Finset.univ.erase x, (c i)! :=
            Finset.prod_congr rfl fun i hi => by
              simp [c', Function.update_of_ne (Finset.ne_of_mem_erase hi)]
          rw [herase, show c' x = c x - 1 from Function.update_self x (c x - 1) c]
          have hfac : (c x)! = c x * (c x - 1)! := Nat.mul_factorial_pred (Nat.pos_of_ne_zero hcx)
          rw [hfac]
          ring
        rw [hbij, hprod_eq]
        calc
          (Finset.univ.filter _).card * (c x * ∏ i, (c' i)!)
            = c x * ((Finset.univ.filter _).card * ∏ i, (c' i)!) := by ring
          _ = c x * N ! := by rw [ih c' hc']
    calc
      F.card * ∏ i : Equiv.Perm (Fin 3), (c i)!
        = (∑ x : Equiv.Perm (Fin 3), (S x).card) * ∏ i : Equiv.Perm (Fin 3), (c i)! := by
            rw [hunion, Finset.card_biUnion (fun a ha b hb hab => hdisj ha hb hab)]
      _ = ∑ x : Equiv.Perm (Fin 3), (S x).card * ∏ i : Equiv.Perm (Fin 3), (c i)! := Finset.sum_mul _ _ _
      _ = ∑ x : Equiv.Perm (Fin 3), c x * N ! := Finset.sum_congr rfl fun x _ => hSx x
      _ = (∑ x : Equiv.Perm (Fin 3), c x) * N ! := (Finset.sum_mul _ _ _).symm
      _ = (N + 1) * N ! := by rw [hc]
      _ = (N + 1)! := (Nat.factorial_succ N).symm

private lemma sum_perm_dev_zero (r : Fin 3) :
    ∑ σ : Equiv.Perm (Fin 3), (((σ r).val : ℤ) - 1) = 0 := by
  fin_cases r <;> decide

private lemma countTarget_multinomial_lower (m : ℕ) :
    (6 * m + 1)! ≤ countTarget (6 * m + 1) * ((m + 1)! * (m !) ^ 5) := by
  classical
  let c : Equiv.Perm (Fin 3) → ℕ := fun σ => if σ = 1 then m + 1 else m
  have hc_sum : ∑ σ : Equiv.Perm (Fin 3), c σ = 6 * m + 1 := by
    have h1 : ∑ σ : Equiv.Perm (Fin 3), (if σ = (1 : Equiv.Perm (Fin 3)) then 1 else 0) = 1 := by simp
    have h2 : ∀ σ : Equiv.Perm (Fin 3), c σ = m + (if σ = 1 then 1 else 0) := by
      intro σ; by_cases h : σ = 1 <;> simp [c, h]
    simp_rw [h2, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, card_perm_fin3,
      smul_eq_mul, h1]
  have hc_prod : ∏ σ : Equiv.Perm (Fin 3), (c σ)! = (m + 1)! * (m !) ^ 5 := by
    rw [← Finset.mul_prod_erase Finset.univ (fun σ => (c σ)!) (Finset.mem_univ (1 : Equiv.Perm (Fin 3)))]
    have h1 : c 1 = m + 1 := by simp [c]
    have hrest : ∀ σ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin 3)), (c σ)! = m ! := by
      intro σ hσ
      simp [c, Finset.ne_of_mem_erase hσ]
    rw [h1, Finset.prod_congr rfl hrest, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, card_perm_fin3]
  let F := Finset.univ.filter (fun M : DigitMat (6 * m + 1) =>
    ∀ σ : Equiv.Perm (Fin 3), (Finset.univ.filter (fun j : Fin (6 * m + 1) => M j = σ)).card = c σ)
  have hsub : F ⊆ Finset.univ.filter (fun M : DigitMat (6 * m + 1) => dev M = targetDev) := by
    intro M hM
    rw [Finset.mem_filter] at hM ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    ext r
    rw [dev_eq_sum]
    have hfib :
        ∑ j : Fin (6 * m + 1), (((M j r).val : ℤ) - 1) =
          ∑ σ ∈ Finset.univ,
            ∑ _j ∈ Finset.univ.filter (fun j : Fin (6 * m + 1) => M j = σ),
              (((σ r).val : ℤ) - 1) := by
      rw [← Finset.sum_fiberwise (Finset.univ : Finset (Fin (6 * m + 1))) M
        (fun j => (((M j r).val : ℤ) - 1))]
      refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun j hj => ?_
      rw [(Finset.mem_filter.mp hj).2]
    rw [hfib]
    simp_rw [Finset.sum_const, nsmul_eq_mul, hM.2]
    have hcalc :
        ∑ σ : Equiv.Perm (Fin 3), (c σ : ℤ) * (((σ r).val : ℤ) - 1) =
          (m : ℤ) * (∑ σ : Equiv.Perm (Fin 3), (((σ r).val : ℤ) - 1)) +
            ((((1 : Equiv.Perm (Fin 3)) r).val : ℤ) - 1) := by
      have hterm : ∀ σ : Equiv.Perm (Fin 3),
          (c σ : ℤ) * (((σ r).val : ℤ) - 1) =
            (m : ℤ) * (((σ r).val : ℤ) - 1) +
              (if σ = 1 then (((σ r).val : ℤ) - 1) else 0) := by
        intro σ
        by_cases h : σ = 1
        · simp [c, h]; ring
        · simp [c, h]
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
    rw [hcalc, sum_perm_dev_zero r, mul_zero, zero_add]
    rfl
  have hle : F.card ≤ countTarget (6 * m + 1) := Finset.card_le_card hsub
  have heq := card_fiber_eq_mul_factorial (6 * m + 1) c hc_sum
  rw [hc_prod] at heq
  nlinarith

private lemma central_multinomial_step (m : ℕ) (hm : 4 ≤ m) :
    15625 * ((6 * m)! * ((m + 1)!) ^ 6) ≤ (6 * (m + 1))! * (m !) ^ 6 := by
  have hf1 : 5 * (m + 1) ≤ 6 * m + 1 := by omega
  have hf2 : 5 * (m + 1) ≤ 6 * m + 2 := by omega
  have hf3 : 5 * (m + 1) ≤ 6 * m + 3 := by omega
  have hf4 : 5 * (m + 1) ≤ 6 * m + 4 := by omega
  have hf5 : 5 * (m + 1) ≤ 6 * m + 5 := by omega
  have hf6 : 5 * (m + 1) ≤ 6 * m + 6 := by omega
  have hprod : 15625 * (m + 1) ^ 6 ≤
      (6 * m + 6) * (6 * m + 5) * (6 * m + 4) * (6 * m + 3) * (6 * m + 2) * (6 * m + 1) := by
    have h6 : (5 * (m + 1)) ^ 6 ≤
        (6 * m + 6) * (6 * m + 5) * (6 * m + 4) * (6 * m + 3) * (6 * m + 2) * (6 * m + 1) := by
      calc
        (5 * (m + 1)) ^ 6 =
            (5 * (m + 1)) * (5 * (m + 1)) * (5 * (m + 1)) *
              (5 * (m + 1)) * (5 * (m + 1)) * (5 * (m + 1)) := by ring
        _ ≤ (6 * m + 6) * (6 * m + 5) * (6 * m + 4) * (6 * m + 3) * (6 * m + 2) * (6 * m + 1) := by
            gcongr
    linarith [show 15625 * (m + 1) ^ 6 = (5 * (m + 1)) ^ 6 by ring]
  have hfac6 : (6 * (m + 1))! =
      (6 * m + 6) * (6 * m + 5) * (6 * m + 4) * (6 * m + 3) * (6 * m + 2) * (6 * m + 1) * (6 * m)! := by
    rw [show 6 * (m + 1) = 6 * m + 6 by omega]
    simp only [Nat.factorial_succ]
    ring
  have hfac_m : ((m + 1)!) ^ 6 = (m + 1) ^ 6 * (m !) ^ 6 := by
    rw [Nat.factorial_succ]
    ring
  rw [hfac6, hfac_m]
  nlinarith [Nat.zero_le ((6 * m)!), Nat.zero_le ((m !) ^ 6)]

private lemma central_multinomial_growth (k : ℕ) :
    15625 ^ k * ((6 * 4)! * ((k + 4)!) ^ 6) ≤ (6 * (k + 4))! * (4 !) ^ 6 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep := central_multinomial_step (k + 4) (by omega)
    have hmul :
        15625 ^ (k + 1) * ((6 * 4)! * ((k + 1 + 4)!) ^ 6) * ((6 * (k + 4))! * ((k + 4)!) ^ 6) ≤
          (15625 * ((6 * (k + 4))! * ((k + 4 + 1)!) ^ 6)) *
            (15625 ^ k * ((6 * 4)! * ((k + 4)!) ^ 6)) := by
      have heq : k + 1 + 4 = k + 4 + 1 := by omega
      rw [heq, pow_succ']
      ring_nf
      exact le_rfl
    have hmul2 :
        (15625 * ((6 * (k + 4))! * ((k + 4 + 1)!) ^ 6)) *
            (15625 ^ k * ((6 * 4)! * ((k + 4)!) ^ 6)) ≤
          ((6 * (k + 4 + 1))! * ((k + 4)!) ^ 6) * ((6 * (k + 4))! * (4 !) ^ 6) :=
      Nat.mul_le_mul hstep ih
    have hrearr :
        ((6 * (k + 4 + 1))! * ((k + 4)!) ^ 6) * ((6 * (k + 4))! * (4 !) ^ 6) =
          ((6 * (k + 1 + 4))! * (4 !) ^ 6) * ((6 * (k + 4))! * ((k + 4)!) ^ 6) := by
      have heq : k + 1 + 4 = k + 4 + 1 := by omega
      rw [heq]
      ring
    have hfin := hmul.trans hmul2
    rw [hrearr] at hfin
    have hpos : 0 < (6 * (k + 4))! * ((k + 4)!) ^ 6 :=
      Nat.mul_pos (Nat.factorial_pos _) (pow_pos (Nat.factorial_pos _) 6)
    exact Nat.le_of_mul_le_mul_right hfin hpos

/-- **Putnam 1995 A-6**: There exists `n ≥ 1995` such that
    `4 * countEqual n ≤ countStep n` (since all `6^n` matrices are equally likely,
    the step-sum event is at least four times as likely as the equal-sum event). -/
theorem putnam_1995_A6 :
    ∃ n : ℕ, 1995 ≤ n ∧ 4 * countEqual n ≤ countStep n := by
  by_contra h
  push Not at h
  have hstep_lt : ∀ n : ℕ, 1995 ≤ n → countTarget (n + 1) < 4 * countTarget n := by
    intro n hn
    have hlt := h (n + 1) (by omega)
    have h1 := six_mul_countTarget_le_countStep (n + 1)
    have h2 := countEqual_succ_eq n
    omega
  have hpow_le : ∀ k : ℕ, countTarget (1995 + k) ≤ 4 ^ k * countTarget 1995 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hlt := hstep_lt (1995 + k) (by omega)
      rw [← Nat.add_assoc, pow_succ']
      omega
  let m : ℕ := 10000
  have hn_ge : 1995 ≤ 6 * m + 1 := by decide
  have hk_eq : 1995 + (6 * m + 1 - 1995) = 6 * m + 1 := by omega
  have h_upper : countTarget (6 * m + 1) ≤ 4 ^ (6 * m + 1 - 1995) * 6 ^ 1995 := by
    calc
      countTarget (6 * m + 1) = countTarget (1995 + (6 * m + 1 - 1995)) := by rw [hk_eq]
      _ ≤ 4 ^ (6 * m + 1 - 1995) * countTarget 1995 := hpow_le (6 * m + 1 - 1995)
      _ ≤ 4 ^ (6 * m + 1 - 1995) * 6 ^ 1995 := Nat.mul_le_mul_left _ (countTarget_le_six_pow 1995)
  have h_lower := countTarget_multinomial_lower m
  have h_growth := central_multinomial_growth (m - 4)
  have hm4 : m - 4 + 4 = m := by decide
  rw [hm4] at h_growth
  have h_comb : 15625 ^ (m - 4) * ((6 * 4)! * (m + 1) * (m !) ^ 6) ≤
      countTarget (6 * m + 1) * ((m + 1)! * (m !) ^ 5) * (4 !) ^ 6 := by
    have h6m1 : (6 * m + 1)! = (6 * m + 1) * (6 * m)! := Nat.factorial_succ (6 * m)
    have h_le : m + 1 ≤ 6 * m + 1 := by omega
    have hge1 : 15625 ^ (m - 4) * ((6 * 4)! * (m + 1) * (m !) ^ 6) ≤
        ((6 * m + 1) * (6 * m)!) * (4 !) ^ 6 := by
      calc
        15625 ^ (m - 4) * ((6 * 4)! * (m + 1) * (m !) ^ 6)
          = (m + 1) * (15625 ^ (m - 4) * ((6 * 4)! * (m !) ^ 6)) := by ring
        _ ≤ (6 * m + 1) * ((6 * m)! * (4 !) ^ 6) := Nat.mul_le_mul h_le h_growth
        _ = ((6 * m + 1) * (6 * m)!) * (4 !) ^ 6 := by ring
    rw [← h6m1] at hge1
    exact hge1.trans (Nat.mul_le_mul_right _ h_lower)
  have hm_fac : (m + 1)! * (m !) ^ 5 = (m + 1) * (m !) ^ 6 := by
    rw [Nat.factorial_succ]
    ring
  rw [hm_fac] at h_comb
  have h_simp : 15625 ^ (m - 4) * (6 * 4)! ≤ 4 ^ (6 * m + 1 - 1995) * 6 ^ 1995 * (4 !) ^ 6 := by
    have h1 : 15625 ^ (m - 4) * (6 * 4)! * ((m + 1) * (m !) ^ 6) ≤
        (4 ^ (6 * m + 1 - 1995) * 6 ^ 1995 * (4 !) ^ 6) * ((m + 1) * (m !) ^ 6) := by
      calc
        15625 ^ (m - 4) * (6 * 4)! * ((m + 1) * (m !) ^ 6)
          = 15625 ^ (m - 4) * ((6 * 4)! * (m + 1) * (m !) ^ 6) := by ring
        _ ≤ countTarget (6 * m + 1) * ((m + 1) * (m !) ^ 6) * (4 !) ^ 6 := h_comb
        _ ≤ (4 ^ (6 * m + 1 - 1995) * 6 ^ 1995) * ((m + 1) * (m !) ^ 6) * (4 !) ^ 6 := by
            gcongr
        _ = (4 ^ (6 * m + 1 - 1995) * 6 ^ 1995 * (4 !) ^ 6) * ((m + 1) * (m !) ^ 6) := by ring
    have hpos : 0 < (m + 1) * (m !) ^ 6 :=
      Nat.mul_pos (Nat.succ_pos m) (pow_pos (Nat.factorial_pos m) 6)
    exact Nat.le_of_mul_le_mul_right h1 hpos
  have h6_bound : 6 ^ 1995 ≤ 4 ^ 2994 := by
    have h6_le : 6 ^ 1995 ≤ 6 ^ 1996 := Nat.pow_le_pow_right (by decide) (by decide)
    have h36 : (6 : ℕ) ^ 2 ≤ 4 ^ 3 := by decide
    calc
      6 ^ 1995 ≤ (6 ^ 2) ^ 998 := by simpa [← pow_mul] using h6_le
      _ ≤ (4 ^ 3) ^ 998 := Nat.pow_le_pow_left h36 998
      _ = 4 ^ 2994 := by ring
  have h24_fac : (4 !) ^ 6 ≤ (6 * 4)! := by decide
  have h_cancel24 : 15625 ^ (m - 4) ≤ 4 ^ (6 * m + 1 - 1995 + 2994) := by
    have h2 : 15625 ^ (m - 4) * (6 * 4)! ≤ 4 ^ (6 * m + 1 - 1995 + 2994) * (6 * 4)! := by
      calc
        15625 ^ (m - 4) * (6 * 4)! ≤ 4 ^ (6 * m + 1 - 1995) * 6 ^ 1995 * (4 !) ^ 6 := h_simp
        _ ≤ 4 ^ (6 * m + 1 - 1995) * 4 ^ 2994 * (6 * 4)! := by gcongr
        _ = 4 ^ (6 * m + 1 - 1995 + 2994) * (6 * 4)! := by rw [← pow_add]
    exact Nat.le_of_mul_le_mul_right h2 (Nat.factorial_pos _)
  have hexp_le : 6 * m + 1 - 1995 + 2994 ≤ 6 * 10167 := by decide
  have hrhs_le : 4 ^ (6 * m + 1 - 1995 + 2994) ≤ 4096 ^ 10167 := by
    calc
      4 ^ (6 * m + 1 - 1995 + 2994) ≤ 4 ^ (6 * 10167) := Nat.pow_le_pow_right (by decide) hexp_le
      _ = (4 ^ 6) ^ 10167 := by ring
      _ = 4096 ^ 10167 := by norm_num
  have hlhs_gt : 4096 ^ 10167 < 15625 ^ (m - 4) := by
    have h15 : 3 * 4096 ≤ 15625 := by decide
    have h38 : 4096 < 3 ^ 8 := by decide
    have hm4_eq : m - 4 = 9996 := by decide
    rw [hm4_eq]
    calc
      4096 ^ 10167 < 4096 ^ 1249 * 4096 ^ 9996 := by
            rw [← pow_add]
            exact Nat.pow_lt_pow_right (by decide) (by decide)
      _ ≤ (3 ^ 8) ^ 1249 * 4096 ^ 9996 := by gcongr
      _ ≤ 3 ^ 9996 * 4096 ^ 9996 := by
            have h9 : 8 * 1249 ≤ 9996 := by decide
            rw [← pow_mul]
            exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) h9)
      _ = (3 * 4096) ^ 9996 := by ring
      _ ≤ 15625 ^ 9996 := Nat.pow_le_pow_left h15 9996
  omega

end Putnam1995A6
