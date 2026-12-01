/-
Putnam 1995, Problem B-5
========================

Problem (`Problems & Solutions (1995-Present)/TeX/1995.tex`, B--5):
  A game starts with four heaps of beans, containing 3, 4, 5, and 6 beans.
  The two players move alternately. A move consists of taking either:
    a) one bean from a heap, provided at least two beans are left behind, or
    b) a complete heap of two or three beans.
  The player who takes the last heap wins. To win the game, do you want to
  move first or second? Give a winning strategy.

Solution (`Problems & Solutions (1995-Present)/TeX/1995s.tex`, B--5):
  By Sprague-Grundy theory, a single heap of size k ≤ 6 has nim-value:
    g(0) = 0, g(1) = 0, g(2) = 1, g(3) = 2, g(4) = 0, g(5) = 1, g(6) = 0.
  The starting state (3, 4, 5, 6) has nim-value 2 ⊕ 0 ⊕ 1 ⊕ 0 = 3 ≠ 0, so the
  first player wins (beginning by reducing the heap of 3 to 2, leaving
  nim-value 1 ⊕ 0 ⊕ 1 ⊕ 0 = 0).
-/

import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.SimpRw

namespace Putnam1995B5

/-- Four-heap game state. -/
abbrev State := Fin 4 → ℕ

/-- Valid single-heap transitions: take 1 leaving ≥ 2 (so `k ≥ 3 ↦ k - 1`),
    or remove an entire heap of size 2 or 3 (`2 ↦ 0` or `3 ↦ 0`). -/
def ValidHeapMove (a b : ℕ) : Prop :=
  (3 ≤ a ∧ b = a - 1) ∨ ((a = 2 ∨ a = 3) ∧ b = 0)
  deriving Decidable

/-- Valid game move on one of the four heaps. -/
def ValidMove (s t : State) : Prop :=
  ∃ i : Fin 4, ValidHeapMove (s i) (t i) ∧ ∀ j : Fin 4, j ≠ i → t j = s j

/-- Total bean count strictly decreases on every valid move. -/
lemma sum_lt_of_validMove {s t : State} (h : ValidMove s t) :
    (t 0 + t 1 + t 2 + t 3) < (s 0 + s 1 + s 2 + s 3) := by
  rcases h with ⟨i, hi, hrest⟩
  have hlt : t i < s i := by
    rcases hi with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> omega
  fin_cases i
  · have h1 := hrest 1 (by decide)
    have h2 := hrest 2 (by decide)
    have h3 := hrest 3 (by decide)
    omega
  · have h0 := hrest 0 (by decide)
    have h2 := hrest 2 (by decide)
    have h3 := hrest 3 (by decide)
    omega
  · have h0 := hrest 0 (by decide)
    have h1 := hrest 1 (by decide)
    have h3 := hrest 3 (by decide)
    omega
  · have h0 := hrest 0 (by decide)
    have h1 := hrest 1 (by decide)
    have h2 := hrest 2 (by decide)
    omega

/-- `FirstWins s` holds iff the player to move from `s` has a winning strategy. -/
def FirstWins (s : State) : Prop :=
  ∃ t : State, ValidMove s t ∧ ¬ FirstWins t
termination_by s 0 + s 1 + s 2 + s 3
decreasing_by exact sum_lt_of_validMove ‹ValidMove s t›

/-- Single-heap Sprague-Grundy nim-value (for heaps of size ≤ 6). -/
def nimVal : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | 2 => 1
  | 3 => 2
  | 4 => 0
  | 5 => 1
  | 6 => 0
  | _ => 0

/-- Total nim-sum (XOR) of the four heaps. -/
def stateXor (s : State) : ℕ :=
  nimVal (s 0) ^^^ nimVal (s 1) ^^^ nimVal (s 2) ^^^ nimVal (s 3)

lemma validHeapMove_le6 {a b : ℕ} (ha : a ≤ 6) (h : ValidHeapMove a b) : b ≤ 6 := by
  rcases h with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega

lemma validHeapMove_ne_nimVal {a b : ℕ} (ha : a ≤ 6) (h : ValidHeapMove a b) :
    nimVal b ≠ nimVal a := by
  have hb : b ≤ 6 := validHeapMove_le6 ha h
  rcases h with ⟨h3, rfl⟩ | ⟨h23, rfl⟩
  · interval_cases a <;> decide
  · rcases h23 with rfl | rfl <;> decide

lemma exists_heap_move_nimVal {a v : ℕ} (ha : a ≤ 6) (hv : v < nimVal a) :
    ∃ b : ℕ, ValidHeapMove a b ∧ nimVal b = v := by
  interval_cases a
  · simp [nimVal] at hv
  · simp [nimVal] at hv
  · simp [nimVal] at hv
    obtain rfl : v = 0 := by omega
    exact ⟨0, Or.inr ⟨Or.inl rfl, rfl⟩, rfl⟩
  · simp [nimVal] at hv
    rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl
    · exact ⟨0, Or.inr ⟨Or.inr rfl, rfl⟩, rfl⟩
    · exact ⟨2, Or.inl ⟨by decide, rfl⟩, rfl⟩
  · simp [nimVal] at hv
  · simp [nimVal] at hv
    obtain rfl : v = 0 := by omega
    exact ⟨4, Or.inl ⟨by decide, rfl⟩, rfl⟩
  · simp [nimVal] at hv

private lemma nimVal_le2 {a : ℕ} (ha : a ≤ 6) : nimVal a ≤ 2 := by
  interval_cases a <;> decide

private lemma xor_zero_iff_eq {x y : ℕ} : x ^^^ y = 0 ↔ x = y := Nat.xor_eq_zero

private lemma nim_sum_move_lt {x₀ x₁ x₂ x₃ : ℕ}
    (hx₀ : x₀ ≤ 2) (hx₁ : x₁ ≤ 2) (hx₂ : x₂ ≤ 2) (hx₃ : x₃ ≤ 2)
    (hne : x₀ ^^^ x₁ ^^^ x₂ ^^^ x₃ ≠ 0) :
    (x₁ ^^^ x₂ ^^^ x₃ < x₀) ∨
    (x₀ ^^^ x₂ ^^^ x₃ < x₁) ∨
    (x₀ ^^^ x₁ ^^^ x₃ < x₂) ∨
    (x₀ ^^^ x₁ ^^^ x₂ < x₃) := by
  interval_cases x₀ <;> interval_cases x₁ <;> interval_cases x₂ <;> interval_cases x₃ <;>
    revert hne <;> decide

private lemma nim_sum_preserve_ne {x₀ x₁ x₂ x₃ y : ℕ} (hy : y ≠ x₀)
    (hzero : x₀ ^^^ x₁ ^^^ x₂ ^^^ x₃ = 0) :
    y ^^^ x₁ ^^^ x₂ ^^^ x₃ ≠ 0 := by
  intro h
  have h1 : y = x₁ ^^^ x₂ ^^^ x₃ := by
    have := congrArg (· ^^^ (x₁ ^^^ x₂ ^^^ x₃)) h
    simpa [Nat.xor_assoc] using this
  have h0 : x₀ = x₁ ^^^ x₂ ^^^ x₃ := by
    have := congrArg (· ^^^ (x₁ ^^^ x₂ ^^^ x₃)) hzero
    simpa [Nat.xor_assoc] using this
  exact hy (h1.trans h0.symm)

private lemma validMove_bounded {s t : State} (hs : ∀ i, s i ≤ 6) (h : ValidMove s t) :
    ∀ i, t i ≤ 6 := by
  rcases h with ⟨k, hk, hrest⟩
  intro i
  by_cases hik : i = k
  · subst hik
    exact validHeapMove_le6 (hs i) hk
  · rw [hrest i hik]
    exact hs i

private lemma stateXor_eq_zero_of_move {s t : State} (hs : ∀ i, s i ≤ 6)
    (hzero : stateXor s = 0) (hm : ValidMove s t) : stateXor t ≠ 0 := by
  rcases hm with ⟨i, hi, hrest⟩
  have hne : nimVal (t i) ≠ nimVal (s i) := validHeapMove_ne_nimVal (hs i) hi
  fin_cases i
  · have h1 := hrest 1 (by decide)
    have h2 := hrest 2 (by decide)
    have h3 := hrest 3 (by decide)
    dsimp only [stateXor] at hzero ⊢
    rw [h1, h2, h3]
    exact nim_sum_preserve_ne hne hzero
  · have h0 := hrest 0 (by decide)
    have h2 := hrest 2 (by decide)
    have h3 := hrest 3 (by decide)
    dsimp only [stateXor] at hzero ⊢
    rw [h0, h2, h3]
    have hzero' : nimVal (s 1) ^^^ nimVal (s 0) ^^^ nimVal (s 2) ^^^ nimVal (s 3) = 0 := by
      rw [Nat.xor_comm (nimVal (s 1)) (nimVal (s 0))]
      exact hzero
    rw [Nat.xor_comm (nimVal (s 0)) (nimVal (t 1))]
    exact nim_sum_preserve_ne hne hzero'
  · have h0 := hrest 0 (by decide)
    have h1 := hrest 1 (by decide)
    have h3 := hrest 3 (by decide)
    dsimp only [stateXor] at hzero ⊢
    rw [h0, h1, h3]
    have hzero' : nimVal (s 2) ^^^ nimVal (s 0) ^^^ nimVal (s 1) ^^^ nimVal (s 3) = 0 := by
      have : nimVal (s 0) ^^^ nimVal (s 1) ^^^ nimVal (s 2) =
          nimVal (s 2) ^^^ nimVal (s 0) ^^^ nimVal (s 1) := by
        rw [Nat.xor_comm _ (nimVal (s 2)), Nat.xor_assoc]
      rw [← this]
      exact hzero
    have hgoal' : nimVal (s 0) ^^^ nimVal (s 1) ^^^ nimVal (t 2) ^^^ nimVal (s 3) =
        nimVal (t 2) ^^^ nimVal (s 0) ^^^ nimVal (s 1) ^^^ nimVal (s 3) := by
      rw [Nat.xor_comm _ (nimVal (t 2)), Nat.xor_assoc]
    rw [hgoal']
    exact nim_sum_preserve_ne hne hzero'
  · have h0 := hrest 0 (by decide)
    have h1 := hrest 1 (by decide)
    have h2 := hrest 2 (by decide)
    dsimp only [stateXor] at hzero ⊢
    rw [h0, h1, h2]
    have hzero' : nimVal (s 3) ^^^ (nimVal (s 0) ^^^ nimVal (s 1) ^^^ nimVal (s 2)) = 0 := by
      rw [Nat.xor_comm]
      exact hzero
    have hzero'' : nimVal (s 3) ^^^ nimVal (s 0) ^^^ nimVal (s 1) ^^^ nimVal (s 2) = 0 := by
      simpa [Nat.xor_assoc] using hzero'
    have hgoal' : nimVal (s 0) ^^^ nimVal (s 1) ^^^ nimVal (s 2) ^^^ nimVal (t 3) =
        nimVal (t 3) ^^^ nimVal (s 0) ^^^ nimVal (s 1) ^^^ nimVal (s 2) := by
      rw [Nat.xor_comm]
      simp [Nat.xor_assoc]
    rw [hgoal']
    exact nim_sum_preserve_ne hne hzero''

/-- Sprague-Grundy theorem for states with all heaps `≤ 6`:
    `FirstWins s ↔ stateXor s ≠ 0`. -/
theorem firstWins_iff_stateXor_ne_zero (N : ℕ) :
    ∀ s : State, (∀ i, s i ≤ 6) → s 0 + s 1 + s 2 + s 3 ≤ N →
      (FirstWins s ↔ stateXor s ≠ 0) := by
  induction N with
  | zero =>
    intro s hs hN
    have hs0 : s 0 = 0 ∧ s 1 = 0 ∧ s 2 = 0 ∧ s 3 = 0 := by omega
    have hzero : stateXor s = 0 := by
      simp [stateXor, hs0.1, hs0.2.1, hs0.2.2.1, hs0.2.2.2, nimVal]
    constructor
    · intro fw
      rw [FirstWins] at fw
      rcases fw with ⟨t, ht, _⟩
      have hlt := sum_lt_of_validMove ht
      omega
    · intro hne
      exact False.elim (hne hzero)
  | succ N ih =>
    intro s hs hN
    constructor
    · intro fw
      rw [FirstWins] at fw
      rcases fw with ⟨t, hst, hnot⟩
      have hsum_t : t 0 + t 1 + t 2 + t 3 ≤ N := by
        have := sum_lt_of_validMove hst
        omega
      have ht_win := (ih t (validMove_bounded hs hst) hsum_t).not.mp hnot
      have ht_zero : stateXor t = 0 := not_not.mp ht_win
      by_contra hs_zero
      exact (stateXor_eq_zero_of_move hs hs_zero hst) ht_zero
    · intro hne
      rw [FirstWins]
      have hlt_cases := nim_sum_move_lt (nimVal_le2 (hs 0)) (nimVal_le2 (hs 1))
        (nimVal_le2 (hs 2)) (nimVal_le2 (hs 3)) hne
      rcases hlt_cases with h0 | h1 | h2 | h3
      · obtain ⟨b, hb_move, hb_val⟩ := exists_heap_move_nimVal (hs 0) h0
        let t := Function.update s 0 b
        have hst : ValidMove s t := ⟨0, by simpa [t] using hb_move, fun j hj => by simp [t, hj]⟩
        have ht_zero : stateXor t = 0 := by
          dsimp only [stateXor, t]
          simp [hb_val]
          have := Nat.xor_cancel_right (nimVal (s 1) ^^^ nimVal (s 2) ^^^ nimVal (s 3))
          -- Wait: (x1 ^^^ x2 ^^^ x3) ^^^ x1 ^^^ x2 ^^^ x3 = 0
          simp [Nat.xor_assoc]
        have hsum_t : t 0 + t 1 + t 2 + t 3 ≤ N := by have := sum_lt_of_validMove hst; omega
        exact ⟨t, hst, (ih t (validMove_bounded hs hst) hsum_t).not.mpr (not_not.mpr ht_zero)⟩
      · obtain ⟨b, hb_move, hb_val⟩ := exists_heap_move_nimVal (hs 1) h1
        let t := Function.update s 1 b
        have hst : ValidMove s t := ⟨1, by simpa [t] using hb_move, fun j hj => by simp [t, hj]⟩
        have ht_zero : stateXor t = 0 := by
          dsimp only [stateXor, t]
          simp [hb_val]
          rw [Nat.xor_comm (nimVal (s 0)) (nimVal (s 0) ^^^ nimVal (s 2) ^^^ nimVal (s 3))]
          simp [Nat.xor_assoc]
        have hsum_t : t 0 + t 1 + t 2 + t 3 ≤ N := by have := sum_lt_of_validMove hst; omega
        exact ⟨t, hst, (ih t (validMove_bounded hs hst) hsum_t).not.mpr (not_not.mpr ht_zero)⟩
      · obtain ⟨b, hb_move, hb_val⟩ := exists_heap_move_nimVal (hs 2) h2
        let t := Function.update s 2 b
        have hst : ValidMove s t := ⟨2, by simpa [t] using hb_move, fun j hj => by simp [t, hj]⟩
        have ht_zero : stateXor t = 0 := by
          dsimp only [stateXor, t]
          simp [hb_val]
          have h1 : (nimVal (s 0) ^^^ nimVal (s 1)) ^^^ (nimVal (s 0) ^^^ nimVal (s 1) ^^^ nimVal (s 3)) =
              nimVal (s 3) := by
            rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
          rw [h1, Nat.xor_self]
        have hsum_t : t 0 + t 1 + t 2 + t 3 ≤ N := by have := sum_lt_of_validMove hst; omega
        exact ⟨t, hst, (ih t (validMove_bounded hs hst) hsum_t).not.mpr (not_not.mpr ht_zero)⟩
      · obtain ⟨b, hb_move, hb_val⟩ := exists_heap_move_nimVal (hs 3) h3
        let t := Function.update s 3 b
        have hst : ValidMove s t := ⟨3, by simpa [t] using hb_move, fun j hj => by simp [t, hj]⟩
        have ht_zero : stateXor t = 0 := by
          dsimp only [stateXor, t]
          simp [hb_val, Nat.xor_self]
        have hsum_t : t 0 + t 1 + t 2 + t 3 ≤ N := by have := sum_lt_of_validMove hst; omega
        exact ⟨t, hst, (ih t (validMove_bounded hs hst) hsum_t).not.mpr (not_not.mpr ht_zero)⟩

/-- Initial heap configuration `(3, 4, 5, 6)`. -/
def startState : State := ![3, 4, 5, 6]

/-- Winning opening move: reduce the heap of `3` beans to `2` beans, leaving `(2, 4, 5, 6)`. -/
def openingMoveState : State := ![2, 4, 5, 6]

/-- **Putnam 1995 B-5**: The first player has a winning strategy from `(3, 4, 5, 6)`,
    and reducing the heap of `3` to `2` is a winning opening move. -/
theorem putnam_1995_B5 :
    FirstWins startState ∧ ValidMove startState openingMoveState ∧ ¬ FirstWins openingMoveState := by
  have hs : ∀ i, startState i ≤ 6 := fun i => by fin_cases i <;> decide
  have ht : ∀ i, openingMoveState i ≤ 6 := fun i => by fin_cases i <;> decide
  have hmove : ValidMove startState openingMoveState := by
    refine ⟨0, Or.inl ⟨by decide, by decide⟩, fun j hj => ?_⟩
    fin_cases j
    · contradiction
    · rfl
    · rfl
    · rfl
  have hwin_start : FirstWins startState :=
    (firstWins_iff_stateXor_ne_zero 18 startState hs (by decide)).mpr (by decide)
  have hlose_open : ¬ FirstWins openingMoveState :=
    (firstWins_iff_stateXor_ne_zero 17 openingMoveState ht (by decide)).not.mpr (by decide)
  exact ⟨hwin_start, hmove, hlose_open⟩

end Putnam1995B5
