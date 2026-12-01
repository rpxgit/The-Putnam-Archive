/-
Putnam 1995, Problem A-3
========================

Problem (`Problems & Solutions (1995-Present)/TeX/1995.tex`, A--3):
  The number d₁d₂…d₉ has nine (not necessarily distinct) decimal digits.
  The number e₁e₂…e₉ is such that each of the nine 9-digit numbers formed by
  replacing just one of the digits dᵢ in d₁d₂…d₉ by the corresponding digit eᵢ
  (1 ≤ i ≤ 9) is divisible by 7. The number f₁f₂…f₉ is related to e₁e₂…e₉
  in the same way. Show that, for each i, dᵢ - fᵢ is divisible by 7.

Solution (`Problems & Solutions (1995-Present)/TeX/1995s.tex`, A--3):
  Let D and E be the 9-digit numbers d₁…d₉ and e₁…e₉. We are given
    (eᵢ - dᵢ) · 10^(9-i) + D ≡ 0 (mod 7)
    (fᵢ - eᵢ) · 10^(9-i) + E ≡ 0 (mod 7)
  for each i. Summing the first relation over i gives
    (E - D) + 9D ≡ E + D ≡ 0 (mod 7).
  Adding the first and second relations at any i gives
    (fᵢ - dᵢ) · 10^(9-i) + (E + D) ≡ 0 (mod 7).
  Since E + D ≡ 0 (mod 7) and gcd(10, 7) = 1, we obtain dᵢ - fᵢ ≡ 0 (mod 7).
-/

import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Push
import Mathlib.Tactic.LinearCombination

namespace Putnam1995A3

/-- Value of a 9-digit sequence `g : Fin 9 → ℤ` in base 10. -/
def evalDigits (g : Fin 9 → ℤ) : ℤ :=
  ∑ i : Fin 9, g i * 10 ^ (8 - i.val)

/-- Value of the 9-digit number obtained from `g` by replacing digit `i` with `v`. -/
def replaceDigit (g : Fin 9 → ℤ) (i : Fin 9) (v : ℤ) : ℤ :=
  evalDigits (Function.update g i v)

lemma replaceDigit_eq (g : Fin 9 → ℤ) (i : Fin 9) (v : ℤ) :
    replaceDigit g i v = evalDigits g + (v - g i) * 10 ^ (8 - i.val) := by
  unfold replaceDigit evalDigits
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase Finset.univ (fun j => g j * 10 ^ (8 - j.val)) (Finset.mem_univ i)]
  have hrest :
      ∑ j ∈ Finset.univ.erase i, Function.update g i v j * 10 ^ (8 - j.val) =
      ∑ j ∈ Finset.univ.erase i, g j * 10 ^ (8 - j.val) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [hrest, Function.update_self]
  ring

/-- **Putnam 1995 A-3**: For any 9-element digit sequences `d, e, f : Fin 9 → ℤ`,
    if replacing any single digit `d i` with `e i` yields a multiple of `7`, and
    likewise replacing `e i` with `f i` yields a multiple of `7`, then `7 ∣ d i - f i`
    for every `i : Fin 9`. -/
theorem putnam_1995_A3 (d e f : Fin 9 → ℤ)
    (hde : ∀ i : Fin 9, (7 : ℤ) ∣ replaceDigit d i (e i))
    (hef : ∀ i : Fin 9, (7 : ℤ) ∣ replaceDigit e i (f i)) :
    ∀ i : Fin 9, (7 : ℤ) ∣ d i - f i := by
  haveI : Fact (Nat.Prime 7) := ⟨by decide⟩
  let D : ZMod 7 := (evalDigits d : ZMod 7)
  let E : ZMod 7 := (evalDigits e : ZMod 7)
  have hde_z : ∀ i : Fin 9, ((e i - d i : ℤ) : ZMod 7) * (10 : ZMod 7) ^ (8 - i.val) + D = 0 := by
    intro i
    have h0 : ((replaceDigit d i (e i) : ℤ) : ZMod 7) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mpr (hde i)
    rw [replaceDigit_eq] at h0
    push_cast at h0 ⊢
    linear_combination h0
  have hef_z : ∀ i : Fin 9, ((f i - e i : ℤ) : ZMod 7) * (10 : ZMod 7) ^ (8 - i.val) + E = 0 := by
    intro i
    have h0 : ((replaceDigit e i (f i) : ℤ) : ZMod 7) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mpr (hef i)
    rw [replaceDigit_eq] at h0
    push_cast at h0 ⊢
    linear_combination h0
  have hED_sum : E - D + 9 * D = 0 := by
    have hsum : ∑ i : Fin 9, (((e i - d i : ℤ) : ZMod 7) * (10 : ZMod 7) ^ (8 - i.val) + D) = 0 :=
      Finset.sum_eq_zero fun i _ => hde_z i
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin] at hsum
    have hdiff : ∑ i : Fin 9, ((e i - d i : ℤ) : ZMod 7) * (10 : ZMod 7) ^ (8 - i.val) = E - D := by
      have hsub : evalDigits e - evalDigits d = ∑ i : Fin 9, (e i - d i) * 10 ^ (8 - i.val) := by
        unfold evalDigits
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
      have hcast := congrArg (Int.cast : ℤ → ZMod 7) hsub
      simpa [D, E] using hcast.symm
    rw [hdiff, nsmul_eq_mul] at hsum
    simpa using hsum
  have hED : E + D = 0 := by
    have h7 : (7 : ZMod 7) = 0 := by decide
    linear_combination hED_sum - D * h7
  intro i
  have hadd := congrArg₂ (· + ·) (hde_z i) (hef_z i)
  have hprod : ((f i - d i : ℤ) : ZMod 7) * (10 : ZMod 7) ^ (8 - i.val) = 0 := by
    have h_eq :
        ((e i - d i : ℤ) : ZMod 7) * (10 : ZMod 7) ^ (8 - i.val) + D +
        (((f i - e i : ℤ) : ZMod 7) * (10 : ZMod 7) ^ (8 - i.val) + E) =
        ((f i - d i : ℤ) : ZMod 7) * (10 : ZMod 7) ^ (8 - i.val) + (E + D) := by
      push_cast
      ring
    rw [h_eq, hED, add_zero, zero_add] at hadd
    exact hadd
  have h510 : (5 : ZMod 7) * (10 : ZMod 7) = 1 := by decide
  have hfd : ((f i - d i : ℤ) : ZMod 7) = 0 := by
    have hmul := congrArg (· * (5 : ZMod 7) ^ (8 - i.val)) hprod
    simp only [zero_mul, mul_assoc, ← mul_pow] at hmul
    rw [mul_comm (10 : ZMod 7) 5, h510, one_pow, mul_one] at hmul
    exact hmul
  have hdf : ((d i - f i : ℤ) : ZMod 7) = 0 := by
    push_cast at hfd ⊢
    linear_combination -hfd
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mp hdf

end Putnam1995A3
