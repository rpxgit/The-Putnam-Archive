/-
Putnam 2000, Problem B-2 — Lean 4 Formalization (Core Lean 4, no Mathlib)
=========================================================================

Problem (`Problems & Solutions (1995-Present)/TeX/2000.tex`, B--2):
  Prove that the expression
    (gcd(m, n) / n) * C(n, m)
  is an integer for all pairs of integers n ≥ m ≥ 1.

Solution (`Problems & Solutions (1995-Present)/TeX/2000s.tex`, B--2):
  Since gcd(m, n) is an integer linear combination of m and n, it follows that
    (gcd(m, n) / n) * C(n, m)
  is an integer linear combination of the integers
    (m / n) * C(n, m) = C(n - 1, m - 1)   and   (n / n) * C(n, m) = C(n, m)
  and hence is itself an integer.

Formalization notes:
  Because no external library (such as Mathlib) is installed in this folder,
  this proof is completely self-contained in core Lean 4 (`Init`):
    1. `binom` defines the binomial coefficient via Pascal's recurrence.
    2. `binom_absorption` proves `(k + 1) * C(n + 1, k + 1) = (n + 1) * C(n, k)`,
       giving the key identity `m * C(n, m) = n * C(n - 1, m - 1)` for `m, n ≥ 1`.
    3. `bezout` computes integer Bézout coefficients `(a, b)` via the extended
       Euclidean algorithm, and `bezout_spec` proves `a * m + b * n = gcd(m, n)`.
    4. `putnam_2000_B2_combo` exhibits the explicit integer witness
       `a * C(n - 1, m - 1) + b * C(n, m)`, matching the LaTeX solution verbatim,
       and `putnam_2000_B2` states the equivalent divisibility `n ∣ gcd(m, n) * C(n, m)`.
-/

import Init.Data.Nat.Gcd
import Init.Data.Int.Gcd

namespace Putnam2000B2

/-! ## 1. Binomial coefficients and the absorption identity -/

/-- `binom n k` is the binomial coefficient `C(n, k)`, defined by Pascal's recurrence. -/
def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

@[simp] theorem binom_zero_right (n : Nat) : binom n 0 = 1 := by
  cases n <;> rfl

@[simp] theorem binom_zero_left (k : Nat) : binom 0 (k + 1) = 0 := rfl

theorem binom_succ_succ (n k : Nat) :
    binom (n + 1) (k + 1) = binom n k + binom n (k + 1) := rfl

/-- `C(n, k) = 0` whenever `n < k`. -/
theorem binom_eq_zero_of_lt : ∀ {n k : Nat}, n < k → binom n k = 0 := by
  intro n k hlt
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ k' => rfl
  | succ n' ih =>
    cases k with
    | zero => omega
    | succ k' =>
      rw [binom_succ_succ, ih (by omega : n' < k'), ih (by omega : n' < k' + 1)]

/-- `C(n, 1) = n`. -/
theorem binom_one_right (n : Nat) : binom n 1 = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [binom_succ_succ, binom_zero_right, ih]
    omega

/-- Absorption identity: `(k + 1) * C(n + 1, k + 1) = (n + 1) * C(n, k)`. -/
theorem binom_absorption (n k : Nat) :
    (k + 1) * binom (n + 1) (k + 1) = (n + 1) * binom n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => rfl
    | succ k' =>
      rw [binom_eq_zero_of_lt (by omega : 1 < k' + 2),
          binom_eq_zero_of_lt (by omega : 0 < k' + 1)]
      simp
  | succ n ih =>
    cases k with
    | zero =>
      rw [binom_one_right, binom_zero_right]
      omega
    | succ k =>
      change (k + 2) * binom (n + 2) (k + 2) = (n + 2) * binom (n + 1) (k + 1)
      rw [binom_succ_succ (n + 1) (k + 1)]
      let B := binom n k
      let C := binom n (k + 1)
      let P := binom (n + 1) (k + 1)
      let Q := binom (n + 1) (k + 2)
      have ha : (k + 1) * P = (n + 1) * B := ih k
      have hb : (k + 2) * Q = (n + 1) * C := ih (k + 1)
      have hP : P = B + C := binom_succ_succ n k
      calc
        (k + 2) * (P + Q)
          = (k + 2) * P + (k + 2) * Q := Nat.mul_add (k + 2) P Q
        _ = ((k + 1) + 1) * P + (k + 2) * Q := rfl
        _ = ((k + 1) * P + 1 * P) + (k + 2) * Q := by rw [Nat.add_mul (k + 1) 1 P]
        _ = ((n + 1) * B + P) + (n + 1) * C := by rw [ha, Nat.one_mul, hb]
        _ = ((n + 1) * B + (n + 1) * C) + P := by omega
        _ = (n + 1) * (B + C) + P := by rw [← Nat.mul_add (n + 1) B C]
        _ = (n + 1) * P + 1 * P := by rw [← hP, Nat.one_mul]
        _ = ((n + 1) + 1) * P := by rw [← Nat.add_mul (n + 1) 1 P]
        _ = (n + 2) * P := rfl

/-- For `m ≥ 1` and `n ≥ 1`, `(m / n) * C(n, m) = C(n - 1, m - 1)` cleared of denominators. -/
theorem mul_binom_eq (m n : Nat) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    m * binom n m = n * binom (n - 1) (m - 1) := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  exact binom_absorption n' m'

/-! ## 2. Bézout's identity for `Nat.gcd` -/

/-- Extended Euclidean algorithm returning integer Bézout coefficients `(a, b)`
    such that `a * m + b * n = gcd(m, n)`. -/
def bezout : Nat → Nat → Int × Int
  | 0, _ => (0, 1)
  | m + 1, n =>
    let p := bezout (n % (m + 1)) (m + 1)
    (p.2 - ((n / (m + 1) : Nat) : Int) * p.1, p.1)
termination_by m _ => m
decreasing_by
  exact Nat.mod_lt n (Nat.succ_pos m)

/-- Bézout's identity: `(bezout m n).1 * m + (bezout m n).2 * n = gcd(m, n)`. -/
theorem bezout_spec (m n : Nat) :
    (bezout m n).1 * (m : Int) + (bezout m n).2 * (n : Int) = (m.gcd n : Int) := by
  match m with
  | 0 =>
    simp [bezout, Nat.gcd_zero_left]
  | m + 1 =>
    have ih := bezout_spec (n % (m + 1)) (m + 1)
    unfold bezout
    dsimp only
    let a := (bezout (n % (m + 1)) (m + 1)).1
    let b := (bezout (n % (m + 1)) (m + 1)).2
    let q : Int := ((n / (m + 1) : Nat) : Int)
    let r : Int := ((n % (m + 1) : Nat) : Int)
    let d : Int := ((m + 1 : Nat) : Int)
    have hdiv : (n : Int) = d * q + r := by
      have h := Nat.div_add_mod n (m + 1)
      have hcast := congrArg (Nat.cast : Nat → Int) h
      simpa [Int.natCast_add, Int.natCast_mul, d, q, r] using hcast.symm
    rw [Nat.gcd_rec (m + 1) n, ← ih]
    calc
      (b - q * a) * d + a * (n : Int)
        = (b * d - (q * a) * d) + a * (d * q + r) := by rw [Int.sub_mul, ← hdiv]
      _ = (b * d - a * (d * q)) + (a * (d * q) + a * r) := by
            rw [Int.mul_add, Int.mul_comm q a, Int.mul_assoc a q d, Int.mul_comm q d]
      _ = a * r + b * d := by omega
termination_by m
decreasing_by
  exact Nat.mod_lt n (Nat.succ_pos m)

/-! ## 3. Main theorems (Putnam 2000, B-2) -/

/-- **Putnam 2000 B-2 (explicit integer combination form)**:
    Writing `gcd(m, n) = a * m + b * n`, we have
      `gcd(m, n) * C(n, m) = (a * C(n - 1, m - 1) + b * C(n, m)) * n`.
    Dividing by `n` yields the integer `a * C(n - 1, m - 1) + b * C(n, m)`. -/
theorem putnam_2000_B2_combo (m n : Nat) (hm : 1 ≤ m) (hmn : m ≤ n) :
    (m.gcd n : Int) * (binom n m : Int) =
      ((bezout m n).1 * (binom (n - 1) (m - 1) : Int) +
        (bezout m n).2 * (binom n m : Int)) * (n : Int) := by
  let a := (bezout m n).1
  let b := (bezout m n).2
  have hbez : a * (m : Int) + b * (n : Int) = (m.gcd n : Int) := bezout_spec m n
  have habs : (m : Int) * (binom n m : Int) = (n : Int) * (binom (n - 1) (m - 1) : Int) := by
    have h := mul_binom_eq m n hm (by omega : 1 ≤ n)
    have hcast := congrArg (Nat.cast : Nat → Int) h
    simpa [Int.natCast_mul] using hcast
  calc
    (m.gcd n : Int) * (binom n m : Int)
      = (a * (m : Int) + b * (n : Int)) * (binom n m : Int) := by rw [hbez]
    _ = a * ((m : Int) * (binom n m : Int)) + b * ((n : Int) * (binom n m : Int)) := by
          rw [Int.add_mul, Int.mul_assoc a (m : Int) (binom n m : Int),
              Int.mul_assoc b (n : Int) (binom n m : Int)]
    _ = a * ((n : Int) * (binom (n - 1) (m - 1) : Int)) + b * ((n : Int) * (binom n m : Int)) := by
          rw [habs]
    _ = (a * (binom (n - 1) (m - 1) : Int)) * (n : Int) + (b * (binom n m : Int)) * (n : Int) := by
          rw [Int.mul_left_comm a (n : Int) (binom (n - 1) (m - 1) : Int),
              Int.mul_comm (n : Int) (a * (binom (n - 1) (m - 1) : Int)),
              Int.mul_left_comm b (n : Int) (binom n m : Int),
              Int.mul_comm (n : Int) (b * (binom n m : Int))]
    _ = (a * (binom (n - 1) (m - 1) : Int) + b * (binom n m : Int)) * (n : Int) := by
          rw [← Int.add_mul]

/-- **Putnam 2000 B-2 (divisibility form)**:
    For all integers `n ≥ m ≥ 1`, `n ∣ gcd(m, n) * C(n, m)`, i.e.,
    `(gcd(m, n) / n) * C(n, m)` is an integer. -/
theorem putnam_2000_B2 (m n : Nat) (hm : 1 ≤ m) (hmn : m ≤ n) :
    n ∣ m.gcd n * binom n m := by
  have hcombo := putnam_2000_B2_combo m n hm hmn
  have hdvd : (n : Int) ∣ (m.gcd n : Int) * (binom n m : Int) := by
    refine ⟨(bezout m n).1 * (binom (n - 1) (m - 1) : Int) +
              (bezout m n).2 * (binom n m : Int), ?_⟩
    rw [hcombo, Int.mul_comm]
  have hdvdNat : (n : Int) ∣ ((m.gcd n * binom n m : Nat) : Int) := by
    simpa [Int.natCast_mul] using hdvd
  exact Int.natCast_dvd_natCast.mp hdvdNat

/-! ## 4. Concrete sanity check -/

-- Example: m = 6, n = 10 → gcd(6, 10) = 2, C(10, 6) = 210, (2/10)*210 = 42
example : Nat.gcd 6 10 * binom 10 6 = 42 * 10 := by decide

end Putnam2000B2
