import Mathlib

-- Source §1: c_r = binom(2r, r) * binom(3r, r).
def sunC (r : ℕ) : ℤ := ((Nat.choose (2 * r) r * Nat.choose (3 * r) r : ℕ) : ℤ)

-- Source §2: D_k = det(c_{i+j})_{0 ≤ i,j < k} (empty determinant = 1).
def sunD (k : ℕ) : ℤ := (Matrix.of fun i j : Fin k => sunC (i.val + j.val)).det

-- Source §2: E_k = det(c_{i+j+1})_{0 ≤ i,j < k}.
def sunE (k : ℕ) : ℤ := (Matrix.of fun i j : Fin k => sunC (i.val + j.val + 1)).det

def wishpool_target_prop : Prop :=
  ∀ k : ℕ, 0 < sunD k ∧ 0 < sunE k
