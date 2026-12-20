import Mathlib

/-!
# Erdős Problem 36: the minimum overlap problem, finite version (OEIS A393584)

Split `{1, …, 2n}` into `X` and `Y = {1, …, 2n} \ X` with `|X| = n`. For a shift `x`,
`overlap n X x` counts pairs `(a, b) ∈ X × Y` with `a - b = x`. The sequence A393584 is
`a(n) = min over X of max over x of overlap n X x`.
-/

namespace Erdos36

/-- Number of pairs `(a, b) ∈ X × Y` with `a - b = x`, where `Y = {1..2n} \ X`. -/
def overlap (n : ℕ) (X : Finset ℕ) (x : ℤ) : ℕ :=
  ((X ×ˢ (Finset.Icc 1 (2 * n) \ X)).filter (fun p : ℕ × ℕ => (p.1 : ℤ) - p.2 = x)).card

/-- `X` is a balanced half of `{1..2n}` whose overlap never exceeds `T`. -/
def Witness (n T : ℕ) (X : Finset ℕ) : Prop :=
  X ⊆ Finset.Icc 1 (2 * n) ∧ X.card = n ∧ ∀ x : ℤ, overlap n X x ≤ T

/-- `a(n)` of OEIS A393584: the least `T` for which a witness exists. -/
noncomputable def minOverlap (n : ℕ) : ℕ := sInf {T | ∃ X, Witness n T X}

theorem minOverlap_le {n T : ℕ} {X : Finset ℕ} (h : Witness n T X) : minOverlap n ≤ T :=
  Nat.sInf_le ⟨X, h⟩

/-- Shifts with `|x| ≥ 2n` have no pairs at all. -/
theorem overlap_eq_zero_of_large (n : ℕ) (X : Finset ℕ) (hX : X ⊆ Finset.Icc 1 (2 * n))
    (x : ℤ) (hx : 2 * (n : ℤ) ≤ x ∨ x ≤ -(2 * (n : ℤ))) : overlap n X x = 0 := by
  unfold overlap
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro ⟨a, b⟩ hp
  simp only [Finset.mem_product, Finset.mem_sdiff, Finset.mem_Icc] at hp
  have ha := Finset.mem_Icc.mp (hX hp.1)
  omega

/-- Reduce the check over all integers to the `4n` shifts `k - 2n`, `k < 4n`. -/
theorem witness_of_check (n T : ℕ) (X : Finset ℕ) (hX : X ⊆ Finset.Icc 1 (2 * n))
    (hc : X.card = n) (h : ∀ k < 4 * n, overlap n X ((k : ℤ) - 2 * n) ≤ T) :
    Witness n T X := by
  refine ⟨hX, hc, fun x => ?_⟩
  by_cases hx : 2 * (n : ℤ) ≤ x ∨ x ≤ -(2 * (n : ℤ))
  · rw [overlap_eq_zero_of_large n X hX x hx]; exact Nat.zero_le _
  · push Not at hx
    have := h (x + 2 * n).toNat (by omega)
    rwa [show (((x + 2 * n).toNat : ℕ) : ℤ) - 2 * n = x by omega] at this

end Erdos36
