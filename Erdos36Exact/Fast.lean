import Erdos36Exact.Defs

/-!
# A light-weight witness check for Erdős Problem 36

`witness_of_check` in `Defs.lean` makes the kernel evaluate `Finset` products and
differences, which costs gigabytes of memory for `n` around 60. Here the half `X` is
given by a bit mask `m` (`a ∈ X ↔ a ≤ 2n ∧ m.testBit a`) and every count is a plain list
filter over `0..2n`, which the kernel evaluates cheaply.

The only bridge needed: a pair `(a, b) ∈ X × Y` with `a - b = x` is determined by `a`,
so `overlap n X x` counts the `a ∈ X` whose partner `a - x` lies in `Y`.
-/

namespace Erdos36

/-- The half of `{0..2n}` selected by the mask `m`. -/
def ofMask (n m : ℕ) : Finset ℕ := (Finset.range (2 * n + 1)).filter (fun a => m.testBit a)

/-- Membership of `b` (an integer) in `Y = {1..2n} \ X`, as a Boolean. -/
def inY (n m : ℕ) (b : ℤ) : Bool :=
  decide (1 ≤ b) && decide (b ≤ 2 * (n : ℤ)) && !(m.testBit b.toNat)

/-- Count of `a ∈ X` with `a - x ∈ Y`. -/
def cnt (n m : ℕ) (x : ℤ) : ℕ :=
  ((List.range (2 * n + 1)).filter (fun a => m.testBit a && inY n m ((a : ℤ) - x))).length

theorem card_filter_range (N : ℕ) (p : ℕ → Bool) :
    ((Finset.range N).filter (fun a => p a)).card = ((List.range N).filter p).length := by
  rw [Finset.card_def, Finset.filter_val, Finset.range_val, Multiset.range,
    Multiset.filter_coe, Multiset.coe_card]
  congr 1

theorem overlap_ofMask (n m : ℕ) (x : ℤ) : overlap n (ofMask n m) x = cnt n m x := by
  unfold cnt
  rw [← card_filter_range]
  unfold overlap
  apply Finset.card_nbij (fun p => p.1)
  · intro p hp
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_filter, Finset.mem_product,
      Finset.mem_sdiff, Finset.mem_Icc, ofMask, Finset.mem_range] at hp ⊢
    obtain ⟨⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩, hb3⟩, hx⟩ := hp
    refine ⟨ha1, ?_⟩
    simp only [Bool.and_eq_true, ha2, true_and, inY, decide_eq_true_eq, Bool.not_eq_true']
    have hb : ((p.1 : ℤ) - x) = p.2 := by omega
    rw [hb]
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    simp only [Int.toNat_natCast]
    by_contra h
    exact hb3 ⟨by omega, by simpa using h⟩
  · intro p hp q hq h
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hp hq
    have h1 := hp.2; have h2 := hq.2
    ext
    · exact h
    · have : (p.1 : ℤ) = q.1 := by exact_mod_cast h
      omega
  · intro a ha
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_range, Bool.and_eq_true,
      inY, decide_eq_true_eq, Bool.not_eq_true'] at ha
    obtain ⟨ha1, ha2, ⟨hb1, hb2⟩, hb3⟩ := ha
    refine ⟨(a, ((a : ℤ) - x).toNat), ?_, rfl⟩
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_product, Finset.mem_sdiff,
      Finset.mem_Icc, ofMask, Finset.mem_filter, Finset.mem_range]
    refine ⟨⟨⟨ha1, ha2⟩, ⟨by omega, by omega⟩, ?_⟩, by omega⟩
    rintro ⟨_, h⟩
    simp [hb3] at h

/-- Witness from three cheap kernel checks on the mask. -/
theorem witness_of_mask (n T m : ℕ) (h0 : m.testBit 0 = false)
    (hc : ((List.range (2 * n + 1)).filter (fun a => m.testBit a)).length = n)
    (h : (List.range (4 * n)).all (fun k => decide (cnt n m ((k : ℤ) - 2 * n) ≤ T)) = true) :
    Witness n T (ofMask n m) := by
  apply witness_of_check
  · intro a ha
    simp only [ofMask, Finset.mem_filter, Finset.mem_range] at ha
    rw [Finset.mem_Icc]
    refine ⟨?_, by omega⟩
    rcases Nat.eq_zero_or_pos a with rfl | hpos
    · rw [h0] at ha; exact absurd ha.2 (by simp)
    · exact hpos
  · rw [ofMask, card_filter_range]; exact hc
  · intro k hk
    rw [overlap_ofMask]
    rw [List.all_eq_true] at h
    simpa using h k (List.mem_range.mpr hk)

end Erdos36
