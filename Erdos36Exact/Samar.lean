import Erdos36Exact.Fast
import Erdos36Exact.Witness.W41
import Erdos36Exact.Witness.W50
import Erdos36Exact.Witness.W51
import Erdos36Exact.Witness.W58
import Erdos36Exact.Witness.W71
import Erdos36Exact.Witness.W79
import Erdos36Exact.Witness.W92
import Erdos36Exact.Witness.W69
import Erdos36Exact.Witness.W74
import Erdos36Exact.Witness.W87
import Erdos36Exact.Witness.W113
import Erdos36Exact.Witness.W100
import Erdos36Exact.Witness.W64
import Erdos36Exact.Witness.W46

/-!
# Bridge to the formal-conjectures definition, and the exact values a(50), a(58), a(71)

`FC.Overlap`, `FC.MaxOverlap`, `FC.M`, `FC.MinOverlapQuotient` below are copied verbatim
(only the namespace differs) from `google-deepmind/formal-conjectures`,
`FormalConjectures/ErdosProblems/36.lean`, as reproduced in `Challenge.lean` of
J. P. Samar, github.com/jsamar/erdos36-lower-bound-lean4 (commit 6cd3294, Dec 2026).
That repository proves, in Lean with standard axioms only,

  `minOverlap_lower_bound (N : ℕ) (hN : 1 ≤ N) : 38063623 / 100000000 ≤ MinOverlapQuotient N`.

We do not rebuild it here (it needs 32-48 GB of RAM per build worker). Its statement enters as
the hypothesis `SamarBound`; everything else is proved here.

Bridge: every witness for our `minOverlap` is a partition for `FC.M` with the same maximum
overlap, so `FC.M n ≤ minOverlap n` (`M_le_minOverlap`).
-/

namespace Erdos36

namespace FC

/-- Verbatim from formal-conjectures. -/
def Overlap (A B : Finset ℤ) (k : ℤ) : ℕ := ((A.product B).filter <| fun (a, b) => a - b = k).card

/-- Verbatim from formal-conjectures. -/
noncomputable def MaxOverlap (A B : Finset ℤ) : ℕ := iSup <| Overlap A B

/-- Verbatim from formal-conjectures. -/
noncomputable def M (n : ℕ) : ℕ :=
  sInf {MaxOverlap A B | (A : Finset ℤ) (B : Finset ℤ)
    (_disjoint : Disjoint A B)
    (_union : A ∪ B = Finset.Icc (1 : ℤ) (2 * n))
    (_same_card : A.card = B.card)}

/-- Verbatim from formal-conjectures. -/
noncomputable def MinOverlapQuotient (N : ℕ) := (M N : ℝ) / N

end FC

/-- The statement of Samar's `minOverlap_lower_bound`, taken as a hypothesis. -/
def SamarBound : Prop :=
  ∀ N : ℕ, 1 ≤ N → (38063623 : ℝ) / 100000000 ≤ FC.MinOverlapQuotient N

/-- The integer copy of a half `X ⊆ {1..2n}`. -/
def zA (X : Finset ℕ) : Finset ℤ := X.map Nat.castEmbedding

/-- Its complement in `{1..2n}`. -/
def zB (n : ℕ) (X : Finset ℕ) : Finset ℤ := Finset.Icc (1 : ℤ) (2 * n) \ zA X

theorem mem_zA {X : Finset ℕ} {a : ℤ} : a ∈ zA X ↔ 0 ≤ a ∧ a.toNat ∈ X := by
  simp only [zA, Finset.mem_map, Nat.castEmbedding_apply]
  constructor
  · rintro ⟨x, hx, rfl⟩; simpa using hx
  · rintro ⟨h0, h⟩; exact ⟨a.toNat, h, by omega⟩

theorem overlap_eq_FC (n : ℕ) (X : Finset ℕ) (k : ℤ) :
    FC.Overlap (zA X) (zB n X) k = overlap n X k := by
  unfold FC.Overlap overlap
  apply Finset.card_nbij' (fun p : ℤ × ℤ => (p.1.toNat, p.2.toNat))
    (fun p : ℕ × ℕ => ((p.1 : ℤ), (p.2 : ℤ)))
  · intro p hp
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_product, zB, Finset.mem_sdiff,
      Finset.mem_Icc, mem_zA, Finset.product_eq_sprod] at hp ⊢
    obtain ⟨⟨⟨h0, ha⟩, ⟨hb1, hb2⟩, hb3⟩, hk⟩ := hp
    refine ⟨⟨ha, ⟨by omega, by omega⟩, fun h => hb3 ⟨by omega, h⟩⟩, by omega⟩
  · intro p hp
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_product, zB, Finset.mem_sdiff,
      Finset.mem_Icc, mem_zA, Finset.product_eq_sprod] at hp ⊢
    obtain ⟨⟨ha, ⟨hb1, hb2⟩, hb3⟩, hk⟩ := hp
    refine ⟨⟨⟨by omega, by simpa using ha⟩, ⟨by omega, by omega⟩, ?_⟩, hk⟩
    rintro ⟨_, h⟩; exact hb3 (by simpa using h)
  · intro p hp
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_product, zB, Finset.mem_sdiff,
      Finset.mem_Icc, mem_zA, Finset.product_eq_sprod] at hp
    obtain ⟨⟨⟨h0, _⟩, ⟨hb1, _⟩, _⟩, _⟩ := hp
    ext <;> simp <;> omega
  · intro p _
    simp

/-- A witness for our definition is an admissible partition for `FC.M`. -/
theorem M_le_of_witness {n T : ℕ} {X : Finset ℕ} (h : Witness n T X) : FC.M n ≤ T := by
  obtain ⟨hX, hc, hov⟩ := h
  have hsub : zA X ⊆ Finset.Icc (1 : ℤ) (2 * n) := by
    intro a ha
    rw [mem_zA] at ha
    have := Finset.mem_Icc.mp (hX ha.2)
    rw [Finset.mem_Icc]; omega
  have hcardA : (zA X).card = n := by simp [zA, hc]
  have hcardB : (zB n X).card = n := by
    rw [zB, Finset.card_sdiff_of_subset hsub, hcardA, Int.card_Icc]; omega
  have hmem : FC.MaxOverlap (zA X) (zB n X) ∈ {FC.MaxOverlap A B | (A : Finset ℤ) (B : Finset ℤ)
      (_disjoint : Disjoint A B) (_union : A ∪ B = Finset.Icc (1 : ℤ) (2 * n))
      (_same_card : A.card = B.card)} :=
    ⟨zA X, zB n X, Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hsub,
      by rw [hcardA, hcardB], rfl⟩
  exact (Nat.sInf_le hmem).trans
    (ciSup_le fun k => (overlap_eq_FC n X k).le.trans (hov k))

/-- `FC.M n ≤ minOverlap n` as soon as some witness exists (else `minOverlap n = sInf ∅ = 0`). -/
theorem M_le_minOverlap {n T : ℕ} {X : Finset ℕ} (hw : Witness n T X) : FC.M n ≤ minOverlap n := by
  obtain ⟨Y, hY⟩ := Nat.sInf_mem (s := {T | ∃ X, Witness n T X}) ⟨T, X, hw⟩
  exact M_le_of_witness hY

/-- Samar's bound, stated for our `minOverlap`: `0.38063623 n ≤ a(n)`. -/
theorem le_minOverlap_of_samar (hS : SamarBound) {n T : ℕ} {X : Finset ℕ} (hn : 1 ≤ n)
    (hw : Witness n T X) : (38063623 : ℝ) / 100000000 * n ≤ minOverlap n := by
  have h := hS n hn
  unfold FC.MinOverlapQuotient at h
  rw [le_div_iff₀ (by exact_mod_cast hn)] at h
  exact h.trans (by exact_mod_cast M_le_minOverlap hw)

/-- A witness of size `T` is optimal when `T - 1 < 0.38063623 n`. -/
theorem eq_of_samar (hS : SamarBound) {n T : ℕ} {X : Finset ℕ} (hn : 1 ≤ n) (hw : Witness n T X)
    (hT : 100000000 * T < 38063623 * n + 100000000) : minOverlap n = T := by
  apply le_antisymm (minOverlap_le hw)
  by_contra hlt
  have hle : minOverlap n + 1 ≤ T := by omega
  have h := le_minOverlap_of_samar hS hn hw
  have hle' : ((minOverlap n : ℕ) : ℝ) + 1 ≤ T := by exact_mod_cast hle
  have hT' : (100000000 : ℝ) * T < 38063623 * n + 100000000 := by exact_mod_cast hT
  linarith

/-- a(41) = 16, given Samar's published Lean theorem (White's 0.379005 would also suffice). -/
theorem minOverlap_41 (hS : SamarBound) : minOverlap 41 = 16 :=
  eq_of_samar hS (by norm_num) W41.witness (by norm_num)

/-- a(50) = 20, given Samar's published Lean theorem. -/
theorem minOverlap_50 (hS : SamarBound) : minOverlap 50 = 20 :=
  eq_of_samar hS (by norm_num) W50.witness (by norm_num)

/-- a(51) = 20, given Samar's published Lean theorem (White's 0.379005 would also suffice). -/
theorem minOverlap_51 (hS : SamarBound) : minOverlap 51 = 20 :=
  eq_of_samar hS (by norm_num) W51.witness (by norm_num)

/-- a(58) = 23, given Samar's published Lean theorem. -/
theorem minOverlap_58 (hS : SamarBound) : minOverlap 58 = 23 :=
  eq_of_samar hS (by norm_num) W58.witness (by norm_num)

/-- a(71) = 28, given Samar's published Lean theorem. -/
theorem minOverlap_71 (hS : SamarBound) : minOverlap 71 = 28 :=
  eq_of_samar hS (by norm_num) W71.witness (by norm_num)

/-- a(79) = 31, given Samar's published Lean theorem. -/
theorem minOverlap_79 (hS : SamarBound) : minOverlap 79 = 31 :=
  eq_of_samar hS (by norm_num) W79.witness (by norm_num)

/-- a(92) = 36, given Samar's published Lean theorem. -/
theorem minOverlap_92 (hS : SamarBound) : minOverlap 92 = 36 :=
  eq_of_samar hS (by norm_num) W92.witness (by norm_num)

/-- a(69) = 27, given Samar's published Lean theorem (White's 0.379005 also suffices: 26.15). -/
theorem minOverlap_69 (hS : SamarBound) : minOverlap 69 = 27 :=
  eq_of_samar hS (by norm_num) W69.witness (by norm_num)

/-- a(74) = 29, given Samar's published Lean theorem (White's 0.379005 also suffices: 28.05). -/
theorem minOverlap_74 (hS : SamarBound) : minOverlap 74 = 29 :=
  eq_of_samar hS (by norm_num) W74.witness (by norm_num)

/-- a(46) = 18, given Samar's published Lean theorem (White's 0.379005 also suffices: 17.43). -/
theorem minOverlap_46 (hS : SamarBound) : minOverlap 46 = 18 :=
  eq_of_samar hS (by norm_num) W46.witness (by norm_num)

/-- a(87) = 34, given Samar's published Lean theorem (White's 0.379005 only gives 33). -/
theorem minOverlap_87 (hS : SamarBound) : minOverlap 87 = 34 :=
  eq_of_samar hS (by norm_num) W87.witness (by norm_num)

/-- a(64) = 25, given Samar's published Lean theorem (White's 0.379005 gives 24.26, which also suffices). -/
theorem minOverlap_64 (hS : SamarBound) : minOverlap 64 = 25 :=
  eq_of_samar hS (by norm_num) W64.witness (by norm_num)

/-- a(100) = 39, given Samar's published Lean theorem (White's 0.379005 gives 37.90, not enough). -/
theorem minOverlap_100 (hS : SamarBound) : minOverlap 100 = 39 :=
  eq_of_samar hS (by norm_num) W100.witness (by norm_num)

/-- a(113) = 44, given Samar's published Lean theorem (White's 0.379005 gives 42.83, not enough). -/
theorem minOverlap_113 (hS : SamarBound) : minOverlap 113 = 44 :=
  eq_of_samar hS (by norm_num) W113.witness (by norm_num)

end Erdos36
