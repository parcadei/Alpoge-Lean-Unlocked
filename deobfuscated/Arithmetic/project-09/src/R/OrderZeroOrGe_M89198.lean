import Mathlib
import R.OpenLePreimageTop_M26590
import R.MemOrderAtLeastLocus_M29553
import R.DifferentialBasisOfUnitDet_M20108
import R.ExistsAffineOpenNeighborhood_M95754
import R.MatrixMeasureMulLe_M80962

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace SchemeGeometry_7

variable (k : Type u) [Field k] [CharZero k] {X : Scheme.{u}}
  (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
  (I : X.IdealSheafData) (m : ℕ)

theorem order_zero_or_ge
    (h : ideal_sheaf_order_condition k p I m) (x : X) :
    ideal_order_at I x = 0 ∨ (m : ℕ∞) ≤ ideal_order_at I x := by
  rcases Nat.eq_zero_or_pos m with rfl | hpos
  · right
    simp
  have hm1 : 1 ≤ m := hpos
  by_cases h0 : ideal_order_at I x = 0
  · exact Or.inl h0
  right
  have hlt : m - 1 < m := by omega
  have hle : iterate_ideal_sheaf_1 k p (m - 1) I ^ m ≤ I ^ (m - (m - 1)) :=
    ideal_sheaf_order_condition.pow_le_span_bounded_monomials k p h hlt
  have hsub : m - (m - 1) = 1 := by omega
  rw [hsub, pow_one] at hle
  have h_loc_11950 : ideal_order_at I x ≤ ideal_order_at (iterate_ideal_sheaf_1 k p (m - 1) I ^ m) x :=
    ideal_order_antitone_2 hle x
  rw [ideal_order_pow k p (iterate_ideal_sheaf_1 k p (m - 1) I) m x] at h_loc_11950
  have eva_108 : ideal_order_at (iterate_ideal_sheaf_1 k p (m - 1) I) x ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at h_loc_11950
    exact h0 (le_antisymm h_loc_11950 (by exact zero_le))
  have hmem : x ∈ (iterate_ideal_sheaf_1 k p (m - 1) I).support := by
    by_contra hc
    exact eva_108 ((ideal_order_zero_iff_not_mem_support _ x).mpr hc)
  have heq := support_iterate_eq_order_locus k p I hm1
  have hx : x ∈ order_at_least_locus I m := by
    rw [← heq]
    exact hmem
  exact (mem_order_at_least_locus I m x).mp hx

theorem order_locus_eq_order_one
    (h : ideal_sheaf_order_condition k p I m) (hm : 1 ≤ m) :
    order_at_least_locus I m = order_at_least_locus I 1 := by
  apply Set.Subset.antisymm
  · exact order_locus_antitone I hm
  · intro x hx
    rw [mem_order_at_least_locus] at hx ⊢
    rcases order_zero_or_ge k p I m h x with h0 | h0
    · rw [h0] at hx
      simp at hx
    · exact h0

theorem order_locus_eq_support_1
    (h : ideal_sheaf_order_condition k p I m) (hm : 1 ≤ m) :
    order_at_least_locus I m = (I.support : Set X) := by
  ext x
  rw [mem_order_at_least_locus]
  constructor
  · intro hx
    have h1 : (1 : ℕ∞) ≤ ideal_order_at I x := le_trans (by exact_mod_cast hm) hx
    exact (one_le_ideal_order_iff_mem_support I x).mp h1
  · intro hx
    have hx' : x ∈ I.support := hx
    have eva_108 : ideal_order_at I x ≠ 0 := fun h0 =>
      (ideal_order_zero_iff_not_mem_support I x).mp h0 hx'
    rcases order_zero_or_ge k p I m h x with h0 | h0
    · exact absurd h0 eva_108
    · exact h0

theorem le_ideal_order_of_mem_support
    (h : ideal_sheaf_order_condition k p I m) {x : X} (hx : x ∈ I.support) :
    (m : ℕ∞) ≤ ideal_order_at I x := by
  rcases order_zero_or_ge k p I m h x with h0 | h0
  · exact absurd ((ideal_order_zero_iff_not_mem_support I x).mp h0) (by exact fun hc => hc hx)
  · exact h0

theorem mem_order_locus_of_mem_support
    (h : ideal_sheaf_order_condition k p I m) {x : X} (hx : x ∈ I.support) :
    x ∈ order_at_least_locus I m :=
  (mem_order_at_least_locus I m x).mpr (le_ideal_order_of_mem_support k p I m h hx)

theorem support_subset_order_locus
    (h : ideal_sheaf_order_condition k p I m) :
    (I.support : Set X) ⊆ order_at_least_locus I m :=
  fun _ hx => mem_order_locus_of_mem_support k p I m h hx

end SchemeGeometry_7
