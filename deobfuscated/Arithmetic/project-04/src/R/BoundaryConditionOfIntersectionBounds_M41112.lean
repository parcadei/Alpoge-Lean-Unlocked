import Mathlib
import R.TransitionIsBlowup_M98547
import R.IdealSheafPullbackEqComap_M66304
import R.MemOrderAtLeastLocus_M29553
import R.FlatBaseChangeCompatible_M04576
import R.StableUnderBaseChangedEndomorphism_M91027
import R.BoundaryIntersectionBounds_M42939
import R.SchemeOverField_M99152
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry

namespace SchemeGeometry_7

def ideal_order_comap_off_support : Prop :=
  ∀ (T : SchemeOverField.{u}), T.theta_value_entry_nonvanishing →
    ∀ (X' : Scheme.{u}) (π : X' ⟶ T.scheme) (Z : T.scheme.IdealSheafData), ideal_morphism_condition π Z →
      ∀ x' : ↥X', x' ∉ (pullback_ideal_sheaf π Z).support →
        ∀ A : T.scheme.IdealSheafData, ideal_order_at (A.comap π) x' = ideal_order_at A (π x')

theorem boundary_condition_of_intersection_bounds (h : BoundaryIntersectionBounds.{u}) :
    ideal_order_comap_off_support.{u} :=
  h.local_construction_eq

theorem center_support_order_bound (h_loc_24468 : ideal_order_comap_off_support.{u})
    (T : SchemeOverField.{u}) (hT : T.theta_value_entry_nonvanishing) (Z : T.scheme.IdealSheafData)
    (X' : Scheme.{u}) (π : X' ⟶ T.scheme) (hπ : ideal_morphism_condition π Z)
    (J : T.scheme.IdealSheafData) (μ : ℕ)
    (int_109 : (↑Z.support : Set ↥T.scheme) ⊆ order_at_least_locus J μ)
    (J' : X'.IdealSheafData)
    (hJ' : pullback_ideal_sheaf π Z ^ μ * J' = J.comap π)
    (c : ℕ) (hc : c ≤ μ) :
    order_at_least_locus J' c ⊆ ⇑π ⁻¹' order_at_least_locus J c := by
  intro x' hx'
  rw [Set.mem_preimage, mem_order_at_least_locus]
  by_cases hE : x' ∈ (pullback_ideal_sheaf π Z).support
  · have hmem : x' ∈ (↑(Z.comap π).support : Set ↥X') := by
      rw [← ideal_sheaf_pullback_eq_comap π Z]
      exact hE
    have h_mem_1727 : π x' ∈ (↑Z.support : Set ↥T.scheme) := by
      simpa [AlgebraicGeometry.Scheme.IdealSheafData.mem_support_comap_of_mem_support] using hmem
    have h2 : (μ : ℕ∞) ≤ ideal_order_at J (π x') := (mem_order_at_least_locus J μ (π x')).1 (int_109 h_mem_1727)
    exact le_trans (by exact_mod_cast hc) h2
  · have h1 : ideal_order_at (J.comap π) x' = ideal_order_at J (π x') := h_loc_24468 T hT X' π Z hπ x' hE J
    have h2 := order_add_le_order_mul (pullback_ideal_sheaf π Z ^ μ) J' x'
    rw [hJ', h1] at h2
    have h3 : (c : ℕ∞) ≤ ideal_order_at J' x' := (mem_order_at_least_locus J' c x').1 hx'
    exact le_trans h3 (le_trans le_add_self h2)

private theorem descend_refl {X : Scheme.{u}} (s : BlowupSequence_1 X) {i : ℕ} (h : i ≤ i)
    (x : ↥(s.extend_by_product i)) : s.exists_prime_le_of_derivative_det_not_mem h x = x :=
  congrFun (congrArg (fun f : s.extend_by_product i ⟶ s.extend_by_product i => (f : ↥(s.extend_by_product i) → ↥(s.extend_by_product i)))
    (s.tower_transition_self h)) x

private theorem descend_trans {X : Scheme.{u}} (s : BlowupSequence_1 X) {i j l : ℕ} (hij : i ≤ j)
    (hjl : j ≤ l) (x : ↥(s.extend_by_product l)) :
    s.exists_prime_le_of_derivative_det_not_mem hij (s.exists_prime_le_of_derivative_det_not_mem hjl x) = s.exists_prime_le_of_derivative_det_not_mem (hij.trans hjl) x := by
  have h := s.transition_comp_1 hij hjl
  calc s.exists_prime_le_of_derivative_det_not_mem hij (s.exists_prime_le_of_derivative_det_not_mem hjl x) = (s.exists_prime_le_of_derivative_det_not_mem hjl ≫ s.exists_prime_le_of_derivative_det_not_mem hij) x := rfl
    _ = s.exists_prime_le_of_derivative_det_not_mem (hij.trans hjl) x := by rw [h]

namespace IdealBoundarySequence

theorem order_locus_succ_subset (h_loc_24468 : ideal_order_comap_off_support.{u})
    (T : SchemeOverField.{u}) (s : T.UltrafilterSpecialization)
    (com_102 : ∀ i ≤ s.toBlowupSequence_1.length, (T.hom_congruence_of_trace_nondegenerate s i).theta_value_entry_nonvanishing)
    (i : ℕ) (hi : i < s.toBlowupSequence_1.length) (c : ℕ) (hc : c ≤ T.mult) :
    order_at_least_locus (s.ideal (i + 1)) c ⊆
      ⇑(s.toBlowupSequence_1.transition_map i) ⁻¹' order_at_least_locus (s.ideal i) c := by
  have h_loc_18471 := com_102 i (le_of_lt hi)
  exact center_support_order_bound h_loc_24468 (T.hom_congruence_of_trace_nondegenerate s i) h_loc_18471
    (s.toBlowupSequence_1.center i) (s.toBlowupSequence_1.extend_by_product (i + 1)) (s.toBlowupSequence_1.transition_map i)
    (s.toBlowupSequence_1.transition_is_blowup i hi) (s.ideal i) T.mult (s.invariant_boundary_lt_eq i hi)
    (s.ideal (i + 1)) (s.boundary_index_lt_1 i hi) c hc

theorem order_locus_stage_subset (h_loc_24468 : ideal_order_comap_off_support.{u})
    (T : SchemeOverField.{u}) (s : T.UltrafilterSpecialization)
    (com_102 : ∀ i ≤ s.toBlowupSequence_1.length, (T.hom_congruence_of_trace_nondegenerate s i).theta_value_entry_nonvanishing)
    (c : ℕ) (hc : c ≤ T.mult) (i j : ℕ) (hij : i ≤ j) (hj : j ≤ s.toBlowupSequence_1.length) :
    order_at_least_locus (s.ideal j) c ⊆ ⇑(s.toBlowupSequence_1.exists_prime_le_of_derivative_det_not_mem hij) ⁻¹' order_at_least_locus (s.ideal i) c := by
  revert hj
  induction j, hij using Nat.le_induction with
  | base =>
      intro _ x hx
      rw [Set.mem_preimage, descend_refl]
      exact hx
  | succ j hij ih =>
      intro hj1
      have h_lt_447 : j < s.toBlowupSequence_1.length := Nat.lt_of_succ_le hj1
      have exists_square_parameter_configuration := order_locus_succ_subset h_loc_24468 T s com_102 j h_lt_447 c hc
      have h_loc_17198 := ih (le_of_lt h_lt_447)
      intro x hx
      rw [Set.mem_preimage]
      have h1 : s.toBlowupSequence_1.transition_map j x ∈ order_at_least_locus (s.ideal j) c := exists_square_parameter_configuration hx
      have h2 : s.toBlowupSequence_1.exists_prime_le_of_derivative_det_not_mem hij (s.toBlowupSequence_1.transition_map j x) ∈
          order_at_least_locus (s.ideal i) c := h_loc_17198 h1
      rw [s.toBlowupSequence_1.transition_map_eq_descend j, descend_trans] at h2
      exact h2

end IdealBoundarySequence

end SchemeGeometry_7
