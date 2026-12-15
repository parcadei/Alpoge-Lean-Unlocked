module

public import P.NonnegativeBoundProfile_M19487
public import P.GeodesicFunctionalEstimate_M56219
public import P.PolynomialPairIndexLift_M24901
import P.ProjectiveCombinationCommutesWithMap_M57807

@[expose] public section

open MeasureTheory Polynomial
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.PrimePolynomialMeasure

open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.weighted_atlas_transform Ari_102.Pri_101 MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.DiscreteScaleBounds ExtendedRiemannHypothesis_1.ring_lift_compatible

variable {p : ℕ} [Fact p.Prime]

theorem residue_coordinates_representative_1 (f g : (ZMod p)[X]) (v : OnePoint (ZMod p)) :
    factorization_residue_coordinates f g (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p v) = exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p (rational_map_apply f g v) ∧
      local_polynomial_order f g (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p v) = finite_place_order v (polynomial_pair_index f g) (projective_polynomial_combination (rational_map_apply f g v) f g) := by
  have hr : ∀ u : OnePoint (ZMod p), exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p u = u.map (algebraMap (ZMod p) (padic_matrix_set_transform p)) := fun _ => rfl
  have h1 : factorization_residue_coordinates f g (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p v) = exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p (rational_map_apply f g v) := by
    rw [hr, hr]
    show rational_map_apply (f.map (algebraMap (ZMod p) (padic_matrix_set_transform p))) (g.map (algebraMap (ZMod p) (padic_matrix_set_transform p)))
        (v.map (algebraMap (ZMod p) (padic_matrix_set_transform p))) = (rational_map_apply f g v).map (algebraMap (ZMod p) (padic_matrix_set_transform p))
    exact PolynomialMatrices_4.rational_map_apply_map (algebraMap (ZMod p) (padic_matrix_set_transform p)) f g v
  refine ⟨h1, ?_⟩
  unfold local_polynomial_order
  rw [h1, hr, hr]
  show finite_place_order (v.map (algebraMap (ZMod p) (padic_matrix_set_transform p))) (polynomial_pair_index f g) (projective_polynomial_combination ((rational_map_apply f g v).map (algebraMap (ZMod p) (padic_matrix_set_transform p)))
      (f.map (algebraMap (ZMod p) (padic_matrix_set_transform p))) (g.map (algebraMap (ZMod p) (padic_matrix_set_transform p)))) = _
  rw [PolynomialMatrices_4.projective_combination_commutes_with_map, PolynomialMatrices_4.finite_place_order_map_eq]

theorem polynomial_pair_index_bound (N : Finset (OnePoint (ZMod p))) (hN : N.card = 3) {e : ℕ} (he : Odd e) :
    ∃ f g : (ZMod p)[X], IsCoprime f g ∧ 1 ≤ polynomial_pair_index f g ∧ ∃ c : OnePoint (ZMod p) → ℕ,
      ∑ v ∈ N, c v + polynomial_pair_index f g ≤ (3 * e - 1) / 2 ∧
      (∀ v ∈ N, e - c v ≠ 0 →
        factorization_residue_coordinates f g (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p v) = exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p v ∧ e - c v ≤ local_polynomial_order f g (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p v)) ∧
      ∀ s : marked_geometric_fiber, ∃ t : marked_geometric_fiber, exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p (t.exists_multiple_of_eigenvalue_mem p) = factorization_residue_coordinates f g (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p (s.exists_multiple_of_eigenvalue_mem p)) := by
  haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  obtain ⟨k, rfl⟩ := he
  have hsum : ∑ v ∈ N, (fun _ => 2 * k + 1) v = 2 * ((3 * (2 * k + 1) - 1) / 2) + 1 := by
    simp only [Finset.sum_const, hN, smul_eq_mul]; omega
  have h_loc_7251 : ∀ v ∈ N, ∀ w ∈ N, v ≠ w →
      (3 * (2 * k + 1) - 1) / 2 < (fun _ => 2 * k + 1) v + (fun _ => 2 * k + 1) w := by
    intro v _ w _ _
    show (3 * (2 * k + 1) - 1) / 2 < 2 * k + 1 + (2 * k + 1)
    omega
  obtain ⟨f, g, hfg, h1, hd, c, hc, wed_100⟩ := ExtendedRiemannHypothesis_1.ring_lift_compatible.exists_integral_curve_polynomial N hN (fun _ => 2 * k + 1) _ hsum h_loc_7251
  have h_mem_1036 : ∀ x : OnePoint (ZMod p), ∃ t : marked_geometric_fiber, t.exists_multiple_of_eigenvalue_mem p = x := by
    intro x
    induction x using OnePoint.rec with
    | infty => exact ⟨none, rfl⟩
    | coe a => exact ⟨some (a.val : ℤ), by simp [marked_geometric_fiber.exists_multiple_of_eigenvalue_mem, ZMod.natCast_zmod_val]⟩
  refine ⟨f, g, hfg, h1, c, by omega, ?_, ?_⟩
  · intro v h_le_8635 eva_108
    obtain ⟨-, polynomial_span_condition_holds⟩ := wed_100 v h_le_8635
    obtain ⟨hfix, h_loc_11950⟩ := polynomial_span_condition_holds (show c v < 2 * k + 1 by omega)
    obtain ⟨hr1, rea_104⟩ := residue_coordinates_representative_1 f g v
    refine ⟨by rw [hr1, hfix], ?_⟩
    rw [rea_104, hfix]
    exact h_loc_11950
  · intro s
    obtain ⟨t, ht⟩ := h_mem_1036 (rational_map_apply f g (s.exists_multiple_of_eigenvalue_mem p))
    refine ⟨t, ?_⟩
    rw [ht, (residue_coordinates_representative_1 f g (s.exists_multiple_of_eigenvalue_mem p)).1]

end ExtendedRiemannHypothesis_1.PrimePolynomialMeasure
