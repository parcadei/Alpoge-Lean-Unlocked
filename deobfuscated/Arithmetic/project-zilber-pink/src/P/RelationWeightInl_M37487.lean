import P.ModelLiftingPrinciples_M89658
import P.PrimePowPos_M40766

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
open Ari_102 Ari_102.number_field_zeta_condition MetricCone
open w_arith.G (FilteredNilpotentGenerators NormalizedWeightCoordinates)

variable {A : MaskedCoefficientBounds} {n : ℕ} {ι : Type} [Fintype ι]
  {K : BlockMatrixModel A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}

private theorem adapted_coordinate_false_index (hR : ScaledRoundingBounds K dep τ) (β : FilteredNilpotentGenerators dep) :
    ∃ i : Fin (K.Q ^ 13 + 1), commute_or_bounded_common_multiple K τ (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β) = (i : ℕ) + 1 ∧
      exists_valuation_adapted_coordinates K dep τ (β, false) = .inl (β, i) := by
  refine ⟨Fin.ofNat _ ⌈(τ (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β) : ℝ) * (K.Q : ℝ) ^ 13⌉₊, ?_, rfl⟩
  have h := (hR.generators_mem_ker_of_span_eq (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β)).2.1
  unfold commute_or_bounded_common_multiple at h ⊢
  rw [Fin.val_ofNat, Nat.mod_eq_of_lt (by omega)]

omit [Fintype ι] in
private theorem transform_adapted_relation_coefficients (u : ℤ) (β : FilteredNilpotentGenerators dep) {i : Fin (K.Q ^ 13 + 1)}
    (h_loc_5812 : commute_or_bounded_common_multiple K τ (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β) = (i : ℕ) + 1) (hb : exists_valuation_adapted_coordinates K dep τ (β, false) = .inl (β, i))
    (w : FiniteRelationWitnesses K dep → ℤ) :
    transform_relation_coeffs K dep τ u w (exists_valuation_adapted_coordinates K dep τ (β, false)) =
      (∑ k ∈ Finset.range ((i : ℕ) + 1),
        u ^ ((i : ℕ) + 1 - (k + 1)) * w (scaled_filtration_equivariant_le K dep β (k + 1))) +
        u ^ ((i : ℕ) + 1) * w (.inr (β, false)) := by
  simp only [hb, transform_relation_coeffs, h_loc_5812, le_refl, ↓reduceIte]
  rw [show (i : ℕ) + 2 = (i : ℕ) + 1 + 1 from rfl, Finset.sum_range_succ']
  simp only [scaled_filtration_equivariant_le, Nat.sub_zero]

section PlaceFamily
variable [DecidableEq ι]

private theorem relation_weight_inl (y : ι → K.C → ℤ) (v : FiniteRelationWitnesses K dep × K.C → ℤ) (x : prime_place_data K dep)
    (c : K.C) :
    relation_weight_transform K dep y v (.inl x, c) = v (.inl x, c) := by
  simp [relation_weight_transform, weighted_incidence_operator_1]

private theorem relation_generator_apply (y : ι → K.C → ℤ) (v : FiniteRelationWitnesses K dep × K.C → ℤ)
    (β : FilteredNilpotentGenerators dep) (c : K.C) :
    relation_weight_transform K dep y v (.inr (β, false), c) =
      v (.inr (β, false), c) + y (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β) c * v (.inr (β, true), ∅) := by
  simp [relation_weight_transform, weighted_incidence_operator_1]

private theorem relation_transform_right_true (y : ι → K.C → ℤ) (v : FiniteRelationWitnesses K dep × K.C → ℤ)
    (β : FilteredNilpotentGenerators dep) (c : K.C) :
    relation_weight_transform K dep y v (.inr (β, true), c) = v (.inr (β, true), c) := by
  simp [relation_weight_transform, weighted_incidence_operator_1]

private theorem relation_generator_reindex (hR : ScaledRoundingBounds K dep τ) (z : ι → K.C → ℤ)
    (v : FiniteRelationWitnesses K dep × K.C → ℤ) :
    relation_shift_1 K dep τ z v ∘ Prod.map (exists_valuation_adapted_coordinates K dep τ) id =
      weight_coordinate_operator K dep z (v ∘ Prod.map (exists_valuation_adapted_coordinates K dep τ) id) := by
  funext ⟨α, c⟩
  simp only [Function.comp_apply, Prod.map, id, relation_shift_1, weight_coordinate_operator, weighted_incidence_operator_1, hR.zero_one_two_injective.eq_iff]
  rfl

private theorem relation_generator_scale (hR : ScaledRoundingBounds K dep τ) (u : ℤ) (y : ι → K.C → ℤ)
    (v : FiniteRelationWitnesses K dep × K.C → ℤ) :
    theta_addition_condition_of_plane_curve (transform_relation_coeffs K dep τ u) (relation_weight_transform K dep y v) ∘ Prod.map (exists_valuation_adapted_coordinates K dep τ) id =
      weight_coordinate_operator K dep (fun l I => y l I * u ^ commute_or_bounded_common_multiple K τ l)
        (theta_addition_condition_of_plane_curve (transform_relation_coeffs K dep τ u) v ∘ Prod.map (exists_valuation_adapted_coordinates K dep τ) id) := by
  funext ⟨⟨β, b⟩, c⟩
  cases b with
  | false =>
    obtain ⟨i, h_loc_5812, hb⟩ := adapted_coordinate_false_index hR β
    have hsum : ∀ β' : FilteredNilpotentGenerators dep, ((β', false) : NormalizedWeightCoordinates dep) = (β, false) ↔ β' = β := fun β' => by simp
    simp only [Function.comp_apply, Prod.map, id, theta_addition_condition_of_plane_curve, weight_coordinate_operator, weighted_incidence_operator_1, hsum]
    rw [transform_adapted_relation_coefficients u β h_loc_5812 hb, transform_adapted_relation_coefficients u β h_loc_5812 hb]
    simp only [scaled_filtration_equivariant_le, relation_weight_inl, relation_generator_apply, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true, h_loc_5812]
    simp only [exists_valuation_adapted_coordinates, transform_relation_coeffs]
    ring
  | true =>
    simp only [Function.comp_apply, Prod.map, id, theta_addition_condition_of_plane_curve, weight_coordinate_operator, weighted_incidence_operator_1, exists_valuation_adapted_coordinates, transform_relation_coeffs, relation_transform_right_true]
    simp

end PlaceFamily

private theorem eval_filtered_generator (hR : ScaledRoundingBounds K dep τ) (u : ℤ) (β : FilteredNilpotentGenerators dep) :
    ∃ f : (prime_place_data K dep → ℤ) → ℤ, ∀ v, transform_relation_coeffs K dep τ u v (exists_valuation_adapted_coordinates K dep τ (β, false)) =
      f (v ∘ Sum.inl) + u ^ commute_or_bounded_common_multiple K τ (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β) * v (.inr (β, false)) := by
  obtain ⟨i, h_loc_5812, hb⟩ := adapted_coordinate_false_index hR β
  refine ⟨fun w => ∑ k ∈ Finset.range ((i : ℕ) + 1),
    u ^ ((i : ℕ) + 1 - (k + 1)) * w (β, Fin.ofNat _ k), fun v => ?_⟩
  rw [transform_adapted_relation_coefficients u β h_loc_5812 hb, h_loc_5812]
  rfl

theorem finite_family_theorem_2 : index_block_core_bound_condition := by
  intro hR A n ι _ _ K dep τ hN hS
  have h : ScaledRoundingBounds K dep τ := hR K dep τ hN hS
  exact ⟨relation_generator_reindex h, fun y v x c => relation_weight_inl y v x c, relation_generator_scale h,
    eval_filtered_generator h⟩

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
