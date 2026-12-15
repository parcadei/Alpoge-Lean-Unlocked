import P.ModelLiftingPrinciples_M89658
import P.PrimePowPos_M40766

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
open Ari_102 Ari_102.number_field_zeta_condition MetricCone
open w_arith.G (FilteredNilpotentGenerators NormalizedWeightCoordinates)

variable {A : MaskedCoefficientBounds} {n : ℕ} {ι : Type} [Fintype ι]
  {K : BlockMatrixModel A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}

omit [Fintype ι] in
private theorem adapted_coordinates_false (β : FilteredNilpotentGenerators dep) : exists_valuation_adapted_coordinates K dep τ (β, false) = .inl (β, 0) := by
  obtain ⟨c, hc⟩ : ∃ c, top K τ (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β) = c + 1 :=
    Nat.exists_eq_succ_of_ne_zero ((Nat.succ_pos _).trans_le (le_max_left _ _)).ne'
  show scaled_filtration_equivariant_le K dep τ β (top K τ (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β)) = _
  rw [hc, scaled_filtration_equivariant_le, hc, Nat.sub_self]
  rfl

omit [Fintype ι] in
private theorem transform_adapted_relation_coefficients (u : ℤ) (β : FilteredNilpotentGenerators dep) (w : FiniteRelationWitnesses K dep → ℤ) :
    transform_relation_coeffs K dep τ u w (.inl (β, 0)) = (∑ k ∈ Finset.range (top K τ (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β)),
      u ^ (top K τ (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β) - (k + 1)) * w (scaled_filtration_equivariant_le K dep τ β (k + 1))) + u ^ top K τ (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β) * w (.inr (β, false)) :=
  (if_pos ((Nat.succ_pos _).trans_le (le_max_left _ _))).trans (Finset.sum_range_succ' _ _)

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

private theorem relation_generator_scale (u : ℤ) (y : ι → K.C → ℤ) (v : FiniteRelationWitnesses K dep × K.C → ℤ) (hy : ∀ l I, I ≠ ∅ → y l I = 0) :
    lift_exponent_transform (transform_relation_coeffs K dep τ u) (relation_weight_transform K dep y v) ∘ Prod.map (exists_valuation_adapted_coordinates K dep τ) id =
      weight_coordinate_operator K dep (fun l I => y l I * u ^ top K τ l) (lift_exponent_transform (transform_relation_coeffs K dep τ u) v ∘ Prod.map (exists_valuation_adapted_coordinates K dep τ) id) := by
  funext ⟨⟨β, b⟩, c⟩
  cases b with
  | false =>
    have hsum : ∀ β' : FilteredNilpotentGenerators dep, ((β', false) : NormalizedWeightCoordinates dep) = (β, false) ↔ β' = β := fun β' => by simp
    simp only [Function.comp_apply, Prod.map, id, lift_exponent_transform, weight_coordinate_operator, weighted_incidence_operator_1, hsum, adapted_coordinates_false, transform_adapted_relation_coefficients,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    by_cases hc : c = ∅
    · simp only [hc, ite_true, scaled_filtration_equivariant_le, relation_weight_inl, relation_generator_apply, exists_valuation_adapted_coordinates, transform_relation_coeffs]
      ring
    · simp [hc, relation_weight_inl, hy _ c hc]
  | true =>
    simp only [Function.comp_apply, Prod.map, id, lift_exponent_transform, weight_coordinate_operator, weighted_incidence_operator_1, exists_valuation_adapted_coordinates, transform_relation_coeffs, relation_transform_right_true]
    simp

end PlaceFamily

theorem finite_family_theorem_2 : index_block_core_bound_condition := by
  intro hR A n ι _ _ K dep τ hN hS
  have h : ScaledRoundingBounds K dep τ := hR K dep τ hN hS
  exact ⟨relation_generator_reindex h, fun y v x c => relation_weight_inl y v x c, relation_generator_scale, fun u β =>
    ⟨fun w => ∑ k ∈ Finset.range (top K τ (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β)), u ^ (top K τ (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β) - (k + 1)) *
      w (β, Fin.ofNat _ (top K τ (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β) - (k + 1))), fun v => adapted_coordinates_false (K := K) (τ := τ) β ▸ transform_adapted_relation_coefficients u β v⟩⟩

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
