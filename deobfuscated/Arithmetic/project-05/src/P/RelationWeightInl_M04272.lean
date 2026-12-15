import P.ModelLiftingPrinciples_M74246
import P.PrimePowPos_M66878

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.E.RationalUltrascale
open Ari_102 Ari_102.number_field_zeta_condition MetricCone w_arith.E.SubmoduleLimitModel w_arith.E.BlockNormalForm
open w_arith.G (FilteredNilpotentGenerators NormalizedWeightCoordinates)

variable {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : BlockMatrixModel d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}

theorem adapted_coordinate_false_index (hR : ScaledRoundingBounds K dep τ) (β : FilteredNilpotentGenerators dep) :
    ∃ i : Fin (K.Q ^ 13 + 1), commute_or_bounded_common_multiple K τ (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β) = (i : ℕ) + 1 ∧ exists_valuation_adapted_coordinates K dep τ (β, false) = .inl (β, i) := by
  refine ⟨Fin.ofNat _ ⌈(τ (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β) : ℝ) * (K.Q : ℝ) ^ 13⌉₊, ?_, rfl⟩
  have h := (hR.generators_mem_ker_of_span_eq (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β)).2.1
  unfold commute_or_bounded_common_multiple at h ⊢
  rw [Fin.val_ofNat, Nat.mod_eq_of_lt (by omega)]

theorem adapted_coordinates_true (β : FilteredNilpotentGenerators dep) : exists_valuation_adapted_coordinates K dep τ (β, true) = .inr (β, true) := rfl

theorem relation_weight_inl (y : ι → ℤ) (v : FiniteRelationWitnesses K dep → ℤ) (x : prime_place_data K dep) : relation_weight_transform K dep y v (.inl x) = v (.inl x) := by
  simp [relation_weight_transform, incidence_update]

theorem relation_generator_apply (y : ι → ℤ) (v : FiniteRelationWitnesses K dep → ℤ) (β : FilteredNilpotentGenerators dep) :
    relation_weight_transform K dep y v (.inr (β, false)) = v (.inr (β, false)) + y (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β) * v (.inr (β, true)) := by
  simp [relation_weight_transform, incidence_update]

theorem relation_generator_reindex (hR : ScaledRoundingBounds K dep τ) (z : ι → ℤ) (v : FiniteRelationWitnesses K dep → ℤ) :
    relation_shift_1 K dep τ z v ∘ exists_valuation_adapted_coordinates K dep τ = G.exists_fraction_of_adjoin_eq dep z (v ∘ exists_valuation_adapted_coordinates K dep τ) := by
  funext α
  rcases α with ⟨β, _ | _⟩
  · have hinj : ∀ b : FilteredNilpotentGenerators dep, exists_valuation_adapted_coordinates K dep τ (b, false) = exists_valuation_adapted_coordinates K dep τ (β, false) ↔ b = β := fun b =>
      ⟨fun h => by simpa using hR.zero_one_two_injective h, fun h => h ▸ rfl⟩
    simp only [Function.comp_apply, relation_shift_1, incidence_update, hinj, G.exists_fraction_of_adjoin_eq, smul_eq_mul]
    simp [adapted_coordinates_true]
  · have eva_108 : ∀ b : FilteredNilpotentGenerators dep, exists_valuation_adapted_coordinates K dep τ (b, false) ≠ .inr (β, true) := fun b => by
      obtain ⟨i, -, hb⟩ := adapted_coordinate_false_index hR b
      rw [hb]
      exact Sum.inl_ne_inr
    simp only [Function.comp_apply, relation_shift_1, incidence_update, G.exists_fraction_of_adjoin_eq, adapted_coordinates_true]
    simp [eva_108]

theorem relation_generator_scale (hR : ScaledRoundingBounds K dep τ) (u : ℤ) (y : ι → ℤ) (v : FiniteRelationWitnesses K dep → ℤ) :
    transform_relation_coeffs K dep τ u (relation_weight_transform K dep y v) ∘ exists_valuation_adapted_coordinates K dep τ =
      G.exists_fraction_of_adjoin_eq dep (fun l => y l * u ^ commute_or_bounded_common_multiple K τ l) (transform_relation_coeffs K dep τ u v ∘ exists_valuation_adapted_coordinates K dep τ) := by
  funext α
  rcases α with ⟨β, _ | _⟩
  · obtain ⟨i, h_loc_5812, hb⟩ := adapted_coordinate_false_index hR β
    simp only [Function.comp_apply, G.exists_fraction_of_adjoin_eq, smul_eq_mul, hb, adapted_coordinates_true, transform_relation_coeffs, h_loc_5812, le_refl, ite_true, ↓reduceIte]
    rw [show (i : ℕ) + 2 = (i : ℕ) + 1 + 1 from rfl]
    simp only [Finset.sum_range_succ', scaled_filtration_equivariant_le, relation_weight_inl, relation_generator_apply, Nat.sub_zero]
    ring
  · simp [adapted_coordinates_true, transform_relation_coeffs, relation_weight_transform, incidence_update, G.exists_fraction_of_adjoin_eq]

theorem eval_filtered_generator (hR : ScaledRoundingBounds K dep τ) (u : ℤ) (β : FilteredNilpotentGenerators dep) :
    ∃ f : (prime_place_data K dep → ℤ) → ℤ, ∀ v, transform_relation_coeffs K dep τ u v (exists_valuation_adapted_coordinates K dep τ (β, false)) =
      f (v ∘ Sum.inl) + u ^ commute_or_bounded_common_multiple K τ (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β) * v (.inr (β, false)) := by
  obtain ⟨i, h_loc_5812, hb⟩ := adapted_coordinate_false_index hR β
  refine ⟨fun w => ∑ k ∈ Finset.range ((i : ℕ) + 1), u ^ ((i : ℕ) + 1 - (k + 1)) * w (β, Fin.ofNat _ k),
    fun v => ?_⟩
  simp only [hb, transform_relation_coeffs, h_loc_5812, le_refl, ite_true, ↓reduceIte]
  rw [show (i : ℕ) + 2 = (i : ℕ) + 1 + 1 from rfl]
  simp only [Finset.sum_range_succ', scaled_filtration_equivariant_le, Nat.sub_zero, Function.comp_apply]

theorem finite_family_theorem_2 : index_block_core_bound_condition := by
  intro _ hR A d n ι _ _ K dep τ hN hS
  have h : ScaledRoundingBounds K dep τ := hR K dep τ hN hS
  exact ⟨relation_generator_reindex h, relation_weight_inl, relation_generator_scale h, eval_filtered_generator h⟩

end w_arith.E.RationalUltrascale
