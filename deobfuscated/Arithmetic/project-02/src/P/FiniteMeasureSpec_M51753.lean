import P.ResidueMeasureCondition_M94441

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w_arith.E.RelationTerm
open Ari_102 Ari_102.number_field_zeta_condition w_arith.E

theorem is_probability_measure_map_1 {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} [IsProbabilityMeasure μ] {g : α → β} (hg : Measurable g) :
    IsProbabilityMeasure (μ.map g) :=
  ⟨by rw [Measure.map_apply hg MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

theorem product_measure_is_probability {σ : Type} [Fintype σ] {Z : σ → augmented_index_sum} (l : ∀ α, Loc (Z α)) :
    IsProbabilityMeasure (exists_computable_theta_level Z) :=
  is_probability_measure_map_1 (measurable_of_locally_constant_coords l)

theorem finite_measure_spec : modular_measure_bound_1 := by
  intro σ τ _ _ Z z π h e
  refine ⟨fun b => h.1 (e b), ?_⟩
  have hl := measurable_of_locally_constant_coords h.1
  have h1 : exists_computable_theta_level (Z ∘ e) = (exists_computable_theta_level Z).map (fun x b => x (e b)) := by
    unfold exists_computable_theta_level
    rw [Measure.map_map Measurable.of_discrete hl]
    rfl
  have h2 : (Measure.pi fun b => exists_threshold_for_log_bound ((z ∘ e) b)) =
      (Measure.pi fun α => exists_threshold_for_log_bound (z α)).map (fun x b => x (e b)) :=
    (map_pi_embedding (fun α => exists_threshold_for_log_bound (z α)) e).symm
  rw [h1, h2]
  have := product_measure_is_probability h.1
  exact (weight_distance_map_le _ _ _).trans h.2

theorem finite_measure_condition_holds_1 : residue_distribution_hypothesis := by
  intro σ _ Z z π h α
  refine ⟨h.1 α, ?_⟩
  have hl := measurable_of_locally_constant_coords h.1
  have h1 : IntegralFieldRealization.map (Z α) = (exists_computable_theta_level Z).map (fun x => x α) := by
    unfold exists_computable_theta_level
    rw [Measure.map_map Measurable.of_discrete hl]
    rfl
  have h2 : exists_threshold_for_log_bound (z α) = (Measure.pi fun α => exists_threshold_for_log_bound (z α)).map (fun x => x α) :=
    ((measurePreserving_eval (fun α => exists_threshold_for_log_bound (z α)) α).map_eq).symm
  rw [h1, h2]
  have := product_measure_is_probability h.1
  exact (weight_distance_map_le _ _ _).trans h.2

theorem char_zero_coordinate_data_permute : modular_measure_compatibility := by
  intro σ _ Z z π h g
  refine ⟨fun α => (h.1 α).prime_power_lift_condition_reindex g, ?_⟩
  have e : exists_computable_theta_level (permute_configuration g Z) = exists_computable_theta_level Z := by
    have h' := Measure.map_map (μ := IntegralFieldRealization) (measurable_of_locally_constant_coords h.1) (measurable_configuration_permutation g⁻¹)
    rw [realization_map_perm] at h'
    exact h'.symm
  rw [e]
  exact h.2

theorem finite_type_criterion_3 : residue_measure_normalization := by
  intro σ _ Z Z' z π π' h l' hoff
  refine ⟨l', ?_⟩
  have := product_measure_is_probability h.1
  have := product_measure_is_probability l'
  have h1 : valuation_bound_weighted_family (exists_computable_theta_level Z') (exists_computable_theta_level Z) ≤ π' := by
    refine (map_distance_le_disagreement (PrimeLocalAnalysis.Loc.wei_100 l') (PrimeLocalAnalysis.Loc.wei_100 h.1)).trans (le_trans ?_ hoff)
    refine measureReal_mono (fun ω hω => ?_)
    by_contra hc
    simp only [Set.mem_setOf_eq, not_exists, not_not] at hc
    exact hω (funext fun α => (hc α).symm)
  have h2 := valuation_bound_triangle (exists_computable_theta_level Z') (exists_computable_theta_level Z) (Measure.pi fun α => exists_threshold_for_log_bound (z α))
  linarith [h.2]

end w_arith.E.RelationTerm
