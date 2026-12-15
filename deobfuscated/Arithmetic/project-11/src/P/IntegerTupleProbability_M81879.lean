import P.SiegelFamilyBounds_M63113
import P.ExistsUniformAdjointResidualBound_M84161
import P.MemBoxOfWeightGap_M66599
import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Measure.Real

open MeasureTheory
noncomputable section
namespace ExplicitBounds_1
open Ari_102 Ari_102.number_field_zeta_condition

def residue_density_condition : Prop := ∀ {σ τ : Type} [Fintype σ] [Fintype τ] (Z : σ → residue_measure)
  (z : σ → ℝ) (π : ℝ), modular_profile_condition Z z π → ∀ e : τ ↪ σ, modular_profile_condition (Z ∘ e) (z ∘ e) π

def modular_mass_bound : Prop := ∀ {σ : Type} [Fintype σ] (Z : σ → residue_measure)
  (z : σ → ℝ) (π : ℝ), modular_profile_condition Z z π → ∀ α, SiegelFamilyBounds (Z α) (z α) π

def residue_average_condition_1 : Prop := ∀ {σ : Type} [Fintype σ] (Z : σ → residue_measure)
  (z : σ → ℝ) (π : ℝ), modular_profile_condition Z z π → ∀ g : configuration_permutation_subgroup, modular_profile_condition (permute_configuration_1 g Z) z π

def modular_measure_decay : Prop := ∀ {σ : Type} [Fintype σ] (Z Z' : σ → residue_measure)
  (z : σ → ℝ) (π π' : ℝ), modular_profile_condition Z z π → (∀ α, Loc (Z' α)) → residue_family_comparison_1 Z Z' π' →
  modular_profile_condition Z' z (π + π')

def residue_measure_lower_bound : Prop := ∀ {σ τ : Type} [Fintype σ] (Z Z' : σ → residue_measure) (π : ℝ),
  residue_family_comparison_1 Z Z' π → ∀ f : τ → (σ → ℤ) → ℤ,
  residue_family_comparison_1 (fun β ω => f β fun α => Z α ω) (fun β ω => f β fun α => Z' α ω) π

def residue_measure_upper_bound : Prop := ∀ (X : residue_measure) (x π : ℝ), SiegelFamilyBounds X x π →
  thi_100 (fun ω => Real.exp x < |(X ω : ℝ)|) ≤ π

def modular_average_bound : Prop := ∀ {σ : Type} [Fintype σ] (Z Z' : σ → residue_measure) (π : ℝ),
  residue_family_comparison_1 Z Z' π → residue_family_comparison_1 Z' Z π

def residue_measure_additivity : Prop := ∀ {σ : Type} [Fintype σ] (Z Z' Z'' : σ → residue_measure) (π π' : ℝ),
  residue_family_comparison_1 Z Z' π → residue_family_comparison_1 Z' Z'' π' → residue_family_comparison_1 Z Z'' (π + π')

def modular_measure_condition_1 : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q]
  (Z : σ → residue_measure) (E : σ → characteristic_locus → ZMod q) (p p' : ℝ), modular_event_bound q Z E p → p ≤ p' → modular_event_bound q Z E p'

def modular_measure_regular : Prop := ∀ {σ : Type} [Fintype σ] (Z Z' : σ → residue_measure) (π : ℝ)
  (g : configuration_permutation_subgroup), (∀ α, Loc (Z α)) → (∀ α, Loc (Z' α)) → residue_family_comparison_1 Z Z' π →
  residue_family_comparison_1 (permute_configuration_1 g Z) (permute_configuration_1 g Z') π

def residue_measure_approximation : Prop := ∀ {σ : Type} (g g' : configuration_permutation_subgroup) (Z : σ → residue_measure),
  permute_configuration_1 (g * g') Z = permute_configuration_1 g (permute_configuration_1 g' Z)

def modular_distribution_bound : Prop := ∀ {σ : Type} [Fintype σ] (Z : σ → residue_measure) (z : σ → ℝ)
  (π π' : ℝ), modular_profile_condition Z z π → π ≤ π' → modular_profile_condition Z z π'

private theorem integer_tuple_probability {σ : Type} [Finite σ] {Z : σ → residue_measure}
    (l : ∀ α, Loc (Z α)) : IsProbabilityMeasure (integer_tuple_measure Z) :=
  have := Fintype.ofFinite σ
  (Measure.isProbabilityMeasure_map_iff (measurable_of_locally_constant_coords l).aemeasurable).2 inferInstance

private def configuration_measurable_equiv (g : configuration_permutation_subgroup) : characteristic_locus ≃ᵐ characteristic_locus where
  toEquiv := g.1.symm
  measurable_toFun := measurable_configuration_permutation g⁻¹
  measurable_invFun := measurable_configuration_permutation g

theorem finite_type_bound_1 : residue_density_condition := by
  intro σ τ _ _ Z z π h e
  refine ⟨fun b => h.1 (e b), ?_⟩
  have := integer_tuple_probability h.1
  have h1 : integer_tuple_measure (Z ∘ e) = (integer_tuple_measure Z).map fun x b => x (e b) := by
    rw [integer_tuple_measure, integer_tuple_measure, Measure.map_map Measurable.of_discrete (measurable_of_locally_constant_coords h.1)]
    rfl
  rw [h1, show (Measure.pi fun b => exists_threshold_for_log_bound ((z ∘ e) b)) = _ from
    (map_pi_embedding (fun α => exists_threshold_for_log_bound (z α)) e).symm]
  exact (weight_distance_map_le _ _ _).trans h.2

theorem finite_type_estimate_1 : modular_mass_bound := by
  intro σ _ Z z π h α
  refine ⟨h.1 α, ?_⟩
  have := integer_tuple_probability h.1
  have h1 : IntegralFieldRealization.map (Z α) = (integer_tuple_measure Z).map fun x => x α := by
    rw [integer_tuple_measure, Measure.map_map Measurable.of_discrete (measurable_of_locally_constant_coords h.1)]
    rfl
  rw [h1, ← (measurePreserving_eval (fun α => exists_threshold_for_log_bound (z α)) α).map_eq]
  exact (weight_distance_map_le _ _ _).trans h.2

theorem finite_measure_estimate_8 : residue_average_condition_1 := by
  intro σ _ Z z π h g
  refine ⟨fun α => (h.1 α).prime_power_lift_condition_reindex g, ?_⟩
  have e : integer_tuple_measure (permute_configuration_1 g Z) = integer_tuple_measure Z := by
    have h' := Measure.map_map (μ := IntegralFieldRealization) (measurable_of_locally_constant_coords h.1) (measurable_configuration_permutation g⁻¹)
    rw [realization_map_perm] at h'
    exact h'.symm
  rw [e]
  exact h.2

theorem finite_residue_measure_estimate_2 : modular_measure_decay := by
  intro σ _ Z Z' z π π' h l' hoff
  refine ⟨l', ?_⟩
  have := integer_tuple_probability h.1
  have := integer_tuple_probability l'
  have h1 : valuation_bound_weighted_family (integer_tuple_measure Z') (integer_tuple_measure Z) ≤ π' := by
    refine (map_distance_le_disagreement (PrimeLocalAnalysis.Loc.wei_100 l') (PrimeLocalAnalysis.Loc.wei_100 h.1)).trans (le_trans ?_ hoff)
    refine measureReal_mono fun ω hω => ?_
    by_contra hc
    simp only [Set.mem_ofPred_eq, not_exists, not_not] at hc
    exact hω (funext fun α => (hc α).symm)
  linarith [h.2, valuation_bound_triangle (integer_tuple_measure Z') (integer_tuple_measure Z) (Measure.pi fun α => exists_threshold_for_log_bound (z α))]

theorem residue_measure_lower_bound_holds : residue_measure_lower_bound := by
  intro σ τ _ Z Z' π h f
  refine le_trans (measureReal_mono fun ω ⟨β, hβ⟩ => ?_) h
  by_contra hc
  exact hβ (congrArg (f β) (funext fun α => not_not.1 fun hα => hc ⟨α, hα⟩))

theorem residue_measure_exp_estimate : residue_measure_upper_bound := by
  intro X x π ⟨hl, ht⟩
  have key := abs_measure_sub_le_bound (IntegralFieldRealization.map X) (exists_threshold_for_log_bound x) {y : ℤ | Real.exp x < |(y : ℝ)|}
  rw [map_measureReal_apply (measurable_of_loc hl) MeasurableSet.of_discrete,
    measureReal_def (exists_threshold_for_log_bound _), valuation_extension_hypothesis_4.tail_mass_eq_zero, ENNReal.toReal_zero, sub_zero] at key
  exact ((le_abs_self _).trans key).trans ht

theorem residue_family_comparison_symm : modular_average_bound := by
  intro σ _ Z Z' π h
  refine le_trans (measureReal_mono fun ω ⟨α, hα⟩ => ?_) h
  exact ⟨α, Ne.symm hα⟩

theorem finite_residue_distribution_bound : residue_measure_additivity := by
  intro σ _ Z Z' Z'' π π' h h'
  refine le_trans ?_ (add_le_add h h')
  refine le_trans (measureReal_mono fun ω (hω : ∃ α, Z α ω ≠ Z'' α ω) => ?_)
    (measureReal_union_le (μ := IntegralFieldRealization) {ω | ∃ α, Z α ω ≠ Z' α ω} {ω | ∃ α, Z' α ω ≠ Z'' α ω})
  obtain ⟨α, hα⟩ := hω
  by_cases h1 : Z α ω = Z' α ω
  · exact Or.inr ⟨α, h1 ▸ hα⟩
  · exact Or.inl ⟨α, h1⟩

theorem finite_residue_measure_estimate : modular_measure_condition_1 := fun _ _ _ _ _ _ h hp => ⟨h.1, h.2.trans hp⟩

theorem finite_modular_measure_bound : modular_measure_regular := by
  intro σ _ Z Z' π g _ _ h
  have hP : IntegralFieldRealization.map (configuration_measurable_equiv g) = IntegralFieldRealization := realization_map_perm g⁻¹
  refine le_of_eq_of_le ?_ h
  change IntegralFieldRealization.real (configuration_measurable_equiv g ⁻¹' {ω | ∃ α, Z α ω ≠ Z' α ω}) = _
  rw [measureReal_def, ← (configuration_measurable_equiv g).map_apply, hP]
  rfl

theorem modular_measure_estimate_1 : residue_measure_approximation := fun _ _ _ => rfl

theorem residue_measure_family_bound : modular_distribution_bound :=
  fun _ _ _ _ h le => ⟨h.1, h.2.trans le⟩

end ExplicitBounds_1
