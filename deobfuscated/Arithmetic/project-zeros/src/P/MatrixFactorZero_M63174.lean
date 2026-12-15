module
public import P.ScalarFiberConditions_M61046
public import P.ResidueValuationComparison_M93690

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.PrimeMeasureTheory.PrimeProductMeasure
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Ari_102.weighted_atlas_transform Matrix ExtendedRiemannHypothesis_1.PrimeReduction_3 ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.PrimeMeasureTheory.PrimeIntegration

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D)
  {U : Set ℝ} {lam : ℝ≥0} {m : ℕ} (ι : ℕ ↪ ℕ) {Ω : Fin_101.{0} (padic_matrix_set_transform p)} {X : EquivariantPrimeFamily m Ω (pri_101 p (recursive_weight_bound U) (recursive_weight_bound U))}
  {φ : Ω.toint_102.Hom W.M.toint_102} (hφ : Fin_101.is_measure_preserving φ) {ξ : local_measure_index W (m + 1)} {c : Fin (0 + 1) → ℕ → ℝ≥0}

theorem matrix_factor_zero {R : Type*} [CommRing R] (s : R) : scalar_step_matrix 0 s = 1 := by
  ext i l
  fin_cases i
  fin_cases l
  simp [scalar_step_matrix]

theorem exists_witt_lift_parameter (hU : IsOpen U) (hUI : U ⊆ ima_100 p) (ok : AffineRelationSystem p (recursive_weight_bound U) lam)
    (hξ : local_index_and_sum_pullback S U lam m ξ)
    (hX : ∀ N, weighted_bound_condition N → Fin_101.map_mem_cone_of_maps_generators φ (hφ Unit) (X.ζ N) = S.blo_106 (recursive_weight_bound U) lam ι N) (hc : coefficient_level_condition (m + 1) c) :
    ∃ η : scalar_extension_condition_1 p W.M, ScalarFiberConditions S ι hφ (X := X) (U := U) ξ c η := by
  have hL : siegel_uniformization_1 (fun ω α => derivation_minor_term (p := p) (m := m) ι 0 α ω) := by
    have h := uniformization_of_basis_images (p := p) (m := m) (ι := ι) (1 : fib_100 p m) (0 + 1)
    simpa [derivation_minor_term, PrimeLocalAnalysis.exists_fraction_of_adjoin_eq] using h
  have h_loc_8952 : ∀ (v : ZMod (p ^ (m + 1))) (z : Fin (0 + 1) → ZMod (p ^ (m + 1))), exists_unique_power_series_lift v z = z := by
    intro v z
    simp [exists_unique_power_series_lift, matrix_factor_zero]
  have hst : ∀ n : ℕ, com_125.nonnegative_function_family_bound n (0 : ℕ → ℝ → ℝ≥0) := fun _ =>
    ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩
  have house_zero_2 : ∀ a : SignOrderData 0, (∀ i, a i = 0) → ∀ v : ℤ,
      theta_signed_value S (m + 1) a (fun ω α => derivation_minor_term ι 0 α ω) v = 0 := by
    intro a ha v
    have ha' : a = 0 := funext ha
    subst ha'
    simp only [theta_signed_value, h_loc_8952]
    have h := com_125.Cone.weighted_span_nnreal_smul S (A := fun _ : Fin (0 + 1) => (0 : ℕ → ℝ → ℝ≥0))
      (fun _ => hst (m + 1)) (0 : ℝ≥0) hL
    simpa using h
  have hdn : (indexed_signed_level_realization hφ (X := X) 0).exi_145 = 0 :=
    (signed_level_block_lift (r := 0) S ι hφ hU hUI ok hX).1.trans (house_zero_2 _ (fun i => by
      fin_cases i; simp) 0)
  have height_linear_forms_le : (indexed_signed_level_realization hφ (X := X) 0).up = 0 := by
    have h := signed_level_realization_apply (r := 0) S ι hφ hU hUI ok hX
    rw [house_zero_2 (bounded_evaluation_span 0 (m + 1) (recursive_weight_bound U)) (fun i => by simp [bounded_evaluation_span]) 0,
      house_zero_2 (sign_order_data 0 (m + 1) (recursive_weight_bound U)) (fun i => by simp [sign_order_data]) 0, MetricCone.box_zero_eq_top] at h
    exact h
  refine ⟨TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ (measure_of_coefficients (U := U) (m := m) S ι c), ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · show (TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ _).ideal_tuple_condition ≠ ⊤
    rw [TranscendentalParameter.specialization_relation_vanishes]
    exact ENNReal.zero_ne_top
  · intro s _
    have h := PrimeDistribution_8.residue_valuation_comparison (r := 0) S ι hU hUI hξ hc
    rw [matrix_factor_zero] at h
    rw [TranscendentalParameter.recover_lattice_coordinate, matrix_factor_zero]
    exact h
  · rw [height_linear_forms_le, TranscendentalParameter.estimate_zero, hdn, MetricCone.bilinear_form_zero_left, neg_zero]
  · rw [hdn, TranscendentalParameter.estimate_zero, height_linear_forms_le, MetricCone.bilinear_form_zero_left, neg_zero]
  · rw [height_linear_forms_le, hdn]
    simp [TranscendentalParameter.coefficient_bound_of_algebraic_independence, TranscendentalParameter.specialization_relation_vanishes]

end ExtendedRiemannHypothesis_1.PrimeMeasureTheory.PrimeProductMeasure
