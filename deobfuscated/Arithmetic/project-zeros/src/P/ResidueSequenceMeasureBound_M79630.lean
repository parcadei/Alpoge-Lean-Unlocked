module

public import P.ExistsPolynomialLiftWithSupport_M87576
public import P.UniformSequenceBasisBound_M78442
public import P.ProjectiveConditionOfUniformity_M46943

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.GlobalFieldMeasures
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem residue_sequence_measure_bound (hH : Quantitative_1.galois_field_measure_condition L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c →
    ∀ F : E.ArithmeticMeasureIndices, (F.M : ℝ) ≤ E.Z ^ κ → ∀ X₀ : characteristic_locus → mem_of_coordinate_extension E.w.D F.q,
      siegel_uniformization_1 (fun ω => (X₀ ω, fun k => F.sequence_index_bound k ω)) →
      E.S.b (E.ℛ.pow_100 F.y F.q X₀) (E.field_to_space (E.ℛ.pow_100 F.residue_factors_through_zmod F.q X₀)) + E.S.b F.distinguished_filtration (E.field_to_space (distinguished_measure_vector F)) -
          E.g.β * (E.Z ^ k)⁻¹ ≤ E.S.b (evaluate_weight_sequence F X₀) (E.field_to_space (E.ℛ.pow_100 F.residue_factors_through_zmod F.q X₀ ⊞₂ distinguished_measure_vector F)) := by
  intro κ k
  obtain ⟨c₁, h₁⟩ := LocalMeasureComparison.uniform_sequence_basis_bound hH κ
  obtain ⟨c₂, h₂⟩ := LocalMeasureComparison.projective_condition_of_uniformity hH κ
  refine ⟨max (max c₁ c₂) (k + 2), fun E hE F hM X₀ hU => ?_⟩
  obtain ⟨h_loc_99, hap⟩ := h₁ E (hE.mono (le_trans (le_max_left _ _) (le_max_left _ _))) F hM X₀ hU
  obtain ⟨hz, hw, hd⟩ := h₂ E (hE.mono (le_trans (le_max_right _ _) (le_max_left _ _))) F hM X₀ hU
  set y := E.ℛ.pow_100 F.y F.q X₀ with hy
  set u := E.ℛ.pow_100 F.residue_factors_through_zmod F.q X₀ with hu
  have h_loc_19124 : quadruple_pair_condition E.w.toExt {y} {F.distinguished_filtration} := by
    obtain ⟨g, I, I', hI, hA, hB⟩ := hap
    exact ⟨g, I, I', hI, fun v wed_100 => hA v (by rw [Set.mem_singleton_iff.1 wed_100]; exact Set.mem_insert _ _),
      fun v wed_100 => hB v (by rw [Set.mem_singleton_iff.1 wed_100]; exact Set.mem_insert _ _)⟩
  have h_loc_25241 : quadruple_pair_condition E.w.toExt {u} {F.distinguished_filtration, distinguished_measure_vector F} := by
    obtain ⟨g, I, I', hI, hA, hB⟩ := hap
    exact ⟨g, I, I', hI, fun v wed_100 => hA v (by
      rw [Set.mem_singleton_iff.1 wed_100]; exact Set.mem_insert_of_mem _ (Set.mem_singleton _)), hB⟩
  have hvol : E.S.compact_chart_density_gluing (E.field_to_space (u ⊞₂ distinguished_measure_vector F)) = 0 := (E.S.exists_alg_closed_valuation_extension.filtration_projection_properties (E.A • (u ⊞₂ distinguished_measure_vector F)) (E.A • (u ⊞₂ distinguished_measure_vector F))).2.1
  have hsup : E.S.b y (E.field_to_space (u ⊞₂ distinguished_measure_vector F)) + E.S.b F.distinguished_filtration (E.field_to_space (u ⊞₂ distinguished_measure_vector F)) - E.A * E.γ ≤
      E.S.b (y ⊞₂ F.distinguished_filtration) (E.field_to_space (u ⊞₂ distinguished_measure_vector F)) :=
    E.indep.sup y u h_loc_99 F.distinguished_filtration hz h_loc_19124 _ hvol hd
  have h_loc_22223 : |E.S.b y (E.field_to_space (u ⊞₂ distinguished_measure_vector F)) - E.S.b y (E.field_to_space u)| ≤ E.A * E.γ :=
    E.indep.uniform_test_estimate y u h_loc_99 F.distinguished_filtration (distinguished_measure_vector F) hz hw hap
  have h_loc_14014 : |E.S.b F.distinguished_filtration (E.field_to_space (u ⊞₂ distinguished_measure_vector F)) - E.S.b F.distinguished_filtration (E.field_to_space (distinguished_measure_vector F))| ≤ E.A * E.γ :=
    E.indep.drop y u h_loc_99 F.distinguished_filtration (distinguished_measure_vector F) hz hw h_loc_25241
  obtain ⟨-, hZc, hγ⟩ := hE
  have h_le_5451 : (100 : ℝ) ≤ E.Z := E.number_field_measure_eq
  have map_zeta_ratio : (1 : ℝ) ≤ E.Z := by linarith
  have h_diff : (0 : ℝ) < E.Z := by linarith
  have pol_110 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.hundred_le_thirtieth_power
  have hβ : 0 < E.g.β := E.g.beta_condition
  have hc : k + 2 ≤ max (max c₁ c₂) (k + 2) := le_max_right _ _
  have hγ' : E.γ ≤ (E.Z ^ (k + 2))⁻¹ := by
    refine hγ.trans (inv_anti₀ (by positivity) ?_)
    calc E.Z ^ (k + 2) ≤ E.Z ^ max (max c₁ c₂) (k + 2) := pow_le_pow_right₀ map_zeta_ratio hc
      _ ≤ E.sc.T := hZc
      _ ≤ E.sc.T ^ max (max c₁ c₂) (k + 2) := le_self_pow₀ pol_110 (by omega)
  have hA : (E.A : ℝ) = E.g.β * E.Z := by
    unfold BlowupSequenceOpenCover.A; exact Real.coe_toNNReal _ (by positivity)
  have he : E.Z * (E.Z ^ (k + 2))⁻¹ = (E.Z ^ k)⁻¹ * E.Z⁻¹ := by
    field_simp
    ring
  have h_loc_5685 : 3 * E.Z⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one h_diff]; linarith
  have hpos : 0 ≤ E.g.β * (E.Z ^ k)⁻¹ := by positivity
  have hlo_101 : 3 * ((E.A : ℝ) * E.γ) ≤ E.g.β * (E.Z ^ k)⁻¹ := by
    rw [hA]
    calc 3 * (E.g.β * E.Z * E.γ) ≤ 3 * (E.g.β * E.Z * (E.Z ^ (k + 2))⁻¹) := by gcongr
      _ = E.g.β * (E.Z ^ k)⁻¹ * (3 * E.Z⁻¹) := by rw [mul_assoc E.g.β, he]; ring
      _ ≤ E.g.β * (E.Z ^ k)⁻¹ := mul_le_of_le_one_right hpos h_loc_5685
  have h₁' := (abs_le.1 h_loc_22223).1
  have h₂' := (abs_le.1 h_loc_14014).1
  show E.S.b y (E.field_to_space u) + E.S.b F.distinguished_filtration (E.field_to_space (distinguished_measure_vector F)) - E.g.β * (E.Z ^ k)⁻¹ ≤
    E.S.b (y ⊞₂ F.distinguished_filtration) (E.field_to_space (u ⊞₂ distinguished_measure_vector F))
  linarith

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.GlobalFieldMeasures

end
