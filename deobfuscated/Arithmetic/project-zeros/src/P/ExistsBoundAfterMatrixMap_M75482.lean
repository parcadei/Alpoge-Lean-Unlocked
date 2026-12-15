module
public import P.CombineResidueFamilies_M10520
public import P.ProjCoordinateEq_M26956
public import P.FiltrationLevelOfBoundedIntegral_M13752
public import P.LocalComponentLifting_M51577
public import P.BoundedMultiplierOfCellBounds_M26407
public import P.IntegralZeroSetBounds_M47483
public import P.SeparatedMatrixFamilyEstimate_M23622
public import P.DistNormalizeLeOfZero_M88122
public import P.FinitePolynomialSystemEstimate_M26091
public import P.PrimePowerLiftConditionReindex_M74183
public import P.UniformCriterionIffCongruent_M26108
public import P.PairingSingletonEqIntegral_M94734
public import P.BoundedAndZeroSmul_M44795
public import P.FiltrationLevelConditionBoundedFiltrat_M52114
public import P.FilteredPieceLeHomogeneousImage_M33476
public import P.AlgebraicIndependentOfAdjoinEqTop_M62551
public import P.BoundedParameterSetOfLoc_M68071
public import P.ArithmeticAction_M35644
public import P.ResidueWeightEqSucc_M71103
public import P.FiltrationSumProjection_M65838

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1
open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone
variable {w : com_125.FlatUltrafilterModel}
namespace FiniteIndexData

section Comap

variable {Γ Γ' : Type} [Fintype Γ] [Fintype Γ']

theorem uniformization_comp_1 {f : Γ' → Γ} (hf : padic_coefficient_condition f) (X : characteristic_locus → Γ') (hX : siegel_uniformization_1 X) :
    siegel_uniformization_1 fun o => f (X o) :=
  hX.comp hf

def exi_108 (f : Γ' → Γ) (hf : padic_coefficient_condition f) (y : Inv_100 w Γ) : Inv_100 w Γ' :=
  y.exi_108 f (uniformization_comp_1 hf)

end Comap

section Zero

variable {Γ : Type} [Fintype Γ]

theorem equivariant_zero : Eqv fun _ : characteristic_locus → Γ => (0 : w.A.M.F) := by
  intro g _ _
  exact pri_109 g

theorem projection_zero : (0 : w.A.M.F).mul_volume_ball_le_lintegral_of_circle_average = 0 :=
  Mri_100.projection_eq_zero_of_galois

theorem bounded_parameter_set_zero_2 (X : characteristic_locus → Γ) : bou_100 X (0 : w.A.M.F) := by
  intro g _
  exact pri_109 g

def exists_bounded_local_ideal_expansion : Inv_100 w Γ where
  Y _ := 0
  eqv := equivariant_zero
  mean _ _ := projection_zero
  fix X _ := bounded_parameter_set_zero_2 X

def add (y y' : Inv_100 w Γ) : Inv_100 w Γ := y.combine_siegel_families y'

end Zero

section h_arg_8752

variable {Γ Θ : Type} [Fintype Γ] [Fintype Θ]

theorem projection_coloring_eq_zero_2 (Z : characteristic_locus → Θ) (int_109 : Loc Z) : (witt_lift_matrix_condition w.A.toNormalizedMeasureAction Z).mul_volume_ball_le_lintegral_of_circle_average = 0 :=
  (w.A.toNormalizedMeasureAction.eventual_residue_invariants (eventual_residue_model_of_local int_109)).1

theorem equivariant_add_smul (ρ : ℝ≥0) (φ : Γ → Θ) (y : Inv_100 w Γ) :
    Eqv fun X : characteristic_locus → Γ => y.Y X ⊞₂ ρ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => φ (X o) := by
  intro g X hX
  have hL : Loc fun o => φ (X o) := hX.1.comp φ
  simp only
  rw [smul_box_add, smul_comm, smul_local_observable g hL, y.eqv g X hX]
  rfl

theorem valuation_shift_projection_zero (ρ : ℝ≥0) (φ : Γ → Θ) (y : Inv_100 w Γ) (X : characteristic_locus → Γ) (hX : siegel_uniformization_1 X) :
    (y.Y X ⊞₂ ρ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => φ (X o)).mul_volume_ball_le_lintegral_of_circle_average = 0 := by
  have hL : Loc fun o => φ (X o) := hX.1.comp φ
  rw [Mri_100.filtration_sum_projection, Mri_100.residue_weight_eq_succ, y.mean X hX, projection_coloring_eq_zero_2 _ hL, mul_zero, add_zero]

theorem bounded_parameter_set_shift (ρ : ℝ≥0) (φ : Γ → Θ) (y : Inv_100 w Γ) (X : characteristic_locus → Γ) (hX : siegel_uniformization_1 X) :
    bou_100 X (y.Y X ⊞₂ ρ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => φ (X o)) := by
  have h₁ := y.fix X hX
  have hL : Loc fun o => φ (X o) := hX.1.comp φ
  have h₂ : bou_100 X (witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => φ (X o)) :=
    (bounded_parameter_set_of_loc hL).mono fun ω ω' h => congrArg φ h
  intro g hg
  rw [smul_box_add, smul_comm, h₁ g hg, h₂ g hg]

def square_corner_bounds_map (ρ : ℝ≥0) (φ : Γ → Θ) (y : Inv_100 w Γ) : Inv_100 w Γ where
  Y X := y.Y X ⊞₂ ρ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => φ (X o)
  eqv := equivariant_add_smul ρ φ y
  mean := valuation_shift_projection_zero ρ φ y
  fix := bounded_parameter_set_shift ρ φ y

end h_arg_8752

section Push

variable {Γ Φ : Type} [Fintype Γ] [Fintype Φ]

open Classical in
def siegel_family_projection (y : Inv_100 w (Γ × Φ)) (X : characteristic_locus → Γ) : w.A.M.F :=
  if h : ∃ U : characteristic_locus → Φ, siegel_uniformization_1 (exi_114 X U) then filtration_level_condition_bounded_filtration_map X (y.Y (exi_114 X h.choose)) else 0

theorem siegel_family_projection_eq_filtration_map (y : Inv_100 w (Γ × Φ)) (X : characteristic_locus → Γ) (U : characteristic_locus → Φ) (h : siegel_uniformization_1 (exi_114 X U)) :
    siegel_family_projection y X = filtration_level_condition_bounded_filtration_map X (y.Y (exi_114 X U)) := by
  have hex : ∃ U : characteristic_locus → Φ, siegel_uniformization_1 (exi_114 X U) := ⟨U, h⟩
  rw [siegel_family_projection, dif_pos hex]
  obtain ⟨g, h_le_6348, hgU⟩ := siegel_uniformization_1.weight_three_modular_form_comparison hex.choose_spec h
  have hfix : bou_100 X (filtration_level_condition_bounded_filtration_map X (y.Y (exi_114 X hex.choose))) := SiegelGeneratorStep.bounded_filtration_map_mem X _
  have hp : prime_power_lift_condition_reindex g (exi_114 X hex.choose) = exi_114 (prime_power_lift_condition_reindex g X) (prime_power_lift_condition_reindex g hex.choose) := rfl
  calc filtration_level_condition_bounded_filtration_map X (y.Y (exi_114 X hex.choose))
      = g • filtration_level_condition_bounded_filtration_map X (y.Y (exi_114 X hex.choose)) := (hfix g h_le_6348).symm
    _ = filtration_level_condition_bounded_filtration_map (prime_power_lift_condition_reindex g X) (g • y.Y (exi_114 X hex.choose)) := smul_bounded_filtration_map g X _
    _ = filtration_level_condition_bounded_filtration_map X (y.Y (exi_114 X U)) := by rw [y.eqv g _ hex.choose_spec, hp, h_le_6348, hgU]

theorem equivariant_projection (y : Inv_100 w (Γ × Φ)) : Eqv (siegel_family_projection y) := by
  intro g X hX
  by_cases hex : ∃ U : characteristic_locus → Φ, siegel_uniformization_1 (exi_114 X U)
  · obtain ⟨U, hU⟩ := hex
    have hp : prime_power_lift_condition_reindex g (exi_114 X U) = exi_114 (prime_power_lift_condition_reindex g X) (prime_power_lift_condition_reindex g U) := rfl
    have hU' : siegel_uniformization_1 (exi_114 (prime_power_lift_condition_reindex g X) (prime_power_lift_condition_reindex g U)) := by rw [← hp]; exact hU.prime_power_lift_condition_reindex g
    rw [siegel_family_projection_eq_filtration_map y X U hU, siegel_family_projection_eq_filtration_map y _ _ hU', smul_bounded_filtration_map, y.eqv g _ hU, hp]
  · have hex' : ¬ ∃ U : characteristic_locus → Φ, siegel_uniformization_1 (exi_114 (prime_power_lift_condition_reindex g X) U) := by
      rintro ⟨U', hU'⟩
      apply hex
      refine ⟨prime_power_lift_condition_reindex g⁻¹ U', ?_⟩
      have hu := hU'.prime_power_lift_condition_reindex g⁻¹
      have hp : prime_power_lift_condition_reindex g⁻¹ (exi_114 (prime_power_lift_condition_reindex g X) U') = exi_114 (prime_power_lift_condition_reindex g⁻¹ (prime_power_lift_condition_reindex g X)) (prime_power_lift_condition_reindex g⁻¹ U') := rfl
      rwa [hp, FiniteSetMeasure.reindex_inv_reindex_1] at hu
    rw [siegel_family_projection, dif_neg hex, siegel_family_projection, dif_neg hex', pri_109]

theorem projection_degree_zero (y : Inv_100 w (Γ × Φ)) (X : characteristic_locus → Γ) (hX : siegel_uniformization_1 X) : (siegel_family_projection y X).mul_volume_ball_le_lintegral_of_circle_average = 0 := by
  by_cases hex : ∃ U : characteristic_locus → Φ, siegel_uniformization_1 (exi_114 X U)
  · obtain ⟨U, hU⟩ := hex
    rw [siegel_family_projection_eq_filtration_map y X U hU]
    exact SiegelGeneratorStep.projection_zero_bounded_map X (y.mean _ hU)
  · rw [siegel_family_projection, dif_neg hex]
    exact Mri_100.projection_eq_zero_of_galois

theorem bounded_projection (y : Inv_100 w (Γ × Φ)) (X : characteristic_locus → Γ) (hX : siegel_uniformization_1 X) : bou_100 X (siegel_family_projection y X) := by
  by_cases hex : ∃ U : characteristic_locus → Φ, siegel_uniformization_1 (exi_114 X U)
  · obtain ⟨U, hU⟩ := hex
    rw [siegel_family_projection_eq_filtration_map y X U hU]
    exact SiegelGeneratorStep.bounded_filtration_map_mem X _
  · rw [siegel_family_projection, dif_neg hex]
    intro g _
    exact pri_109 g

def push (y : Inv_100 w (Γ × Φ)) : Inv_100 w Γ where
  Y := siegel_family_projection y
  eqv := equivariant_projection y
  mean := projection_degree_zero y
  fix := bounded_projection y

end Push

section is_relative_polynomial_zero_locus

variable {Γ : Type} [Fintype Γ]

theorem equivariant_scale (θ : ℝ≥0) (y : Inv_100 w Γ) : Eqv fun X => mat_100 w.A.toNormalizedMeasureAction θ (y.Y X) := by
  intro g X hX
  simp only
  rw [smul_local_average g ((y.fix X hX).parameter_condition_of_local hX.1) θ, y.eqv g X hX]

theorem centered_projection_eq_zero (θ : ℝ≥0) (y : Inv_100 w Γ) (X : characteristic_locus → Γ) (hX : siegel_uniformization_1 X) :
    (mat_100 w.A.toNormalizedMeasureAction θ (y.Y X)).mul_volume_ball_le_lintegral_of_circle_average = 0 := by
  unfold PrimeLocalAnalysis.mat_100
  split_ifs with h
  · have hn : (finite_coordinate_element w.A.toNormalizedMeasureAction h.choose).mul_volume_ball_le_lintegral_of_circle_average = 0 :=
      (w.A.toNormalizedMeasureAction.eventual_residue_invariants (Ari_102.PrimeLocalAnalysis.eventual_residue_model_top h.choose)).1
    refine SiegelGeneratorStep.projection_zero_bounded_map _ ?_
    rw [Mri_100.filtration_sum_projection, Mri_100.residue_weight_eq_succ, y.mean X hX, hn, mul_zero, add_zero]
  · exact y.mean X hX

theorem bounded_parameter_of_uniform_1 (θ : ℝ≥0) (y : Inv_100 w Γ) (X : characteristic_locus → Γ) (hX : siegel_uniformization_1 X) :
    bou_100 X (mat_100 w.A.toNormalizedMeasureAction θ (y.Y X)) :=
  bounded_parameter_transform hX.1 (y.fix X hX) θ

def global_bound_of_projective_image (θ : ℝ≥0) (y : Inv_100 w Γ) : Inv_100 w Γ where
  Y X := mat_100 w.A.toNormalizedMeasureAction θ (y.Y X)
  eqv := equivariant_scale θ y
  mean := centered_projection_eq_zero θ y
  fix := bounded_parameter_of_uniform_1 θ y

end is_relative_polynomial_zero_locus

end FiniteIndexData
end ExtendedRiemannHypothesis_1
