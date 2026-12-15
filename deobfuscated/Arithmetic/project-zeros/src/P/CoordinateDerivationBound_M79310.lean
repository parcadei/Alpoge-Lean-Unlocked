module
public import P.FieldRangeLeOfRatiosGenerate_M97185
public import P.WeightedMatrixConditionResidue_M40657
public import P.CoordinateDerivationBound_M16698
public import P.ResidueMapPreservesInvariants_M93060
public import P.MapToResidueFieldSmul_M56492

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace ExtendedRiemannHypothesis_1.GaloisAction
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone weighted_atlas_transform com_125 com_125.Field com_125.Field.Quantitative_1

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace ResidueMeasureParameters

variable {w : FlatUltrafilterModel L} {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {h_arg_11094 h_arg_10458 : Type} [Fintype h_arg_11094] [DecidableEq h_arg_11094] [Fintype h_arg_10458] [DecidableEq h_arg_10458] {N : ℕ} [NeZero N]
  {Alg_100 : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (Alg_100 γ)] {C : Type} [Fintype C] [DecidableEq C] {cp : LocallyPermutationInducedMap w.toExt} {p : PadicComplexValuation L}
  {S : EquivariantResidueModel w.toMaskedCoefficientBounds cp p} (D : ResidueMeasureParameters w sc g c σ₀ h_arg_11094 h_arg_10458 N Alg_100 C S)

theorem dist_scaled_fibre_residue_le {Γ : Type} (Z : characteristic_locus → Γ) (t : ℝ≥0) (y : w.W.M.F)
    (hy : dist y ((t : ℝ).toNNReal • witt_lift_matrix_condition w.W Z) ≤ 3) :
    dist (t • D.ControlledFiberMap Z) (S.res.map_105 y) ≤ 3 := by
  rw [Real.toNNReal_coe] at hy
  change dist (t • S.res.map_105 (witt_lift_matrix_condition w.W Z)) _ ≤ 3
  rw [← S.res.map_to_residue_field_smul_2 t, dist_comm]
  exact (S.res.dist_residue_map_le_1 _ _).trans hy

theorem translate_vanishing_bound : D.coordinate_derivation = S.res.scaled_filtration_equivariant_le D.cur.D.exi_107 D.cur.k D.integer_index_set.fin_100.toNNReal := rfl

theorem residue_error_le : 3 * isi_100 (S.res.transcendental_parameter_1 D.cur.D.exi_107) ≤ D.cur.err := by
  rw [S.res.pair_local_tests D.cur.D.exi_107 (p := ((0 : L), (1 : L))) (by simp [Prod.ext_iff])]
  exact D.cur.card_transporter_mul_card_le

theorem scale_pow_le_current_index : sc.T ^ 60 ≤ (D.cur.k : ℝ) := by
  rw [D.cur.hk]; exact Nat.le_ceil _

theorem index_measure_eq_card_mul_constant :
    ∑ τ', weight_family_integral sc.n (D.integer_index_set.b (some (.inr D.integer_index_set.j), τ')) = D.integer_index_set.fin_100 * D.measure_normalization_constant := by
  have hA : 0 ≤ D.integer_index_set.fin_100 := g.beta_condition.le.trans D.integer_index_set.beta_le_mul
  simp only [com_125.Field.Quantitative_1.subspace_bound_condition.IntegerRingMeasures.weight_integral_sum_estimate D.integer_index_set hA, ResidueMeasureParameters.measure_normalization_constant, Finset.mul_sum]

theorem empty_filtration_degree_lower_bound (t : ℝ≥0) (ht : D.hi ≤ t) :
    D.integer_index_set.fin_100 * (t * D.measure_normalization_constant) + D.integer_index_set.D₁ ≤ D.integer_index_set.map_111 t ∅ := by
  rw [com_125.Field.Quantitative_1.subspace_bound_condition.IntegerRingMeasures.index_integral_sum_bound D.integer_index_set D.exists_group_factorization ht, D.index_measure_eq_card_mul_constant]
  exact le_of_eq (by ring)

variable {D}

theorem coordinate_derivation_bound_2 (t : ℝ≥0) (mem_base_of_mem_dvr_localizations : 1 ≤ t) (ht : D.hi ≤ t) (ht' : (t : ℝ) ≤ g.β * sc.T ^ 2) :
    t * D.measure_normalization_constant - D.o ≤ TranscendentalParameter.estimate_of_single_depth_weight OnePoint.infty (t • D.ControlledFiberMap D.Y) D.coordinate_derivation - D.coordinate_derivation.coefficient_bound_of_algebraic_independence := by
  have hβ : 0 < g.β := g.beta_condition
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have adj_101 : 0 < sc.T := by linarith
  have h_ne_zero_861 : 0 < D.integer_index_set.fin_100 := lt_of_lt_of_le hβ D.integer_index_set.beta_le_mul
  have h_loc_21032 : (1 : ℝ) ≤ t := by exact_mod_cast mem_base_of_mem_dvr_localizations
  have hY : siegel_uniformization_1 D.Y := D.integer_index_set.uniform_comparison (.inr ())
  obtain ⟨y, hyI, h_loc_14963, hyg⟩ := D.cur.galois_compatibility_4 (t : ℝ) h_loc_21032 ht' (mem_of_coordinate_extension w.D (Alg_100 (.inr ())))
    (com_125.Field.Quantitative_1.subspace_bound_condition.IntegerRingMeasures.card_coordinate_extension_le_exp_double adj_101.le (D.integer_index_set.uniform_power_bounds (.inr ())).2) D.Y hY
    (fun x => exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) x)
    (com_125.Field.Quantitative_1.subspace_bound_condition.IntegerRingMeasures.probability_le_of_forall_not (fun o h => h rfl) (by positivity)) ∅
    (Finset.notMem_empty _) (by simp)
  have dif_105 : (toPol_101 !![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) (𝓞 L)).det = 1 := by
    simp [toPol_101, Matrix.det_fin_two]
  have hF : toF (toPol_101 !![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) (𝓞 L)) =
      projective_point_matrix (OnePoint.infty : OnePoint L) := by
    rw [matrix_at_infty]; ext i j; fin_cases i <;> fin_cases j <;> simp [toPol_101, toF]
  have hgx : (toPol_101 !![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) (𝓞 L)).map p.1.ι =
      projective_point_matrix (OnePoint.infty : OnePoint (prime_field_alg_closure p.1.P)) := by
    rw [matrix_at_infty]; ext i j; fin_cases i <;> fin_cases j <;> simp [toPol_101]
  have hc := S.res.filtration_residue_ball_estimate D.cur.D.exi_107 D.cur.k D.integer_index_set.fin_100.toNNReal dif_105 hgx hyI
    (D.dist_scaled_fibre_residue_le D.Y t y h_loc_14963)
  rw [hF, Real.coe_toNNReal _ h_ne_zero_861.le] at hc
  rw [translate_vanishing_bound]
  unfold ResidueMeasureParameters.o
  exact com_125.Field.Quantitative_1.subspace_bound_condition.IntegerRingMeasures.galois_error_absorption hβ (by linarith) D.scale_pow_le_current_index D.integer_index_set.beta_le_mul D.cur.valuation_derivation_change_le hyg
    D.cur.index_le_of_coeff_not_dvd D.residue_error_le (D.empty_filtration_degree_lower_bound t ht) hc

theorem fiber_map_derivation_error (t : ℝ≥0) (mem_base_of_mem_dvr_localizations : 1 ≤ t) (ht : D.hi ≤ t) (ht' : (t : ℝ) ≤ g.β * sc.T ^ 2) :
    t * D.measure_normalization_constant - D.o ≤ TranscendentalParameter.estimate_of_single_depth_weight ((0 : prime_field_alg_closure p.1.P) : OnePoint (prime_field_alg_closure p.1.P)) (t • D.ControlledFiberMap D.integer_index_set.X) D.coordinate_derivation - D.coordinate_derivation.coefficient_bound_of_algebraic_independence := by
  have hβ : 0 < g.β := g.beta_condition
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have adj_101 : 0 < sc.T := by linarith
  have h_ne_zero_861 : 0 < D.integer_index_set.fin_100 := lt_of_lt_of_le hβ D.integer_index_set.beta_le_mul
  have h_loc_21032 : (1 : ℝ) ≤ t := by exact_mod_cast mem_base_of_mem_dvr_localizations
  have hX : siegel_uniformization_1 D.integer_index_set.X := Ari_102.PrimeLocalAnalysis.FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 (E := D.integer_index_set.X)
    (E' := fun o => (D.integer_index_set.T₀ o, D.integer_index_set.T₁ o)) D.integer_index_set.eventually_norm_sub_fderiv_le_second_variable
  have hu : ∀ v, D.integer_index_set.τ • (0 : 𝓞 L) ≠ (D.cur.cN v : 𝓞 L) := by
    intro v
    rw [_root_.smul_zero]
    exact (Int.cast_ne_zero.2 (by have := (D.cur.place_bounds v).2; omega)).symm
  have hh : Real.log (1 + NumberField.house ((0 : 𝓞 L) : L)) ≤ sc.T ^ 2 := by
    have h0 : NumberField.house ((0 : 𝓞 L) : L) = 0 := by simp [NumberField.house]
    rw [h0, add_zero, Real.log_one]; positivity
  obtain ⟨y, hyI, h_loc_14963, hyg⟩ := D.cur.galois_compatibility_1 0 hu hh (t : ℝ) h_loc_21032 ht' (mem_of_coordinate_extension w.D N)
    (com_125.Field.Quantitative_1.subspace_bound_condition.IntegerRingMeasures.card_coordinate_extension_le_exp_double adj_101.le D.integer_index_set.index_bounds.2) D.integer_index_set.X hX (fun x => exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) x)
    (com_125.Field.Quantitative_1.subspace_bound_condition.IntegerRingMeasures.probability_le_of_forall_not (fun o h => h (by simp [NumberFieldScaleData.V]))
      (by positivity)) ∅ (Finset.notMem_empty _) (by simp)
  have dif_105 : (weighted_incidence_operator (D.integer_index_set.τ • (0 : 𝓞 L))).det = 1 := by simp [weighted_incidence_operator, Matrix.det_fin_two_of]
  have hgx : (weighted_incidence_operator (D.integer_index_set.τ • (0 : 𝓞 L))).map p.1.ι =
      projective_point_matrix ((0 : prime_field_alg_closure p.1.P) : OnePoint (prime_field_alg_closure p.1.P)) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [weighted_incidence_operator, projective_point_matrix]
  have hc := S.res.filtration_residue_ball_estimate D.cur.D.exi_107 D.cur.k D.integer_index_set.fin_100.toNNReal dif_105 hgx hyI
    (D.dist_scaled_fibre_residue_le D.integer_index_set.X t y h_loc_14963)
  rw [Real.coe_toNNReal _ h_ne_zero_861.le] at hc
  rw [translate_vanishing_bound]
  unfold ResidueMeasureParameters.o
  exact com_125.Field.Quantitative_1.subspace_bound_condition.IntegerRingMeasures.galois_error_absorption hβ (by linarith) D.scale_pow_le_current_index D.integer_index_set.beta_le_mul D.cur.valuation_derivation_change_le hyg
    D.cur.index_le_of_coeff_not_dvd D.residue_error_le (D.empty_filtration_degree_lower_bound t ht) hc

end ResidueMeasureParameters

end ExtendedRiemannHypothesis_1.GaloisAction
