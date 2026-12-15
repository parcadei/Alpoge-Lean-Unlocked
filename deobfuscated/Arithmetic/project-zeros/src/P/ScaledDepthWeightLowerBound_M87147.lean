module
public import P.FieldRangeLeOfRatiosGenerate_M97185
public import P.WeightedMatrixConditionResidue_M40657
public import P.FiniteGaloisFamilyEstimate_M25146
public import P.ExistsUniformArithmeticBound_M34832
public import P.LogOneAddLeSquare_M53066
public import P.SiegelUniformizationCoordinateRelation_M64342
public import P.EventFunctionalMono_M01722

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

variable {D}

theorem controlled_fiber_estimate (v : C) (t : ℝ≥0) (ht : (t : ℝ) ≤ D.lo) :
    t * D.mem_span_variables_of_constant_coeff_zero - D.o ≤ TranscendentalParameter.estimate_of_single_depth_weight (D.field_range_le_of_ratios_generate v) (t • D.ControlledFiberMap fun o => (D.complex_vector_action v o, D.integer_index_set.T₀ o)) D.coordinate_derivation := by
  classical
  have hc1 : 1 ≤ c := le_trans (by norm_num) D.quadratic_le_constant
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have h_le_1699 : 1 ≤ g.β := by
    obtain ⟨-, -, h_loc_22088, -⟩ := D.log_terms_le_fractional_powers.1.2
    exact le_trans (one_le_pow₀ (by linarith)) h_loc_22088
  have h_le_1780 : 1 ≤ D.lo := h_le_1699.trans D.lower_scale_ge
  have h_le_3419 : D.lo ≤ g.β * sc.T ^ 2 := D.lo_le.trans D.exp_factor_le_scale_sq
  have h_loc_3583 : observable_relation (w.conjugate_integer_family 1 (D.integer_index_set.U (.inr D.integer_index_set.j))) D.integer_index_set.T₁ := fun o o' h => by
    simp only [FlatUltrafilterModel.conjugate_integer_family]; rw [D.integer_index_set.random_variable_refl D.integer_index_set.j o o' h]
  obtain ⟨h_arg_11388, _, _, automorphic_norm_condition_holds⟩ := MeasureScaleEstimates.siegel_uniformization_coordinate_relation w p D.integer_index_set.X D.integer_index_set.T₀ D.integer_index_set.T₁ D.integer_index_set.eventually_norm_sub_fderiv_le_second_variable D.integer_index_set.index_bounds.2
    D.integer_index_set.mem_family D.integer_index_set.local_condition_1 (w.conjugate_integer_family 1 (D.integer_index_set.U (.inr D.integer_index_set.j))) h_loc_3583
  have h_loc_8499 : siegel_uniformization_1 (fun o => (D.complex_vector_action v o, D.integer_index_set.T₀ o)) := (automorphic_norm_condition_holds (D.ul v)).1
  have hcard : (Fintype.card (mem_of_coordinate_extension w.D N × h_arg_11094) : ℝ) ≤ Real.exp (2 * sc.T) := by
    rw [Fintype.card_prod, Fintype.card_fun, ZMod.card]
    push_cast
    have lie_103 : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
    have h_loc_1758 : (N : ℝ) ^ Fintype.card w.D ≤ Real.exp sc.T := by
      rw [← Real.exp_log (pow_pos lie_103 _), Real.log_pow]
      exact Real.exp_le_exp.2 D.integer_index_set.index_bounds.2
    rw [show 2 * sc.T = sc.T + sc.T by ring, Real.exp_add]
    exact mul_le_mul h_loc_1758 D.integer_index_set.mem_family (by positivity) (Real.exp_pos _).le
  have exh_100 := ArithmeticVolumeBounds.log_one_add_le_square hT (NumberField.house_nonneg _) (D.norm_embedding_le_mul_height_of_ne_zero v)
  have hκ : thi_100 (fun o => (fun z : mem_of_coordinate_extension w.D N × h_arg_11094 => exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) z.1) (D.complex_vector_action v o, D.integer_index_set.T₀ o) ≠
      D.integer_index_set.V none o + D.ul v * D.integer_index_set.V (some (.inr D.integer_index_set.j)) o) ≤ (sc.T ^ 901)⁻¹ := GaloisCardinality_1.exists_uniform_arithmetic_bound D v
  have hfA : ∀ γ ∈ Finset.univ.map (Function.Embedding.inl : σ₀ ↪ σ₀ ⊕ Unit),
      observable_relation (D.integer_index_set.U γ) fun o => (D.complex_vector_action v o, D.integer_index_set.T₀ o) := by
    intro γ hγ
    simp only [Finset.mem_map, Function.Embedding.inl_apply] at hγ
    obtain ⟨a', -, rfl⟩ := hγ
    intro o o' h
    exact D.integer_index_set.initial_bound_eq a' o o' (congrArg Prod.snd h)
  obtain ⟨y, hyI, h_loc_14963, hyc⟩ := D.cur.galois_compatibility_1 (D.ul v) (D.off v) exh_100 D.lo h_le_1780 h_le_3419 (mem_of_coordinate_extension w.D N × h_arg_11094) hcard
    _ h_loc_8499 (fun z => exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) z.1) hκ (Finset.univ.map Function.Embedding.inl) (by simp) hfA
  rw [GaloisMeasure_1.integer_index_weight_bound D] at hyc
  have hg₀ : (weighted_incidence_operator (D.integer_index_set.τ • D.ul v)).det = 1 := by simp [weighted_incidence_operator, Matrix.det_fin_two_of]
  have hgx : (weighted_incidence_operator (D.integer_index_set.τ • D.ul v)).map p.1.ι = projective_point_matrix (D.field_range_le_of_ratios_generate v) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [weighted_incidence_operator, projective_point_matrix, ResidueMeasureParameters.field_range_le_of_ratios_generate]
  exact ArithmeticVolumeBounds.integral_filtration_estimate D (D.field_range_le_of_ratios_generate v) _ hg₀ hgx _ h_loc_8499.1 D.mem_span_variables_of_constant_coeff_zero y hyI h_loc_14963 hyc (D.ord v _) t ht

theorem scaled_depth_weight_lower_bound (t : ℝ≥0) (ht : (t : ℝ) ≤ D.lo) :
    t * D.measure_constant_1 - D.o ≤ TranscendentalParameter.estimate_of_single_depth_weight ((0 : prime_field_alg_closure p.1.P) : OnePoint (prime_field_alg_closure p.1.P)) (t • D.ControlledFiberMap D.integer_index_set.X) D.coordinate_derivation := by
  classical
  have hc1 : 1 ≤ c := le_trans (by norm_num) D.quadratic_le_constant
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have h_le_1699 : 1 ≤ g.β := by
    obtain ⟨-, -, h_loc_22088, -⟩ := D.log_terms_le_fractional_powers.1.2
    exact le_trans (one_le_pow₀ (by linarith)) h_loc_22088
  have h_le_1780 : 1 ≤ D.lo := h_le_1699.trans D.lower_scale_ge
  have h_le_3419 : D.lo ≤ g.β * sc.T ^ 2 := D.lo_le.trans D.exp_factor_le_scale_sq
  obtain ⟨hX, -, -⟩ := uniform_pair_iff.1 D.integer_index_set.eventually_norm_sub_fderiv_le_second_variable
  have hcard : (Fintype.card (mem_of_coordinate_extension w.D N) : ℝ) ≤ Real.exp (2 * sc.T) := by
    rw [Fintype.card_fun, ZMod.card]
    push_cast
    have lie_103 : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
    have h_loc_1758 : (N : ℝ) ^ Fintype.card w.D ≤ Real.exp sc.T := by
      rw [← Real.exp_log (pow_pos lie_103 _), Real.log_pow]
      exact Real.exp_le_exp.2 D.integer_index_set.index_bounds.2
    exact h_loc_1758.trans (Real.exp_le_exp.2 (by linarith))
  have exh_100 := ArithmeticVolumeBounds.log_one_add_le_square hT (NumberField.house_nonneg _) (D.norm_embedding_le_mul_height_of_ne_zero D.c₀)
  have hκ : thi_100 (fun o => (fun z : mem_of_coordinate_extension w.D N => exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) z) (D.integer_index_set.X o) ≠
      D.integer_index_set.V none o + D.ul D.c₀ * D.integer_index_set.V (some (.inr D.integer_index_set.j)) o) ≤ (sc.T ^ 901)⁻¹ := by
    rw [ResidueSums.measure_eq_zero_of_forall_not_1 (fun o h => h (by simp [D.vanishes_at_base, NumberFieldScaleData.V, FlatUltrafilterModel.conjugate_integer_family]))]
    positivity
  obtain ⟨y, hyI, h_loc_14963, hyc⟩ := D.cur.galois_compatibility_1 (D.ul D.c₀) (D.off D.c₀) exh_100 D.lo h_le_1780 h_le_3419 (mem_of_coordinate_extension w.D N) hcard
    D.integer_index_set.X hX (fun z => exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) z) hκ ∅ (by simp) (by simp)
  rw [GaloisMeasure_1.filtration_empty D] at hyc
  have exists_ad_nilpotent_eigenvector_of_row_pairings : D.field_range_le_of_ratios_generate D.c₀ = ((0 : prime_field_alg_closure p.1.P) : OnePoint (prime_field_alg_closure p.1.P)) := by simp [ResidueMeasureParameters.field_range_le_of_ratios_generate, D.vanishes_at_base]
  have hg₀ : (weighted_incidence_operator (D.integer_index_set.τ • D.ul D.c₀)).det = 1 := by simp [weighted_incidence_operator, Matrix.det_fin_two_of]
  have hgx : (weighted_incidence_operator (D.integer_index_set.τ • D.ul D.c₀)).map p.1.ι = projective_point_matrix ((0 : prime_field_alg_closure p.1.P) : OnePoint (prime_field_alg_closure p.1.P)) := by
    rw [← exists_ad_nilpotent_eigenvector_of_row_pairings]; ext i j; fin_cases i <;> fin_cases j <;> simp [weighted_incidence_operator, projective_point_matrix, ResidueMeasureParameters.field_range_le_of_ratios_generate]
  have hOr : S.res.valuation_neighborhood_condition D.cur.D.exi_107 (D.field_range_le_of_ratios_generate D.c₀) (2 * ultrascale_ball_index sc g) ≤ g.β ^ 2 * sc.T ^ 40 := D.ord D.c₀ _
  rw [exists_ad_nilpotent_eigenvector_of_row_pairings] at hOr
  exact ArithmeticVolumeBounds.integral_filtration_estimate D _ _ hg₀ hgx D.integer_index_set.X hX.1 D.measure_constant_1 y hyI h_loc_14963 hyc hOr t ht

end ResidueMeasureParameters

end ExtendedRiemannHypothesis_1.GaloisAction
