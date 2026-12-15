module
public import P.FieldRangeLeOfRatiosGenerate_M97185
public import P.WeightedMatrixConditionResidue_M40657
public import P.BoundedFiltrationResidueDistance_M47964
public import P.EntropyLeLogCardOfLoc_M03106
public import P.CardCoordinateExtension_M32419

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

private theorem measure_normalization_bound : sum_weight_family_integrals sc.n D.integer_index_set.b = D.integer_index_set.fin_100 * (D.mem_span_variables_of_constant_coeff_zero + D.measure_normalization_constant) := by
  have h_ne_zero_861 : 0 ≤ D.integer_index_set.fin_100 := le_trans g.beta_condition.le D.integer_index_set.beta_le_mul
  have hs : ∀ i, weight_family_integral sc.n (D.integer_index_set.b i) = D.integer_index_set.fin_100 * weight_family_integral sc.n (D.integer_index_set.a i) := by
    intro i
    simp only [weight_family_integral, NumberFieldScaleData.b, NNReal.coe_mul, Real.coe_toNNReal _ h_ne_zero_861, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← MeasureTheory.integral_const_mul]
    congr 1
    funext μ
    ring
  simp only [sum_weight_family_integrals, hs, ← Finset.mul_sum]
  congr 1
  rw [Fintype.sum_prod_type, Fintype.sum_option, Fintype.sum_sum_type]
  simp only [mem_span_variables_of_constant_coeff_zero, measure_constant_1, measure_normalization_constant, Finset.univ_unique, Finset.sum_singleton, PUnit.default_eq_unit]
  ring

private theorem norm_top_sq_le_three_mul_scale (B : FilteredNilpotentGenerators) (hB : B.Is fun o => (D.integer_index_set.X o, D.integer_index_set.T₀ o, D.Y o)) :
    isi_100 (B.top w.W) ^ 2 ≤ 3 * sc.T := by
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have hTop : B.top w.W = witt_lift_matrix_condition w.W (fun o => (D.integer_index_set.X o, D.integer_index_set.T₀ o, D.Y o)) := by
    rw [witt_lift_matrix_condition, hB]
    rfl
  rw [hTop, local_value_sq_eq hB.exists_column_choice_for_det_product]
  refine (com_125.entropy_le_log_card_of_loc hB.exists_column_choice_for_det_product).trans ?_
  rw [Fintype.card_prod, Fintype.card_prod, w.card_coordinate_extension_1, w.card_coordinate_extension_1]
  rcases Nat.eq_zero_or_pos (Fintype.card h_arg_11094) with h0 | h0
  · rw [h0]
    simp only [zero_mul, mul_zero, Nat.cast_zero, Real.log_zero]
    linarith
  · have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
    have hQ : (0 : ℝ) < Alg_100 (.inr ()) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    have hΘ : (0 : ℝ) < Fintype.card h_arg_11094 := by exact_mod_cast h0
    push_cast
    rw [Real.log_mul (pow_pos hN _).ne' (mul_pos hΘ (pow_pos hQ _)).ne',
      Real.log_mul hΘ.ne' (pow_pos hQ _).ne', Real.log_pow, Real.log_pow]
    have h1 := D.integer_index_set.index_bounds.2
    have h2 := (D.integer_index_set.uniform_power_bounds (.inr ())).2
    have h3 : Real.log (Fintype.card h_arg_11094) ≤ sc.T := by
      rw [Real.log_le_iff_le_exp hΘ]
      exact D.integer_index_set.mem_family
    linarith

variable {D}

theorem residue_bilinear_lower_bound (B : FilteredNilpotentGenerators) (hB : B.Is fun o => (D.integer_index_set.X o, D.integer_index_set.T₀ o, D.Y o)) :
    -(D.mem_span_variables_of_constant_coeff_zero + D.measure_normalization_constant) - D.o / (g.β * sc.T ^ 2) ≤
      matrix_family_bilinear_form D.coordinate_derivation (TranscendentalParameter.algebraic_relation_of_cofinite_specializations (residue_backward_orbit p.1.P) (S.dist_le_of_rare_residue_error (B.exi_106 w.W))) := by
  have hβ := g.beta_condition
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have hA : g.β ≤ D.integer_index_set.fin_100 := D.integer_index_set.beta_le_mul
  have h_ne_zero_861 : 0 < D.integer_index_set.fin_100 := lt_of_lt_of_le hβ hA
  have hk : sc.T ^ 60 ≤ (D.cur.k : ℝ) := by
    rw [D.cur.hk]
    exact Nat.le_ceil _
  have h_loc_24569 : 0 < sc.T ^ 60 := by positivity
  have matrix_comparison_of_local_data : 0 < (D.cur.k : ℝ) := lt_of_lt_of_le h_loc_24569 hk
  have hneg := D.cur.neg B (norm_top_sq_le_three_mul_scale D B hB)
  have hip := S.res.residue_backward_orbit_specialization_1 D.cur.D D.cur.k D.integer_index_set.fin_100.toNNReal (B.exi_106 w.W)
  rw [Real.coe_toNNReal _ h_ne_zero_861.le] at hip
  refine le_trans ?_ hip
  rw [le_div_iff₀ (mul_pos matrix_comparison_of_local_data h_ne_zero_861)]
  refine le_trans ?_ hneg
  rw [measure_normalization_bound D]
  have hlo_101 : D.cur.err ≤ D.o * (D.cur.k * D.integer_index_set.fin_100) := by
    have e1 : D.o = 20 * g.β / sc.T ^ 20 := by
      simp only [o, zpow_neg, zpow_ofNat]
      ring
    rw [e1]
    have e2 : 20 * g.β / sc.T ^ 20 * (sc.T ^ 60 * g.β) = 20 * g.β ^ 2 * sc.T ^ 40 := by
      field_simp
    have h_le_6153 : sc.T ^ 30 ≤ sc.T ^ 40 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have hb2 : 0 < g.β ^ 2 := by positivity
    calc D.cur.err ≤ g.β ^ 2 * sc.T ^ 30 := D.cur.valuation_derivation_change_le
      _ ≤ 20 * g.β ^ 2 * sc.T ^ 40 := by
        have h5 := mul_le_mul_of_nonneg_left h_le_6153 hb2.le
        have abv_100 : 0 ≤ g.β ^ 2 * sc.T ^ 40 := by positivity
        linarith
      _ = 20 * g.β / sc.T ^ 20 * (sc.T ^ 60 * g.β) := e2.symm
      _ ≤ 20 * g.β / sc.T ^ 20 * (D.cur.k * D.integer_index_set.fin_100) := by gcongr
  have h_mem_2083 : 0 < g.β * sc.T ^ 2 := by positivity
  have h4 : D.cur.err / (g.β * sc.T ^ 2) ≤ D.o / (g.β * sc.T ^ 2) * (D.cur.k * D.integer_index_set.fin_100) := by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hlo_101 h_mem_2083.le
  have spe_100 : (-(D.mem_span_variables_of_constant_coeff_zero + D.measure_normalization_constant) - D.o / (g.β * sc.T ^ 2)) * (D.cur.k * D.integer_index_set.fin_100) =
      -(D.cur.k * (D.integer_index_set.fin_100 * (D.mem_span_variables_of_constant_coeff_zero + D.measure_normalization_constant))) - D.o / (g.β * sc.T ^ 2) * (D.cur.k * D.integer_index_set.fin_100) := by
    ring
  rw [spe_100]
  linarith

end ResidueMeasureParameters

end ExtendedRiemannHypothesis_1.GaloisAction
