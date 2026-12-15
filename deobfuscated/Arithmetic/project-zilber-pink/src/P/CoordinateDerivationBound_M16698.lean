module
public import P.FieldRangeLeOfRatiosGenerate_M87003
public import P.BoundedFiltrationResidueDistance_M47964
public import P.MapToResidueFieldSmul_M56492
public import P.MatrixAtInfty_M49035
public import P.WeightedIncidenceOperator_M91876
public import P.ResidueMapValuationMatrix_M34458
public import P.ExistsMaximalIdealOfValuation_M25131
public import P.PrimePowerLiftConditionReindex_M74183

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace com_125.Field.Quantitative_1.subspace_bound_condition.IntegerRingMeasures

open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone weighted_atlas_transform com_125.Field com_125.Field.Quantitative_1

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem probability_le_of_forall_not {A : characteristic_locus → Prop} (h : ∀ o, ¬ A o) {r : ℝ} (hr : 0 ≤ r) : thi_100 A ≤ r := by
  have hA : {o | A o} = ∅ := by ext o; simp [h o]
  simp [thi_100, hA, hr]

theorem card_coordinate_extension_le_exp_double {D' : Type} [Fintype D'] [DecidableEq D'] {q : ℕ} [NeZero q] {T : ℝ} (hT : 0 ≤ T)
    (h : (Fintype.card D' : ℝ) * Real.log q ≤ T) : (Fintype.card (mem_of_coordinate_extension D' q) : ℝ) ≤ Real.exp (2 * T) := by
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  rw [Fintype.card_fun, ZMod.card]
  push_cast
  rw [← Real.exp_log (pow_pos hq _), Real.log_pow]
  exact Real.exp_le_exp.2 (by linarith)

theorem galois_error_absorption {K A e β T G D1 dg galois_valuation_estimate ci X M : ℝ} (hβ : 0 < β) (hT : 1 ≤ T) (hK : T ^ 60 ≤ K) (hA : β ≤ A)
    (he : e ≤ β ^ 2 * T ^ 30) (h_loc_4271 : K * G - 2 * e ≤ ci) (con_105 : dg ≤ K * D1 + e) (hnr : 3 * galois_valuation_estimate ≤ e)
    (hG : A * M + D1 ≤ G) (hc : (ci - dg - 6 * galois_valuation_estimate) / (K * A) ≤ X) : M - 20 * β * T ^ (-20 : ℤ) ≤ X := by
  have h_ne_zero_861 : 0 < A := lt_of_lt_of_le hβ hA
  have h_loc_24569 : 0 < T ^ 60 := by positivity
  have hK0 : 0 < K := lt_of_lt_of_le h_loc_24569 hK
  have hKA : 0 < K * A := mul_pos hK0 h_ne_zero_861
  have hnum : K * A * M - 5 * e ≤ ci - dg - 6 * galois_valuation_estimate := by
    nlinarith [mul_le_mul_of_nonneg_left hG hK0.le]
  have h1 : T ^ (-20 : ℤ) * T ^ 60 = T ^ 40 := by
    rw [← zpow_natCast T 60, ← zpow_add₀ (ne_of_gt (by linarith)), show (-20 : ℤ) + ((60 : ℕ) : ℤ) = ((40 : ℕ) : ℤ) by norm_num,
      zpow_natCast]
  have h2 : T ^ 30 ≤ T ^ 40 := pow_le_pow_right₀ hT (by norm_num)
  have hTm : 0 ≤ T ^ (-20 : ℤ) := zpow_nonneg (by linarith) _
  have h_loc_15676 : 5 * e ≤ 20 * β * T ^ (-20 : ℤ) * (K * A) := by
    calc 5 * e ≤ 5 * (β ^ 2 * T ^ 30) := by linarith
      _ ≤ 20 * (β ^ 2 * T ^ 40) := by
        have abv_100 := mul_le_mul_of_nonneg_left h2 (sq_nonneg β)
        have h7 : 0 ≤ β ^ 2 * T ^ 30 := by positivity
        linarith
      _ = 20 * β * T ^ (-20 : ℤ) * (T ^ 60 * β) := by
        rw [show 20 * β * T ^ (-20 : ℤ) * (T ^ 60 * β) = 20 * β ^ 2 * (T ^ (-20 : ℤ) * T ^ 60) by ring, h1]; ring
      _ ≤ 20 * β * T ^ (-20 : ℤ) * (K * A) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hK hA hβ.le hK0.le) (by positivity)
  have h3 : 5 * e / (K * A) ≤ 20 * β * T ^ (-20 : ℤ) := (div_le_iff₀ hKA).2 h_loc_15676
  have h4 : (K * A * M - 5 * e) / (K * A) = M - 5 * e / (K * A) := by
    rw [sub_div, mul_div_cancel_left₀ M hKA.ne']
  have h5 : (K * A * M - 5 * e) / (K * A) ≤ (ci - dg - 6 * galois_valuation_estimate) / (K * A) :=
    div_le_div_of_nonneg_right hnum hKA.le
  linarith

section valuation_tower_compatibility_4

variable {w : FlatUltrafilterModel L} {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} {c : ℕ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀]
  [Fintype σ₁] [DecidableEq σ₁] {h_arg_11094 h_arg_10458 : Type} [Fintype h_arg_11094] [DecidableEq h_arg_11094] [Fintype h_arg_10458] [DecidableEq h_arg_10458]
  {N : ℕ} [NeZero N] {Alg_100 : σ₀ ⊕ σ₁ → ℕ} [∀ γ, NeZero (Alg_100 γ)]

theorem weight_integral_sum_estimate (integer_index_set : NumberFieldScaleData w sc g c σ₀ σ₁ h_arg_11094 h_arg_10458 N Alg_100) (hA : 0 ≤ integer_index_set.fin_100) (i) :
    weight_family_integral sc.n (integer_index_set.b i) = integer_index_set.fin_100 * weight_family_integral sc.n (integer_index_set.a i) := by
  simp only [weight_family_integral, NumberFieldScaleData.b, NNReal.coe_mul, Real.coe_toNNReal _ hA, mul_div_assoc,
    integral_const_mul, Finset.mul_sum]

theorem weight_family_integral_nonneg (n : ℕ) (a : ℕ → ℝ → ℝ≥0) : 0 ≤ weight_family_integral n a :=
  Finset.sum_nonneg fun _ _ =>
    setIntegral_nonneg measurableSet_Ioi fun _ hμ => div_nonneg (NNReal.coe_nonneg _) (le_of_lt hμ)

theorem index_integral_sum_bound (integer_index_set : NumberFieldScaleData w sc g c σ₀ σ₁ h_arg_11094 h_arg_10458 N Alg_100) {lo hi t : ℝ} (h_mem_156 : integer_index_set.NumberFieldApproximationData lo hi)
    (ht : hi ≤ t) :
    integer_index_set.map_111 t ∅ = t * ∑ τ', weight_family_integral sc.n (integer_index_set.b (some (.inr integer_index_set.j), τ')) + integer_index_set.D₁ := by
  unfold NumberFieldScaleData.map_111 NumberFieldScaleData.D₁ profile_comparison_1
  rw [Finset.sum_empty, mul_zero, add_zero]
  congr 1
  refine Finset.sum_congr rfl fun m _ => setIntegral_congr_fun measurableSet_Ioi fun μ hμ => ?_
  have hμ0 : 0 < μ := hμ
  have hb : ((integer_index_set.b (none, integer_index_set.τ) m μ : ℝ) - integer_index_set.b (some (.inr integer_index_set.j), integer_index_set.τ) m μ) =
      (integer_index_set.fin_100.toNNReal : ℝ) * ((integer_index_set.a (none, integer_index_set.τ) m μ : ℝ) - integer_index_set.a (some (.inr integer_index_set.j), integer_index_set.τ) m μ) := by
    simp only [NumberFieldScaleData.b, NNReal.coe_mul]; ring
  by_cases hd : (integer_index_set.a (none, integer_index_set.τ) m μ : ℝ) - integer_index_set.a (some (.inr integer_index_set.j), integer_index_set.τ) m μ = 0
  · simp only [hb, hd, mul_zero, zero_mul, zero_div]
  · have stable_subspace_of_commuting_span : min t μ = μ := min_eq_right ((h_mem_156 m μ hd).2.trans ht)
    simp only [stable_subspace_of_commuting_span]
    exact mul_div_cancel_right₀ _ hμ0.ne'

end valuation_tower_compatibility_4

namespace Data_1

variable {w : FlatUltrafilterModel L} {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {h_arg_11094 h_arg_10458 : Type} [Fintype h_arg_11094] [DecidableEq h_arg_11094] [Fintype h_arg_10458] [DecidableEq h_arg_10458] {N : ℕ} [NeZero N]
  {Alg_100 : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (Alg_100 γ)] {C : Type} [Fintype C] [DecidableEq C] {p : PadicComplexValuation L}
  (D : Data_1 w sc g c σ₀ h_arg_11094 h_arg_10458 N Alg_100 C p)

theorem dist_residue_map_le_three {Γ : Type} {Z : characteristic_locus → Γ} (int_109 : Loc Z) (t : ℝ≥0) (y : w.W.M.F)
    (hy : dist y ((t : ℝ).toNNReal • witt_lift_matrix_condition w.W Z) ≤ 3) :
    dist (t • witt_lift_matrix_condition (w.A.res p.1.P) Z) ((w.res p).map_105 y) ≤ 3 := by
  rw [Real.toNNReal_coe] at hy
  rw [← com_125.Field.Quantitative_1.subspace_bound_condition.residue_map_valuation_matrix w.toMaskedCoefficientBounds p int_109]
  change dist (t • (w.res p).map_105 (witt_lift_matrix_condition w.W Z)) _ ≤ 3
  rw [← (w.res p).map_to_residue_field_smul_2 t, dist_comm]
  exact (com_125.Field.MaskedCoefficientBounds.dist_map_to_residue_field_le w.toMaskedCoefficientBounds p y _).trans hy

theorem translate_vanishing_weight_bound : D.coordinate_derivation = (w.res p).scaled_filtration_equivariant_le D.cur.D.exi_107 D.cur.k D.integer_index_set.fin_100.toNNReal := rfl

theorem residue_parameter_error_le : 3 * isi_100 ((w.res p).transcendental_parameter_1 D.cur.D.exi_107) ≤ D.cur.err := by
  rw [(w.res p).pair_local_tests D.cur.D.exi_107 (p := ((0 : L), (1 : L))) (by simp [Prod.ext_iff])]
  exact D.cur.card_transporter_mul_card_le

theorem ultrascale_pow_le_index : sc.T ^ 60 ≤ (D.cur.k : ℝ) := by
  rw [D.cur.hk]; exact Nat.le_ceil _

theorem index_measure_eq_mul :
    ∑ τ', weight_family_integral sc.n (D.integer_index_set.b (some (.inr D.integer_index_set.j), τ')) = D.integer_index_set.fin_100 * D.measure_normalization_constant := by
  have hA : 0 ≤ D.integer_index_set.fin_100 := g.beta_condition.le.trans D.integer_index_set.beta_le_mul
  simp only [weight_integral_sum_estimate D.integer_index_set hA, Data_1.measure_normalization_constant, Finset.mul_sum]

theorem coordinate_derivation_bound_2 (t : ℝ≥0) (mem_base_of_mem_dvr_localizations : 1 ≤ t) (ht : D.hi ≤ t) (ht' : (t : ℝ) ≤ g.β * sc.T ^ 2) :
    t * D.measure_normalization_constant - D.o ≤ TranscendentalParameter.estimate_of_single_depth_weight OnePoint.infty (t • D.ControlledFiberMap D.Y) D.coordinate_derivation - D.coordinate_derivation.coefficient_bound_of_algebraic_independence := by
  have hβ : 0 < g.β := g.beta_condition
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have adj_101 : 0 < sc.T := by linarith
  have h_ne_zero_861 : 0 < D.integer_index_set.fin_100 := lt_of_lt_of_le hβ D.integer_index_set.beta_le_mul
  have h_loc_21032 : (1 : ℝ) ≤ t := by exact_mod_cast mem_base_of_mem_dvr_localizations
  have hY : siegel_uniformization_1 D.Y := D.integer_index_set.uniform_comparison (.inr ())
  obtain ⟨y, hyI, h_loc_14963, hyg⟩ := D.cur.galois_compatibility_4 (t : ℝ) h_loc_21032 ht' (mem_of_coordinate_extension w.D (Alg_100 (.inr ())))
    (card_coordinate_extension_le_exp_double adj_101.le (D.integer_index_set.uniform_power_bounds (.inr ())).2) D.Y hY (fun x => exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) x)
    (probability_le_of_forall_not (fun o h => h rfl) (by positivity)) ∅ (Finset.notMem_empty _) (by simp)
  have dif_105 : (toPol_101 !![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) (𝓞 L)).det = 1 := by
    simp [toPol_101, Matrix.det_fin_two]
  have hF : toF (toPol_101 !![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) (𝓞 L)) = projective_point_matrix (OnePoint.infty : OnePoint L) := by
    rw [matrix_at_infty]; ext i j; fin_cases i <;> fin_cases j <;> simp [toPol_101, toF]
  have hgx : (toPol_101 !![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) (𝓞 L)).map p.1.ι =
      projective_point_matrix (OnePoint.infty : OnePoint (prime_field_alg_closure p.1.P)) := by
    rw [matrix_at_infty]; ext i j; fin_cases i <;> fin_cases j <;> simp [toPol_101]
  have hc := (w.res p).filtration_residue_ball_estimate D.cur.D.exi_107 D.cur.k D.integer_index_set.fin_100.toNNReal dif_105 hgx hyI
    (dist_residue_map_le_three hY.1 t y h_loc_14963)
  rw [hF, Real.coe_toNNReal _ h_ne_zero_861.le] at hc
  rw [translate_vanishing_weight_bound]
  have hG : D.integer_index_set.fin_100 * (t * D.measure_normalization_constant) + D.integer_index_set.D₁ ≤ D.integer_index_set.map_111 t ∅ := by
    rw [index_integral_sum_bound D.integer_index_set D.exists_group_factorization ht, D.index_measure_eq_mul]; exact le_of_eq (by ring)
  unfold Data_1.o
  exact galois_error_absorption hβ (by linarith) D.ultrascale_pow_le_index D.integer_index_set.beta_le_mul D.cur.valuation_derivation_change_le hyg D.cur.index_le_of_coeff_not_dvd D.residue_parameter_error_le hG hc

theorem fiber_map_derivation_error (t : ℝ≥0) (mem_base_of_mem_dvr_localizations : 1 ≤ t) (ht : D.hi ≤ t) (ht' : (t : ℝ) ≤ g.β * sc.T ^ 2) :
    -D.o ≤ TranscendentalParameter.estimate_of_single_depth_weight ((0 : prime_field_alg_closure p.1.P) : OnePoint (prime_field_alg_closure p.1.P)) (t • D.ControlledFiberMap D.integer_index_set.X) D.coordinate_derivation - D.coordinate_derivation.coefficient_bound_of_algebraic_independence := by
  have hβ : 0 < g.β := g.beta_condition
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have adj_101 : 0 < sc.T := by linarith
  have h_ne_zero_861 : 0 < D.integer_index_set.fin_100 := lt_of_lt_of_le hβ D.integer_index_set.beta_le_mul
  have h_loc_21032 : (1 : ℝ) ≤ t := by exact_mod_cast mem_base_of_mem_dvr_localizations
  have hX : siegel_uniformization_1 D.integer_index_set.X := Ari_102.PrimeLocalAnalysis.FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 (E := D.integer_index_set.X) (E' := fun o => (D.integer_index_set.T₀ o, D.integer_index_set.T₁ o)) D.integer_index_set.eventually_norm_sub_fderiv_le_second_variable
  have hu : ∀ v, D.integer_index_set.τ • (0 : 𝓞 L) ≠ (D.cur.cN v : 𝓞 L) := by
    intro v
    rw [_root_.smul_zero]
    exact (Int.cast_ne_zero.2 (by have := (D.cur.place_bounds v).2; omega)).symm
  have hh : Real.log (1 + NumberField.house ((0 : 𝓞 L) : L)) ≤ sc.T ^ 2 := by
    have h0 : NumberField.house ((0 : 𝓞 L) : L) = 0 := by simp [NumberField.house]
    rw [h0, add_zero, Real.log_one]; positivity
  obtain ⟨y, hyI, h_loc_14963, hyg⟩ := D.cur.galois_compatibility_1 0 hu hh (t : ℝ) h_loc_21032 ht' (mem_of_coordinate_extension w.D N)
    (card_coordinate_extension_le_exp_double adj_101.le D.integer_index_set.index_bounds.2) D.integer_index_set.X hX (fun x => exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) x)
    (probability_le_of_forall_not (fun o h => h (by simp [NumberFieldScaleData.V])) (by positivity)) ∅
    (Finset.notMem_empty _) (by simp)
  have dif_105 : (weighted_incidence_operator (D.integer_index_set.τ • (0 : 𝓞 L))).det = 1 := by simp [weighted_incidence_operator, Matrix.det_fin_two_of]
  have hgx : (weighted_incidence_operator (D.integer_index_set.τ • (0 : 𝓞 L))).map p.1.ι =
      projective_point_matrix ((0 : prime_field_alg_closure p.1.P) : OnePoint (prime_field_alg_closure p.1.P)) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [weighted_incidence_operator, projective_point_matrix]
  have hc := (w.res p).filtration_residue_ball_estimate D.cur.D.exi_107 D.cur.k D.integer_index_set.fin_100.toNNReal dif_105 hgx hyI
    (dist_residue_map_le_three hX.1 t y h_loc_14963)
  rw [Real.coe_toNNReal _ h_ne_zero_861.le] at hc
  rw [translate_vanishing_weight_bound]
  have hG : D.integer_index_set.fin_100 * 0 + D.integer_index_set.D₁ ≤ D.integer_index_set.map_111 t ∅ := by
    rw [index_integral_sum_bound D.integer_index_set D.exists_group_factorization ht, mul_zero, zero_add]
    exact le_add_of_nonneg_left (mul_nonneg t.2 (Finset.sum_nonneg fun _ _ => weight_family_integral_nonneg _ _))
  have h := galois_error_absorption hβ (by linarith) D.ultrascale_pow_le_index D.integer_index_set.beta_le_mul D.cur.valuation_derivation_change_le hyg D.cur.index_le_of_coeff_not_dvd D.residue_parameter_error_le hG hc
  unfold Data_1.o
  linarith

end Data_1

end com_125.Field.Quantitative_1.subspace_bound_condition.IntegerRingMeasures
