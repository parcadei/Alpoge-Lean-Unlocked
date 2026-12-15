import P.ModelLiftingPrinciples_M89658
import P.PrimePowPos_M40766
import P.ResidueMeasureTheorem_M77512

section

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
open Ari_102 Ari_102.number_field_zeta_condition MetricCone
open w_arith.E (augmented_index_sum CharZeroCoordinateData uniform_polynomial_criterion permute_configuration)
open w_arith.E.RationalUltrascale (cont_diff_at_complex_linear_apply FilteredValuationUnit weighted_monomial_index)
open w_arith.G (FilteredNilpotentGenerators NormalizedWeightCoordinates)

variable {A : MaskedCoefficientBounds} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : BlockMatrixModel A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}

omit [DecidableEq ι] in
private theorem paired_relation_indices (hR : ScaledRoundingBounds K dep τ) :
    FilteredValuationUnit (fun β : FilteredNilpotentGenerators dep => exists_valuation_adapted_coordinates K dep τ (β, false)) fun β => (Sum.inr (β, true) : FiniteRelationWitnesses K dep) := by
  refine ⟨fun β β' h => congrArg Prod.fst (hR.zero_one_two_injective h), fun β β' => ?_⟩
  change scaled_filtration_equivariant_le K dep β (commute_or_bounded_common_multiple K τ (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β)) ≠ _
  exact hR.dependency_ne_inr_true β β' _

omit [DecidableEq ι] in
private theorem adapted_coefficients_reindex (hR : ScaledRoundingBounds K dep τ) (ω : ι → ℝ≥0) (β : FilteredNilpotentGenerators dep)
    (h : ω (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β) = τ (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β)) :
    (fun j => (exists_polynomial_circuit_coefficients K dep τ + relation_weight_zero_on_left K dep τ ω) (exists_valuation_adapted_coordinates K dep τ (β, false), j)) =
      fun j => (exists_polynomial_circuit_coefficients K dep τ + relation_weight_zero_on_left K dep τ ω) (Sum.inr (β, true), j) := by
  funext j
  have h₁ : relation_weight_zero_on_left K dep τ ω (exists_valuation_adapted_coordinates K dep τ (β, false), j) = 0 := (hR.adapted_coordinate_eq ω).1 (β, false) j
  change exists_polynomial_circuit_coefficients K dep τ (exists_valuation_adapted_coordinates K dep τ (β, false), j) + relation_weight_zero_on_left K dep τ ω (exists_valuation_adapted_coordinates K dep τ (β, false), j) =
    0 + exists_rational_intertwiner_of_weight_vanishing K dep τ ω ((β, true), j)
  rw [h₁, hR.endpoint_eq_weighted_monomial β j]
  simp [exists_rational_intertwiner_of_weight_vanishing, h]

theorem nonnegative_weight_theorem : index_block_core_extension_condition := by
  intro finite_family_eq measure_independence_eq finite_family_eq_1 finite_type_eq real_identity A n ι _ _ K dep τ hK hS R q m hg ω z g hz hoff
  have hR := finite_family_eq K dep τ hK hS
  have L := measure_independence_eq K hK R.Z (K.exists_complementary_rank_minor (FiniteRelationWitnesses K dep))
  have height_bihomogeneous_le := (finite_family_eq_1 K).1 (FiniteRelationWitnesses K dep)
  have hloc := R.finite_index_condition_3.1
  have h2 : 1 + 1 ≤ K.Q ^ 60 :=
    le_trans (by norm_num) (le_trans hK.hundred_le_Q (Nat.le_self_pow (by norm_num) _))
  have abv_100 : 3 + 3 ≤ K.Q ^ 59 :=
    le_trans (by norm_num) (le_trans hK.hundred_le_Q (Nat.le_self_pow (by norm_num) _))
  set top : FilteredNilpotentGenerators dep → FiniteRelationWitnesses K dep := fun β => exists_valuation_adapted_coordinates K dep τ (β, false)
  set bot : FilteredNilpotentGenerators dep → FiniteRelationWitnesses K dep := fun β => Sum.inr (β, true)
  have hsep : FilteredValuationUnit top bot := paired_relation_indices hR
  have h_loc_20196 : ∀ β, exponent_vector_bound.int (top β) = false ∧ exponent_vector_bound.int (bot β) = true :=
    fun β => ⟨hR.kind.2 (β, false), rfl⟩
  have h_loc_7057 : K.LieRepresentationData R.Z (K.exists_complementary_rank_minor _) (exists_polynomial_circuit_coefficients K dep τ + relation_weight_zero_on_left K dep τ ω) (R.y₀ ⊞₂ R.Θ ω)
      (K.eval_append_rename_right 60 + K.eval_append_rename_right 60 + 1) 100 (1 + 1 + 1) :=
    L.box _ _ _ _ _ _ _ _ _ R.representation_data (R.lie_representation ω) h2
  have h_loc_2744 : K.LieRepresentationData R.Z (weighted_incidence_operator top bot (fun _ => (0 : A.Pol_101)) (K.exists_complementary_rank_minor _)) (exists_polynomial_circuit_coefficients K dep τ + relation_weight_zero_on_left K dep τ ω)
      (R.y₀ ⊞₂ R.Θ ω) (K.eval_append_rename_right 60 + K.eval_append_rename_right 60 + 1) (99 + 1) (1 + 1 + 1) :=
    (L.finite_polynomial_system_estimate top bot _ _ _ _ _ _ hsep fun _ => Or.inl rfl).2 h_loc_7057
  have positive_matrix_family_data := (height_bihomogeneous_le.finite_polynomial_system_estimate top bot (fun β => z (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β)) hsep).2.2 h_loc_20196 fun _ => 0
  have h_loc_8203 : uniform_polynomial_criterion (permute_configuration g R.Z) (cont_diff_at_complex_linear_apply (relation_shift_1 K dep τ z) R.Z) (((1 : ℕ) : ℝ) * K.π) := by
    rwa [Nat.cast_one, one_mul]
  have L₀ := measure_independence_eq K hK R.Z (weighted_incidence_operator top bot (fun _ => (0 : A.Pol_101)) (K.exists_complementary_rank_minor (FiniteRelationWitnesses K dep)))
  have derivation_residue_set := L₀.carry R.Z (relation_shift_1 K dep τ z) _ g _ _ _ 99 1 _ hloc h_loc_8203 positive_matrix_family_data h_loc_2744
  have sum_mul_vec_smul : K.LieRepresentationData R.Z (K.exists_complementary_rank_minor _) (exists_polynomial_circuit_coefficients K dep τ + relation_weight_zero_on_left K dep τ ω) (g • (R.y₀ ⊞₂ R.Θ ω))
      (K.eval_append_rename_right 60 + K.eval_append_rename_right 60 + 1) 99 (1 + 1 + 1) := by
    refine (L.finite_polynomial_system_estimate top bot _ _ _ _ _ _ hsep fun β => ?_).1 derivation_residue_set
    by_cases h : ω (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β) = τ (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β)
    · refine Or.inr fun l => le_of_eq ?_
      exact congrArg (fun f => norm_kronecker_eq_mul f l) (adapted_coefficients_reindex hR ω β h)
    · refine Or.inl ?_
      simp [hz _ h, BlockMatrixModel.val]
  have pro_100 : K.S.Inv_100 R.Z ((10 : ℕ) * K.π) :=
    ((finite_type_eq K hK).2 R.Z (hom_100 K dep) R.finite_index_condition_3 hR.card.1).1 (fun α => (hR.size α).2) 10 (by norm_num)
  have hd := real_identity K hK R.Z _ _ _ _ _ _ _ 99 100 _ _ pro_100 sum_mul_vec_smul h_loc_7057 (by norm_num) (by norm_num) abv_100
  have one_le := hK.one_le_eval_append_rename_right_of_le_sixty (i := 60) (by norm_num)
  have h_loc_24226 : dist (g • (R.y₀ ⊞₂ R.Θ ω)) (R.y₀ ⊞₂ R.Θ ω) ≤ 7 * K.eval_append_rename_right 60 := by
    have := (abs_le.1 hd.1).2
    rw [hd.2.2.2.2, sub_zero] at this
    linarith
  have hν : dist (g • R.theta_subobject q m ω) (R.theta_subobject q m ω) ≤ m * (7 * K.eval_append_rename_right 60) := by
    unfold finite_matrix_family_condition.theta_subobject
    rw [← (A.action_equivariant_and_weight_invariant q g ((m : ℝ≥0) • (R.y₀ ⊞₂ R.Θ ω)) 0 ProjectiveKobayashiChain.o).1]
    refine ((A.exi_101 q).dist_fixed_tripotent_le _ _).trans ?_
    rw [NormalizedMeasureAction.permutation_smul, ← NormalizedMeasureAction.smul_eq_left_mul_matrix, MetricCone.dist_smul_smul, NNReal.coe_natCast]
    exact mul_le_mul_of_nonneg_left h_loc_24226 (Nat.cast_nonneg m)
  have exh_100 : 0 ≤ Real.log (q : ℕ) := Real.log_nonneg (by exact_mod_cast q.2.one_lt.le)
  have h_loc_22077 : m * Real.log (q : ℕ) ≤ K.L := hg.hi.trans (by linarith [hK.bounded_complexity_polynomial_locus.1])
  have hfin : K.L * (7 * K.eval_append_rename_right 60) ≤ K.eval_append_rename_right 10 * K.J := by
    have e₁ := hK.hundred_mul_later_le_earlier (i := 10) (j := 73) (by norm_num)
    have e₂ := hK.scale_function_pos 73
    have e₃ := BlockMatrixModel.ScaleSeparationBounds_1.intertwine_shifted_evaluation (K := K) 60
    have blo_104 := hK.scale_j_pos
    calc K.L * (7 * K.eval_append_rename_right 60) = 7 * (K.eval_append_rename_right 73 * K.J) := by rw [← e₃]; ring
      _ ≤ 100 * K.eval_append_rename_right 73 * K.J := by nlinarith
      _ ≤ K.eval_append_rename_right 10 * K.J := mul_le_mul_of_nonneg_right e₁ blo_104.le
  calc Real.log (q : ℕ) * dist (g • R.theta_subobject q m ω) (R.theta_subobject q m ω)
      ≤ Real.log (q : ℕ) * (m * (7 * K.eval_append_rename_right 60)) := mul_le_mul_of_nonneg_left hν exh_100
    _ = (m * Real.log (q : ℕ)) * (7 * K.eval_append_rename_right 60) := by ring
    _ ≤ K.L * (7 * K.eval_append_rename_right 60) := mul_le_mul_of_nonneg_right h_loc_22077 (by linarith)
    _ ≤ K.eval_append_rename_right 10 * K.J := hfin

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
open Ari_102 Ari_102.number_field_zeta_condition
open w_arith.E (augmented_index_sum uniform_polynomial_criterion permute_configuration)
open w_arith.E.RationalUltrascale (cont_diff_at_complex_linear_apply FilteredValuationUnit)
open w_arith.G (FilteredNilpotentGenerators NormalizedWeightCoordinates)

variable {A : MaskedCoefficientBounds} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : BlockMatrixModel A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}

private theorem exists_common_multiple_log_bound (hN : K.ScaleSeparationBounds_1) (hS : ValuativeRankOneBounds K dep τ) (hR : ScaledRoundingBounds K dep τ)
    {R : finite_matrix_family_condition K dep τ} {q : Nat.Primes} {m : ℕ} (hg : Num_100 R q m) (l : ι) :
    τ l * K.J ≤ (m * commute_or_bounded_common_multiple K τ l : ℕ) * Real.log (q : ℕ) ∧
      (m * commute_or_bounded_common_multiple K τ l : ℕ) * Real.log (q : ℕ) ≤ 2 * K.J := by
  obtain ⟨-, -, h3, h4⟩ := hR.generators_mem_ker_of_span_eq l
  have hcast : ((m * commute_or_bounded_common_multiple K τ l : ℕ) : ℝ) * Real.log (q : ℕ) =
      (commute_or_bounded_common_multiple K τ l : ℝ) * ((m : ℝ) * Real.log (q : ℕ)) := by
    push_cast; ring
  rw [hcast]
  have hlo := hg.lo
  have hhi := hg.hi
  have h_loc_16777 := hN.bounded_complexity_polynomial_locus.1
  have hp : (100 : ℝ) ≤ (K.Q : ℝ) ^ 13 := by
    simpa using hN.mul_pow_le_of_mul_le (i := 0) (j := 13) (by norm_num)
  have hpL : (K.Q : ℝ) ^ 13 * K.L = K.J := hN.pow_mul_length_eq_scale
  have hb : (K.Q : ℝ) ^ 13 * (K.J / (K.Q : ℝ) ^ 60) = K.J / (K.Q : ℝ) ^ 47 :=
    hN.pow_mul_div_pow K.J (by norm_num)
  have hb2 : 100 * (K.J / (K.Q : ℝ) ^ 47) ≤ K.L :=
    hN.scaled_div_pow_le hN.scale_j_pos.le (i := 13) (j := 47) (by norm_num)
  have ha0 : 0 ≤ K.J / (K.Q : ℝ) ^ 60 := div_nonneg hN.scale_j_pos.le (hN.prime_pow_pos 60).le
  have h_lt_325 : 0 ≤ K.L := hN.length_pos_1.le
  have exc_101 : (0 : ℝ) ≤ τ l := (τ l).coe_nonneg
  have mem_base_of_mem_dvr_localizations : (τ l : ℝ) ≤ 1 := by exact_mod_cast hS.tau l
  have h_lt_1281 : (0 : ℝ) ≤ commute_or_bounded_common_multiple K τ l := Nat.cast_nonneg _
  generalize K.J / (K.Q : ℝ) ^ 60 = a at *
  generalize K.J / (K.Q : ℝ) ^ 47 = b at *
  generalize (K.Q : ℝ) ^ 13 = p at *
  generalize (m : ℝ) * Real.log (q : ℕ) = x at *
  generalize (commute_or_bounded_common_multiple K τ l : ℝ) = r at *
  generalize (τ l : ℝ) = t at *
  have analytic_polynomial_condition_of_special_linear : 0 ≤ b := by rw [← hb]; exact mul_nonneg (by linarith) ha0
  have hab : a ≤ b := by rw [← hb]; exact le_mul_of_one_le_left ha0 (by linarith)
  have h_le_3234 : 0 ≤ K.L - a := by linarith
  constructor
  · have e1 : t * (p * K.L) = t * K.J := by rw [hpL]
    have e2 : t * (p * a) = t * b := by rw [hb]
    nlinarith [mul_le_mul_of_nonneg_left hlo h_lt_1281, mul_le_mul_of_nonneg_right h3 h_le_3234,
      mul_le_of_le_one_left analytic_polynomial_condition_of_special_linear mem_base_of_mem_dvr_localizations]
  · have htp : t * p ≤ p := mul_le_of_le_one_left (by linarith) mem_base_of_mem_dvr_localizations
    have hxL : x ≤ K.L := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hxL h_lt_1281,
      mul_le_mul_of_nonneg_right (h4.trans (by linarith) : r ≤ p + 2) h_lt_325,
      mul_le_mul_of_nonneg_right hp h_lt_325]

omit [DecidableEq ι] in
private theorem relation_coordinates_reindex (hR : ScaledRoundingBounds K dep τ) :
    FilteredValuationUnit (fun β : FilteredNilpotentGenerators dep => exists_valuation_adapted_coordinates K dep τ (β, false)) fun β => (Sum.inr (β, true) : FiniteRelationWitnesses K dep) := by
  refine ⟨fun β β' h => (Prod.mk.inj (hR.zero_one_two_injective h)).1, fun β β' h => ?_⟩
  exact Bool.false_ne_true (Prod.mk.inj (hR.zero_one_two_injective
    (show exists_valuation_adapted_coordinates K dep τ (β, false) = exists_valuation_adapted_coordinates K dep τ (β', true) from h))).2

private theorem abs_generator_eval_bound (hN : K.ScaleSeparationBounds_1) (hR : ScaledRoundingBounds K dep τ) {R : finite_matrix_family_condition K dep τ}
    {q : Nat.Primes} {m : ℕ} (hg : Num_100 R q m) {z : ι → K.C → ℤ}
    (hz : embedding_exponent_bound K q (fun l => m * commute_or_bounded_common_multiple K τ l) 2 z) (β : FilteredNilpotentGenerators dep) (I : K.C) :
    |(z (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β) I : ℝ)| * Real.exp (hom_100 K dep (Sum.inr (β, true)) + 2 * K.x * K.r + K.prime_parameter_2) ≤
      Real.exp (hom_100 K dep (exists_valuation_adapted_coordinates K dep τ (β, false))) := by
  have hX : hom_100 K dep (Sum.inr (β, true)) = K.prime_parameter_2 := rfl
  have hW : hom_100 K dep (exists_valuation_adapted_coordinates K dep τ (β, false)) = K.relation_scale + (commute_or_bounded_common_multiple K τ (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β) : ℕ) * K.L :=
    hR.vanishing_order_eq_affine β _ (hR.generators_mem_ker_of_span_eq _).2.1
  rw [hX, hW]
  have hq : (0 : ℝ) < ((q : ℕ) : ℝ) := Nat.cast_pos.2 q.2.pos
  have h_loc_16777 := hN.bounded_complexity_polynomial_locus.1
  have hzs := hN.bounded_complexity_polynomial_locus.2.2.2.1
  have hhi := hg.hi
  have hr0 : (0 : ℝ) ≤ (commute_or_bounded_common_multiple K τ (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β) : ℕ) := Nat.cast_nonneg _
  have ten_101 : ((q : ℕ) : ℝ) ^ (m * commute_or_bounded_common_multiple K τ (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β)) ≤
      Real.exp ((commute_or_bounded_common_multiple K τ (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β) : ℕ) * K.L) := by
    rw [← Real.exp_log (pow_pos hq _), Real.log_pow, Real.exp_le_exp]
    push_cast
    have h1 : (commute_or_bounded_common_multiple K τ (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β) : ℝ) * ((m : ℝ) * Real.log (q : ℕ)) ≤
        (commute_or_bounded_common_multiple K τ (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β) : ℝ) * K.L :=
      mul_le_mul_of_nonneg_left (by linarith) (by exact_mod_cast hr0)
    linarith
  have hz' : |(z (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β) I : ℝ)| ≤
      2 * (((q : ℕ) : ℝ) ^ (m * commute_or_bounded_common_multiple K τ (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β)) * Real.exp (K.J / (K.Q : ℝ) ^ 12)) := by
    exact_mod_cast hz (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β) I
  have h2 : (2 : ℝ) ≤ Real.exp K.prime_parameter_2 := by linarith [Real.add_one_le_exp K.prime_parameter_2]
  calc |(z (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β) I : ℝ)| * Real.exp (K.prime_parameter_2 + 2 * K.x * K.r + K.prime_parameter_2)
      ≤ Real.exp K.prime_parameter_2 * (Real.exp ((commute_or_bounded_common_multiple K τ (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β) : ℕ) * K.L) *
          Real.exp (K.J / (K.Q : ℝ) ^ 12)) * Real.exp (K.prime_parameter_2 + 2 * K.x * K.r + K.prime_parameter_2) :=
        mul_le_mul_of_nonneg_right (hz'.trans (mul_le_mul h2
          (mul_le_mul_of_nonneg_right ten_101 (Real.exp_pos _).le) (by positivity)
          (Real.exp_pos _).le)) (Real.exp_pos _).le
    _ = Real.exp (K.prime_parameter_2 + (commute_or_bounded_common_multiple K τ (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β) : ℕ) * K.L + K.J / (K.Q : ℝ) ^ 12 +
          (K.prime_parameter_2 + 2 * K.x * K.r + K.prime_parameter_2)) := by
        simp only [Real.exp_add]; ring
    _ ≤ Real.exp (K.relation_scale + (commute_or_bounded_common_multiple K τ (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β) : ℕ) * K.L) := Real.exp_le_exp.2 (by linarith)

private theorem relation_shift_zero_compatible (hN : K.ScaleSeparationBounds_1) (Z : FiniteRelationWitnesses K dep × K.C → augmented_index_sum) :
    uniform_polynomial_criterion (permute_configuration 1 Z) (cont_diff_at_complex_linear_apply (relation_shift_1 K dep τ 0) Z) K.π := by
  have e1 : permute_configuration 1 Z = Z := rfl
  have e2 : cont_diff_at_complex_linear_apply (relation_shift_1 K dep τ 0) Z = Z := by
    funext x ω
    simp [cont_diff_at_complex_linear_apply, relation_shift_1, weighted_incidence_operator_1]
  rw [e1, e2]
  simp [uniform_polynomial_criterion, Ari_102.PrimeLocalAnalysis.thi_100, hN.analytic_component_size.1.le]

private theorem prime_configuration_weight_condition (h_loc_24376 : AdaptedCoordinateCompatibility K dep τ) {R : finite_matrix_family_condition K dep τ} {g : configuration_permutation_subgroup}
    {z : ι → K.C → ℤ} {p : ℝ} (h : uniform_polynomial_criterion (permute_configuration g R.Z) (cont_diff_at_complex_linear_apply (relation_shift_1 K dep τ z) R.Z) p) :
    uniform_polynomial_criterion (permute_configuration g R.F) (cont_diff_at_complex_linear_apply (weight_coordinate_operator K dep z) R.F) p := by
  have is_unit_of_matrix_base_change := w_arith.E.residue_measure_theorem.2.2.2.2.1 _ _ _ h
    (fun (α : NormalizedWeightCoordinates dep × K.C) v => v (Prod.map (exists_valuation_adapted_coordinates K dep τ) id α))
  have e : cont_diff_at_complex_linear_apply (weight_coordinate_operator K dep z) R.F =
      fun α ω => cont_diff_at_complex_linear_apply (relation_shift_1 K dep τ z) R.Z (Prod.map (exists_valuation_adapted_coordinates K dep τ) id α) ω := by
    funext α ω
    exact (congrFun (h_loc_24376.coordinate_map_comp z fun x => R.Z x ω) α).symm
  rw [e]
  exact is_unit_of_matrix_base_change

theorem prime_density_of_uniform_core_hypotheses : uniform_core_condition := by
  intro h_loc_21359 h_mem_130 h_le_2943 A n ι _ _ K dep τ hN hS R q m hg
  have hR := h_loc_21359 K dep τ hN hS
  have h_loc_24376 := h_mem_130 K dep τ hN hS
  refine ⟨fun l => exists_common_multiple_log_bound hN hS hR hg l, ?_⟩
  have hex : ∀ z : ι → K.C → ℤ, ∃ g : configuration_permutation_subgroup, embedding_exponent_bound K q (fun l => m * commute_or_bounded_common_multiple K τ l) 2 z →
      uniform_polynomial_criterion (permute_configuration g R.Z) (cont_diff_at_complex_linear_apply (relation_shift_1 K dep τ z) R.Z) K.π := by
    intro z
    by_cases hz : embedding_exponent_bound K q (fun l => m * commute_or_bounded_common_multiple K τ l) 2 z
    · obtain ⟨g, hg'⟩ := ((h_le_2943 K hN).2 R.Z (hom_100 K dep) R.finite_index_condition_3 hR.card.1).2.2
        (fun β : FilteredNilpotentGenerators dep => exists_valuation_adapted_coordinates K dep τ (β, false)) (fun β => Sum.inr (β, true))
        (fun β => z (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β)) (relation_coordinates_reindex hR) (abs_generator_eval_bound hN hR hg hz)
      refine ⟨g, fun _ => ?_⟩
      unfold uniform_polynomial_criterion at hg' ⊢
      exact hg'.trans (by linarith [hN.analytic_component_size.1])
    · exact ⟨1, fun h => absurd h hz⟩
  classical
  refine ⟨fun z => if z = 0 then 1 else Classical.choose (hex z), by simp, fun z hz => ?_⟩
  have key : uniform_polynomial_criterion (permute_configuration (if z = 0 then 1 else Classical.choose (hex z)) R.Z)
      (cont_diff_at_complex_linear_apply (relation_shift_1 K dep τ z) R.Z) K.π := by
    split_ifs with h0
    · subst h0
      exact relation_shift_zero_compatible hN R.Z
    · exact Classical.choose_spec (hex z) hz
  exact ⟨key, prime_configuration_weight_condition h_loc_24376 key⟩

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
open Ari_102 Ari_102.number_field_zeta_condition MetricCone NumberField translated_modular_norm
open w_arith.G (FilteredNilpotentGenerators NormalizedWeightCoordinates)
open Ari_102.Pri_101 (BoundedLatticePairs)

theorem core_condition_of_prime_residues : core_uniqueness := by
  intro exists_ad_nilpotent_eigenvector_of_row_pairings height_bihomogeneous_le A n ι _ _ K dep
  refine ⟨fun z s t b => ?_, fun U x hU => ?_⟩
  · intro P hP E hE h hh
    have hL := exists_ad_nilpotent_eigenvector_of_row_pairings K.S P (normalized_weight_polynomial K dep z) E hP (((height_bihomogeneous_le K).2 dep z z).2.2.2.2.1 P) hE
    change ((A.exists_residue_specialization P).act.hom h).app Unit ((K.S.field_range_le_of_ratios_generate (normalized_weight_polynomial K dep z) (G.wt dep s t) P E).step b) =
      (K.S.field_range_le_of_ratios_generate (normalized_weight_polynomial K dep z) (G.wt dep s t) P E).step b
    rw [← NormalizedMeasureAction.action_step, ← NormalizedMeasureAction.smul_eq_left_mul_matrix, hL.fix _ h hh]
  · intro P hP E hE h hh
    induction x with
    | atom i => exact hU i P hP E hE h hh
    | sup x y ihx ihy =>
      change ((A.exists_residue_specialization P).act.hom h).app Unit (x.eval _ ⊔ y.eval _) = x.eval _ ⊔ y.eval _
      rw [int_102.Hom.app_sup, ihx, ihy]
    | inf x y ihx ihy =>
      change ((A.exists_residue_specialization P).act.hom h).app Unit (x.eval _ ⊓ y.eval _) = x.eval _ ⊓ y.eval _
      rw [int_102.Hom.app_inf, ihx, ihy]

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
open Ari_102 Ari_102.number_field_zeta_condition MetricCone
open w_arith.G (FilteredNilpotentGenerators NormalizedWeightCoordinates)

theorem core_estimate_3 : core_finiteness_2 := by
  intro auxiliary_condition_25 finite_family_eq finset_card_eq nnreal_estimate _ finite_type_eq real_identity A n ι _ _ K dep τ a hK hS N s t y
    hN hst hrp
  have h_loc_4271 := a.local_exponent_sum_sub_correction N s t y hN hst hrp
  have hmid : K.AdjointInvariantProjector y := (nnreal_estimate K hK).mid (K.Q ^ 10) y hrp.1 le_rfl
  have h_loc_7696 := (auxiliary_condition_25 K.S a.F).rep _ _ y _ _ _ hrp.2
  have h_loc_20605 : K.S.algebraic_coordinate_polynomial_condition a.F y (N * K.eval_append_rename_right 50) (10 * K.π) ((K.Q : ℝ) ^ 10 * K.μ) := by
    push_cast at h_loc_7696
    exact h_loc_7696
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have blo_104 := hK.scale_j_pos
  have homogeneous_pred := hK.eventually_one_le_scale_1
  have frame_sub_ne_zero := hK.scale_function_pos 10
  have h_loc_24931 := hK.scale_function_pos 40
  have h_loc_21515 := hK.scale_function_pos 50
  have he0 : 0 ≤ (N : ℝ) * K.eval_append_rename_right 50 := mul_nonneg (Nat.cast_nonneg N) h_loc_21515.le
  have htop := a.top y (N * K.eval_append_rename_right 50) hmid he0 h_loc_20605
  unfold MaskedCoefficientBounds.prime_local_weight_1 at htop
  have extended_function_family := ((finite_type_eq K hK).2 a.F a.irreducibility_scalar a.finite_index_condition_3 (finite_family_eq K dep τ hK hS).card.2.2).1
    (fun α => (a.size α).2) 10 (by norm_num)
  have hc : K.Q ^ 10 + K.Q ^ 10 ≤ K.Q ^ 59 := by
    calc K.Q ^ 10 + K.Q ^ 10 = 2 * K.Q ^ 10 := by ring
      _ ≤ 100 * K.Q ^ 10 := Nat.mul_le_mul_right _ (by norm_num)
      _ ≤ K.Q ^ 59 := hK.mul_pow_le_geometric_moment (show 10 <        59 by norm_num)
  have h_loc_6445 := (real_identity K hK a.F _ _ _ y y _ _ 10 10 (K.Q ^ 10) (K.Q ^ 10) extended_function_family hrp hrp le_rfl le_rfl
    hc).2.2.1
  have hX : isi_100 y.exists_maximal_ideal_of_valuation ≤ N * (9 / 10 * K.Q * K.lam) + N * K.eval_append_rename_right 50 := by
    have hw := ((finset_card_eq K dep τ hK hS).bounded_weight_comparison_1 N s t hst).1
    have := (abs_le.1 h_loc_6445).2
    linarith
  have hQe : (K.Q : ℝ) * K.eval_append_rename_right 10 = K.eval_append_rename_right 9 := hK.scale_mul_successor 9
  have h_loc_18377 : (K.Q : ℝ) ^ 11 * K.eval_append_rename_right 50 = K.eval_append_rename_right 39 := hK.scale_pow_mul_shift (by norm_num)
  have h_le_4474 : K.eval_append_rename_right 50 ≤ K.lam := by
    have := hK.weighted_valuation_bound (show 0 ≤ 50 by norm_num)
    rwa [BlockMatrixModel.ScaleSeparationBounds_1.eval_zero_1] at this
  have rational_representation_exists := hK.hundred_mul_later_le_earlier (show 9 < 10 by norm_num)
  have h_loc_19573 := hK.hundred_mul_later_le_earlier (show 9 < 39 by norm_num)
  have h_loc_19861 := hK.hundred_mul_later_le_earlier (show 9 < 40 by norm_num)
  have hP0 : 0 ≤ (N : ℝ) * K.J * K.lam :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg N) blo_104.le) (zero_le_one.trans homogeneous_pred)
  have hP1 : K.J ≤ (N : ℝ) * K.J * K.lam := by
    have h1 : 1 ≤ (N : ℝ) * K.lam := one_le_mul_of_one_le_of_one_le hN1 homogeneous_pred
    calc K.J = K.J * 1 := (mul_one _).symm
      _ ≤ K.J * ((N : ℝ) * K.lam) := mul_le_mul_of_nonneg_left h1 blo_104.le
      _ = (N : ℝ) * K.J * K.lam := by ring
  have a1 : K.eval_append_rename_right 10 * K.J * isi_100 y.exists_maximal_ideal_of_valuation ≤
      K.eval_append_rename_right 10 * K.J * (N * (9 / 10 * K.Q * K.lam) + N * K.eval_append_rename_right 50) :=
    mul_le_mul_of_nonneg_left hX (mul_nonneg frame_sub_ne_zero.le blo_104.le)
  have a2 : K.eval_append_rename_right 10 * K.J * (N * K.eval_append_rename_right 50) ≤ K.eval_append_rename_right 10 * ((N : ℝ) * K.J * K.lam) :=
    calc K.eval_append_rename_right 10 * K.J * (N * K.eval_append_rename_right 50) = (K.eval_append_rename_right 10 * K.J * N) * K.eval_append_rename_right 50 := by ring
      _ ≤ (K.eval_append_rename_right 10 * K.J * N) * K.lam :=
        mul_le_mul_of_nonneg_left h_le_4474 (mul_nonneg (mul_nonneg frame_sub_ne_zero.le blo_104.le) (Nat.cast_nonneg N))
      _ = K.eval_append_rename_right 10 * ((N : ℝ) * K.J * K.lam) := by ring
  have a3 : K.eval_append_rename_right 10 * K.J * (N * (9 / 10 * K.Q * K.lam)) =
      9 / 10 * K.eval_append_rename_right 9 * ((N : ℝ) * K.J * K.lam) := by
    rw [← hQe]; ring
  have le_one_sub_inv_mul : (K.Q : ℝ) ^ 11 * K.lam * K.J * (N * K.eval_append_rename_right 50) =
      K.eval_append_rename_right 39 * ((N : ℝ) * K.J * K.lam) := by
    rw [← h_loc_18377]; ring
  have iterate_two_pow_le_ack : K.eval_append_rename_right 40 * K.J ≤ K.eval_append_rename_right 40 * ((N : ℝ) * K.J * K.lam) :=
    mul_le_mul_of_nonneg_left hP1 h_loc_24931.le
  have h_loc_24637 := mul_le_mul_of_nonneg_right rational_representation_exists hP0
  have h_loc_16009 := mul_le_mul_of_nonneg_right h_loc_19573 hP0
  have h_loc_17568 := mul_le_mul_of_nonneg_right h_loc_19861 hP0
  have assemble_block_matrix := mul_nonneg (hK.scale_function_pos 9).le hP0
  linarith

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
open Ari_102 Ari_102.number_field_zeta_condition MetricCone NumberField translated_modular_norm
open w_arith.G (FilteredNilpotentGenerators NormalizedWeightCoordinates)

theorem real_bound_property : disjoint_blocks_core_comparison := by
  intro rescaled_level_condition sequence_level_and_generated_sublattice exists_finite_level_representatives A n ι _ _ K dep τ a hK _ w x b hx h_loc_6445 hD
  have signed_level_action_growth_bounds := sequence_level_and_generated_sublattice K hK
  have repeated_block_matrix := exists_finite_level_representatives K hK a.F (K.exists_complementary_rank_minor (NormalizedWeightCoordinates dep))
  have SL := rescaled_level_condition K.S a.F
  obtain ⟨h_loc_16413, hL2, h_loc_11313, h_loc_1812⟩ := hK.ceiling_scale_bounds
  set L : ℕ := ⌈K.eval_append_rename_right 4⌉₊
  have hx1 : K.sequence_level_condition 1 x := hx.1
  obtain ⟨hfin, outside_exceptional_primes, hne_103⟩ := hx1
  obtain ⟨⟨hrf, h_loc_14562, h_loc_7313⟩, hrn, -, c, hc1, nor_101, h_loc_11894⟩ :=
    K.S.exists_bihomogeneous_coordinates.twist.weight_sequence_bounds a.q a.Λ x (1 * K.ρ) L ⌊b⌋ a.compact_chart_density_gluing hfin outside_exceptional_primes h_loc_11313
  set r := number_field_zeta_condition.NumberFieldApproximationData.com_108 ((⌊b⌋ : ℤ) : ℝ) (L : ℝ≥0) x
  have rea_104 : K.sequence_level_condition 2 r := by
    unfold BlockMatrixModel.sequence_level_condition
    refine ⟨hrf, h_loc_14562.mono (by omega), ?_⟩
    have h0 := hK.base_constant_pos
    push_cast at hne_103 ⊢
    linarith
  have h_le_2327 : 2 ≤ K.Q ^ 10 :=
    le_trans (by norm_num) (hK.hundred_le_Q.trans (Nat.le_self_pow (by norm_num) _))
  have h_loc_4049 : K.AdjointInvariantProjector r := signed_level_action_growth_bounds.mid 2 r rea_104 h_le_2327
  have h_loc_2769 := repeated_block_matrix.rescaled_level_condition w x (K.eval_append_rename_right 60) 100 1 hx
  have h_loc_6955 := SL.comp x (K.eval_append_rename_right 60) ((100 : ℕ) * K.π) ((1 : ℕ) * K.μ)
    (NumberFieldApproximationData.real_scale_profile ((⌊b⌋ : ℤ) : ℝ) (L : ℝ≥0)) (NumberFieldApproximationData.polynomial_backward_orbit_real_scale_profile _ _) (NumberFieldApproximationData.scale_map_lipschitz_one _ _) h_loc_2769
  have hπ := hK.analytic_component_size.1
  have hμ := hK.first_scale_nonneg
  have h_le_5239 := hK.one_le_relation_prime_pow 10
  have h_loc_21398 : K.S.algebraic_coordinate_polynomial_condition a.F r (K.eval_append_rename_right 60) (10 * K.π) ((K.Q : ℝ) ^ 10 * K.μ) :=
    SL.mono r _ _ _ _ _ _ h_loc_6955 le_rfl (by push_cast; linarith) (by push_cast; nlinarith)
  have htop := a.top r (K.eval_append_rename_right 60) h_loc_4049 (hK.scale_function_pos 60).le h_loc_21398
  have blo_104 := hK.scale_j_pos
  have homogeneous_pred := hK.eventually_one_le_scale_1
  have h_le_2706 : 0 ≤ K.lam * K.J := by positivity
  have field_condition_of_matrix_valuation : (K.Q : ℝ) * K.eval_append_rename_right 10 = K.eval_append_rename_right 9 := hK.scale_mul_successor 9
  have h_loc_21769 : (K.Q : ℝ) ^ 11 * K.eval_append_rename_right 60 = K.eval_append_rename_right 49 := hK.scale_pow_mul_shift (a := 11) (i := 49) (j := 60) rfl
  have differential_control_of_integrality : K.eval_append_rename_right 4 * K.eval_append_rename_right 4 = K.eval_append_rename_right 8 * K.lam := BlockMatrixModel.ScaleSeparationBounds_1.scale_product_identity (K := K) 4 4
  have product_le_large_power := hK.hundred_mul_later_le_earlier (i := 9) (j := 40) (by norm_num)
  have h_loc_20676 := hK.hundred_mul_later_le_earlier (i := 9) (j := 49) (by norm_num)
  have algebra_identity_eq_1 := hK.hundred_mul_later_le_earlier (i := 8) (j := 9) (by norm_num)
  have transpose_mul_form_eq_form_mul := hK.scale_function_pos 4
  have h_loc_2733 := hK.scale_function_pos 10
  have h_loc_9756 := hK.scale_function_pos 40
  have t1 : K.eval_append_rename_right 10 * K.J * isi_100 r.exists_maximal_ideal_of_valuation ≤ K.eval_append_rename_right 9 * (K.lam * K.J) := by
    calc K.eval_append_rename_right 10 * K.J * isi_100 r.exists_maximal_ideal_of_valuation ≤ K.eval_append_rename_right 10 * K.J * (K.Q * K.lam) :=
          mul_le_mul_of_nonneg_left (hrn.trans h_loc_6445) (by positivity)
      _ = (K.Q * K.eval_append_rename_right 10) * (K.lam * K.J) := by ring
      _ = K.eval_append_rename_right 9 * (K.lam * K.J) := by rw [field_condition_of_matrix_valuation]
  have t2 : (K.Q : ℝ) ^ 11 * K.lam * K.J * K.eval_append_rename_right 60 = K.eval_append_rename_right 49 * (K.lam * K.J) := by
    rw [← h_loc_21769]; ring
  have matrix_submodule_bound_combined : K.eval_append_rename_right 40 * K.J ≤ K.eval_append_rename_right 40 * (K.lam * K.J) := by
    have := mul_le_mul_of_nonneg_left homogeneous_pred (mul_nonneg h_loc_9756.le blo_104.le)
    nlinarith
  have integral_base_of_positive_level : K.eval_append_rename_right 49 * (K.lam * K.J) + K.eval_append_rename_right 40 * (K.lam * K.J) ≤ K.eval_append_rename_right 9 * (K.lam * K.J) := by
    nlinarith
  have valuation_of_lie_reduction_1 : 4 * (K.eval_append_rename_right 9 * (K.lam * K.J)) ≤ K.eval_append_rename_right 8 * (K.lam * K.J) := by nlinarith
  have prime_measure_bound_7 : -A.prime_local_weight_1 a.q a.Λ r + A.prime_local_weight_1 a.q a.Λ x ≤ K.eval_append_rename_right 8 * (K.lam * K.J) := by
    have hD' : A.prime_local_weight_1 a.q a.Λ x ≤ 2 * (K.eval_append_rename_right 9 * (K.lam * K.J)) := by linarith
    linarith
  refine ⟨c, ?_, ?_, ?_⟩
  · have h1 : (⌊b⌋ : ℝ) + 1 ≤ (c : ℝ) := by exact_mod_cast Int.add_one_le_iff.2 hc1
    linarith [Int.lt_floor_add_one b]
  · have h1 : (c : ℝ) ≤ (⌊b⌋ : ℝ) + (L : ℝ) := by exact_mod_cast nor_101
    linarith [Int.floor_le b]
  · by_contra! hlt
    have h_loc_10135 : (0 : ℝ) < L := by exact_mod_cast h_loc_11313
    have h1 : (L : ℝ) * A.projective_residue_value a.q a.Λ (x.step c) < (L : ℝ) * (-(K.eval_append_rename_right 4 * K.J)) :=
      mul_lt_mul_of_pos_left hlt h_loc_10135
    have h2 : (L : ℝ) * (-(K.eval_append_rename_right 4 * K.J)) ≤ K.eval_append_rename_right 4 * (-(K.eval_append_rename_right 4 * K.J)) :=
      mul_le_mul_of_nonpos_right h_loc_16413 (by nlinarith)
    have h3 : K.eval_append_rename_right 4 * (-(K.eval_append_rename_right 4 * K.J)) = -(K.eval_append_rename_right 8 * (K.lam * K.J)) := by
      rw [show K.eval_append_rename_right 4 * (-(K.eval_append_rename_right 4 * K.J)) = -((K.eval_append_rename_right 4 * K.eval_append_rename_right 4) * K.J) by ring, differential_control_of_integrality]; ring
    linarith

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1

end

end
