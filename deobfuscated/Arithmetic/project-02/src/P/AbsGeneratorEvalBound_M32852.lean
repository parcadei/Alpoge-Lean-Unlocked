import P.AddLeSubThetaSq_M98376
import P.ModelLiftingPrinciples_M89658
import P.PrimePowPos_M40766
import P.ResidueMeasureTheorem_M77512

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
    |(z (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β) I : ℝ)| * Real.exp (hom_100 K dep τ (Sum.inr (β, true)) + K.prime_parameter_2) ≤
      Real.exp (hom_100 K dep τ (exists_valuation_adapted_coordinates K dep τ (β, false)) - K.exists_common_exceptional_integer I) := by
  have hX : hom_100 K dep τ (Sum.inr (β, true)) = K.prime_parameter_2 := rfl
  have hW : hom_100 K dep τ (exists_valuation_adapted_coordinates K dep τ (β, false)) = K.relation_scale + (top K τ (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β) : ℕ) * K.L :=
    hR.vanishing_order_eq_affine β _ le_rfl
  have htop := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 (hR.top_mem (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β)).1) hN.length_pos_1.le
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
      2 * (((q : ℕ) : ℝ) ^ (m * commute_or_bounded_common_multiple K τ (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β)) * Real.exp (K.J / (K.Q : ℝ) ^ 12 - K.exists_common_exceptional_integer I)) :=
    (hz (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β) I).trans (mul_le_mul (by norm_num) (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.2 (hN.add_le_sub_theta_sq _ I)) (by positivity)) (by positivity) (by norm_num))
  have h2 : (2 : ℝ) ≤ Real.exp K.prime_parameter_2 := by linarith [Real.add_one_le_exp K.prime_parameter_2]
  calc |(z (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β) I : ℝ)| * Real.exp (K.prime_parameter_2 + K.prime_parameter_2)
      ≤ Real.exp K.prime_parameter_2 * (Real.exp ((commute_or_bounded_common_multiple K τ (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β) : ℕ) * K.L) *
          Real.exp (K.J / (K.Q : ℝ) ^ 12 - K.exists_common_exceptional_integer I)) * Real.exp (K.prime_parameter_2 + K.prime_parameter_2) :=
        mul_le_mul_of_nonneg_right (hz'.trans (mul_le_mul h2
          (mul_le_mul_of_nonneg_right ten_101 (Real.exp_pos _).le) (by positivity)
          (Real.exp_pos _).le)) (Real.exp_pos _).le
    _ = Real.exp (K.prime_parameter_2 + (commute_or_bounded_common_multiple K τ (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β) : ℕ) * K.L + (K.J / (K.Q : ℝ) ^ 12 - K.exists_common_exceptional_integer I) +
          (K.prime_parameter_2 + K.prime_parameter_2)) := by
        simp only [Real.exp_add]; ring
    _ ≤ _ := Real.exp_le_exp.2 (by linarith)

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
    · obtain ⟨g, hg'⟩ := ((h_le_2943 K hN).2 R.Z (hom_100 K dep τ) R.finite_index_condition_3 hR.card.1).2.2
        (fun β : FilteredNilpotentGenerators dep => exists_valuation_adapted_coordinates K dep τ (β, false)) (fun β => Sum.inr (β, true))
        (fun β => z (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β)) (relation_coordinates_reindex hR) (fun _ => le_rfl) (abs_generator_eval_bound hN hR hg hz)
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
  refine ⟨fun l hl => funext fun I => hN.int_eq_zero_of_exp_bound (c := (2 : ℕ)) (I := I) (prime_power_window_of_ne hN hR hg hl)
    (by norm_num) ?_, key, prime_configuration_weight_condition h_loc_24376 key⟩
  rw [Real.exp_nat_mul, Real.exp_log (Nat.cast_pos.2 q.2.pos)]
  exact hz l I

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
