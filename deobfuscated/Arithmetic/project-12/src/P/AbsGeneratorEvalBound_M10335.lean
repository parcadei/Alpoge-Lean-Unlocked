import P.ModelLiftingPrinciples_M74246
import P.PrimePowPos_M66878

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.E.RationalUltrascale
open Ari_102 Ari_102.number_field_zeta_condition w_arith.E
open w_arith.G (FilteredNilpotentGenerators NormalizedWeightCoordinates)

variable {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : BlockMatrixModel d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}

theorem Num_100.exists_common_multiple_log_bound (hN : K.ScaleSeparationBounds_1) (hS : ValuativeRankOneBounds K dep τ) (hR : ScaledRoundingBounds K dep τ) {R : finite_matrix_family_condition K dep τ}
    {q : Nat.Primes} {m : ℕ} (hg : Num_100 R q m) (l : ι) :
    τ l * K.J ≤ (m * commute_or_bounded_common_multiple K τ l : ℕ) * Real.log (q : ℕ) ∧ (m * commute_or_bounded_common_multiple K τ l : ℕ) * Real.log (q : ℕ) ≤ 2 * K.J := by
  obtain ⟨-, -, h3, h4⟩ := hR.generators_mem_ker_of_span_eq l
  have hcast : ((m * commute_or_bounded_common_multiple K τ l : ℕ) : ℝ) * Real.log (q : ℕ) = (commute_or_bounded_common_multiple K τ l : ℝ) * ((m : ℝ) * Real.log (q : ℕ)) := by
    push_cast; ring
  rw [hcast]
  have hlo := hg.lo
  have hhi := hg.hi
  have h_loc_16777 := hN.bounded_complexity_polynomial_locus.1
  have hp : (100 : ℝ) ≤ (K.Q : ℝ) ^ 13 := by simpa using hN.mul_pow_le_of_mul_le (i := 0) (j := 13) (by norm_num)
  have hpL : (K.Q : ℝ) ^ 13 * K.L = K.J := hN.pow_mul_length_eq_scale
  have hb : (K.Q : ℝ) ^ 13 * (K.J / (K.Q : ℝ) ^ 60) = K.J / (K.Q : ℝ) ^ 47 := hN.pow_mul_div_pow K.J (by norm_num)
  have hb2 : 100 * (K.J / (K.Q : ℝ) ^ 47) ≤ K.L := hN.scaled_div_pow_le hN.scale_j_pos.le (i := 13) (j := 47) (by norm_num)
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
    nlinarith [mul_le_mul_of_nonneg_left hxL h_lt_1281, mul_le_mul_of_nonneg_right (h4.trans (by linarith) : r ≤ p + 2) h_lt_325,
      mul_le_mul_of_nonneg_right hp h_lt_325]

theorem relation_coordinates_reindex (hR : ScaledRoundingBounds K dep τ) :
    FilteredValuationUnit (fun β : FilteredNilpotentGenerators dep => exists_valuation_adapted_coordinates K dep τ (β, false)) fun β => (Sum.inr (β, true) : FiniteRelationWitnesses K dep) := by
  refine ⟨fun β β' h => (Prod.mk.inj (hR.zero_one_two_injective h)).1, fun β β' h => ?_⟩
  exact Bool.false_ne_true (Prod.mk.inj (hR.zero_one_two_injective (show exists_valuation_adapted_coordinates K dep τ (β, false) = exists_valuation_adapted_coordinates K dep τ (β', true) from h))).2

theorem Num_100.abs_generator_eval_bound (hN : K.ScaleSeparationBounds_1) (hR : ScaledRoundingBounds K dep τ) {R : finite_matrix_family_condition K dep τ} {q : Nat.Primes} {m : ℕ}
    (hg : Num_100 R q m) {z : ι → ℤ} (hz : embedding_exponent_bound K q (fun l => m * commute_or_bounded_common_multiple K τ l) z) (β : FilteredNilpotentGenerators dep) :
    |(z (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β) : ℝ)| * Real.exp (hom_100 K dep (Sum.inr (β, true)) + K.prime_parameter_2) ≤
      Real.exp (hom_100 K dep (exists_valuation_adapted_coordinates K dep τ (β, false))) := by
  have hX : hom_100 K dep (Sum.inr (β, true)) = K.prime_parameter_2 := rfl
  have hW : hom_100 K dep (exists_valuation_adapted_coordinates K dep τ (β, false)) = K.relation_scale + (commute_or_bounded_common_multiple K τ (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β) : ℕ) * K.L :=
    hR.vanishing_order_eq_affine β _ (hR.generators_mem_ker_of_span_eq _).2.1
  rw [hX, hW]
  have hq : (0 : ℝ) < ((q : ℕ) : ℝ) := Nat.cast_pos.2 q.2.pos
  have h_loc_16777 := hN.bounded_complexity_polynomial_locus.1
  have hzs := hN.bounded_complexity_polynomial_locus.2.2.2.1
  have hhi := hg.hi
  have hr1 : (1 : ℝ) ≤ (commute_or_bounded_common_multiple K τ (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β) : ℕ) := by exact_mod_cast (hR.generators_mem_ker_of_span_eq _).1
  have ten_101 : ((q : ℕ) : ℝ) ^ (m * commute_or_bounded_common_multiple K τ (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β)) ≤ Real.exp ((commute_or_bounded_common_multiple K τ (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β) : ℕ) * K.L) := by
    rw [← Real.exp_log (pow_pos hq _), Real.log_pow, Real.exp_le_exp]
    push_cast
    have h1 : (commute_or_bounded_common_multiple K τ (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β) : ℝ) * ((m : ℝ) * Real.log (q : ℕ)) ≤ (commute_or_bounded_common_multiple K τ (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β) : ℝ) * K.L :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    linarith
  calc |(z (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β) : ℝ)| * Real.exp (K.prime_parameter_2 + K.prime_parameter_2)
      ≤ Real.exp ((commute_or_bounded_common_multiple K τ (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β) : ℕ) * K.L) * Real.exp (K.J / (K.Q : ℝ) ^ 12) * Real.exp (K.prime_parameter_2 + K.prime_parameter_2) :=
        mul_le_mul_of_nonneg_right ((hz _).trans (mul_le_mul_of_nonneg_right ten_101 (Real.exp_pos _).le))
          (Real.exp_pos _).le
    _ = Real.exp ((commute_or_bounded_common_multiple K τ (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β) : ℕ) * K.L + K.J / (K.Q : ℝ) ^ 12 + (K.prime_parameter_2 + K.prime_parameter_2)) := by
        simp only [Real.exp_add]
    _ ≤ Real.exp (K.relation_scale + (commute_or_bounded_common_multiple K τ (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β) : ℕ) * K.L) := Real.exp_le_exp.2 (by linarith)

theorem relation_shift_zero_compatible (hN : K.ScaleSeparationBounds_1) (Z : FiniteRelationWitnesses K dep → augmented_index_sum) : uniform_polynomial_criterion (permute_configuration 1 Z) (cont_diff_at_complex_linear_apply (relation_shift_1 K dep τ 0) Z) K.π := by
  have e1 : permute_configuration 1 Z = Z := rfl
  have e2 : cont_diff_at_complex_linear_apply (relation_shift_1 K dep τ 0) Z = Z := by
    funext x ω
    simp [cont_diff_at_complex_linear_apply, relation_shift_1, incidence_update]
  rw [e1, e2]
  simp [uniform_polynomial_criterion, Ari_102.PrimeLocalAnalysis.thi_100, hN.analytic_component_size.1.le]

theorem prime_density_of_uniform_core_hypotheses : uniform_core_condition := by
  intro logarithmic_bound_data h_loc_21359 h_mem_130 hSM A d n ι _ _ K dep τ hN hS R q m hg
  have hR := h_loc_21359 K dep τ hN hS
  have h_loc_24376 := h_mem_130 K dep τ hN hS
  refine ⟨fun l => hg.exists_common_multiple_log_bound hN hS hR l, ?_⟩
  have hex : ∀ z : ι → ℤ, ∃ g : configuration_permutation_subgroup, embedding_exponent_bound K q (fun l => m * commute_or_bounded_common_multiple K τ l) z →
      uniform_polynomial_criterion (permute_configuration g R.Z) (cont_diff_at_complex_linear_apply (relation_shift_1 K dep τ z) R.Z) K.π := by
    intro z
    by_cases hz : embedding_exponent_bound K q (fun l => m * commute_or_bounded_common_multiple K τ l) z
    · obtain ⟨g, hg'⟩ := hSM K hN (fun β : FilteredNilpotentGenerators dep => exists_valuation_adapted_coordinates K dep τ (β, false)) (fun β => Sum.inr (β, true))
        (fun β => z (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β)) R.Z (hom_100 K dep) (relation_coordinates_reindex hR) hS.card R.finite_index_condition_3 (hg.abs_generator_eval_bound hN hR hz)
      refine ⟨g, fun _ => ?_⟩
      unfold uniform_polynomial_criterion at hg' ⊢
      exact hg'.trans (by linarith [hN.analytic_component_size.1])
    · exact ⟨1, fun h => absurd h hz⟩
  classical
  refine ⟨fun z => if z = 0 then 1 else Classical.choose (hex z), if_pos rfl, fun z hz => ?_⟩
  have key : uniform_polynomial_criterion (permute_configuration (if z = 0 then 1 else Classical.choose (hex z)) R.Z) (cont_diff_at_complex_linear_apply (relation_shift_1 K dep τ z) R.Z) K.π := by
    by_cases h0 : z = 0
    · subst h0
      rw [if_pos rfl]
      exact relation_shift_zero_compatible hN R.Z
    · rw [if_neg h0]
      exact Classical.choose_spec (hex z) hz
  refine ⟨key, ?_⟩
  have is_unit_of_matrix_base_change := logarithmic_bound_data.var.2.2.2.2.1 _ _ _ key (fun α v => v (exists_valuation_adapted_coordinates K dep τ α))
  have e : (fun (α : NormalizedWeightCoordinates dep) (ω : characteristic_locus) => cont_diff_at_complex_linear_apply (relation_shift_1 K dep τ z) R.Z (exists_valuation_adapted_coordinates K dep τ α) ω) = G.exists_fraction_of_adjoin_eq dep z R.F := by
    funext α ω
    have h := congrFun (h_loc_24376.coordinate_map_comp z fun x => R.Z x ω) α
    simp only [Function.comp_apply] at h
    rw [show cont_diff_at_complex_linear_apply (relation_shift_1 K dep τ z) R.Z (exists_valuation_adapted_coordinates K dep τ α) ω = relation_shift_1 K dep τ z (fun x => R.Z x ω) (exists_valuation_adapted_coordinates K dep τ α) from rfl, h]
    rcases α with ⟨β, _ | _⟩ <;> rfl
  rw [← e]
  exact is_unit_of_matrix_base_change

end w_arith.E.RationalUltrascale
