import P.WeightedNormMulLe_M21367
import P.LinearCountLeLogCube_M95065
import P.HeightMarginInequality_M69458
import P.ExistsBoundedPrincipalMultiple_M35350
import P.VojtaConjectureHolds_M69347
import P.ModularSizeMulLe_M89165
import P.WeightSingle_M81211

open scoped BigOperators
open Classical
noncomputable section
namespace w_arith.Flat.One
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial NumberField translated_modular_norm w_arith.AllDegreesForm_1 Module IsDedekindDomain
open w_arith.ridout_form_condition w_arith.ridout_form_condition.ValuationOperatorBounds
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform)

namespace weighted_norm_dedekind_bound
variable {F : Type} [Field F] [NumberField F]

def reindexed_fiber_set (r o δ : ℕ) : Prop := 0 < o ∧ ((r ^ 2 ≤ o ∧ r * δ ≤ o) ∨ (o < r ^ 2 ∧ δ ≤ 1))

def arithmetic_order_bound (r o : ℕ) : ℕ := if o < r ^ 2 then o else r

def cyclotomic_coordinate_map (r o : ℕ) : ℕ := if o < r ^ 2 then 1 else o / r

def admissible_coordinate_family (r : ℕ) (hr : 1 ≤ r) (j : Fin 3) (o : ℕ) : AdmissiblePolynomialFamily r :=
  (j, some ⟨min (arithmetic_order_bound r o - 1) (r ^ 2 - 1), by have : 1 ≤ r ^ 2 := Nat.one_le_pow _ _ hr; omega⟩)

theorem ramification_index_eq (r : ℕ) (hr : 2 ≤ r) (j : Fin 3) {o : ℕ} (ho : 0 < o) : (admissible_coordinate_family r (by omega) j o).e = arithmetic_order_bound r o := by
  have h1 : r ≤ r ^ 2 := by nlinarith
  simp only [admissible_coordinate_family, AdmissiblePolynomialFamily.e, Option.elim, arithmetic_order_bound]
  split_ifs with h <;> omega

theorem cyclotomic_parameter_bounds {r o δ : ℕ} (hr : 2 ≤ r) (h : reindexed_fiber_set r o δ) :
    0 < cyclotomic_coordinate_map r o ∧ δ ≤ cyclotomic_coordinate_map r o ∧ arithmetic_order_bound r o * cyclotomic_coordinate_map r o ≤ o := by
  have h1 : r ≤ r ^ 2 := by nlinarith
  obtain ⟨h0, h⟩ := h
  simp only [cyclotomic_coordinate_map, arithmetic_order_bound]
  split_ifs with ho
  · refine ⟨one_pos, ?_, by omega⟩
    rcases h with h | h
    · omega
    · exact h.2
  · rcases h with h | h
    · refine ⟨Nat.div_pos (by omega) (by omega), (Nat.le_div_iff_mul_le (by omega)).2 (by linarith [h.2]),
        Nat.mul_div_le o r⟩
    · omega

theorem total_degree_ge_eight {x : F} {t : ℕ} (hsize : (tangent_minor_cross_identity t : ℝ) * number_field_bound_1 (order t) F ≤ AbcStatement_1.ht x)
    (hlo_139 : 40 ≤ number_field_bound_1 (order t) F) : 8 * number_field_bound_1 (order t) F ≤ AbcStatement_1.ht x := by
  have : (8 : ℝ) ≤ tangent_minor_cross_identity t := by
    have : 8 ≤ tangent_minor_cross_identity t := by
      simp only [tangent_minor_cross_identity, relation_term_weight, marked_ideal_order]; nlinarith [Nat.zero_le (order t)]
    exact_mod_cast this
  nlinarith

theorem four_mul_relation_weight_le {x : F} {t : ℕ} (hsize : (tangent_minor_cross_identity t : ℝ) * number_field_bound_1 (order t) F ≤ AbcStatement_1.ht x)
    (hlo_139 : 40 ≤ number_field_bound_1 (order t) F) : 4 * (relation_term_weight t : ℝ) ≤ AbcStatement_1.ht x + number_field_bound_1 (order t) F := by
  have : (relation_term_weight t : ℝ) ≤ tangent_minor_cross_identity t := by
    have : relation_term_weight t ≤ tangent_minor_cross_identity t := by
      have hm1 : 1 ≤ relation_term_weight t := by unfold relation_term_weight marked_ideal_order; omega
      have h2 : 1 ≤ relation_term_weight t ^ 2 + order t := by nlinarith
      simp only [tangent_minor_cross_identity]
      calc relation_term_weight t = relation_term_weight t * 1 := (mul_one _).symm
        _ ≤ relation_term_weight t * (relation_term_weight t ^ 2 + order t) := Nat.mul_le_mul_left _ h2
    exact_mod_cast this
  have hm : (0 : ℝ) ≤ relation_term_weight t := Nat.cast_nonneg _
  nlinarith

theorem map_val_eq {ι : Type} (p : ℕ) [Fact p.Prime] (m : ℕ)
    (h_linIndep_45 : ∀ k : Fin 2, exponent_vector 2 (m + 1) k = (fun _ : Fin 2 ⊕ ι => m + 1) (Sum.inl k)) (h : MvPolynomial (Fin 2) (padic_matrix_set_transform p)) :
    rename (Ari_102.Pri_101.PolynomialElimination_2.MultivariatePolynomials_1.map_val_1 Sum.inl h_linIndep_45) (disjoint_average_norm_dist_bounds p (exponent_vector 2 (m + 1)) (padic_matrix_set_transform p) h) =
      disjoint_average_norm_dist_bounds p (fun _ : Fin 2 ⊕ ι => m + 1) (padic_matrix_set_transform p) (rename Sum.inl h) := by
  have key : (rename (Ari_102.Pri_101.PolynomialElimination_2.MultivariatePolynomials_1.map_val_1 Sum.inl h_linIndep_45)).comp (disjoint_average_norm_dist_bounds p (exponent_vector 2 (m + 1)) (padic_matrix_set_transform p)) =
      (disjoint_average_norm_dist_bounds p (fun _ : Fin 2 ⊕ ι => m + 1) (padic_matrix_set_transform p)).comp (rename Sum.inl) := by
    refine MvPolynomial.algHom_ext fun y => ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, rename_X, disjoint_average_norm_dist_bounds, disjoint_average_norm_dist_bounds, aeval_X, aeval_X, map_pow,
      ← Ari_102.Pri_101.PolynomialElimination_2.MultivariatePolynomials_1.map_rename_universal_witt (p := p) (K := padic_matrix_set_transform p) (dep := fun _ : Fin 2 ⊕ ι => m + 1)
        (h_loc_2562 := exponent_vector 2 (m + 1)) (φ := Sum.inl) h_linIndep_45 y, WittVector.map_coeff]
    rfl
  exact DFunLike.congr_fun key h

theorem commutator_height_pow_le (x : 𝓞 F) (n : ℕ) : lie_hom_of_commutator (x ^ n) ≤ n * lie_hom_of_commutator x := by
  induction n with
  | zero => simp [lie_hom_of_commutator, house_eq_sup']
  | succ n ih =>
    rw [pow_succ]; push_cast
    linarith [(CommonFormallyEtaleHypersurfaceChart.prime_norm_bound_holds_1 F (x ^ n) x).1]

theorem valuation_exponent_mul (v : HeightOneSpectrum (𝓞 F)) {x y : 𝓞 F} (hx : x ≠ 0) (hy : y ≠ 0) :
    valuation_pow_degree_le_of_total_degree_le v (x * y) = valuation_pow_degree_le_of_total_degree_le v x + valuation_pow_degree_le_of_total_degree_le v y := by
  unfold valuation_pow_degree_le_of_total_degree_le
  rw [← Ideal.span_singleton_mul_span_singleton]
  refine multiplicity_mul (Ideal.prime_of_isPrime v.ne_bot v.isPrime) ?_
  refine FiniteMultiplicity.of_not_isUnit ?_ ?_
  · rw [Ideal.isUnit_iff]; exact v.isPrime.ne_top
  · rw [Ideal.span_singleton_mul_span_singleton, Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]; exact mul_ne_zero hx hy

theorem neighborhood_condition_prod (v : HeightOneSpectrum (𝓞 F)) : valuation_pow_degree_le_of_total_degree_le v (1 : 𝓞 F) = 0 := by
  unfold valuation_pow_degree_le_of_total_degree_le; rw [Ideal.span_singleton_one]
  have h_loc_6260 : ¬IsUnit v.asIdeal := by rw [Ideal.isUnit_iff]; exact v.isPrime.ne_top
  exact (multiplicity_eq_zero (FiniteMultiplicity.of_not_isUnit h_loc_6260 (by rw [Ideal.zero_eq_bot]; exact top_ne_bot))).2
    fun h => v.isPrime.ne_top (top_le_iff.1 (Ideal.le_of_dvd h))

theorem valuation_exponent_pow (v : HeightOneSpectrum (𝓞 F)) {x : 𝓞 F} (hx : x ≠ 0) (n : ℕ) : valuation_pow_degree_le_of_total_degree_le v (x ^ n) = n * valuation_pow_degree_le_of_total_degree_le v x := by
  induction n with
  | zero => simp [neighborhood_condition_prod]
  | succ n ih => rw [pow_succ, valuation_exponent_mul v (pow_ne_zero _ hx) hx, ih]; ring

theorem mem_ideal_pow_of_le_order (v : HeightOneSpectrum (𝓞 F)) {x : 𝓞 F} {n : ℕ} (h : n ≤ valuation_pow_degree_le_of_total_degree_le v x) : x ∈ v.asIdeal ^ n := by
  rw [← Ideal.dvd_span_singleton]; exact pow_dvd_of_le_multiplicity h

theorem infinite_place_pos_of_ne_zero {x : 𝓞 F} (hx : x ≠ 0) (v : InfinitePlace F) : 0 < v (x : F) :=
  InfinitePlace.pos_iff.2 (by exact_mod_cast hx)

theorem log_infinite_place_le_1 {x : 𝓞 F} (hx : x ≠ 0) (v : InfinitePlace F) : Real.log (v (x : F)) ≤ lie_hom_of_commutator x :=
  (Real.log_le_iff_le_exp (infinite_place_pos_of_ne_zero hx v)).2 (w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart.Data_1.arithmetic_polynomial_bound_7.infinite_place_le_exp_bound v x)

theorem paired_integrals_nonneg (v : HeightOneSpectrum (𝓞 F)) : 0 ≤ paired_integrals_eq_diagonal v := by
  have wed_100 : Ideal.absNorm v.asIdeal ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot
  exact Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 wed_100)

theorem two_le_degree_exponential_bound : 2 ≤ degree_exponential_bound F := by
  unfold degree_exponential_bound
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have he : 1 ≤ Real.exp (log_discriminant F) := Real.one_le_exp (log_discriminant_nonneg_3 F)
  have has_deriv_at_linear_mul_difference : (1 : ℝ) ≤ (finrank ℚ F : ℝ) ^ 2 := one_le_pow₀ hd
  nlinarith

theorem logarithmic_constraint_bound {integer_constraint_entry integral_field_realization_norm_of_coords lv θ R G ValuationPullbackBounds : ℝ} (filtered_coefficient_height_estimate : 0 < integer_constraint_entry) (exists_factorial_unit_bound : 0 < integral_field_realization_norm_of_coords) (hR : 0 < R) (hG : 0 ≤ G) (h_loc_1261 : 0 ≤ ValuationPullbackBounds)
    (h1 : R * Real.log integer_constraint_entry ≤ (R - 1) * θ + Real.log lv) (h2 : (R + 1) * θ - 2 * R ≤ Real.log integral_field_realization_norm_of_coords) (n k : ℕ)
    (hn : (n : ℝ) = G) (hk : (k : ℝ) = ValuationPullbackBounds) :
    integer_constraint_entry ^ n * Real.exp (G * (θ - Real.log lv) / R - 2 * R * ValuationPullbackBounds + ValuationPullbackBounds * (R + 1) * θ) ≤ integral_field_realization_norm_of_coords ^ k * Real.exp (G * θ) := by
  have exists_root_action_scalar : G * Real.log integer_constraint_entry ≤ G * (((R - 1) * θ + Real.log lv) / R) :=
    mul_le_mul_of_nonneg_left ((le_div_iff₀ hR).2 (by linarith)) hG
  have grading_compatibility_of_conjugation : G * (((R - 1) * θ + Real.log lv) / R) + G * (θ - Real.log lv) / R = G * θ := by
    field_simp; ring
  have h_le_516 : ValuationPullbackBounds * ((R + 1) * θ - 2 * R) ≤ ValuationPullbackBounds * Real.log integral_field_realization_norm_of_coords := mul_le_mul_of_nonneg_left h2 h_loc_1261
  have e1 : integer_constraint_entry ^ n = Real.exp (n * Real.log integer_constraint_entry) := by rw [Real.exp_nat_mul, Real.exp_log filtered_coefficient_height_estimate]
  have e2 : integral_field_realization_norm_of_coords ^ k = Real.exp (k * Real.log integral_field_realization_norm_of_coords) := by rw [Real.exp_nat_mul, Real.exp_log exists_factorial_unit_bound]
  rw [e1, e2, ← Real.exp_add, ← Real.exp_add, hn, hk]
  exact Real.exp_le_exp.2 (by linarith)

theorem invariant_family_of_coefficient_bounds {t : ℕ} (hCE : finite_place_sum_bounds) (h_arg_4990 : prime_sequence_growth 3 (polynomial_size_bound_add_three 3) (pow_four_half_size_sub_one 3) (polynomial_complexity_bound_9 3))
    (c : SeparatingFormFamily F (order t) (residue_degree_eq_finrank_of_surjective t) (SevenIndexConstraint (relation_term_weight t)) (AdmissiblePolynomialFamily (relation_term_weight t)) (AdmissiblePolynomialFamily (relation_term_weight t)) Unit)
    (hρ : c.ρ = AdmissiblePolynomialFamily.rational_shadow_estimate) (hw : c.w = weighted_norm_mul_le (relation_term_weight t))
    (hΛ : ∀ f, c.Λ f = X (.inr (f, 2)) ^ arithmetic_degree_bound_4 (polynomial_size_bound_add_three 3) (tuple_height t) (pow_four_half_size_sub_one 3 (tuple_height t)))
    (homogeneous_pred : ∀ f, c.lam f = arithmetic_degree_bound_4 (polynomial_size_bound_add_three 3) (tuple_height t) (pow_four_half_size_sub_one 3 (tuple_height t)) * f.weighted_norm_mul_le 2)
    (hμ : ∀ f, c.μ f = fun _ => X (.inr (f, 0)) ^ f.local_exponent_sum_sub_correction (polynomial_size_bound_add_three 3) (tuple_height t) (pow_four_half_size_sub_one 3 (tuple_height t)))
    (h_loc_24055 : ∀ f, c.mu f = fun _ => f.local_exponent_sum_sub_correction (polynomial_size_bound_add_three 3) (tuple_height t) (pow_four_half_size_sub_one 3 (tuple_height t)) * f.weighted_norm_mul_le 0)
    (h_arg_5617 : ∀ f, c.use f = Finset.univ) (hE : c.E = polynomial_index_count (polynomial_size_bound_add_three 3) (tuple_height t) (pow_four_half_size_sub_one 3 (tuple_height t))) :
    ∀ (p : ℕ) [Fact p.Prime], residue_degree_eq_finrank_of_surjective t < p →
      ∃ (h : MvPolynomial (Fin 2) (padic_matrix_set_transform p)) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ δ ≤ residue_degree_eq_finrank_of_surjective t ∧
        disjoint_average_norm_dist_bounds p (fun _ : SevenIndexConstraint (relation_term_weight t) => order t) (padic_matrix_set_transform p) (rename .inl h) ∈
          Submodule.span (padic_matrix_set_transform p) {P | c.invariant_moment_condition p P} * weight_filtration_1 p _ (padic_matrix_set_transform p) 1 (residue_degree_eq_finrank_of_surjective t) := by
  intro p _ hp
  have hr1 : 1 ≤ (relation_term_weight t) := by unfold relation_term_weight marked_ideal_order; omega
  obtain ⟨hn1, -, hn3, h_le_4618, h_loc_18914⟩ := PolynomialEvaluation_8.deg_101 t
  have hcd : polynomial_complexity_bound_9 3 (tuple_height t) ≤ residue_degree_eq_finrank_of_surjective t := Nat.le_add_left _ _
  have hsq := PolynomialEvaluation_8.relation_weight_sq_le_bound t
  have h_lt_920 : (relation_term_weight t) ^ 2 < p := by omega
  have h_lt_653 : polynomial_complexity_bound_9 3 (tuple_height t) < p := by omega
  have h_loc_16078 : ((polynomial_index_count (polynomial_size_bound_add_three 3) (tuple_height t) (pow_four_half_size_sub_one 3 (tuple_height t)) : ℕ) : ℝ) ≤ residue_degree_eq_finrank_of_surjective t := by
    exact_mod_cast hn3.trans (PolynomialEvaluation_8.polynomial_degree_le_residue_bound t)
  have hk : 4 * ((relation_term_weight t) ^ 2 + 2) * arithmetic_degree_bound_4 (polynomial_size_bound_add_three 3) (tuple_height t) (pow_four_half_size_sub_one 3 (tuple_height t)) + 1 ≤ residue_degree_eq_finrank_of_surjective t := by
    generalize arithmetic_degree_bound_4 (polynomial_size_bound_add_three 3) (tuple_height t) (pow_four_half_size_sub_one 3 (tuple_height t)) = C at h_le_4618 h_loc_18914 ⊢
    generalize relation_term_weight t ^ 2 = has_prescribed_valuation_weights_1 at hn1 h_loc_18914 ⊢
    generalize residue_degree_eq_finrank_of_surjective t = k at h_loc_18914 ⊢
    nlinarith
  have hinj : Function.Injective (fun v : Fin 3 => ((coordinate_derivative_of_simple_root v : witt_vector_ring p)).coeff 0) := by
    have hp3 : 3 ≤ p := by omega
    have hc : ∀ z : ℤ, ((z : witt_vector_ring p)).coeff 0 = (z : padic_matrix_set_transform p) := fun z =>
      map_intCast (WittVector.constantCoeff (p := p) (R := padic_matrix_set_transform p)) z
    have h2 : (2 : padic_matrix_set_transform p) ≠ 0 := by
      intro h
      have h' : ((2 : ℕ) : padic_matrix_set_transform p) = 0 := by exact_mod_cast h
      rw [CharP.cast_eq_zero_iff (padic_matrix_set_transform p) p] at h'
      have := Nat.le_of_dvd two_pos h'; omega
    intro i j hij
    simp only [hc] at hij
    fin_cases i <;> fin_cases j <;> simp [coordinate_derivative_of_simple_root] at hij ⊢ <;>
      first | (apply h2; linear_combination hij) | (apply h2; linear_combination -hij)
  obtain ⟨h, δ, log_height_linear_family, hhom, hδ, hmem⟩ := h_arg_4990 (tuple_height t) p (padic_matrix_set_transform p) (fun j => (coordinate_derivative_of_simple_root j : witt_vector_ring p)) ((relation_term_weight t) ^ 2) hinj h_lt_920 h_lt_653
  refine ⟨h, δ, log_height_linear_family, hhom, hδ.trans hcd, ?_⟩
  have h_linIndep_45 : ∀ k : Fin 2, exponent_vector 2 ((pow_four_half_size_sub_one 3 (tuple_height t)) + 1) k = (fun _ : SevenIndexConstraint (relation_term_weight t) => (pow_four_half_size_sub_one 3 (tuple_height t)) + 1) (Sum.inl k) := fun _ => rfl
  have h_loc_7355 : ev (padic_matrix_set_transform p) (exponent_vector 2 ((pow_four_half_size_sub_one 3 (tuple_height t)) + 1)) (fun i => exists_universal_support_polynomial p (fun _ : SevenIndexConstraint (relation_term_weight t) => (pow_four_half_size_sub_one 3 (tuple_height t)) + 1) (padic_matrix_set_transform p) (.inl i)) =
      rename (Ari_102.Pri_101.PolynomialElimination_2.MultivariatePolynomials_1.map_val_1 Sum.inl h_linIndep_45) :=
    Ari_102.Pri_101.PolynomialElimination_2.MultivariatePolynomials_1.eval_universal_eq_rename (p := p) (K := padic_matrix_set_transform p) (dep := fun _ : SevenIndexConstraint (relation_term_weight t) => (pow_four_half_size_sub_one 3 (tuple_height t)) + 1)
      (h_loc_2562 := exponent_vector 2 ((pow_four_half_size_sub_one 3 (tuple_height t)) + 1)) (φ := Sum.inl) h_linIndep_45
  have ho : order t = pow_four_half_size_sub_one 3 (tuple_height t) + 1 := rfl
  have h_loc_16210 : disjoint_average_norm_dist_bounds p (fun _ : SevenIndexConstraint (relation_term_weight t) => order t) (padic_matrix_set_transform p) (rename .inl h) =
      rename (Ari_102.Pri_101.PolynomialElimination_2.MultivariatePolynomials_1.map_val_1 Sum.inl h_linIndep_45) (disjoint_average_norm_dist_bounds p (exponent_vector 2 ((pow_four_half_size_sub_one 3 (tuple_height t)) + 1)) (padic_matrix_set_transform p) h) :=
    (map_val_eq (ι := AdmissiblePolynomialFamily (relation_term_weight t) × Fin 3) p (pow_four_half_size_sub_one 3 (tuple_height t)) h_linIndep_45 h).symm
  rw [h_loc_16210]
  refine Submodule.span_induction (p := fun x _ => rename (Ari_102.Pri_101.PolynomialElimination_2.MultivariatePolynomials_1.map_val_1 Sum.inl h_linIndep_45) x ∈ _)
    ?_ ?_ ?_ ?_ hmem
  · rintro _ ⟨P, hP, A, hA, rfl⟩
    rw [map_mul]
    refine Submodule.mul_mem_mul (Submodule.subset_span ?_) ?_
    · have hP1 : P ∈ weight_filtration_1 p (exponent_vector 2 ((pow_four_half_size_sub_one 3 (tuple_height t)) + 1)) (padic_matrix_set_transform p) 1 (2 * ((cross_ratios_in_subfield (pow_four_half_size_sub_one 3 (tuple_height t)) : ℝ) * ((tuple_height t) + (polynomial_size_bound_add_three 3)))) := (Submodule.mem_inf.1 hP).1
      refine ⟨?_, fun f => ?_⟩
      · refine Ari_102.Pri_101.PolynomialElimination_2.MultivariatePolynomials_1.rename_mem_weight_filtration (p := p) (K := padic_matrix_set_transform p)
          (dep := fun _ : SevenIndexConstraint (relation_term_weight t) => (pow_four_half_size_sub_one 3 (tuple_height t)) + 1) (h_loc_2562 := exponent_vector 2 ((pow_four_half_size_sub_one 3 (tuple_height t)) + 1)) (φ := Sum.inl) (ω := 1) h_linIndep_45 fun a ha => ?_
        have h1 := hP1 ha
        have h2 : (2 * ((cross_ratios_in_subfield (pow_four_half_size_sub_one 3 (tuple_height t)) : ℝ) * ((tuple_height t : ℝ) + (polynomial_size_bound_add_three 3 : ℝ)))) =
            ((polynomial_index_count (polynomial_size_bound_add_three 3) (tuple_height t) (pow_four_half_size_sub_one 3 (tuple_height t)) : ℕ) : ℝ) := by
          push_cast [polynomial_index_count]; ring
        exact h1.trans (h2.le.trans h_loc_16078)
      · have := hCE p (relation_term_weight t) (polynomial_size_bound_add_three 3) (tuple_height t) (pow_four_half_size_sub_one 3 (tuple_height t)) (residue_degree_eq_finrank_of_surjective t) f P hr1 hk hP
        rw [h_loc_7355] at this
        rw [hρ, hw, hΛ, homogeneous_pred, hμ, h_loc_24055, h_arg_5617, hE]
        exact this
    · refine Ari_102.Pri_101.PolynomialElimination_2.MultivariatePolynomials_1.rename_mem_weight_filtration (p := p) (K := padic_matrix_set_transform p)
          (dep := fun _ : SevenIndexConstraint (relation_term_weight t) => (pow_four_half_size_sub_one 3 (tuple_height t)) + 1) (h_loc_2562 := exponent_vector 2 ((pow_four_half_size_sub_one 3 (tuple_height t)) + 1)) (φ := Sum.inl) (ω := 1) h_linIndep_45 fun a ha => ?_
      have h1 := hA ha
      have h2 : (δ : ℝ) ≤ residue_degree_eq_finrank_of_surjective t := by exact_mod_cast hδ.trans hcd
      exact h1.trans h2
  · simp only [map_zero]; exact zero_mem _
  · intro x y _ _ hx hy; rw [map_add]; exact add_mem hx hy
  · intro a x _ hx; rw [map_smul]; exact Submodule.smul_mem _ a hx

end weighted_norm_dedekind_bound

theorem growth_bound_of_squarefree_specialization : weighted_norm_dedekind_bound := by
  intro hFE h_exists_155 filtered_interpolant finite_point_modification h_loc_13705 hCE h_arg_4990 F _ _ x t hx0 hx1 hsize h_loc_1568
  set r := relation_term_weight t with h_arg_1849
  set l := tuple_height t with h_arg_1600
  set m := pow_four_half_size_sub_one 3 (tuple_height t) with h_loc_5267
  set s := polynomial_size_bound_add_three 3 with h_arg_4937
  set C := arithmetic_degree_bound_4 s l m with h_arg_4861
  have rea_104 : 2 ≤ r := by simp only [h_arg_1849, relation_term_weight, marked_ideal_order]; omega
  obtain ⟨Δ, h_ne_zero_829, h_loc_8740, h_arg_1498, hlo_139⟩ := hFE F (order t) (by simp [order])
  set ν := number_field_bound_1 (order t) F with h_arg_7345
  have h_loc_9582 : 8 * ν ≤ AbcStatement_1.ht x := weighted_norm_dedekind_bound.total_degree_ge_eight hsize hlo_139
  obtain ⟨a, b, hB, hN⟩ := h_exists_155 F x Δ ν hx0 hx1 h_ne_zero_829 h_arg_1498 h_loc_9582
  set θ := AbcStatement_1.ht x + ν with h_arg_5842
  have h_loc_14099 : 4 * (r : ℝ) ≤ θ := weighted_norm_dedekind_bound.four_mul_relation_weight_le hsize hlo_139
  obtain ⟨S0, j, j', continuous_matrix_eq, differential_eq, h_arg_9277, h_arg_12701⟩ := h_loc_13705 F x Δ θ a b hB
  set o : HeightOneSpectrum (𝓞 F) → ℕ := fun v => valuation_pow_degree_le_of_total_degree_le v (exists_branched_fibers_and_pullback (j v) a b) with h_arg_12447
  set S := S0.filter (fun v => weighted_norm_dedekind_bound.reindexed_fiber_set r (o v) (valuation_pow_degree_le_of_total_degree_le v Δ)) with h_arg_6805
  set cls : HeightOneSpectrum (𝓞 F) → AdmissiblePolynomialFamily r := fun v => weighted_norm_dedekind_bound.admissible_coordinate_family r (by omega) (j v) (o v) with h_arg_10603
  set y : HeightOneSpectrum (𝓞 F) → ℕ := fun v => weighted_norm_dedekind_bound.cyclotomic_coordinate_map r (o v) with h_arg_14383
  have h_loc_3638 : ∀ f : AdmissiblePolynomialFamily r, ∃ aeval_mem_span_of_quotient_span : Fin 3 → 𝓞 F, AdmissibleIntegralTuple f Δ θ a b aeval_mem_span_of_quotient_span ∧
      (∀ v ∈ S, cls v = f → valuation_pow_degree_le_of_total_degree_le v (aeval_mem_span_of_quotient_span 0) = y v ∧ valuation_pow_degree_le_of_total_degree_le v (aeval_mem_span_of_quotient_span 2) = valuation_pow_degree_le_of_total_degree_le v Δ) ∧
      (f.2 = none → ∀ v : InfinitePlace F, r * Real.log (v (aeval_mem_span_of_quotient_span 0)) ≤ (r - 1) * θ +
        Real.log (v ((exists_branched_fibers_and_pullback f.1 a b : 𝓞 F) : F)) ∧ (r + 1) * θ - 2 * r ≤ Real.log (v (aeval_mem_span_of_quotient_span 2))) := by
    intro f
    obtain ⟨eventually_eq_of_equal_invariants, i⟩ := f
    cases i with
    | none =>
      obtain ⟨aeval_mem_span_of_quotient_span, hF, wed_100⟩ := finite_point_modification F x Δ θ a b r eventually_eq_of_equal_invariants rea_104 h_loc_14099 hB
      exact ⟨aeval_mem_span_of_quotient_span, hF, fun v _ hc => absurd (congrArg Prod.snd hc) (by simp [cls, weighted_norm_dedekind_bound.admissible_coordinate_family]), fun _ => wed_100⟩
    | some i =>
      obtain ⟨aeval_mem_span_of_quotient_span, hF, wed_100⟩ := filtered_interpolant F x Δ θ a b r (eventually_eq_of_equal_invariants, some i) (S.filter (fun v => cls v = (eventually_eq_of_equal_invariants, some i))) y hB rfl
        (fun v wed_100 => by
          obtain ⟨h_mem_1658, hc⟩ := Finset.mem_filter.1 wed_100
          obtain ⟨_, hk⟩ := Finset.mem_filter.1 h_mem_1658
          have hj : j v = eventually_eq_of_equal_invariants := congrArg Prod.fst hc
          have he : AdmissiblePolynomialFamily.e ((eventually_eq_of_equal_invariants, some i) : AdmissiblePolynomialFamily r) = weighted_norm_dedekind_bound.arithmetic_order_bound r (o v) := by
            rw [← hc]; exact weighted_norm_dedekind_bound.ramification_index_eq r rea_104 _ hk.1
          obtain ⟨h1, h2, h3⟩ := weighted_norm_dedekind_bound.cyclotomic_parameter_bounds rea_104 hk
          refine ⟨h1, h2, ?_⟩
          rw [he, ← hj]; exact h3)
      exact ⟨aeval_mem_span_of_quotient_span, hF, fun v h_mem_1658 hc => wed_100 v (Finset.mem_filter.2 ⟨h_mem_1658, hc⟩), fun h => by simp at h⟩
  choose tt hF hfin hinf using h_loc_3638
  set z : SevenIndexConstraint r → 𝓞 F := Sum.elim ![a, b] fun q => tt q.1 q.2 with h_arg_4264
  set g : AdmissiblePolynomialFamily r → ℕ := fun f => f.local_exponent_sum_sub_correction s l m with h_arg_10410
  set h_loc_13078 : InfinitePlace F → ℝ := fun v => θ - Real.log (v ((exists_branched_fibers_and_pullback (j' v) a b : 𝓞 F) : F)) with h_arg_13211
  set V : InfinitePlace F → ℝ := fun v => g ((j' v, none) : AdmissiblePolynomialFamily r) * h_loc_13078 v / r - 2 * r * C with h_arg_11849
  have h_loc_5653 : 0 ≤ ν := by linarith
  have h_le_6442 : 0 ≤ AbcStatement_1.ht x := by linarith
  have h_ne_zero_1249 : 0 ≤ θ := by linarith
  have exists_chain_preimage : ∀ w : 𝓞 F, Δ ∣ w → ring_element_condition_1 (order t) w := by
    rintro w ⟨c, rfl⟩; exact h_loc_8740 c
  have log_height_le_of_size_bound : number_field_bound_1 (order t) F ≤ θ ∧ polynomial_index_count s l m ≤ residue_degree_eq_finrank_of_surjective t ∧ ∀ q, 0 < weighted_norm_mul_le r q ∧ weighted_norm_mul_le r q ≤ residue_degree_eq_finrank_of_surjective t ∧
      ring_element_condition_1 (order t) (z q) ∧ lie_hom_of_commutator (z q) ≤ weighted_norm_mul_le r q * θ := by
    refine ⟨by linarith, (PolynomialEvaluation_8.deg_101 t).2.2.1.trans (PolynomialEvaluation_8.polynomial_degree_le_residue_bound t), fun q => ?_⟩
    obtain ⟨hw1, exists_norm_reduction⟩ := PolynomialEvaluation_8.exponent_le_sum_exponent_of_injective t q
    refine ⟨hw1, exists_norm_reduction, ?_, ?_⟩
    · rcases q with i | ⟨f, i⟩
      · fin_cases i
        · exact exists_chain_preimage _ hB.mem.1
        · exact exists_chain_preimage _ hB.mem.2.1
      · exact exists_chain_preimage _ ((hF f).1 i).2.1
    · rcases q with i | ⟨f, i⟩
      · fin_cases i
        · show lie_hom_of_commutator a ≤ ((1 : ℕ) : ℝ) * θ
          simpa using hB.le.1
        · show lie_hom_of_commutator b ≤ ((1 : ℕ) : ℝ) * θ
          have := hB.le.2 0
          simpa [exists_branched_fibers_and_pullback, coordinate_derivative_of_simple_root] using this
      · exact ((hF f).1 i).2.2
  have hrel : ∀ f : AdmissiblePolynomialFamily r, (∃ D, IsForm_1 (residue_degree_eq_finrank_of_surjective t) (weighted_norm_mul_le r) (AdmissiblePolynomialFamily.rational_shadow_estimate f) D) ∧
      aeval z (AdmissiblePolynomialFamily.rational_shadow_estimate f) = 0 := fun f => ⟨⟨_, PolynomialEvaluation_8.weighted_norm_estimate t f⟩, by
    have h := (hF f).2
    simp only [AdmissiblePolynomialFamily.rational_shadow_estimate, exists_branched_fibers_and_pullback, map_sub, map_mul, map_pow, aeval_X, map_intCast]
    show tt f 2 * (b - (coordinate_derivative_of_simple_root f.1 : 𝓞 F) * a) - tt f 0 ^ f.e * tt f 1 = 0
    simp only [exists_branched_fibers_and_pullback] at h
    rw [h, sub_self]⟩
  have hlead : ∀ f : AdmissiblePolynomialFamily r, IsForm_1 (residue_degree_eq_finrank_of_surjective t) (weighted_norm_mul_le r) (X (.inr (f, 2)) ^ C) (C * f.weighted_norm_mul_le 2) ∧
      aeval z (X (.inr (f, 2)) ^ C : MvPolynomial (SevenIndexConstraint r) ℤ) ≠ 0 ∧
      lie_hom_of_commutator (aeval z (X (.inr (f, 2)) ^ C : MvPolynomial (SevenIndexConstraint r) ℤ)) ≤ ((C * f.weighted_norm_mul_le 2 : ℕ) : ℝ) * θ := fun f => by
    refine ⟨PolynomialEvaluation_8.is_form_of_homogeneous t _ (PolynomialEvaluation_8.polynomial_degree_le_residue_bound t), ?_, ?_⟩
    · rw [map_pow, aeval_X]; exact pow_ne_zero _ ((hF f).1 2).1
    · rw [map_pow, aeval_X]
      refine (weighted_norm_dedekind_bound.commutator_height_pow_le _ _).trans ?_
      have h := ((hF f).1 2).2.2
      push_cast
      calc (C : ℝ) * lie_hom_of_commutator (z (.inr (f, 2))) ≤ C * (f.weighted_norm_mul_le 2 * θ) := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)
        _ = C * f.weighted_norm_mul_le 2 * θ := by ring
  have h_loc_5629 : ∀ f : AdmissiblePolynomialFamily r, ∀ ψ ∈ (Finset.univ : Finset Unit),
      IsForm_1 (residue_degree_eq_finrank_of_surjective t) (weighted_norm_mul_le r) (X (.inr (f, 0)) ^ g f) (g f * f.weighted_norm_mul_le 0) ∧
      lie_hom_of_commutator (aeval z (X (.inr (f, 0)) ^ g f : MvPolynomial (SevenIndexConstraint r) ℤ)) ≤ ((g f * f.weighted_norm_mul_le 0 : ℕ) : ℝ) * θ := fun f _ _ => by
    refine ⟨PolynomialEvaluation_8.is_form_of_homogeneous t _ (PolynomialEvaluation_8.height_bound_of_local_bounds t f), ?_⟩
    rw [map_pow, aeval_X]
    refine (weighted_norm_dedekind_bound.commutator_height_pow_le _ _).trans ?_
    have h := ((hF f).1 0).2.2
    push_cast
    calc (g f : ℝ) * lie_hom_of_commutator (z (.inr (f, 0))) ≤ g f * (f.weighted_norm_mul_le 0 * θ) := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)
      _ = g f * f.weighted_norm_mul_le 0 * θ := by ring
  have hfinite : ∀ v ∈ S, ∀ ψ ∈ (Finset.univ : Finset Unit),
      aeval z (X (.inr (cls v, 0)) ^ g (cls v) : MvPolynomial (SevenIndexConstraint r) ℤ) ∈ v.asIdeal ^ (g (cls v) * y v) := by
    intro v wed_100 _ _
    rw [map_pow, aeval_X]
    refine weighted_norm_dedekind_bound.mem_ideal_pow_of_le_order v ?_
    have h0 : z (.inr (cls v, 0)) ≠ 0 := ((hF (cls v)).1 0).1
    rw [weighted_norm_dedekind_bound.valuation_exponent_pow v h0]
    have h1 := (hfin (cls v) v wed_100 rfl).1
    show g (cls v) * y v ≤ g (cls v) * valuation_pow_degree_le_of_total_degree_le v (tt (cls v) 0)
    rw [h1]
  have h_loc_10944 : ∀ v : InfinitePlace F, ∀ ψ ∈ (Finset.univ : Finset Unit),
      v ((aeval z (X (.inr (((j' v, none) : AdmissiblePolynomialFamily r), 0)) ^ g (j' v, none) : MvPolynomial (SevenIndexConstraint r) ℤ) : 𝓞 F) : F) *
        Real.exp (V v + ((C * AdmissiblePolynomialFamily.weighted_norm_mul_le ((j' v, none) : AdmissiblePolynomialFamily r) 2 : ℕ) : ℝ) * θ) ≤
      v ((aeval z (X (.inr (((j' v, none) : AdmissiblePolynomialFamily r), 2)) ^ C : MvPolynomial (SevenIndexConstraint r) ℤ) : 𝓞 F) : F) *
        Real.exp (((g (j' v, none) * AdmissiblePolynomialFamily.weighted_norm_mul_le ((j' v, none) : AdmissiblePolynomialFamily r) 0 : ℕ) : ℝ) * θ) := by
    intro v _ _
    obtain ⟨h1, h2⟩ := hinf ((j' v, none) : AdmissiblePolynomialFamily r) rfl v
    have h_mem_1528 : z (.inr (((j' v, none) : AdmissiblePolynomialFamily r), 0)) ≠ 0 := ((hF _).1 0).1
    have form_nonneg_of_mem : z (.inr (((j' v, none) : AdmissiblePolynomialFamily r), 2)) ≠ 0 := ((hF _).1 2).1
    have self_adjoint_lie_projection_reindex := weighted_norm_dedekind_bound.infinite_place_pos_of_ne_zero h_mem_1528 v
    have exists_factorial_unit_bound := weighted_norm_dedekind_bound.infinite_place_pos_of_ne_zero form_nonneg_of_mem v
    have hR : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
    have exists_norm_reduction : AdmissiblePolynomialFamily.weighted_norm_mul_le ((j' v, none) : AdmissiblePolynomialFamily r) 2 = r + 1 := rfl
    have hw0 : AdmissiblePolynomialFamily.weighted_norm_mul_le ((j' v, none) : AdmissiblePolynomialFamily r) 0 = 1 := rfl
    have hb := weighted_norm_dedekind_bound.logarithmic_constraint_bound self_adjoint_lie_projection_reindex exists_factorial_unit_bound hR (Nat.cast_nonneg _) (Nat.cast_nonneg _) h1 h2 (g (j' v, none)) C rfl rfl
    rw [exists_norm_reduction, hw0, map_pow, aeval_X, map_pow, aeval_X]
    push_cast
    rw [map_pow, map_pow]
    convert hb using 3
    all_goals (try simp only [h_arg_11849, h_arg_13211])
    all_goals ring
  have h_ne_zero_1097 : ∀ v ∈ S, (cls v).e = o v ∧ y v = 1 ∨ (cls v).e = relation_term_weight t ∧ y v = o v / relation_term_weight t ∧ relation_term_weight t ^ 2 ≤ o v := by
    intro v wed_100
    have hk := (Finset.mem_filter.1 wed_100).2
    have he := weighted_norm_dedekind_bound.ramification_index_eq r rea_104 (j v) hk.1
    simp only [weighted_norm_dedekind_bound.arithmetic_order_bound] at he
    by_cases ho : o v < r ^ 2
    · left; rw [if_pos ho] at he; exact ⟨he, by simp [y, weighted_norm_dedekind_bound.cyclotomic_coordinate_map, ho]⟩
    · right; rw [if_neg ho] at he; exact ⟨he, by show weighted_norm_dedekind_bound.cyclotomic_coordinate_map r (o v) = o v / r; simp [weighted_norm_dedekind_bound.cyclotomic_coordinate_map, ho], Nat.le_of_not_lt ho⟩
  have h_le_79 : ∀ v ∈ S0, v ∉ S → o v ≤ relation_term_weight t ^ 2 * valuation_pow_degree_le_of_total_degree_le v Δ := by
    intro v wed_100 h_mem_1658
    have hnk : ¬ weighted_norm_dedekind_bound.reindexed_fiber_set r (o v) (valuation_pow_degree_le_of_total_degree_le v Δ) := fun hk => h_mem_1658 (Finset.mem_filter.2 ⟨wed_100, hk⟩)
    unfold weighted_norm_dedekind_bound.reindexed_fiber_set at hnk
    push_neg at hnk
    have hr1 : r ≤ r ^ 2 := by nlinarith
    by_cases h0 : o v = 0
    · rw [h0]; exact Nat.zero_le _
    · obtain ⟨hA, hB'⟩ := hnk (Nat.pos_of_ne_zero h0)
      by_cases ho : r ^ 2 ≤ o v
      · have h1 := hA ho
        nlinarith [Nat.mul_le_mul_right (valuation_pow_degree_le_of_total_degree_le v Δ) hr1]
      · have h2 := hB' (by omega)
        nlinarith
  have hL : 4 * lie_hom_of_commutator Δ ≤ ν := by
    have := weighted_norm_dedekind_bound.two_le_degree_exponential_bound (F := F)
    have h3 : 0 ≤ Real.log (3 * degree_exponential_bound F) := Real.log_nonneg (by linarith)
    linarith
  have hd : ∑ v : InfinitePlace F, (v.mult : ℝ) = finrank ℚ F := by exact_mod_cast InfinitePlace.sum_mult_eq
  have h_exists_126 : ∀ v, 0 ≤ h_loc_13078 v := fun v => by
    have h1 := weighted_norm_dedekind_bound.log_infinite_place_le_1 (hB.eq.2 (j' v)) v
    have h2 := hB.le.2 (j' v)
    show 0 ≤ θ - _
    linarith
  obtain ⟨hb', hg'⟩ := FinitePlaceBounds.weighted_multiplicity_bound t (Finset.filter_subset _ S0) o (fun v => valuation_pow_degree_le_of_total_degree_le v Δ) y cls paired_integrals_eq_diagonal j'
    (fun v => (v.mult : ℝ)) h_loc_13078 (fun v => weighted_norm_dedekind_bound.paired_integrals_nonneg v) (fun v => Nat.cast_nonneg _) hd h_exists_126 h_ne_zero_1097
    h_le_79 continuous_matrix_eq differential_eq h_arg_9277 h_arg_12701 hL (FinitePlaceBounds.relation_weight_le_number_field_bound t F) hsize h_loc_1568
  have hbounded : ∑ v ∈ S, ((g (cls v) * y v : ℕ) : ℝ) * paired_integrals_eq_diagonal v + ∑ v : InfinitePlace F, (v.mult : ℝ) * |V v| ≤
      finrank ℚ F * ((residue_degree_eq_finrank_of_surjective t : ℝ) ^ 3 * θ) := hb'
  have h_loc_12316 : ∀ v ∈ S, valuation_pow_degree_le_of_total_degree_le v (aeval z (X (.inr (cls v, 2)) ^ C : MvPolynomial (SevenIndexConstraint r) ℤ)) = C * valuation_pow_degree_le_of_total_degree_le v Δ := by
    intro v wed_100
    have h0 : z (.inr (cls v, 2)) ≠ 0 := ((hF (cls v)).1 2).1
    rw [map_pow, aeval_X, weighted_norm_dedekind_bound.valuation_exponent_pow v h0]
    show C * valuation_pow_degree_le_of_total_degree_le v (tt (cls v) 2) = _
    rw [(hfin (cls v) v wed_100 rfl).2]
  have weight_difference_bound : (finrank ℚ F : ℝ) * (((polynomial_index_count s l m : ℕ) + 4) * θ) ≤
      ∑ v ∈ S, (((g (cls v) * y v : ℕ) : ℝ) - valuation_pow_degree_le_of_total_degree_le v (aeval z (X (.inr (cls v, 2)) ^ C : MvPolynomial (SevenIndexConstraint r) ℤ))) *
        paired_integrals_eq_diagonal v + ∑ v : InfinitePlace F, (v.mult : ℝ) * V v := by
    refine hg'.trans_eq ?_
    congr 1
    refine Finset.sum_congr rfl fun v wed_100 => ?_
    rw [h_loc_12316 v wed_100]
  refine ⟨SeparatingFormFamily.mk θ (weighted_norm_mul_le r) z AdmissiblePolynomialFamily.rational_shadow_estimate (fun f => X (.inr (f, 2)) ^ C) (fun f => C * f.weighted_norm_mul_le 2)
      (fun f _ => X (.inr (f, 0)) ^ g f) (fun f _ => g f * f.weighted_norm_mul_le 0) (fun _ => Finset.univ) S cls
      (fun v => g (cls v) * y v) (fun v => (j' v, none)) V (polynomial_index_count s l m)
      log_height_le_of_size_bound hrel hlead h_loc_5629 hfinite h_loc_10944 hbounded weight_difference_bound, ?_, ?_, ?_⟩
  · show AbcStatement_1.ht x ≤ θ
    linarith
  · refine ⟨fun _ => rfl, ?_, fun v => hB.ge v, ?_⟩
    · show 8 * number_field_bound_1 (order t) F ≤ θ
      linarith
    · show 4 * Real.log (Ideal.absNorm (Ideal.span {a, b})) ≤ finrank ℚ F * θ
      have h0 : 0 ≤ (finrank ℚ F : ℝ) * (AbcStatement_1.ht x - 3 * ν - 4) := mul_nonneg (Nat.cast_nonneg _) (by linarith)
      nlinarith
  · exact weighted_norm_dedekind_bound.invariant_family_of_coefficient_bounds hCE h_arg_4990 _ rfl rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) rfl

end w_arith.Flat.One
