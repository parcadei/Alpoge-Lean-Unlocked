import P.ExistsJointModularModel_M34108
import P.ModularSizeMulLe_M89165

open scoped BigOperators
open Classical
noncomputable section
namespace w_arith.Flat.LieFactorIsomorphism
open MvPolynomial NumberField translated_modular_norm w_arith.AllDegreesForm_1 Module IsDedekindDomain

namespace weighted_norm_dedekind_bound
variable {F : Type} [Field F] [NumberField F]

section WittCoordinateRelations
variable {r : ℕ}

theorem ring_condition_of_prime_powers (h2 : vanishing_differential_condition_1) (hloc : has_prime_decomposition) {x : 𝓞 F} (hx : x ∈ distinguished_ideal_1 F) : ring_element_condition_1 2 x := by
  refine h2 _ x (hloc F x fun v e he _ => ?_)
  have wed_100 : Ideal.absNorm v.asIdeal ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot
  refine ⟨0, Ideal.absNorm v.asIdeal ^ (e - 1), ?_, Nat.pos_of_ne_zero (pow_ne_zero _ wed_100), ?_⟩
  · push_cast; exact Ideal.pow_mem_pow (Ideal.absNorm_mem _) _
  · rw [zero_pow (pow_ne_zero _ wed_100), sub_zero]; exact Ideal.le_of_dvd he hx

theorem translated_modular_norm_one : lie_hom_of_commutator (1 : 𝓞 F) = 0 := by
  simp [lie_hom_of_commutator, house_eq_sup']

theorem height_prod_le_add (x y : 𝓞 F) : lie_hom_of_commutator (x * y) ≤ lie_hom_of_commutator x + lie_hom_of_commutator y := (CommonFormallyEtaleHypersurfaceChart.prime_norm_bound_holds_1 F x y).1

theorem commutator_height_pow_le (x : 𝓞 F) (n : ℕ) : lie_hom_of_commutator (x ^ n) ≤ n * lie_hom_of_commutator x := by
  induction n with
  | zero => simp [translated_modular_norm_one]
  | succ n ih =>
    rw [pow_succ]; push_cast
    linarith [height_prod_le_add (x ^ n) x]

theorem product_invariant_eq_sum (s : Finset (Fin 6)) (g : Fin 6 → 𝓞 F) : lie_hom_of_commutator (∏ i ∈ s, g i) ≤ ∑ i ∈ s, lie_hom_of_commutator (g i) := by
  induction s using Finset.induction_on with
  | empty => simp [translated_modular_norm_one]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    linarith [height_prod_le_add (g i) (∏ i ∈ s, g i)]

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

theorem submodule_exponent_prod (v : HeightOneSpectrum (𝓞 F)) (s : Finset (Fin 6)) (g : Fin 6 → 𝓞 F) (hg : ∀ i, g i ≠ 0) :
    valuation_pow_degree_le_of_total_degree_le v (∏ i ∈ s, g i) = ∑ i ∈ s, valuation_pow_degree_le_of_total_degree_le v (g i) := by
  induction s using Finset.induction_on with
  | empty => simp [neighborhood_condition_prod]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, valuation_exponent_mul v (hg i) (Finset.prod_ne_zero_iff.2 fun j _ => hg j), ih]

theorem mem_ideal_pow_of_le_order (v : HeightOneSpectrum (𝓞 F)) {x : 𝓞 F} {n : ℕ} (h : n ≤ valuation_pow_degree_le_of_total_degree_le v x) : x ∈ v.asIdeal ^ n := by
  rw [← Ideal.dvd_span_singleton]; exact pow_dvd_of_le_multiplicity h

theorem exponent_ne_zero_1 (f : AdmissiblePolynomialFamily r) : f.e ≠ 0 := by
  rcases f with f | f <;> simp [AdmissiblePolynomialFamily.e]

def exists_theta_mem_mul_with_smul_identity (f : AdmissiblePolynomialFamily r) : SevenIndexConstraint r → SevenIndexConstraint r := Sum.map id fun x => (f, x.2)

theorem threshold_subspace_invariant (f : AdmissiblePolynomialFamily r) (i : Fin 5) : rename (exists_theta_mem_mul_with_smul_identity f) (f.thr_101 i) = f.thr_101 i := by
  simp [AdmissiblePolynomialFamily.thr_101, exists_theta_mem_mul_with_smul_identity]

theorem rename_first_polynomial_eq_self (f : AdmissiblePolynomialFamily r) : rename (exists_theta_mem_mul_with_smul_identity f) f.exists_level_three_translate = f.exists_level_three_translate := by
  unfold AdmissiblePolynomialFamily.exists_level_three_translate; generalize f.valuation_comparison_of_linear_forms = j; fin_cases j <;> simp [exists_theta_mem_mul_with_smul_identity]

theorem rename_snd_eq_self (f : AdmissiblePolynomialFamily r) : rename (exists_theta_mem_mul_with_smul_identity f) f.snd = f.snd := by
  unfold AdmissiblePolynomialFamily.snd; generalize f.valuation_comparison_of_linear_forms = j; fin_cases j <;> simp [exists_theta_mem_mul_with_smul_identity]

theorem rename_second_polynomial_eq_self (f : AdmissiblePolynomialFamily r) : rename (exists_theta_mem_mul_with_smul_identity f) f.exists_adjoin_coeffs_of_valuation_cover = f.exists_adjoin_coeffs_of_valuation_cover := by
  unfold AdmissiblePolynomialFamily.exists_adjoin_coeffs_of_valuation_cover; split_ifs <;> simp [threshold_subspace_invariant]

theorem rename_top_eq_self (f : AdmissiblePolynomialFamily r) : rename (exists_theta_mem_mul_with_smul_identity f) f.top = f.top := by
  unfold AdmissiblePolynomialFamily.top; split_ifs <;> simp [threshold_subspace_invariant, rename_first_polynomial_eq_self, rename_snd_eq_self]

theorem rename_shadow (f : AdmissiblePolynomialFamily r) : rename (exists_theta_mem_mul_with_smul_identity f) f.rational_shadow_estimate = f.rational_shadow_estimate := by
  simp [AdmissiblePolynomialFamily.rational_shadow_estimate, threshold_subspace_invariant, rename_top_eq_self, rename_second_polynomial_eq_self, rename_snd_eq_self]

theorem rename_gram_form (f : AdmissiblePolynomialFamily r) (s : Fin 6) : rename (exists_theta_mem_mul_with_smul_identity f) (f.gram_form_eq_quadratic_of_sum s) = f.gram_form_eq_quadratic_of_sum s := by
  fin_cases s <;> simp [AdmissiblePolynomialFamily.gram_form_eq_quadratic_of_sum, threshold_subspace_invariant, rename_top_eq_self, rename_first_polynomial_eq_self, rename_snd_eq_self]

theorem rename_lead_eq_self (f : AdmissiblePolynomialFamily r) : rename (exists_theta_mem_mul_with_smul_identity f) f.lead = f.lead := by
  simp [AdmissiblePolynomialFamily.lead, threshold_subspace_invariant, rename_top_eq_self, rename_second_polynomial_eq_self]


theorem modular_model_pos (r : ℕ) (hr : 1 ≤ r) : 0 < exists_joint_modular_model r := by unfold exists_joint_modular_model; omega

theorem gram_form_of_unit_bounds (r : ℕ) (hr : 1 ≤ r) : 50 * exists_joint_modular_model r * iterated_square_bound r ≤ arithmetic_degree_bound_2 r := by
  unfold arithmetic_degree_bound_2
  have h1 : 50 ≤ exists_joint_modular_model r * iterated_square_bound r := by
    unfold exists_joint_modular_model iterated_square_bound; nlinarith [Nat.one_le_pow 3 (r + 1) (by omega)]
  calc 50 * exists_joint_modular_model r * iterated_square_bound r = 50 * (exists_joint_modular_model r * iterated_square_bound r) := by ring
    _ ≤ (exists_joint_modular_model r * iterated_square_bound r + 1) ^ 2 := by nlinarith
    _ ≤ (exists_joint_modular_model r * iterated_square_bound r + 1) ^ 6 := Nat.pow_le_pow_right (by omega) (by norm_num)

theorem joint_modular_model_le (r : ℕ) (hr : 1 ≤ r) : exists_joint_modular_model r * iterated_square_bound r + 1 ≤ arithmetic_degree_bound_2 r := by
  unfold arithmetic_degree_bound_2; exact Nat.le_self_pow (by norm_num) _

theorem sixth_power_dyadic_bound (r : ℕ) (hr : 1 ≤ r) : 250000 * r + 1 ≤ arithmetic_degree_bound_2 r := by
  have := joint_modular_model_le r hr
  have h_loc_9582 : 8 ≤ iterated_square_bound r := by unfold iterated_square_bound; nlinarith [Nat.one_le_pow 3 (r + 1) (by omega)]
  unfold exists_joint_modular_model at this; nlinarith

theorem witt_level_representation_bound (r : ℕ) (hr : 1 ≤ r) : 3 * exists_joint_modular_model r * iterated_square_bound r + 12 ≤ arithmetic_degree_bound_2 r := by
  unfold arithmetic_degree_bound_2
  have h1 : 50 ≤ exists_joint_modular_model r * iterated_square_bound r := by
    unfold exists_joint_modular_model iterated_square_bound; nlinarith [Nat.one_le_pow 3 (r + 1) (by omega)]
  calc 3 * exists_joint_modular_model r * iterated_square_bound r + 12 = 3 * (exists_joint_modular_model r * iterated_square_bound r) + 12 := by ring
    _ ≤ (exists_joint_modular_model r * iterated_square_bound r + 1) ^ 2 := by nlinarith
    _ ≤ (exists_joint_modular_model r * iterated_square_bound r + 1) ^ 6 := Nat.pow_le_pow_right (by omega) (by norm_num)

theorem linear_count_le_log_cube (r : ℕ) (hr : 1 ≤ r) (f : AdmissiblePolynomialFamily r) : f.e < arithmetic_degree_bound_2 r := by
  have hD : r ^ 2 ≤ exists_joint_modular_model r * iterated_square_bound r := by
    unfold exists_joint_modular_model iterated_square_bound; nlinarith [Nat.one_le_pow 3 (r + 1) (by omega)]
  have := joint_modular_model_le r hr
  have he : f.e ≤ r ^ 2 := by
    rcases f with ⟨_, _, i, _⟩ | j
    · simp only [AdmissiblePolynomialFamily.e, Sum.elim_inl]; exact i.isLt
    · simp only [AdmissiblePolynomialFamily.e, Sum.elim_inr]; exact Nat.one_le_pow _ _ (by omega)
  omega
end WittCoordinateRelations

def top (a b : 𝓞 F) (v : HeightOneSpectrum (𝓞 F)) : Fin 3 :=
  (Finset.univ.exists_max_image (fun i => valuation_pow_degree_le_of_total_degree_le v (![a, b, a + b] i)) Finset.univ_nonempty).choose

theorem valuation_exponent_le_top (a b : 𝓞 F) (v : HeightOneSpectrum (𝓞 F)) (i : Fin 3) :
    valuation_pow_degree_le_of_total_degree_le v (![a, b, a + b] i) ≤ valuation_pow_degree_le_of_total_degree_le v (![a, b, a + b] (top a b v)) :=
  (Finset.univ.exists_max_image (fun i => valuation_pow_degree_le_of_total_degree_le v (![a, b, a + b] i)) Finset.univ_nonempty).choose_spec.2 i
    (Finset.mem_univ i)

def low (a b : 𝓞 F) (v : InfinitePlace F) : Fin 3 :=
  (Finset.univ.exists_min_image (fun i => v ((![a, b, a + b] i : 𝓞 F) : F)) Finset.univ_nonempty).choose

theorem mul_lower_le_error (a b : 𝓞 F) (v : InfinitePlace F) (i : Fin 3) :
    v ((![a, b, a + b] (low a b v) : 𝓞 F) : F) ≤ v ((![a, b, a + b] i : 𝓞 F) : F) :=
  (Finset.univ.exists_min_image (fun i => v ((![a, b, a + b] i : 𝓞 F) : F)) Finset.univ_nonempty).choose_spec.2 i
    (Finset.mem_univ i)

def exists_large_parameter_threshold (a b : 𝓞 F) (v : HeightOneSpectrum (𝓞 F)) : ℕ :=
  valuation_pow_degree_le_of_total_degree_le v (![a, b, a + b] (top a b v)) - valuation_pow_degree_le_of_total_degree_le v (![b, a, a] (top a b v))

theorem valuation_snd_le_of_mem_span (a b : 𝓞 F) (v : HeightOneSpectrum (𝓞 F)) (j : Fin 3) :
    ∃ i, ![b, a, a] j = ![a, b, a + b] i := by
  fin_cases j
  · exact ⟨1, rfl⟩
  · exact ⟨0, rfl⟩
  · exact ⟨0, rfl⟩

theorem order_top_eq_add (a b : 𝓞 F) (v : HeightOneSpectrum (𝓞 F)) :
    valuation_pow_degree_le_of_total_degree_le v (![a, b, a + b] (top a b v)) = valuation_pow_degree_le_of_total_degree_le v (![b, a, a] (top a b v)) + exists_large_parameter_threshold a b v := by
  obtain ⟨i, hi⟩ := valuation_snd_le_of_mem_span a b v (top a b v)
  have := valuation_exponent_le_top a b v i
  rw [← hi] at this
  unfold exists_large_parameter_threshold
  omega

def finite_place_sum_bound (a b : 𝓞 F) (h : a * b * (a + b) ≠ 0) : Finset (HeightOneSpectrum (𝓞 F)) :=
  (Ideal.finite_factors (I := Ideal.span {a * b * (a + b)}) (by simpa using h)).toFinset

theorem mem_bad_places_iff (a b : 𝓞 F) (h : a * b * (a + b) ≠ 0) (v : HeightOneSpectrum (𝓞 F)) :
    v ∈ finite_place_sum_bound a b h ↔ a * b * (a + b) ∈ v.asIdeal := by
  simp [finite_place_sum_bound, Ideal.dvd_span_singleton]


theorem height_radical_estimate (r d ht θ logarithmicRadical_1 field_height_constant stabilizer_lift_compatibility AnalyticLieAlgebra SL h_loc_2498 h_arg_1589 h_arg_11302 P : ℝ) (hr : 10 ≤ r) (hd : 0 < d) (hθ : θ ≤ 500 * ht)
    (h_loc_19600 : 40 * r ^ 2 ≤ ht) (hineq : logarithmicRadical_1 + (1 + 2 / r) * field_height_constant ≤ (1 / 2 - 4 / r) * ht) (hSM : 0 ≤ stabilizer_lift_compatibility) (hP : 0 ≤ P)
    (hL : r * SL ≤ r * h_arg_1589 + (r + 2) * h_arg_11302 + stabilizer_lift_compatibility) (stable_subspace_of_commuting_span : h_arg_1589 ≤ d * logarithmicRadical_1) (hδ : h_arg_11302 ≤ d * field_height_constant)
    (hX : d * (θ - ht - 4) ≤ AnalyticLieAlgebra) (hM : d * (3 * ht - 8) ≤ stabilizer_lift_compatibility + P) (hN : h_loc_2498 + P ≤ d * (3 * θ)) :
    d * ((250000 * r + 1 + 4) * θ) ≤ 100000 * r * stabilizer_lift_compatibility + (250000 * r - 1 / 2) * AnalyticLieAlgebra - (100000 * r + 3) * SL -
      6 * h_loc_2498 + (100000 * r - 100003) * P - (600000 * r ^ 2 + 20 * r) * d := by
  have hr0 : 0 < r := by linarith
  have h_loc_24613 : r * logarithmicRadical_1 + (r + 2) * field_height_constant ≤ (r / 2 - 4) * ht := by
    have := mul_le_mul_of_nonneg_left hineq hr0.le
    have e1 : r * (logarithmicRadical_1 + (1 + 2 / r) * field_height_constant) = r * logarithmicRadical_1 + (r + 2) * field_height_constant := by field_simp; try ring
    have e2 : r * ((1 / 2 - 4 / r) * ht) = (r / 2 - 4) * ht := by field_simp; try ring
    linarith
  have hL2 : r * SL ≤ d * ((r / 2 - 4) * ht) + stabilizer_lift_compatibility := by
    have h1 : r * h_arg_1589 ≤ r * (d * logarithmicRadical_1) := mul_le_mul_of_nonneg_left stable_subspace_of_commuting_span hr0.le
    have h2 : (r + 2) * h_arg_11302 ≤ (r + 2) * (d * field_height_constant) := mul_le_mul_of_nonneg_left hδ (by linarith)
    have h3 : d * (r * logarithmicRadical_1 + (r + 2) * field_height_constant) ≤ d * ((r / 2 - 4) * ht) := mul_le_mul_of_nonneg_left h_loc_24613 hd.le
    ring_nf at h1 h2 h3 hL ⊢
    linarith
  have h_le_6442 : 0 ≤ ht := by nlinarith [sq_nonneg r]
  suffices h : r * (d * ((250000 * r + 1 + 4) * θ)) ≤ r * (100000 * r * stabilizer_lift_compatibility + (250000 * r - 1 / 2) * AnalyticLieAlgebra -
      (100000 * r + 3) * SL - 6 * h_loc_2498 + (100000 * r - 100003) * P - (600000 * r ^ 2 + 20 * r) * d) from
    le_of_mul_le_mul_left h hr0
  have c0 : 0 ≤ 100000 * r ^ 2 - 100003 * r := by nlinarith
  have shifted_commutator_sandwich_eq_zero : (100000 * r ^ 2 - 100003 * r) * (d * (3 * ht - 8)) ≤ (100000 * r ^ 2 - 100003 * r) * (stabilizer_lift_compatibility + P) :=
    mul_le_mul_of_nonneg_left hM c0
  have mul_106 : r * (250000 * r - 1 / 2) * (d * (θ - ht - 4)) ≤ r * (250000 * r - 1 / 2) * AnalyticLieAlgebra :=
    mul_le_mul_of_nonneg_left hX (by nlinarith)
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : (100000 * r + 3) * (r * SL) ≤ (100000 * r + 3) * (d * ((r / 2 - 4) * ht) + stabilizer_lift_compatibility) :=
    mul_le_mul_of_nonneg_left hL2 (by linarith)
  have scaled_product_le_scaled_sq : 6 * r * (h_loc_2498 + P) ≤ 6 * r * (d * (3 * θ)) := mul_le_mul_of_nonneg_left hN (by linarith)
  have connected_invariant_open_comparison : 0 ≤ (3 * r - 3) * stabilizer_lift_compatibility := mul_nonneg (by linarith) hSM
  have card_orthogonal_set_le : 0 ≤ 6 * r * P := by positivity
  have differential_generating_system_seven : d * ((47 / 2) * r * θ) ≤ d * ((47 / 2) * r * (500 * ht)) := by
    apply mul_le_mul_of_nonneg_left _ hd.le; nlinarith
  have differential_generating_system_2 : d * (88240 * r * (40 * r ^ 2)) ≤ d * (88240 * r * ht) := by
    apply mul_le_mul_of_nonneg_left _ hd.le; nlinarith
  have differential_generating_system : d * (1800020 * r ^ 2) ≤ d * (2929600 * r ^ 3) := by
    apply mul_le_mul_of_nonneg_left _ hd.le; nlinarith
  have differential_generating_system_1 : 0 ≤ d * (800026 * r + 12 * ht) := by positivity
  ring_nf at shifted_commutator_sandwich_eq_zero mul_106 ad_mul_vec_eq_inclusion_mul_ad_mul_projection scaled_product_le_scaled_sq connected_invariant_open_comparison card_orthogonal_set_le differential_generating_system_seven differential_generating_system_2 differential_generating_system differential_generating_system_1 ⊢
  linarith

end weighted_norm_dedekind_bound
end w_arith.Flat.LieFactorIsomorphism
