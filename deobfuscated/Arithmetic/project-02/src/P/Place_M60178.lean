import P.MemIffSupportWeightLe_M28137
import P.ExistsThetaMemMulWithSmulIdentity_M80493

open scoped BigOperators
open Classical
noncomputable section
namespace w_arith.Flat.LieFactorIsomorphism
open MvPolynomial NumberField translated_modular_norm w_arith.AllDegreesForm_1 Module IsDedekindDomain

namespace weighted_norm_dedekind_bound
variable {F : Type} [Field F] [NumberField F]

section Choice
variable {r : ℕ} (hcc : archimedean_bound_4) (hr : 2 ≤ r)

def exists_multiple_of_eigenvalue_mem (a b : 𝓞 F) (v : HeightOneSpectrum (𝓞 F)) : AdmissiblePolynomialFamily r :=
  (hcc r (exists_large_parameter_threshold a b v) (finite_place_norm_1 v) (top a b v) hr).choose

def integer_constraint_entry (a b : 𝓞 F) (v : HeightOneSpectrum (𝓞 F)) : ℕ :=
  (hcc r (exists_large_parameter_threshold a b v) (finite_place_norm_1 v) (top a b v) hr).choose_spec.choose

theorem matrix_bound_of_scale_bounds (a b : 𝓞 F) (v : HeightOneSpectrum (𝓞 F)) :
    (exists_multiple_of_eigenvalue_mem hcc hr a b v).valuation_comparison_of_linear_forms = top a b v ∧ AuxiliarySizeBounds (exists_multiple_of_eigenvalue_mem hcc hr a b v) (exists_large_parameter_threshold a b v) (finite_place_norm_1 v) (integer_constraint_entry hcc hr a b v) ∧
      r * local_log_height (exists_multiple_of_eigenvalue_mem hcc hr a b v) (exists_large_parameter_threshold a b v) (finite_place_norm_1 v) (integer_constraint_entry hcc hr a b v) ≤
        r * min (exists_large_parameter_threshold a b v) 1 + (r + 2) * finite_place_norm_1 v + exists_large_parameter_threshold a b v :=
  (hcc r (exists_large_parameter_threshold a b v) (finite_place_norm_1 v) (top a b v) hr).choose_spec.choose_spec

def local_pair_order (a b : 𝓞 F) (v : HeightOneSpectrum (𝓞 F)) : ℕ :=
  local_log_height (exists_multiple_of_eigenvalue_mem hcc hr a b v) (exists_large_parameter_threshold a b v) (finite_place_norm_1 v) (integer_constraint_entry hcc hr a b v)

def Num_100 (θ : ℝ) (a b : 𝓞 F) (S : Finset (HeightOneSpectrum (𝓞 F))) (f : AdmissiblePolynomialFamily r) (t : Fin 5 → 𝓞 F) : Prop :=
  AdmissibleIntegralTuple f θ a b t ∧
  (∀ v ∈ S, exists_multiple_of_eigenvalue_mem hcc hr a b v = f →
    f.WeightedOrderConstraints (local_height_term_2 f a b t v) (local_height_term_2 f a b t v 0 + local_height_term_2 f a b t v 1 - local_pair_order hcc hr a b v) ∧
    ∑ s, local_height_term_2 f a b t v s ≤ 6 * valuation_pow_degree_le_of_total_degree_le v (a * b * (a + b)) + 3 * local_pair_order hcc hr a b v) ∧
  ∀ v : InfinitePlace F, f = .inr (low a b v) →
    f.WeightedOrderConstraints (archimedean_form_value f θ a b t v)
      (archimedean_form_value f θ a b t v 0 + archimedean_form_value f θ a b t v 1 - (archimedean_form_value f θ a b t v 0 / r + 6 * r)) ∧
    ∑ s, archimedean_form_value f θ a b t v s ≤ 3 * archimedean_form_value f θ a b t v 0 + 20 * r

theorem weighted_finset_estimate (hfin : dedekind_number_field_extension_condition) (hinf : dedekind_ring_condition_1) {x : F} {θ : ℝ} {a b : 𝓞 F} (hb : TrivialPolynomialReduction x θ a b)
    (hθ : 4 * r ≤ θ) (S : Finset (HeightOneSpectrum (𝓞 F))) (hS : ∀ v, v ∈ S ↔ a * b * (a + b) ∈ v.asIdeal)
    (f : AdmissiblePolynomialFamily r) : ∃ t, Num_100 hcc hr θ a b S f t := by
  rcases f with pair_eq_code_of_equality | j
  · obtain ⟨t, hF, ht⟩ := hfin F x θ a b r (.inl pair_eq_code_of_equality) (S.filter fun v => exists_multiple_of_eigenvalue_mem hcc hr a b v = .inl pair_eq_code_of_equality) (exists_large_parameter_threshold a b)
      (integer_constraint_entry hcc hr a b) hb (by simp) (by
        intro v wed_100
        obtain ⟨wed_100, hc⟩ := Finset.mem_filter.1 wed_100
        obtain ⟨hfr, h_loc_8030, -⟩ := matrix_bound_of_scale_bounds hcc hr a b v
        rw [hc] at hfr h_loc_8030
        refine ⟨(hS v).1 wed_100, ?_, h_loc_8030⟩
        rw [hfr]
        exact order_top_eq_add a b v)
    refine ⟨t, hF, fun v wed_100 hc => ?_, fun v h => absurd h (by simp)⟩
    unfold local_pair_order
    rw [hc]
    exact ht v (Finset.mem_filter.2 ⟨wed_100, hc⟩)
  · obtain ⟨t, hF, ht⟩ := hinf F x θ a b r j hr hθ hb
    refine ⟨t, hF, fun v _ hc => ?_, fun v h => ?_⟩
    · have := (matrix_bound_of_scale_bounds hcc hr a b v).2.1.1
      rw [hc] at this
      simp at this
    · obtain rfl : j = low a b v := Sum.inr_injective h
      have := ht v (mul_lower_le_error a b v)
      exact ⟨this.1, this.2.2⟩

end Choice

section Cover
variable {r : ℕ} (hcc : archimedean_bound_4) (hr : 2 ≤ r) (θ : ℝ) (a b : 𝓞 F) (S : Finset (HeightOneSpectrum (𝓞 F)))
  (t : AdmissiblePolynomialFamily r → Fin 5 → 𝓞 F)

def exi_109 : SevenIndexConstraint r → 𝓞 F := Sum.elim ![a, b] fun x => t x.1 x.2

theorem eval_generic_point_eq_quotient (f : AdmissiblePolynomialFamily r) {g : MvPolynomial (SevenIndexConstraint r) ℤ} (hg : rename (exists_theta_mem_mul_with_smul_identity f) g = g) :
    aeval (exi_109 a b t) g = aeval (combined_theta_values a b (t f)) g := by
  have : combined_theta_values a b (t f) = exi_109 a b t ∘ exists_theta_mem_mul_with_smul_identity f := by
    funext l; rcases l with i | ⟨g, i⟩ <;> rfl
  rw [this, ← aeval_rename, hg]

theorem theta_eval_ne_zero {f : AdmissiblePolynomialFamily r} (hF : AdmissibleIntegralTuple f θ a b (t f)) : aeval (combined_theta_values a b (t f)) f.exists_adjoin_coeffs_of_valuation_cover ≠ 0 := by
  unfold AdmissiblePolynomialFamily.exists_adjoin_coeffs_of_valuation_cover
  split_ifs with hs
  · intro h0
    have hn := (hF.form 5).1
    have hL := (hF.form 2).1
    have := hF.rel
    simp only [AdmissiblePolynomialFamily.rational_shadow_estimate, AdmissiblePolynomialFamily.exists_adjoin_coeffs_of_valuation_cover, if_pos hs, map_sub, map_mul, map_pow] at this
    rw [h0, zero_mul, mul_zero, zero_pow (exponent_ne_zero_1 f), mul_zero, sub_zero] at this
    exact pow_ne_zero _ (mul_ne_zero hn hL) this
  · simp

theorem coeff_top_second_var_ne_zero {f : AdmissiblePolynomialFamily r} (hF : AdmissibleIntegralTuple f θ a b (t f)) : aeval (exi_109 a b t) f.lead ≠ 0 := by
  rw [eval_generic_point_eq_quotient a b t f (rename_lead_eq_self f)]
  simp only [AdmissiblePolynomialFamily.lead, map_mul, map_pow]
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (theta_eval_ne_zero θ a b t hF)) (pow_ne_zero _ (hF.form 5).1))
    (pow_ne_zero _ (hF.form 2).1)

theorem leading_term_bound {f : AdmissiblePolynomialFamily r} (hF : AdmissibleIntegralTuple f θ a b (t f)) (hθ : 0 ≤ θ) :
    lie_hom_of_commutator (aeval (exi_109 a b t) f.lead) ≤ f.weighted_norm_degree_bound * θ := by
  rw [eval_generic_point_eq_quotient a b t f (rename_lead_eq_self f)]
  simp only [AdmissiblePolynomialFamily.lead, map_mul, map_pow]
  have hu : lie_hom_of_commutator (aeval (combined_theta_values a b (t f)) f.exists_adjoin_coeffs_of_valuation_cover) ≤ (if f.shift then 7 else 0) * θ := by
    unfold AdmissiblePolynomialFamily.exists_adjoin_coeffs_of_valuation_cover
    split_ifs with hs
    · have := (hF.flat.2 3).2
      have h7 : f.weighted_norm_mul_le 3 = 7 := by rcases f with f | f <;> rfl
      simpa [AdmissiblePolynomialFamily.thr_101, combined_theta_values, h7] using this
    · simp [translated_modular_norm_one]
  have hn := (hF.form 5).2
  have hL := (hF.form 2).2
  have h1 := height_prod_le_add (aeval (combined_theta_values a b (t f)) f.exists_adjoin_coeffs_of_valuation_cover ^ 2 * aeval (combined_theta_values a b (t f)) (f.thr_101 2) ^ f.e)
    (aeval (combined_theta_values a b (t f)) f.top ^ (f.e - 1))
  have h2 := height_prod_le_add (aeval (combined_theta_values a b (t f)) f.exists_adjoin_coeffs_of_valuation_cover ^ 2) (aeval (combined_theta_values a b (t f)) (f.thr_101 2) ^ f.e)
  have h3 := commutator_height_pow_le (aeval (combined_theta_values a b (t f)) f.exists_adjoin_coeffs_of_valuation_cover) 2
  have h4 := commutator_height_pow_le (aeval (combined_theta_values a b (t f)) (f.thr_101 2)) f.e
  have h5 := commutator_height_pow_le (aeval (combined_theta_values a b (t f)) f.top) (f.e - 1)
  have integral_polynomial_hypothesis_of_aux_conditions : f.gram_form_eq_quadratic_of_sum 5 = f.thr_101 2 := rfl
  have e2 : f.gram_form_eq_quadratic_of_sum 2 = f.top := rfl
  have h_le_6298 : f.coordinate_growth_bound 5 = f.weighted_norm_mul_le 2 := rfl
  rw [integral_polynomial_hypothesis_of_aux_conditions, h_le_6298] at hn
  rw [e2] at hL
  have h_loc_20566 : (f.weighted_norm_degree_bound : ℝ) = (if f.shift then 14 else 0) + f.e * f.weighted_norm_mul_le 2 + ((f.e - 1 : ℕ) : ℝ) * f.coordinate_growth_bound 2 := by
    unfold AdmissiblePolynomialFamily.weighted_norm_degree_bound; split_ifs <;> push_cast <;> ring
  rw [h_loc_20566]
  have : ((if f.shift then 7 else 0 : ℝ)) * 2 = (if f.shift then 14 else 0) := by split_ifs <;> norm_num
  have hn' : (f.e : ℝ) * lie_hom_of_commutator (aeval (combined_theta_values a b (t f)) (f.thr_101 2)) ≤ f.e * (f.weighted_norm_mul_le 2 * θ) :=
    mul_le_mul_of_nonneg_left hn (by positivity)
  have hL' : ((f.e - 1 : ℕ) : ℝ) * lie_hom_of_commutator (aeval (combined_theta_values a b (t f)) f.top) ≤ ((f.e - 1 : ℕ) : ℝ) * (f.coordinate_growth_bound 2 * θ) :=
    mul_le_mul_of_nonneg_left hL (by positivity)
  push_cast at h3
  nlinarith

variable (F) in
abbrev Place_1 : Type := HeightOneSpectrum (𝓞 F) ⊕ InfinitePlace F

def exists_bounded_normalizing_exponent (f : AdmissiblePolynomialFamily r) : Place_1 F → Fin 6 → ℝ := Sum.elim (local_height_term_2 f a b (t f)) (archimedean_form_value f θ a b (t f))

def local_exponent_sum_sub_correction (f : AdmissiblePolynomialFamily r) : Place_1 F → ℝ
  | .inl v => exists_bounded_normalizing_exponent θ a b t f (.inl v) 0 + exists_bounded_normalizing_exponent θ a b t f (.inl v) 1 - local_pair_order hcc hr a b v
  | .inr v => exists_bounded_normalizing_exponent θ a b t f (.inr v) 0 + exists_bounded_normalizing_exponent θ a b t f (.inr v) 1 - (exists_bounded_normalizing_exponent θ a b t f (.inr v) 0 / r + 6 * r)

def fiber_index_relation (f : AdmissiblePolynomialFamily r) : Place_1 F → Prop
  | .inl v => v ∈ S ∧ exists_multiple_of_eigenvalue_mem hcc hr a b v = f
  | .inr v => f = .inr (low a b v)

def local_family_weight (f : AdmissiblePolynomialFamily r) (w : Place_1 F) : ℝ :=
  exists_joint_modular_model r * (f.six_coordinate_weight (exists_bounded_normalizing_exponent θ a b t f w) + local_exponent_sum_sub_correction hcc hr θ a b t f w +
    (1 / 2 - 1 / (2 * exists_joint_modular_model r)) * exists_bounded_normalizing_exponent θ a b t f w 1) - ∑ s, exists_bounded_normalizing_exponent θ a b t f w s

def use (f : AdmissiblePolynomialFamily r) : Finset (Fin 6 → Fin (exists_joint_modular_model r * iterated_square_bound r + 1)) :=
  Finset.univ.filter fun ψ => ∀ w, fiber_index_relation hcc hr a b S f w → local_family_weight hcc hr θ a b t f w ≤ ∑ s, (ψ s : ℕ) * exists_bounded_normalizing_exponent θ a b t f w s

def up (v : HeightOneSpectrum (𝓞 F)) : ℕ := ⌈local_family_weight hcc hr θ a b t (exists_multiple_of_eigenvalue_mem hcc hr a b v) (.inl v)⌉₊

def etale_solution_of_coarsening (v : InfinitePlace F) : ℝ :=
  local_family_weight hcc hr θ a b t (.inr (low a b v)) (.inr v) -
    exists_joint_modular_model r * AdmissiblePolynomialFamily.six_coordinate_weight (Sum.inr (low a b v) : AdmissiblePolynomialFamily r) (exists_bounded_normalizing_exponent θ a b t (.inr (low a b v)) (.inr v))

theorem coordinate_values_eq_triple (f : AdmissiblePolynomialFamily r) : aeval (combined_theta_values a b (t f)) f.exists_level_three_translate = ![a, b, a + b] f.valuation_comparison_of_linear_forms := by
  unfold AdmissiblePolynomialFamily.exists_level_three_translate; generalize f.valuation_comparison_of_linear_forms = j; fin_cases j <;> simp [combined_theta_values]

theorem eval_combined_theta_values (f : AdmissiblePolynomialFamily r) : aeval (combined_theta_values a b (t f)) f.snd = ![b, a, a] f.valuation_comparison_of_linear_forms := by
  unfold AdmissiblePolynomialFamily.snd; generalize f.valuation_comparison_of_linear_forms = j; fin_cases j <;> simp [combined_theta_values]

theorem combined_theta_relation_vanishes {f : AdmissiblePolynomialFamily r} (hF : AdmissibleIntegralTuple f θ a b (t f)) (v : HeightOneSpectrum (𝓞 F)) {G : ℝ}
    (hG : f.WeightedOrderConstraints (local_height_term_2 f a b (t f) v) G) : valuation_pow_degree_le_of_total_degree_le v (aeval (combined_theta_values a b (t f)) f.exists_adjoin_coeffs_of_valuation_cover) = 0 := by
  have hu := theta_eval_ne_zero θ a b t hF
  unfold AdmissiblePolynomialFamily.exists_adjoin_coeffs_of_valuation_cover at hu ⊢
  split_ifs with hs
  · rw [if_pos hs] at hu
    have eva_108 : ∀ s, aeval (combined_theta_values a b (t f)) (f.gram_form_eq_quadratic_of_sum s) ≠ 0 := fun s => (hF.form s).1
    have hrel := hF.rel
    simp only [AdmissiblePolynomialFamily.rational_shadow_estimate, AdmissiblePolynomialFamily.exists_adjoin_coeffs_of_valuation_cover, if_pos hs, map_sub, map_mul, map_pow, sub_eq_zero] at hrel
    have h5 : aeval (combined_theta_values a b (t f)) (f.thr_101 2) ≠ 0 := eva_108 5
    have h2 : aeval (combined_theta_values a b (t f)) f.top ≠ 0 := eva_108 2
    have h3 : aeval (combined_theta_values a b (t f)) (f.thr_101 0) ≠ 0 := eva_108 3
    have h4 : aeval (combined_theta_values a b (t f)) (f.thr_101 1) ≠ 0 := eva_108 4
    have h1 : aeval (combined_theta_values a b (t f)) f.snd ≠ 0 := eva_108 1
    have := congrArg (valuation_pow_degree_le_of_total_degree_le v) hrel
    rw [valuation_exponent_pow v (mul_ne_zero h5 h2), valuation_exponent_mul v h5 h2,
      valuation_exponent_mul v (pow_ne_zero _ h3) (pow_ne_zero _ (mul_ne_zero h4 (mul_ne_zero hu h1))), valuation_exponent_pow v h3,
      valuation_exponent_pow v (mul_ne_zero h4 (mul_ne_zero hu h1)), valuation_exponent_mul v h4 (mul_ne_zero hu h1), valuation_exponent_mul v hu h1] at this
    have hr := hG.rel
    have e : (f.e : ℝ) * valuation_pow_degree_le_of_total_degree_le v (aeval (combined_theta_values a b (t f)) (f.thr_101 3)) = 0 := by
      have := congrArg (fun n : ℕ => (n : ℝ)) this
      simp only [Nat.cast_add, Nat.cast_mul] at this
      simp only [local_height_term_2] at hr
      have integral_polynomial_hypothesis_of_aux_conditions : f.gram_form_eq_quadratic_of_sum 5 = f.thr_101 2 := rfl
      have e2 : f.gram_form_eq_quadratic_of_sum 2 = f.top := rfl
      have spe_100 : f.gram_form_eq_quadratic_of_sum 3 = f.thr_101 0 := rfl
      have finite_prime_condition_of_max_valuation_diff : f.gram_form_eq_quadratic_of_sum 4 = f.thr_101 1 := rfl
      have e1 : f.gram_form_eq_quadratic_of_sum 1 = f.snd := rfl
      rw [integral_polynomial_hypothesis_of_aux_conditions, e2, spe_100, finite_prime_condition_of_max_valuation_diff, e1] at hr
      linear_combination hr - this
    have he : (f.e : ℝ) ≠ 0 := by exact_mod_cast exponent_ne_zero_1 f
    exact_mod_cast (mul_eq_zero.1 e).resolve_left he
  · simp [neighborhood_condition_prod]

theorem log_lead_pow_eq_mul {f : AdmissiblePolynomialFamily r} (hF : AdmissibleIntegralTuple f θ a b (t f)) (v : HeightOneSpectrum (𝓞 F)) {G : ℝ}
    (hG : f.WeightedOrderConstraints (local_height_term_2 f a b (t f) v) G) :
    (valuation_pow_degree_le_of_total_degree_le v (aeval (exi_109 a b t) (f.lead ^ exists_joint_modular_model r)) : ℝ) = exists_joint_modular_model r * f.six_coordinate_weight (local_height_term_2 f a b (t f) v) := by
  have hu := theta_eval_ne_zero θ a b t hF
  have h5 : aeval (combined_theta_values a b (t f)) (f.thr_101 2) ≠ 0 := (hF.form 5).1
  have h2 : aeval (combined_theta_values a b (t f)) f.top ≠ 0 := (hF.form 2).1
  rw [map_pow, eval_generic_point_eq_quotient a b t f (rename_lead_eq_self f)]
  simp only [AdmissiblePolynomialFamily.lead, map_mul, map_pow]
  rw [valuation_exponent_pow v (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hu) (pow_ne_zero _ h5)) (pow_ne_zero _ h2)),
    valuation_exponent_mul v (mul_ne_zero (pow_ne_zero _ hu) (pow_ne_zero _ h5)) (pow_ne_zero _ h2),
    valuation_exponent_mul v (pow_ne_zero _ hu) (pow_ne_zero _ h5), valuation_exponent_pow v hu, valuation_exponent_pow v h5, valuation_exponent_pow v h2,
    combined_theta_relation_vanishes θ a b t hF v hG]
  simp only [AdmissiblePolynomialFamily.six_coordinate_weight, local_height_term_2]
  have integral_polynomial_hypothesis_of_aux_conditions : f.gram_form_eq_quadratic_of_sum 5 = f.thr_101 2 := rfl
  have e2 : f.gram_form_eq_quadratic_of_sum 2 = f.top := rfl
  rw [integral_polynomial_hypothesis_of_aux_conditions, e2]
  push_cast [Nat.cast_sub (Nat.one_le_iff_ne_zero.2 (exponent_ne_zero_1 f))]
  ring

theorem finite_place_window_estimate (ht : ∀ f, Num_100 hcc hr θ a b S f (t f)) (v : HeightOneSpectrum (𝓞 F)) (wed_100 : v ∈ S) :
    exists_joint_modular_model r * exists_large_parameter_threshold a b v + (5 * exists_joint_modular_model r / 2 - 1 / 2) * valuation_pow_degree_le_of_total_degree_le v (![b, a, a] (top a b v)) -
      (exists_joint_modular_model r + 3) * local_pair_order hcc hr a b v - 6 * valuation_pow_degree_le_of_total_degree_le v (a * b * (a + b)) ≤
    (up hcc hr θ a b t v : ℝ) - valuation_pow_degree_le_of_total_degree_le v (aeval (exi_109 a b t) ((exists_multiple_of_eigenvalue_mem hcc hr a b v).lead ^ exists_joint_modular_model r)) := by
  have hfr := (matrix_bound_of_scale_bounds hcc hr a b v).1
  have height_linear_forms_le : local_family_weight hcc hr θ a b t (exists_multiple_of_eigenvalue_mem hcc hr a b v) (.inl v) ≤ up hcc hr θ a b t v := Nat.le_ceil _
  generalize hf : exists_multiple_of_eigenvalue_mem hcc hr a b v = f at hfr height_linear_forms_le ⊢
  obtain ⟨hG, hsum⟩ := (ht f).2.1 v wed_100 hf
  rw [log_lead_pow_eq_mul θ a b t (ht f).1 v hG]
  have hT : (0 : ℝ) < exists_joint_modular_model r := by exact_mod_cast modular_model_pos r (by omega)
  have h0 : local_height_term_2 f a b (t f) v 0 = valuation_pow_degree_le_of_total_degree_le v (![b, a, a] (top a b v)) + exists_large_parameter_threshold a b v := by
    show (valuation_pow_degree_le_of_total_degree_le v (aeval (combined_theta_values a b (t f)) f.exists_level_three_translate) : ℝ) = _
    rw [coordinate_values_eq_triple, hfr, order_top_eq_add]; push_cast; ring
  have h1 : local_height_term_2 f a b (t f) v 1 = valuation_pow_degree_le_of_total_degree_le v (![b, a, a] (top a b v)) := by
    show (valuation_pow_degree_le_of_total_degree_le v (aeval (combined_theta_values a b (t f)) f.snd) : ℝ) = _
    rw [eval_combined_theta_values, hfr]
  have hg : local_exponent_sum_sub_correction hcc hr θ a b t f (.inl v) = local_height_term_2 f a b (t f) v 0 + local_height_term_2 f a b (t f) v 1 -
      local_pair_order hcc hr a b v := rfl
  have hn : local_family_weight hcc hr θ a b t f (.inl v) = exists_joint_modular_model r * (f.six_coordinate_weight (local_height_term_2 f a b (t f) v) +
      local_exponent_sum_sub_correction hcc hr θ a b t f (.inl v) + (1 / 2 - 1 / (2 * exists_joint_modular_model r)) * local_height_term_2 f a b (t f) v 1) -
      ∑ s, local_height_term_2 f a b (t f) v s := rfl
  rw [hn, hg, h0, h1] at height_linear_forms_le
  have e : (exists_joint_modular_model r : ℝ) * (1 / (2 * exists_joint_modular_model r)) = 1 / 2 := by field_simp
  nlinarith [e, hsum, height_linear_forms_le]

theorem exponent_le_rank_sq (hr1 : 1 ≤ r) (f : AdmissiblePolynomialFamily r) : f.e ≤ r ^ 2 := by
  rcases f with ⟨_, _, i, _⟩ | j
  · simp only [AdmissiblePolynomialFamily.e, Sum.elim_inl]; exact i.isLt
  · simp only [AdmissiblePolynomialFamily.e, Sum.elim_inr]; exact Nat.one_le_pow _ _ (by omega)

theorem one_le_order_of_mem_prime (v : HeightOneSpectrum (𝓞 F)) {x : 𝓞 F} (hx : x ≠ 0) (wed_100 : x ∈ v.asIdeal) : 1 ≤ valuation_pow_degree_le_of_total_degree_le v x := by
  unfold valuation_pow_degree_le_of_total_degree_le
  refine (FiniteMultiplicity.of_not_isUnit ?_ ?_).le_multiplicity_of_pow_dvd ?_
  · rw [Ideal.isUnit_iff]; exact v.isPrime.ne_top
  · rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]; exact hx
  · rw [pow_one, Ideal.dvd_span_singleton]; exact wed_100

theorem valuation_lift_bound (ht : ∀ f, Num_100 hcc hr θ a b S f (t f)) (v : HeightOneSpectrum (𝓞 F)) (wed_100 : v ∈ S)
    (hN : 1 ≤ valuation_pow_degree_le_of_total_degree_le v (a * b * (a + b))) (hex : exists_large_parameter_threshold a b v ≤ valuation_pow_degree_le_of_total_degree_le v (a * b * (a + b))) :
    (up hcc hr θ a b t v : ℝ) ≤ 16 * exists_joint_modular_model r * (r ^ 2 + 2) * ((valuation_pow_degree_le_of_total_degree_le v (a * b * (a + b)) : ℝ) + finite_place_norm_1 v) := by
  have hN1 : (1 : ℝ) ≤ valuation_pow_degree_le_of_total_degree_le v (a * b * (a + b)) := by exact_mod_cast hN
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hLr : (local_pair_order hcc hr a b v : ℝ) ≤ 3 * valuation_pow_degree_le_of_total_degree_le v (a * b * (a + b)) + 2 * finite_place_norm_1 v := by
    have h1 : (r : ℝ) * local_pair_order hcc hr a b v ≤ r * ((min (exists_large_parameter_threshold a b v) 1 : ℕ) : ℝ) + (r + 2) * finite_place_norm_1 v + exists_large_parameter_threshold a b v := by
      exact_mod_cast (matrix_bound_of_scale_bounds hcc hr a b v).2.2
    have stable_subspace_of_commuting_span : ((min (exists_large_parameter_threshold a b v) 1 : ℕ) : ℝ) ≤ 1 := by exact_mod_cast min_le_right _ _
    have hM : (exists_large_parameter_threshold a b v : ℝ) ≤ valuation_pow_degree_le_of_total_degree_le v (a * b * (a + b)) := by exact_mod_cast hex
    have hδ : (0 : ℝ) ≤ finite_place_norm_1 v := by positivity
    have shifted_commutator_sandwich_eq_zero : (r : ℝ) * ((min (exists_large_parameter_threshold a b v) 1 : ℕ) : ℝ) ≤ r := by nlinarith
    have mul_106 : (r + 2 : ℝ) * finite_place_norm_1 v ≤ 2 * r * finite_place_norm_1 v := by nlinarith
    have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : (exists_large_parameter_threshold a b v : ℝ) ≤ r * valuation_pow_degree_le_of_total_degree_le v (a * b * (a + b)) := by nlinarith
    by_contra hc
    push_neg at hc
    nlinarith [mul_lt_mul_of_pos_left hc (by linarith : (0 : ℝ) < r)]
  have hfr := (matrix_bound_of_scale_bounds hcc hr a b v).1
  have hc : (up hcc hr θ a b t v : ℝ) ≤ max (local_family_weight hcc hr θ a b t (exists_multiple_of_eigenvalue_mem hcc hr a b v) (.inl v)) 0 + 1 := by
    unfold up
    rcases le_or_gt (local_family_weight hcc hr θ a b t (exists_multiple_of_eigenvalue_mem hcc hr a b v) (.inl v)) 0 with h | h
    · have h0 := le_max_right (local_family_weight hcc hr θ a b t (exists_multiple_of_eigenvalue_mem hcc hr a b v) (.inl v)) 0
      rw [Nat.ceil_eq_zero.2 h]
      push_cast
      linarith
    · have := Nat.ceil_lt_add_one h.le; rw [max_eq_left h.le]; linarith
  obtain ⟨f, hf⟩ : ∃ f, exists_multiple_of_eigenvalue_mem hcc hr a b v = f := ⟨_, rfl⟩
  rw [hf] at hfr hc
  obtain ⟨hG, hsum⟩ := (ht f).2.1 v wed_100 hf
  have hn : local_family_weight hcc hr θ a b t f (.inl v) = exists_joint_modular_model r * (f.six_coordinate_weight (local_height_term_2 f a b (t f) v) +
      (local_height_term_2 f a b (t f) v 0 + local_height_term_2 f a b (t f) v 1 - local_pair_order hcc hr a b v) +
      (1 / 2 - 1 / (2 * exists_joint_modular_model r)) * local_height_term_2 f a b (t f) v 1) - ∑ s, local_height_term_2 f a b (t f) v s := rfl
  rw [hn] at hc
  have ho := hG.nonneg
  have hT : (1 : ℝ) ≤ exists_joint_modular_model r := by
    have h1 : 1 ≤ r := by omega
    have := modular_model_pos r h1
    exact_mod_cast this
  have he : (f.e : ℝ) ≤ r ^ 2 := by
    have h1 : 1 ≤ r := by omega
    exact_mod_cast exponent_le_rank_sq h1 f
  have he1 : (1 : ℝ) ≤ f.e := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (exponent_ne_zero_1 f)
  have h_lt_1280 := Fin.sum_univ_six (local_height_term_2 f a b (t f) v)
  have h_lt_325 : (0 : ℝ) ≤ local_pair_order hcc hr a b v := by positivity
  have hlo : f.six_coordinate_weight (local_height_term_2 f a b (t f) v) ≤ r ^ 2 * ∑ s, local_height_term_2 f a b (t f) v s := by
    unfold AdmissiblePolynomialFamily.six_coordinate_weight
    rw [h_lt_1280]
    nlinarith [ho 0, ho 1, ho 2, ho 3, ho 4, ho 5]
  have hq : (0 : ℝ) ≤ 1 / (2 * exists_joint_modular_model r) := by positivity
  have combine_arithmetic_bounds : f.six_coordinate_weight (local_height_term_2 f a b (t f) v) +
      (local_height_term_2 f a b (t f) v 0 + local_height_term_2 f a b (t f) v 1 - local_pair_order hcc hr a b v) +
      (1 / 2 - 1 / (2 * exists_joint_modular_model r)) * local_height_term_2 f a b (t f) v 1 ≤ (r ^ 2 + 2) * ∑ s, local_height_term_2 f a b (t f) v s := by
    rw [h_lt_1280] at hlo ⊢
    nlinarith [ho 0, ho 1, ho 2, ho 3, ho 4, ho 5]
  have h_le_1139 : ∑ s, local_height_term_2 f a b (t f) v s ≤ 15 * valuation_pow_degree_le_of_total_degree_le v (a * b * (a + b)) + 6 * finite_place_norm_1 v := by
    linarith
  have h_le_1677 : 0 ≤ ∑ s, local_height_term_2 f a b (t f) v s := Finset.sum_nonneg fun s _ => ho s
  have hA : (1 : ℝ) ≤ exists_joint_modular_model r * (r ^ 2 + 2) := by nlinarith
  have hδ : (0 : ℝ) ≤ finite_place_norm_1 v := by positivity
  have shifted_commutator_sandwich_eq_zero : (exists_joint_modular_model r : ℝ) * (f.six_coordinate_weight (local_height_term_2 f a b (t f) v) +
      (local_height_term_2 f a b (t f) v 0 + local_height_term_2 f a b (t f) v 1 - local_pair_order hcc hr a b v) +
      (1 / 2 - 1 / (2 * exists_joint_modular_model r)) * local_height_term_2 f a b (t f) v 1) ≤ exists_joint_modular_model r * ((r ^ 2 + 2) * ∑ s, local_height_term_2 f a b (t f) v s) :=
    mul_le_mul_of_nonneg_left combine_arithmetic_bounds (by linarith)
  have mul_106 : (exists_joint_modular_model r : ℝ) * ((r ^ 2 + 2) * ∑ s, local_height_term_2 f a b (t f) v s) ≤
      exists_joint_modular_model r * (r ^ 2 + 2) * (15 * valuation_pow_degree_le_of_total_degree_le v (a * b * (a + b)) + 6 * finite_place_norm_1 v) := by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left h_le_1139 (by linarith)
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : (1 : ℝ) ≤ exists_joint_modular_model r * (r ^ 2 + 2) * valuation_pow_degree_le_of_total_degree_le v (a * b * (a + b)) := by nlinarith
  have scaled_product_le_scaled_sq : (0 : ℝ) ≤ exists_joint_modular_model r * (r ^ 2 + 2) * finite_place_norm_1 v := by positivity
  have hmax : max (exists_joint_modular_model r * (f.six_coordinate_weight (local_height_term_2 f a b (t f) v) +
      (local_height_term_2 f a b (t f) v 0 + local_height_term_2 f a b (t f) v 1 - local_pair_order hcc hr a b v) +
      (1 / 2 - 1 / (2 * exists_joint_modular_model r)) * local_height_term_2 f a b (t f) v 1) - ∑ s, local_height_term_2 f a b (t f) v s) 0 ≤
      exists_joint_modular_model r * (r ^ 2 + 2) * (15 * valuation_pow_degree_le_of_total_degree_le v (a * b * (a + b)) + 6 * finite_place_norm_1 v) :=
    max_le (by linarith) (by positivity)
  have hfin : (up hcc hr θ a b t v : ℝ) ≤ exists_joint_modular_model r * (r ^ 2 + 2) * (15 * valuation_pow_degree_le_of_total_degree_le v (a * b * (a + b)) + 6 * finite_place_norm_1 v) + 1 := by
    linarith
  linarith

theorem finite_place_lower_bound (ht : ∀ f, Num_100 hcc hr θ a b S f (t f)) (v : InfinitePlace F) :
    (100000 * r - 100003 : ℝ) * (θ - Real.log (v ((![a, b, a + b] (low a b v) : 𝓞 F) : F))) -
      (600000 * r ^ 2 + 20 * r) ≤ etale_solution_of_coarsening hcc hr θ a b t v := by
  unfold etale_solution_of_coarsening
  generalize hj : low a b v = j
  have hG := (ht (.inr j)).2.2 v (by rw [hj])
  obtain ⟨hG, hsum⟩ := hG
  have hT : (exists_joint_modular_model r : ℝ) = 100000 * r := by unfold exists_joint_modular_model; push_cast; ring
  have hr0 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have h0 : archimedean_form_value (Sum.inr j : AdmissiblePolynomialFamily r) θ a b (t (.inr j)) v 0 =
      θ - Real.log (v ((![a, b, a + b] j : 𝓞 F) : F)) := by
    show (1 : ℕ) * θ - Real.log (v ((aeval (combined_theta_values a b (t (.inr j))) (AdmissiblePolynomialFamily.exists_level_three_translate (Sum.inr j : AdmissiblePolynomialFamily r)) : 𝓞 F) : F)) = _
    rw [coordinate_values_eq_triple]; simp [AdmissiblePolynomialFamily.valuation_comparison_of_linear_forms]
  have hlo : AdmissiblePolynomialFamily.six_coordinate_weight (Sum.inr j : AdmissiblePolynomialFamily r) (exists_bounded_normalizing_exponent θ a b t (.inr j) (.inr v)) = exists_bounded_normalizing_exponent θ a b t (.inr j) (.inr v) 5 := by
    simp [AdmissiblePolynomialFamily.six_coordinate_weight, AdmissiblePolynomialFamily.e]
  unfold local_family_weight
  rw [hlo]
  show (100000 * r - 100003 : ℝ) * _ - _ ≤ exists_joint_modular_model r * (archimedean_form_value _ θ a b (t (.inr j)) v 5 +
    (archimedean_form_value _ θ a b (t (.inr j)) v 0 + archimedean_form_value _ θ a b (t (.inr j)) v 1 -
      (archimedean_form_value _ θ a b (t (.inr j)) v 0 / r + 6 * r)) + (1 / 2 - 1 / (2 * exists_joint_modular_model r)) * archimedean_form_value _ θ a b (t (.inr j)) v 1) -
    ∑ s, archimedean_form_value _ θ a b (t (.inr j)) v s - exists_joint_modular_model r * archimedean_form_value _ θ a b (t (.inr j)) v 5
  rw [← h0]
  have h_le_1058 := hG.nonneg 1
  have h_le_1001 := hG.nonneg 0
  have h_ne_zero_192 : (exists_joint_modular_model r : ℝ) ≠ 0 := ne_of_gt (by rw [hT]; linarith)
  have h_loc_10698 : (r : ℝ) ≠ 0 := ne_of_gt (by linarith)
  have e : (exists_joint_modular_model r : ℝ) * (1 / (2 * exists_joint_modular_model r)) = 1 / 2 := by field_simp
  have e2 : (exists_joint_modular_model r : ℝ) * (archimedean_form_value (Sum.inr j : AdmissiblePolynomialFamily r) θ a b (t (.inr j)) v 0 / r) =
      100000 * archimedean_form_value (Sum.inr j : AdmissiblePolynomialFamily r) θ a b (t (.inr j)) v 0 := by
    rw [hT]; field_simp
  have h_le_8561 : 0 ≤ (exists_joint_modular_model r : ℝ) * archimedean_form_value (Sum.inr j : AdmissiblePolynomialFamily r) θ a b (t (.inr j)) v 1 := by positivity
  rw [hT] at h_le_8561 e e2 ⊢
  nlinarith [e, e2, hsum, h_le_8561, h_le_1058, h_le_1001]

theorem theta_sub_log_low_nonneg (ht : ∀ f, Num_100 hcc hr θ a b S f (t f)) (v : InfinitePlace F) :
    0 ≤ θ - Real.log (v ((![a, b, a + b] (low a b v) : 𝓞 F) : F)) := by
  generalize hj : low a b v = j
  have hG := ((ht (.inr j)).2.2 v (by rw [hj])).1.nonneg 0
  have h0 : archimedean_form_value (Sum.inr j : AdmissiblePolynomialFamily r) θ a b (t (.inr j)) v 0 =
      θ - Real.log (v ((![a, b, a + b] j : 𝓞 F) : F)) := by
    show (1 : ℕ) * θ - Real.log (v ((aeval (combined_theta_values a b (t (.inr j))) (AdmissiblePolynomialFamily.exists_level_three_translate (Sum.inr j : AdmissiblePolynomialFamily r)) : 𝓞 F) : F)) = _
    rw [coordinate_values_eq_triple]; simp [AdmissiblePolynomialFamily.valuation_comparison_of_linear_forms]
  rw [h0] at hG; exact hG

theorem infinite_place_window_bound (ht : ∀ f, Num_100 hcc hr θ a b S f (t f)) (v : InfinitePlace F) :
    |etale_solution_of_coarsening hcc hr θ a b t v| ≤ (8 * exists_joint_modular_model r + 3) * (θ - Real.log (v ((![a, b, a + b] (low a b v) : 𝓞 F) : F))) +
      (46 * exists_joint_modular_model r + 20) * r := by
  unfold etale_solution_of_coarsening
  generalize hj : low a b v = j
  obtain ⟨hG, hsum⟩ := (ht (.inr j)).2.2 v (by rw [hj])
  have h0 : archimedean_form_value (Sum.inr j : AdmissiblePolynomialFamily r) θ a b (t (.inr j)) v 0 =
      θ - Real.log (v ((![a, b, a + b] j : 𝓞 F) : F)) := by
    show (1 : ℕ) * θ - Real.log (v ((aeval (combined_theta_values a b (t (.inr j))) (AdmissiblePolynomialFamily.exists_level_three_translate (Sum.inr j : AdmissiblePolynomialFamily r)) : 𝓞 F) : F)) = _
    rw [coordinate_values_eq_triple]; simp [AdmissiblePolynomialFamily.valuation_comparison_of_linear_forms]
  have hlo : AdmissiblePolynomialFamily.six_coordinate_weight (Sum.inr j : AdmissiblePolynomialFamily r) (exists_bounded_normalizing_exponent θ a b t (.inr j) (.inr v)) = exists_bounded_normalizing_exponent θ a b t (.inr j) (.inr v) 5 := by
    simp [AdmissiblePolynomialFamily.six_coordinate_weight, AdmissiblePolynomialFamily.e]
  unfold local_family_weight
  rw [hlo]
  show |exists_joint_modular_model r * (archimedean_form_value _ θ a b (t (.inr j)) v 5 +
    (archimedean_form_value _ θ a b (t (.inr j)) v 0 + archimedean_form_value _ θ a b (t (.inr j)) v 1 -
      (archimedean_form_value _ θ a b (t (.inr j)) v 0 / r + 6 * r)) + (1 / 2 - 1 / (2 * exists_joint_modular_model r)) * archimedean_form_value _ θ a b (t (.inr j)) v 1) -
    ∑ s, archimedean_form_value _ θ a b (t (.inr j)) v s - exists_joint_modular_model r * archimedean_form_value _ θ a b (t (.inr j)) v 5| ≤ _
  rw [← h0]
  have ho := hG.nonneg
  have h_lt_1280 := Fin.sum_univ_six (archimedean_form_value (Sum.inr j : AdmissiblePolynomialFamily r) θ a b (t (.inr j)) v)
  have hT : (1 : ℝ) ≤ exists_joint_modular_model r := by
    have h1 : 1 ≤ r := by omega
    have := modular_model_pos r h1
    exact_mod_cast this
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast (by omega : 1 ≤ r)
  set o := archimedean_form_value (Sum.inr j : AdmissiblePolynomialFamily r) θ a b (t (.inr j)) v with h_arg_4391
  have e2 : (exists_joint_modular_model r : ℝ) * ((1 / 2 - 1 / (2 * exists_joint_modular_model r)) * o 1) = exists_joint_modular_model r * o 1 / 2 - o 1 / 2 := by
    field_simp
  have p1 : 0 ≤ (exists_joint_modular_model r : ℝ) * (o 0 - o 0 / r) := mul_nonneg (by linarith) (sub_nonneg.2 (div_le_self (ho 0) hr1))
  have h_le_6574 : o 1 ≤ 3 * o 0 + 20 * r := by
    rw [h_lt_1280] at hsum; linarith [ho 0, ho 2, ho 3, ho 4, ho 5]
  have p2 : (exists_joint_modular_model r : ℝ) * o 1 ≤ exists_joint_modular_model r * (3 * o 0 + 20 * r) := mul_le_mul_of_nonneg_left h_le_6574 (by linarith)
  have projection_eq_of_bracket_eq_zero : 0 ≤ (exists_joint_modular_model r : ℝ) * o 1 := mul_nonneg (by linarith) (ho 1)
  have transpose_mul_form_eq_form_mul : 0 ≤ (exists_joint_modular_model r : ℝ) * (o 0 / r) := mul_nonneg (by linarith) (div_nonneg (ho 0) (by linarith))
  have closed_pair_orbit_bound : 0 ≤ (exists_joint_modular_model r : ℝ) * o 0 := mul_nonneg (by linarith) (ho 0)
  have mul_vec_mem : 0 ≤ (exists_joint_modular_model r : ℝ) * r := by nlinarith
  have h_le_1677 : 0 ≤ ∑ s, o s := Finset.sum_nonneg fun s _ => ho s
  rw [abs_le]
  constructor <;> nlinarith [e2, p1, p2, projection_eq_of_bracket_eq_zero, transpose_mul_form_eq_form_mul, closed_pair_orbit_bound, mul_vec_mem, hsum, h_le_1677, ho 0, ho 1]

theorem weighted_order_constraints_of_bounds (ht : ∀ f, Num_100 hcc hr θ a b S f (t f)) (f : AdmissiblePolynomialFamily r) (w : Place_1 F) (hw : fiber_index_relation hcc hr a b S f w) :
    f.WeightedOrderConstraints (exists_bounded_normalizing_exponent θ a b t f w) (local_exponent_sum_sub_correction hcc hr θ a b t f w) := by
  rcases w with v | v
  · exact ((ht f).2.1 v hw.1 hw.2).1
  · exact ((ht f).2.2 v hw).1

end Cover
end weighted_norm_dedekind_bound

end w_arith.Flat.LieFactorIsomorphism
