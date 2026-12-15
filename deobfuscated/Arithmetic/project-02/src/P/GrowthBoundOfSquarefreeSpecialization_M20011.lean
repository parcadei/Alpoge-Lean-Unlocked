import P.Place_M60178
import P.WindowBoundLeDegreeCube_M50792

open scoped BigOperators
open Classical
noncomputable section
namespace w_arith.Flat.LieFactorIsomorphism
open MvPolynomial NumberField translated_modular_norm w_arith.AllDegreesForm_1 Module IsDedekindDomain

open weighted_norm_dedekind_bound Ari_102 Ari_102.Pri_101.PolynomialElimination_2 in
theorem growth_bound_of_squarefree_specialization : weighted_norm_dedekind_bound := by
  intro h2 hloc hcc hfin hinf hsum h_loc_17562 exists_square_parameter_configuration hmono F _ _ x θ a b r hr hb hθ h_loc_19600 hineq
  have rea_104 : 2 ≤ r := by omega
  have habc : a * b * (a + b) ≠ 0 := hb.eq.2
  have hS : ∀ v, v ∈ finite_place_sum_bound a b habc ↔ a * b * (a + b) ∈ v.asIdeal := mem_bad_places_iff a b habc
  have h_loc_13705 := hsum F x θ a b (finite_place_sum_bound a b habc) (top a b) (exists_large_parameter_threshold a b) (low a b) hb hS
    (fun v _ => ⟨valuation_exponent_le_top a b v, order_top_eq_add a b v⟩) (mul_lower_le_error a b)
  dsimp only at h_loc_13705
  obtain ⟨A1, A2, root_pairing_trichotomy_2, derivative_independence, differential_independence_3⟩ := h_loc_13705
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h_loc_18941 : ∀ v : HeightOneSpectrum (𝓞 F), 0 ≤ paired_integrals_eq_diagonal v := fun v => Real.log_nonneg (by
    have : Ideal.absNorm v.asIdeal ≠ 0 := by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot
    exact_mod_cast Nat.one_le_iff_ne_zero.2 this)
  have ha0 : a ≠ 0 := fun h => habc (by rw [h]; ring)
  have analytic_polynomial_condition_of_special_linear : b ≠ 0 := fun h => habc (by rw [h]; ring)
  have h_loc_2765 : a + b ≠ 0 := fun h => habc (by rw [h]; ring)
  have h_loc_11950 : ∀ v, ∀ i, valuation_pow_degree_le_of_total_degree_le v (![a, b, a + b] i) ≤ valuation_pow_degree_le_of_total_degree_le v (a * b * (a + b)) := by
    intro v i
    rw [valuation_exponent_mul v (mul_ne_zero ha0 analytic_polynomial_condition_of_special_linear) h_loc_2765, valuation_exponent_mul v ha0 analytic_polynomial_condition_of_special_linear]
    fin_cases i <;> simp <;> omega
  have hex : ∀ v, exists_large_parameter_threshold a b v ≤ valuation_pow_degree_le_of_total_degree_le v (a * b * (a + b)) := fun v => (Nat.sub_le _ _).trans (h_loc_11950 v _)
  have h_le_8453 : 0 ≤ ∑ v ∈ finite_place_sum_bound a b habc, (exists_large_parameter_threshold a b v : ℝ) * paired_integrals_eq_diagonal v :=
    Finset.sum_nonneg fun v _ => mul_nonneg (by positivity) (h_loc_18941 v)
  have hr' : (10 : ℝ) ≤ r := by exact_mod_cast hr
  have h4 : (4 * r : ℝ) ≤ θ := by
    have h_mem_456 : ∑ v ∈ finite_place_sum_bound a b habc, (exists_large_parameter_threshold a b v : ℝ) * paired_integrals_eq_diagonal v ≤
        ∑ v ∈ finite_place_sum_bound a b habc, (valuation_pow_degree_le_of_total_degree_le v (a * b * (a + b)) : ℝ) * paired_integrals_eq_diagonal v :=
      Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_right (by exact_mod_cast hex v) (h_loc_18941 v)
    have h1 : (finrank ℚ F : ℝ) * (3 * AbcStatement_1.ht x - 8) ≤ finrank ℚ F * (3 * θ) := by linarith
    have := le_of_mul_le_mul_left h1 hd
    nlinarith
  have hT := modular_model_pos r (by omega)
  have hk := gram_form_of_unit_bounds r (by omega)
  have h_ne_zero_1249 : 0 ≤ θ := le_trans (integer_invariant_nonneg a) hb.le.1
  choose t ht using weighted_finset_estimate hcc rea_104 hfin hinf hb h4 (finite_place_sum_bound a b habc) hS
  refine ⟨⟨θ, weighted_norm_mul_le r, exi_109 a b t, (fun f => f.rational_shadow_estimate), (fun f => f.lead ^ exists_joint_modular_model r),
      (fun f => exists_joint_modular_model r * f.weighted_norm_degree_bound), (fun f ψ => ∏ s, f.gram_form_eq_quadratic_of_sum s ^ (ψ s : ℕ)),
      (fun f ψ => ∑ s, (ψ s : ℕ) * f.coordinate_growth_bound s), use hcc rea_104 θ a b (finite_place_sum_bound a b habc) t,
      finite_place_sum_bound a b habc, exists_multiple_of_eigenvalue_mem hcc rea_104 a b, up hcc rea_104 θ a b t, (fun v => .inr (low a b v)),
      etale_solution_of_coarsening hcc rea_104 θ a b t, 250000 * r + 1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, rfl, fun i => ?_, ?_⟩
  · refine ⟨hb.le.2.2.2, sixth_power_dyadic_bound r (by omega), fun l => ?_⟩
    obtain ⟨hw0, hwk⟩ := (h_loc_17562 r (exists_joint_modular_model r) (arithmetic_degree_bound_2 r) (.inr 0) hT hk).1 l
    refine ⟨hw0, hwk, ?_⟩
    rcases l with i | ⟨f, i⟩
    · fin_cases i
      · exact ⟨ring_condition_of_prime_powers h2 hloc hb.mem.1, by simpa [exi_109, weighted_norm_mul_le] using hb.le.1⟩
      · exact ⟨ring_condition_of_prime_powers h2 hloc hb.mem.2, by simpa [exi_109, weighted_norm_mul_le] using hb.le.2.1⟩
    · exact ⟨((ht f).1.flat.2 i).1, by simpa [exi_109, weighted_norm_mul_le] using ((ht f).1.flat.2 i).2⟩
  · intro f
    refine ⟨(h_loc_17562 r (exists_joint_modular_model r) (arithmetic_degree_bound_2 r) f hT hk).2.1, ?_⟩
    rw [eval_generic_point_eq_quotient a b t f (rename_shadow f)]
    exact (ht f).1.rel
  · intro f
    refine ⟨(h_loc_17562 r (exists_joint_modular_model r) (arithmetic_degree_bound_2 r) f hT hk).2.2.1, ?_, ?_⟩
    · rw [map_pow]; exact pow_ne_zero _ (coeff_top_second_var_ne_zero θ a b t (ht f).1)
    · rw [map_pow]
      calc lie_hom_of_commutator (aeval (exi_109 a b t) f.lead ^ exists_joint_modular_model r) ≤ exists_joint_modular_model r * lie_hom_of_commutator (aeval (exi_109 a b t) f.lead) := commutator_height_pow_le _ _
        _ ≤ exists_joint_modular_model r * (f.weighted_norm_degree_bound * θ) := by gcongr; exact leading_term_bound θ a b t (ht f).1 h_ne_zero_1249
        _ = _ := by push_cast; ring
  · intro f ψ _
    refine ⟨(h_loc_17562 r (exists_joint_modular_model r) (arithmetic_degree_bound_2 r) f hT hk).2.2.2.2 ψ, ?_⟩
    rw [map_prod]
    refine (product_invariant_eq_sum _ _).trans ?_
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun s _ => ?_
    rw [map_pow, eval_generic_point_eq_quotient a b t f (rename_gram_form f s)]
    refine (commutator_height_pow_le _ _).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left ((ht f).1.form s).2 (by positivity)
  · intro v wed_100 ψ hψ
    show _ ∈ v.asIdeal ^ ⌈local_family_weight hcc rea_104 θ a b t (exists_multiple_of_eigenvalue_mem hcc rea_104 a b v) (.inl v)⌉₊
    generalize hf : exists_multiple_of_eigenvalue_mem hcc rea_104 a b v = f at hψ ⊢
    have hmem := (Finset.mem_filter.1 hψ).2 (.inl v) ⟨wed_100, hf⟩
    have eva_108 : ∀ s, aeval (combined_theta_values a b (t f)) (f.gram_form_eq_quadratic_of_sum s) ≠ 0 := fun s => ((ht f).1.form s).1
    apply mem_ideal_pow_of_le_order
    have heq : aeval (exi_109 a b t) (∏ s, f.gram_form_eq_quadratic_of_sum s ^ (ψ s : ℕ)) =
        ∏ s, aeval (combined_theta_values a b (t f)) (f.gram_form_eq_quadratic_of_sum s) ^ (ψ s : ℕ) := by
      rw [map_prod]; exact Finset.prod_congr rfl fun s _ => by rw [map_pow, eval_generic_point_eq_quotient a b t f (rename_gram_form f s)]
    rw [heq, submodule_exponent_prod v _ _ (fun s => pow_ne_zero _ (eva_108 s))]
    simp only [valuation_exponent_pow v (eva_108 _)]
    rw [Nat.ceil_le]
    push_cast
    exact hmem
  · intro v ψ hψ
    show v _ * Real.exp (etale_solution_of_coarsening hcc rea_104 θ a b t v + _) ≤ _
    unfold etale_solution_of_coarsening
    have hmem := (Finset.mem_filter.1 hψ).2 (.inr v) rfl
    generalize hj : low a b v = j at hψ hmem ⊢
    have eva_108 : ∀ s, ((aeval (combined_theta_values a b (t (.inr j))) (AdmissiblePolynomialFamily.gram_form_eq_quadratic_of_sum (Sum.inr j : AdmissiblePolynomialFamily r) s) : 𝓞 F) : F) ≠ 0 := fun s h =>
      ((ht (.inr j)).1.form s).1 (by exact_mod_cast h)
    have hpos : ∀ s, 0 < v ((aeval (combined_theta_values a b (t (.inr j))) (AdmissiblePolynomialFamily.gram_form_eq_quadratic_of_sum (Sum.inr j : AdmissiblePolynomialFamily r) s) : 𝓞 F) : F) := fun s =>
      (InfinitePlace.pos_iff).2 (eva_108 s)
    have heq : aeval (exi_109 a b t) (∏ s, AdmissiblePolynomialFamily.gram_form_eq_quadratic_of_sum (Sum.inr j : AdmissiblePolynomialFamily r) s ^ (ψ s : ℕ)) =
        ∏ s, aeval (combined_theta_values a b (t (.inr j))) (AdmissiblePolynomialFamily.gram_form_eq_quadratic_of_sum (Sum.inr j : AdmissiblePolynomialFamily r) s) ^ (ψ s : ℕ) := by
      rw [map_prod]
      exact Finset.prod_congr rfl fun s _ => by rw [map_pow, eval_generic_point_eq_quotient a b t _ (rename_gram_form _ s)]
    have hlead : AdmissiblePolynomialFamily.lead (Sum.inr j : AdmissiblePolynomialFamily r) = AdmissiblePolynomialFamily.gram_form_eq_quadratic_of_sum (Sum.inr j : AdmissiblePolynomialFamily r) 5 := by
      simp [AdmissiblePolynomialFamily.lead, AdmissiblePolynomialFamily.exists_adjoin_coeffs_of_valuation_cover, AdmissiblePolynomialFamily.shift, AdmissiblePolynomialFamily.e, AdmissiblePolynomialFamily.gram_form_eq_quadratic_of_sum]
    have heq' : aeval (exi_109 a b t) (AdmissiblePolynomialFamily.lead (Sum.inr j : AdmissiblePolynomialFamily r) ^ exists_joint_modular_model r) =
        aeval (combined_theta_values a b (t (.inr j))) (AdmissiblePolynomialFamily.gram_form_eq_quadratic_of_sum (Sum.inr j : AdmissiblePolynomialFamily r) 5) ^ exists_joint_modular_model r := by
      rw [map_pow, eval_generic_point_eq_quotient a b t _ (rename_lead_eq_self _), hlead]
    rw [heq, heq']
    push_cast
    rw [map_prod, map_pow]
    simp only [map_pow]
    have hA : 0 < ∏ s, v ((aeval (combined_theta_values a b (t (.inr j))) (AdmissiblePolynomialFamily.gram_form_eq_quadratic_of_sum (Sum.inr j : AdmissiblePolynomialFamily r) s) : 𝓞 F) : F) ^ (ψ s : ℕ) :=
      Finset.prod_pos fun s _ => pow_pos (hpos s) _
    rw [← Real.exp_log hA, ← Real.exp_log (pow_pos (hpos 5) _), ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp,
      Real.log_prod fun s _ => (pow_pos (hpos s) _).ne', Real.log_pow]
    simp only [Real.log_pow]
    have exh_100 : ∀ s, Real.log (v ((aeval (combined_theta_values a b (t (.inr j))) (AdmissiblePolynomialFamily.gram_form_eq_quadratic_of_sum (Sum.inr j : AdmissiblePolynomialFamily r) s) : 𝓞 F) : F)) =
        AdmissiblePolynomialFamily.coordinate_growth_bound (Sum.inr j : AdmissiblePolynomialFamily r) s * θ - exists_bounded_normalizing_exponent θ a b t (.inr j) (.inr v) s := fun s => by
      show _ = _ - (_ - _); ring
    simp only [exh_100]
    have hlo : AdmissiblePolynomialFamily.six_coordinate_weight (Sum.inr j : AdmissiblePolynomialFamily r) (exists_bounded_normalizing_exponent θ a b t (.inr j) (.inr v)) = exists_bounded_normalizing_exponent θ a b t (.inr j) (.inr v) 5 := by
      simp [AdmissiblePolynomialFamily.six_coordinate_weight, AdmissiblePolynomialFamily.e]
    have h_loc_20566 : (AdmissiblePolynomialFamily.weighted_norm_degree_bound (Sum.inr j : AdmissiblePolynomialFamily r) : ℝ) = AdmissiblePolynomialFamily.coordinate_growth_bound (Sum.inr j : AdmissiblePolynomialFamily r) 5 := by
      simp [AdmissiblePolynomialFamily.weighted_norm_degree_bound, AdmissiblePolynomialFamily.shift, AdmissiblePolynomialFamily.e, AdmissiblePolynomialFamily.coordinate_growth_bound, AdmissiblePolynomialFamily.weighted_norm_mul_le]
    rw [hlo]
    push_cast
    rw [h_loc_20566]
    have h2 : ∑ s, (ψ s : ℝ) * (AdmissiblePolynomialFamily.coordinate_growth_bound (Sum.inr j : AdmissiblePolynomialFamily r) s * θ - exists_bounded_normalizing_exponent θ a b t (.inr j) (.inr v) s) =
        (∑ s, (ψ s : ℝ) * AdmissiblePolynomialFamily.coordinate_growth_bound (Sum.inr j : AdmissiblePolynomialFamily r) s) * θ - ∑ s, (ψ s : ℝ) * exists_bounded_normalizing_exponent θ a b t (.inr j) (.inr v) s := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun s _ => by ring
    rw [h2]
    push_cast at hmem
    nlinarith [hmem]
  · have hR : log_discriminant F ≤ θ := by
      have h := hb.le.2.2.2
      unfold number_field_bound_1 at h
      push_cast at h
      nlinarith [sq_nonneg (1 + Real.log (finrank ℚ F))]
    exact weighted_local_sum_bound _ h_loc_18941 (fun v => by positivity) (theta_sub_log_low_nonneg hcc rea_104 θ a b _ t ht)
      (fun v wed_100 => valuation_lift_bound hcc rea_104 θ a b _ t ht v wed_100 (one_le_order_of_mem_prime v habc ((hS v).1 wed_100)) (hex v))
      (infinite_place_window_bound hcc rea_104 θ a b _ t ht) (by exact_mod_cast InfinitePlace.sum_mult_eq) root_pairing_trichotomy_2 differential_independence_3 hR h4
      (by exact_mod_cast modular_model_pos r (by omega)) (by positivity) hd.le (window_bound_le_degree_cube r (by omega))
  · have hP : 0 ≤ ∑ v : InfinitePlace F, (v.mult : ℝ) * (θ - Real.log (v ((![a, b, a + b] (low a b v) : 𝓞 F) : F))) :=
      Finset.sum_nonneg fun v _ => mul_nonneg (by positivity) (theta_sub_log_low_nonneg hcc rea_104 θ a b _ t ht v)
    have hT' : (exists_joint_modular_model r : ℝ) = 100000 * r := by unfold exists_joint_modular_model; push_cast; ring
    have hF := Finset.sum_le_sum fun v wed_100 => mul_le_mul_of_nonneg_right
      (finite_place_window_estimate hcc rea_104 θ a b (finite_place_sum_bound a b habc) t ht v wed_100) (h_loc_18941 v)
    have hI := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => mul_le_mul_of_nonneg_left
      (finite_place_lower_bound hcc rea_104 θ a b (finite_place_sum_bound a b habc) t ht v) (by positivity : (0 : ℝ) ≤ v.mult)
    have hm : (∑ v : InfinitePlace F, (v.mult : ℝ)) = finrank ℚ F := by exact_mod_cast InfinitePlace.sum_mult_eq
    have hL : (r : ℝ) * ∑ v ∈ finite_place_sum_bound a b habc, (local_pair_order hcc rea_104 a b v : ℝ) * paired_integrals_eq_diagonal v ≤
        r * ∑ v ∈ finite_place_sum_bound a b habc, ((min (exists_large_parameter_threshold a b v) 1 : ℕ) : ℝ) * paired_integrals_eq_diagonal v +
        (r + 2) * ∑ v ∈ finite_place_sum_bound a b habc, (finite_place_norm_1 v : ℝ) * paired_integrals_eq_diagonal v + ∑ v ∈ finite_place_sum_bound a b habc, (exists_large_parameter_threshold a b v : ℝ) * paired_integrals_eq_diagonal v := by
      have := Finset.sum_le_sum fun v (_ : v ∈ finite_place_sum_bound a b habc) => mul_le_mul_of_nonneg_right
        (by exact_mod_cast (matrix_bound_of_scale_bounds hcc rea_104 a b v).2.2 : (r : ℝ) * (local_pair_order hcc rea_104 a b v : ℝ) ≤
          r * ((min (exists_large_parameter_threshold a b v) 1 : ℕ) : ℝ) + (r + 2) * (finite_place_norm_1 v : ℝ) + (exists_large_parameter_threshold a b v : ℝ)) (h_loc_18941 v)
      simp only [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum] at this
      linarith [this]
    simp only [add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum] at hF
    simp only [← mul_assoc a b (a + b)] at hF
    have hI' : ∀ v : InfinitePlace F, (v.mult : ℝ) * ((100000 * r - 100003 : ℝ) *
        (θ - Real.log (v ((![a, b, a + b] (low a b v) : 𝓞 F) : F))) - (600000 * r ^ 2 + 20 * r)) =
        (100000 * r - 100003 : ℝ) * ((v.mult : ℝ) * (θ - Real.log (v ((![a, b, a + b] (low a b v) : 𝓞 F) : F)))) -
        (600000 * r ^ 2 + 20 * r) * (v.mult : ℝ) := fun v => by ring
    simp only [hI', Finset.sum_sub_distrib, ← Finset.mul_sum, hm] at hI
    set stabilizer_lift_compatibility := ∑ v ∈ finite_place_sum_bound a b habc, (exists_large_parameter_threshold a b v : ℝ) * paired_integrals_eq_diagonal v with h_arg_4871
    set AnalyticLieAlgebra := ∑ v ∈ finite_place_sum_bound a b habc, (valuation_pow_degree_le_of_total_degree_le v (![b, a, a] (top a b v)) : ℝ) * paired_integrals_eq_diagonal v with h_arg_5010
    set SL := ∑ v ∈ finite_place_sum_bound a b habc, (local_pair_order hcc rea_104 a b v : ℝ) * paired_integrals_eq_diagonal v with h_arg_12808
    set h_loc_2498 := ∑ v ∈ finite_place_sum_bound a b habc, (valuation_pow_degree_le_of_total_degree_le v (a * b * (a + b)) : ℝ) * paired_integrals_eq_diagonal v with h_arg_6401
    set PP := ∑ v : InfinitePlace F, (v.mult : ℝ) * (θ - Real.log (v ((![a, b, a + b] (low a b v) : 𝓞 F) : F))) with h_arg_1399
    have G := height_radical_estimate r (finrank ℚ F) (AbcStatement_1.ht x) θ (AbcStatement_1.logarithmicRadical_1 x) (log_discriminant F) _ _ _ _ _ _ _ hr' hd hθ h_loc_19600 hineq
      h_le_8453 hP hL derivative_independence differential_independence_3 A1 A2 root_pairing_trichotomy_2
    rw [hT'] at hF
    beta_reduce
    push_cast
    simp only [add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
    refine le_trans (le_of_eq ?_) (le_trans G (le_trans (le_of_eq ?_) (add_le_add hF hI)))
    · clear * -; ring
    · clear_value stabilizer_lift_compatibility AnalyticLieAlgebra SL h_loc_2498 PP
      clear * -
      ring
  · exact ⟨rfl, rfl⟩
  · intro p _ hp B A P h_loc_2946 hP
    have prime_measure_eq_4 := witt_level_representation_bound r (by omega)
    have h_mem_894 : exists_joint_modular_model r * iterated_square_bound r < p := by have := joint_modular_model_le r (by omega); omega
    have hp2 : p ≠ 2 := by have := joint_modular_model_le r (by omega); unfold exists_joint_modular_model at this h_mem_894; omega
    have h_loc_13041 : P ∈ weight_filtration_1 p _ (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) 1 3 := by
      have h3 := (exists_square_parameter_configuration p r (.inr 0) Empty (fun e => e.elim) (fun e => e.elim) (B 0) (A 0) hp2
        (by have := linear_count_le_log_cube r (by omega) (.inr 0 : AdmissiblePolynomialFamily r); omega) (h_loc_2946 0) (fun e => e.elim)).1
      rw [← hP (.inr 0)]; exact h3
    refine ⟨?_, fun f => ?_⟩
    · have := pow_mem_weight_filtration_4 h_loc_13041 (exists_joint_modular_model r)
      rw [mem_iff_support_weight_le] at this ⊢
      intro m hm
      refine (this m hm).trans ?_
      have : (exists_joint_modular_model r : ℝ) * 3 ≤ arithmetic_degree_bound_2 r := by exact_mod_cast (by
          have h_loc_9582 : 3 ≤ iterated_square_bound r := by unfold iterated_square_bound; nlinarith [Nat.one_le_pow 3 (r + 1) (by omega)]
          have := joint_modular_model_le r (by omega)
          have := Nat.mul_le_mul_left (exists_joint_modular_model r) h_loc_9582
          omega : exists_joint_modular_model r * 3 ≤ arithmetic_degree_bound_2 r)
      exact_mod_cast this
    · have hO := exists_square_parameter_configuration p r f {w : Place_1 F // fiber_index_relation hcc rea_104 a b (finite_place_sum_bound a b habc) f w}
        (fun w => exists_bounded_normalizing_exponent θ a b t f w.1) (fun w => local_exponent_sum_sub_correction hcc rea_104 θ a b t f w.1) (B f.valuation_comparison_of_linear_forms) (A f.valuation_comparison_of_linear_forms) hp2
        (by have := linear_count_le_log_cube r (by omega) f; omega) (h_loc_2946 _) (fun w => weighted_order_constraints_of_bounds hcc rea_104 θ a b _ t ht f w.1 w.2)
      rw [hP f] at hO
      have hmem := Submodule.mem_inf.1 hO.2
      refine hmono p (SevenIndexConstraint r) (AdmissiblePolynomialFamily r) {w : Place_1 F // fiber_index_relation hcc rea_104 a b (finite_place_sum_bound a b habc) f w} (weighted_norm_mul_le r)
        (fun f => f.rational_shadow_estimate) f.gram_form_eq_quadratic_of_sum f.coordinate_growth_bound (fun w => exists_bounded_normalizing_exponent θ a b t f w.1) (iterated_square_bound r) (exists_joint_modular_model r) (arithmetic_degree_bound_2 r)
        (250000 * r + 1 + exists_joint_modular_model r * f.weighted_norm_degree_bound) (f.weighted_norm_degree_bound + 5 / 2 + 1 / (2 * p))
        (fun w => f.six_coordinate_weight (exists_bounded_normalizing_exponent θ a b t f w.1) + local_exponent_sum_sub_correction hcc rea_104 θ a b t f w.1 +
          (1 / 2 - 1 / (2 * p)) * exists_bounded_normalizing_exponent θ a b t f w.1 1) f.lead P (use hcc rea_104 θ a b (finite_place_sum_bound a b habc) t f)
        (fun w s => (weighted_order_constraints_of_bounds hcc rea_104 θ a b _ t ht f w.1 w.2).nonneg s)
        (fun s => (h_loc_17562 r (exists_joint_modular_model r) (arithmetic_degree_bound_2 r) f hT hk).2.2.2.1 s) hmem.1 hmem.2 ?_ prime_measure_eq_4 ?_
      · have hp' : (exists_joint_modular_model r : ℝ) < p := by exact_mod_cast h_mem_894.trans_le' (Nat.le_mul_of_pos_right _ (by unfold iterated_square_bound; positivity))
        have h1 : (exists_joint_modular_model r : ℝ) * (1 / (2 * p)) ≤ 1 := by
          rw [mul_one_div, div_le_one (by linarith [(by positivity : (0 : ℝ) ≤ exists_joint_modular_model r)])]; linarith
        have hT' : (exists_joint_modular_model r : ℝ) = 100000 * r := by unfold exists_joint_modular_model; push_cast; ring
        have e1 : (exists_joint_modular_model r : ℝ) * (f.weighted_norm_degree_bound + 5 / 2 + 1 / (2 * p)) =
            exists_joint_modular_model r * f.weighted_norm_degree_bound + 250000    * r + exists_joint_modular_model r * (1 / (2 * p)) := by
          linear_combination (5 / 2 : ℝ) * hT'
        refine le_trans (le_of_eq e1) ?_
        push_cast
        linarith
      · intro ψ hψ
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun w hw => ?_⟩
        have h := hψ ⟨w, hw⟩
        have h_le_1058 := (weighted_order_constraints_of_bounds hcc rea_104 θ a b _ t ht f w hw).nonneg 1
        have hp' : (exists_joint_modular_model r : ℝ) ≤ p := by
          exact_mod_cast (h_mem_894.trans_le' (Nat.le_mul_of_pos_right _ (by unfold iterated_square_bound; positivity))).le
        have h_loc_18580 : (0 : ℝ) < exists_joint_modular_model r := by exact_mod_cast hT
        have hq : 1 / (2 * (p : ℝ)) ≤ 1 / (2 * exists_joint_modular_model r) := one_div_le_one_div_of_le (by linarith) (by linarith)
        have key : (exists_joint_modular_model r : ℝ) * ((1 / 2 - 1 / (2 * exists_joint_modular_model r)) * exists_bounded_normalizing_exponent θ a b t f w 1) ≤
            exists_joint_modular_model r * ((1 / 2 - 1 / (2 * p)) * exists_bounded_normalizing_exponent θ a b t f w 1) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) h_le_1058) h_loc_18580.le
        unfold local_family_weight
        simp only at h
        nlinarith [key, h]

end w_arith.Flat.LieFactorIsomorphism
