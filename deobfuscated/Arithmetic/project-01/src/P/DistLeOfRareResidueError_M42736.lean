import P.ExistsBranchedFibersAndPullback_M54205
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AlgebraicCoordinates_1.W
open MvPolynomial IntermediateField E291425 AlgebraicCoordinates_1.admissible_local_sections
open ValuedFieldExtensions_6 (exists_intermediate_field_with_indep_generators trdeg_of_independent_coordinate_polynomials eval_eq_zero_of_mapped_theta_vanishing)
noncomputable section
variable {κ Ω : Type} [Field κ] [Field Ω] [Algebra κ Ω]
variable {x : Fin 3 → Ω} {f g : DifferentialLieComparison κ 2} {q : GeneratedDegreeBound Ω 2} {u : Ω} {φ : Ω →ₐ[κ] Ω}

structure OrbitChartFamily (g : DifferentialLieComparison κ 2) (x : Fin 3 → Ω) (φ : Ω →ₐ[κ] Ω) (q : GeneratedDegreeBound Ω 2) (u : Ω) : Prop where
  ind : AlgebraicIndependent κ x
  app : φ ∘ x = g.cont_diff_at_complex_linear_apply x
  bi : Function.Bijective φ
  prime : Prime q
  form : CommonFormallyEtaleHypersurfaceChart q
  on : eval x q = 0
  one : eval_two_relation_of_algebraic_coefficients q ⊆ is_algebraic_of_mem_adjoin_1 κ {u}
  alg : eval_two_relation_of_algebraic_coefficients q ⊆ is_algebraic_of_mem_adjoin_1 κ (Set.range x)
  dvd : q ∣ up Ω g (exists_map_of_cone_preserving φ q)
theorem eval_algebra_map_commutes (σ : Ω →ₐ[κ] Ω) (y : Fin 3 → κ) (q : GeneratedDegreeBound Ω 2) :
    eval (algebraMap κ Ω ∘ y) (exists_map_of_cone_preserving σ q) = σ (eval (algebraMap κ Ω ∘ y) q) := by
  rw [← eval_map_generated, show σ ∘ algebraMap κ Ω ∘ y = algebraMap κ Ω ∘ y from funext fun i => σ.commutes _]
theorem linear_action_algebra_map (g : DifferentialLieComparison κ 2) (y : Fin 3 → κ) : g.cont_diff_at_complex_linear_apply (algebraMap κ Ω ∘ y) = algebraMap κ Ω ∘ g.cont_diff_at_complex_linear_apply y :=
  funext fun i => aeval_algebraMap_apply Ω y (g.F i)
theorem bounded_generated_family_transfer {A B : GeneratedDegreeBound κ 2} (h : MvPolynomial.map (algebraMap κ Ω) A ∣ MvPolynomial.map (algebraMap κ Ω) B) : A ∣ B := by
  classical
  obtain ⟨r, hr⟩ := h
  obtain ⟨π, hπ⟩ := (Algebra.linearMap κ Ω).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (algebraMap κ Ω).injective)
  refine ⟨∑ β ∈ r.support, monomial β (π (r.coeff β)), MvPolynomial.ext _ _ fun α => ?_⟩
  have e := congrArg (fun p => π (p.coeff α)) hr
  simp only [coeff_mul, coeff_map, map_sum, ← Algebra.smul_def, map_smul, smul_eq_mul] at e
  rw [coeff_mul]
  refine (LinearMap.congr_fun hπ _).symm.trans (e.trans (Finset.sum_congr rfl fun p _ => congrArg _ ?_))
  by_cases h : r.coeff p.2 = 0 <;> simp [coeff_sum, coeff_monomial, h]
variable [IsAlgClosed κ]
theorem lo (g : DifferentialLieComparison κ 2) {p p' : GeneratedDegreeBound κ 2} (h : ∀ a, p ∣ g.pull a → p' ∣ a) {y : Fin 3 → κ} (e : eval y p' = 0) :
    ∃ z, eval z p = 0 ∧ g.cont_diff_at_complex_linear_apply z = y := by
  have key : ∀ (A B : Type) [CommRing A] [CommRing B] (j : A →+* B), j.IsIntegral → ∀ (P : Ideal A) [P.IsMaximal] (I : Ideal B),
      I.comap j ≤ P → ∃ Q ≥ I, Q.IsMaximal ∧ Q.comap j = P := fun A B _ _ j hj P _ I h => by
    letI := j.toAlgebra
    haveI : Algebra.IsIntegral A B := ⟨hj⟩
    obtain ⟨Q, a, b, c⟩ := Ideal.exists_ideal_over_prime_of_isIntegral P I h
    exact ⟨Q, a, Ideal.isMaximal_of_isIntegral_of_isMaximal_comap j hj Q (by rw [show Q.comap j = P from c]; infer_instance), c⟩
  obtain ⟨Q, a, b, c⟩ := key _ _ _ g.pull_is_integral (vanishingIdeal κ {y}) (Ideal.span {p}) fun A hA =>
    (mem_vanishingIdeal_singleton_iff _ _).2 (eq_zero_of_pairing_vanishes (h A (Ideal.mem_span_singleton.1 hA)) e)
  obtain ⟨z, rfl⟩ := isMaximal_iff_eq_vanishingIdeal_singleton.1 b
  refine ⟨z, (mem_vanishingIdeal_singleton_iff _ _).1 (a (Ideal.mem_span_singleton_self p)), funext fun i => ?_⟩
  have := (mem_vanishingIdeal_singleton_iff _ _).1 (c.ge ((mem_vanishingIdeal_singleton_iff y (X i - C (y i))).2 (by simp)))
  simpa [sub_eq_zero] using (g.aeval_pull z _).symm.trans this
theorem adjoin_embedding_of_generators (arithmetic_analytic_parametrization_base_change : polynomial_field_relation_condition_1) {E H : GeneratedDegreeBound κ 2} (hE : Prime E) (even_coordinate_form : CommonFormallyEtaleHypersurfaceChart E) (H0 : H ≠ 0) {S : Set ℕ} (hS : S.Infinite)
    (h : ∀ n ∈ S, E ∣ (f.pow n).pull H) : respects_degree_bound f E := by
  choose P p1 p2 projection_eq_of_bracket_eq_zero using fun n => (arithmetic_analytic_parametrization_base_change.1 κ 2 (f.pow n)).1 E hE
  obtain ⟨a, -, b, -, lt, e⟩ := hS.exists_lt_map_eq_of_mapsTo (f := fun n => Associates.mk (P n))
    (fun n hn => Associates.mk_dvd_mk.2 ((projection_eq_of_bracket_eq_zero n H).1 (h n hn))) (finite_prime_indices_dvd H0)
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_lt lt
  refine ⟨even_coordinate_form, fun E' h1 h2 => ⟨P a, a, ⟨p1 a, p2 a even_coordinate_form, c + 1, c.succ_pos, (projection_eq_of_bracket_eq_zero a _).1 ?_⟩, h2.trans ((projection_eq_of_bracket_eq_zero a _).2 dvd_rfl)⟩⟩
  rw [← DifferentialLieComparison.pull_comp, ← DifferentialLieComparison.iterate_add_1]
  exact (projection_eq_of_bracket_eq_zero _ _).2 (Associates.mk_eq_mk_iff_associated.1 e).symm.dvd
variable [CharZero κ]
theorem dist_le_of_rare_residue_error [IsCurveFunctionField κ Ω] (v : Place_1 κ Ω) {p : GeneratedDegreeBound Ω 2} (h : CommonFormallyEtaleHypersurfaceChart p) : ∃ (n : ℤ) (r : GeneratedDegreeBound κ 2), CommonFormallyEtaleHypersurfaceChart r ∧ (∀ α, v.domain_vector_condition (p.coeff α) n) ∧
    (∃ α ∈ p.support, v.valuation_pow_degree_le_of_total_degree_le (p.coeff α) = n) ∧ ∀ y, v.domain_vector_condition (eval (algebraMap κ Ω ∘ y) p) n ∧
      (v.domain_vector_condition (eval (algebraMap κ Ω ∘ y) p) (n + 1) ↔ eval y r = 0) := by
  classical
  obtain ⟨β, hβ, m⟩ := p.support.exists_min_image (fun α => v.valuation_pow_degree_le_of_total_degree_le (p.coeff α)) (support_nonempty.2 h.1)
  have exi_122 := mem_support_iff.1 hβ
  have ge : ∀ α, v.domain_vector_condition (p.coeff α) (v.valuation_pow_degree_le_of_total_degree_le (p.coeff β)) := fun α => (v.order_condition_iff_div_uniformizer).2 ((em _).imp_right fun c => m α (mem_support_iff.2 c))
  have sc : ∀ a n, v.domain_vector_condition ((p.coeff β)⁻¹ * a) n ↔ v.domain_vector_condition a (v.valuation_pow_degree_le_of_total_degree_le (p.coeff β) + n) := fun a n => by
    rw [Place_1.domain_mul_iff (inv_ne_zero exi_122), Place_1.valuation_exponent_inv_3, sub_neg_eq_add, add_comm]
  choose c hc using fun α => v.valuation_specialization_of_injective ((sc _ 0).2 (by simpa using ge α))
  have c1 : c β = 1 := (sub_eq_zero.1 ((v.constant_domain_iff_zero).1 (by simpa [exi_122] using hc β))).symm
  refine ⟨_, ∑ α ∈ p.support, monomial α (c α), (CommonFormallyEtaleHypersurfaceChart.chart_and_degree_of_homogeneous (.sum _ _ _ fun α a => isHomogeneous_monomial _
    (by_contra fun n => mem_support_iff.1 a (h.2.coeff_eq_zero n))) fun e => ?_).1, ge, ⟨β, hβ, rfl⟩, fun y => ?_⟩
  · simpa [coeff_sum, coeff_monomial, exi_122, c1] using congrArg (·.coeff β) e
  have k : v.domain_vector_condition ((p.coeff β)⁻¹ * eval (algebraMap κ Ω ∘ y) p - algebraMap κ Ω (eval y (∑ α ∈ p.support, monomial α (c α)))) 1 := by
    convert Place_1.domain_vector_condition.pol_100 fun α (_ : α ∈ p.support) => (hc α).smul (∏ i, y i ^ α i) using 1
    rw [eval_eq', map_sum, map_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun α _ => by simp [eval_monomial, Algebra.smul_def]; ring
  generalize eval y (∑ α ∈ p.support, monomial α (c α)) = d at k ⊢
  rw [← sc, ← v.constant_domain_iff_zero]
  exact ⟨by simpa using (sc _ 0).1 (by simpa using (k.mono zero_le_one).add (v.constant_regular_at_place d)),
    fun a => by simpa using a.fg_adjoin_and_is_transcendence_basis k, fun a => by simpa using k.add a⟩
variable [IsAlgClosed Ω]
theorem OrbitChartFamily.adjoin_generator_comparison (arithmetic_analytic_parametrization_base_change : polynomial_field_relation_condition_1) (w : OrbitChartFamily g x φ q u) (y : Fin 3 → κ) (h : eval (algebraMap κ Ω ∘ g.cont_diff_at_complex_linear_apply y) q = 0) :
    eval (algebraMap κ Ω ∘ y) q = 0 := by
  have p := prime_map_of_bijective w.bi w.prime
  obtain ⟨r, r1, r2, add_le_mul_add_div⟩ := trdeg_quotient_succ_le_of_lt (algebraMap κ Ω ∘ y) (up Ω g (exists_map_of_cone_preserving φ q)) ((eval_eq_zero_of_aeval_eq_zero_of_indep Ω g).singular_etale_pull_degree (base_change_of_compatible_maps _ w.form).1).1.1
    ((aeval_map_subtype_rename g _ _).trans (by rw [linear_action_algebra_map, eval_algebra_map_commutes, h, map_zero]))
  obtain ⟨s, s1, -, s2⟩ := (arithmetic_analytic_parametrization_base_change.1 Ω 2 (eval_eq_zero_of_aeval_eq_zero_of_indep Ω g)).1 r r1
  obtain ⟨z, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩ := lo (eval_eq_zero_of_aeval_eq_zero_of_indep Ω g) (fun a => (s2 a).1) (y := g.cont_diff_at_complex_linear_apply x) (eq_zero_of_pairing_vanishes (s1.associated_of_dvd p ((s2 _).1 r2)).symm.dvd (by
    rw [← w.app, eval_map_generated, w.on, map_zero]))
  rw [restriction_apply] at determinant_product_equations_of_fintype
  obtain ⟨σ, rfl, k⟩ := pull w.ind w.app w.bi w.prime w.form w.on w.one w.alg w.dvd determinant_product_equations_of_fintype
  have a := prime_factors_at_chart (u := φ u) (.independent_restrictions_of_family (w.ind.map' (f := σ.toAlgHom) σ.injective)) r1 (prime_map_of_bijective (σ := σ.toAlgHom) σ.bijective w.prime) map_zeta_ratio_inv_action
    (by rw [eval_map_generated, w.on, map_zero]) p (base_change_of_compatible_maps _ w.form).1
    (special_dimension_image_subset φ w.one) r2 ((_root_.map_dvd _ w.dvd).trans
      (((bounded_complexity_of_subset p.ne_zero subset_rfl).up g).galois_prime_set_estimate _ (by rintro _ ⟨α, β, rfl⟩; rw [coeff_ratio_map]; exact k _ ⟨α, β, rfl⟩)).dvd)
  exact (map_eq_zero σ.toAlgHom).1 ((eval_algebra_map_commutes _ y q).symm.trans (eq_zero_of_pairing_vanishes a.dvd add_le_mul_add_div))

theorem OrbitChartFamily.homogeneous_mem_span_of_degree_gt (arithmetic_analytic_parametrization_base_change : polynomial_field_relation_condition_1) (den : MarkedFrame.intermediate_field_polynomial_condition_5) (d2 : 2 ≤ f.d) {l : ℕ} (analytic_at_of_local_condition : 0 < l) (w : OrbitChartFamily (f.pow l) x φ q u) : residue_polynomial_condition f := by
  classical
  have not_countable_image_ball := not_mem_range_of_order_neg (.independent_restrictions_of_family w.ind) w.form w.on
  obtain ⟨t, t1, t2⟩ := Set.not_subset.1 not_countable_image_ball
  haveI := (finite_special_locus q).to_subtype
  haveI : IsCurveFunctionField κ (adjoin κ (eval_two_relation_of_algebraic_coefficients q)) := is_curve_function_field_of_transcendental (fun c : eval_two_relation_of_algebraic_coefficients q => ⟨c, subset_adjoin _ _ c.2⟩)
    (map_injective (adjoin κ (eval_two_relation_of_algebraic_coefficients q)).val (by
      rw [adjoin_map, ← Set.range_comp, ← AlgHom.fieldRange_eq_map, fieldRange_val]; exact congrArg _ Subtype.range_coe))
    (trace_one_ne_zero_of_finite_extension.2 ⟨t, subset_adjoin _ _ t1, mt mem_closure_empty_iff_algebraic.2 t2, w.one.trans (quadratic_form_sub_le (Set.singleton_subset_iff.2 (by
      simpa using Matroid.mem_closure_insert t2 (by simpa using w.one t1))))⟩).le (t := ⟨t, subset_adjoin _ _ t1⟩)
    fun c => t2 (mem_closure_empty_iff_algebraic.2 (c.algebraMap (A := Ω)))
  obtain ⟨ψ, hψ⟩ : ∃ ψ : adjoin κ (eval_two_relation_of_algebraic_coefficients q) →ₐ[κ] adjoin κ (eval_two_relation_of_algebraic_coefficients q), ∀ a, (ψ a : Ω) = φ a :=
    ⟨(φ.comp (adjoin κ (eval_two_relation_of_algebraic_coefficients q)).val).codRestrict (adjoin κ (eval_two_relation_of_algebraic_coefficients q)).toSubalgebra fun a =>
      (adjoin_le_iff (T := (adjoin κ (eval_two_relation_of_algebraic_coefficients q)).comap φ)).2 (by
        rintro _ ⟨α, β, rfl⟩
        exact completion_limit_of_lie_relations arithmetic_analytic_parametrization_base_change w.prime (prime_map_of_bijective w.bi w.prime) w.dvd ⟨α, β, (coeff_ratio_map _ q α β).symm⟩) a.2, fun _ => rfl⟩
  obtain ⟨β, hβ⟩ := MvPolynomial.ne_zero_iff.1 w.form.1
  obtain ⟨Q, hQ⟩ : C (q.coeff β)⁻¹ * q ∈ Set.range (MvPolynomial.map (algebraMap (adjoin κ (eval_two_relation_of_algebraic_coefficients q)) Ω)) :=
    mem_range_map_iff_coeffs_subset.2 fun a ha => by
      obtain ⟨α, -, rfl⟩ := mem_coeffs_iff.1 ha
      exact ⟨⟨_, subset_adjoin _ _ ⟨α, β, rfl⟩⟩, by rw [coeff_C_mul, ← div_eq_inv_mul]; rfl⟩
  have aQ : Associated (MvPolynomial.map (algebraMap _ Ω) Q) q := hQ ▸ associated_unit_mul_left _ _ ((inv_ne_zero hβ).isUnit.map C)
  clear hQ
  generalize adjoin κ (eval_two_relation_of_algebraic_coefficients q) = L at *
  have jet_eval : CommonFormallyEtaleHypersurfaceChart Q := (CommonFormallyEtaleHypersurfaceChart.chart_and_degree_of_homogeneous (.of_map (algebraMap L Ω).injective (w.form.integral_condition_of_dvd aQ.dvd).2) fun z =>
    aQ.ne_zero_iff.2 w.form.1 (by rw [z, map_zero])).1
  have ev : ∀ y, eval (algebraMap κ L ∘ y) Q = 0 ↔ eval (algebraMap κ Ω ∘ y) q = 0 := fun y => by
    rw [← map_eq_zero (algebraMap L Ω), map_eval]
    exact ⟨eq_zero_of_pairing_vanishes aQ.dvd, eq_zero_of_pairing_vanishes aQ.symm.dvd⟩
  obtain ⟨R, hR⟩ : Q ∣ up L (f.pow l) (exists_map_of_cone_preserving ψ Q) := bounded_generated_family_transfer (Ω := Ω) (aQ.dvd.trans (w.dvd.trans ((_root_.map_dvd _
    (_root_.map_dvd _ aQ.symm.dvd)).trans (dvd_of_eq (by
      simp only [up, map_bind₁, MvPolynomial.map_map]
      congr 3
      exact RingHom.ext fun a => (hψ a).symm)))))
  have definable_relation_of_terms : CommonFormallyEtaleHypersurfaceChart R := CommonFormallyEtaleHypersurfaceChart.integral_condition_of_dvd (CommonFormallyEtaleHypersurfaceChart.chart_and_degree_of_homogeneous ((eval_eq_zero_of_aeval_eq_zero_of_indep L (f.pow l)).is_homogeneous_pull (base_change_of_compatible_maps (ψ : L →+* L) jet_eval).1.2)
    fun e => by
      obtain ⟨z, hz⟩ := not_forall.1 fun h : ∀ z, eval (algebraMap κ Ω ∘ z) q = 0 => w.form.1 (funext_set
        (fun _ => Set.range (algebraMap κ Ω)) (fun _ => Set.infinite_range_of_injective (algebraMap κ Ω).injective) fun z hz => by
          choose z' hz' using fun i => hz i trivial
          exact (funext hz' : algebraMap κ Ω ∘ z' = z) ▸ h z')
      refine hz (w.adjoin_generator_comparison arithmetic_analytic_parametrization_base_change z ((ev _).1 ((map_eq_zero ψ).1 ?_)))
      rw [← eval_algebra_map_commutes, ← linear_action_algebra_map, ← aeval_map_subtype_rename]
      exact (congrArg _ e).trans (map_zero _)).1 (Dvd.intro_left Q hR.symm)
  choose n r r1 r2 add_le_mul_add_div mul_pow_add_sq_le using fun v : Place_1 κ L => dist_le_of_rare_residue_error v jet_eval
  have step : ∀ v y, eval y (r v) = 0 → eval ((f.pow l).cont_diff_at_complex_linear_apply y) (r (exists_residue_specialization ψ v)) = 0 := fun v y h => by
    obtain ⟨m, s, s1, -, -, s2⟩ := dist_le_of_rare_residue_error v definable_relation_of_terms
    have e : ∀ y, ψ (eval (algebraMap κ L ∘ (f.pow l).cont_diff_at_complex_linear_apply y) Q) = eval (algebraMap κ L ∘ y) Q * eval (algebraMap κ L ∘ y) R :=
      fun y => by rw [← eval_algebra_map_commutes, ← linear_action_algebra_map, ← aeval_map_subtype_rename, hR, map_mul]
    obtain ⟨z, hz⟩ := not_forall.1 fun h : ∀ z, eval z (r v * s) = 0 => ((r1 v).mul s1).1 (MvPolynomial.funext h)
    rw [map_mul, mul_eq_zero, not_or, ← (mul_pow_add_sq_le v z).2, ← (s2 z).2] at hz
    have le : exists_common_coordinate_indexing ψ v * n (exists_residue_specialization ψ v) ≤ n v + m := not_lt.1 fun c => hz.2 (Place_1.domain_vector_condition.cancel_nonzero_differentiable_factor
      ((e z ▸ (residue_specialization_condition_iff ψ v _ _).2 (mul_pow_add_sq_le _ _).1).mono (by omega)) hz.1)
    have := e y ▸ ((mul_pow_add_sq_le v y).2.2 h).mul (s2 y).1
    rw [Place_1.order_condition_iff_div_uniformizer, subgroup_invariant_map_injective, map_eq_zero] at this
    exact (mul_pow_add_sq_le _ _).2.1 ((Place_1.order_condition_iff_div_uniformizer _).2 (this.imp_right fun c => lt_of_mul_lt_mul_left (by omega) (Int.natCast_nonneg (exists_common_coordinate_indexing ψ v))))
  have zero : ∀ a : L, Transcendental κ a → ∃ v : Place_1 κ L, 0 < v.valuation_pow_degree_le_of_total_degree_le a := fun a ha => by_contra fun c =>
    (flag_rank_pos ha).ne' (Int.natCast_eq_zero.1 ((sum_positive_orders_eq_degree a).symm.trans
      (finsum_eq_zero_of_forall_eq_zero fun v => max_eq_right (not_lt.1 fun h => c ⟨v, h⟩))))
  obtain ⟨v₀, -⟩ := zero _ (IsCurveFunctionField.out (k := κ) (Φ := L)).choose_spec.1
  intro G period_function_space
  obtain ⟨y, a, b, lt, cyc, hy⟩ := den κ (Fin 3) _ (f.pow l).F ⟨(f.iterate_degree l).symm ▸ d2.trans (Nat.le_self_pow analytic_at_of_local_condition.ne' _),
    (f.pow l).hom, (f.pow l).common_zero_eq_zero⟩ _ (mul_ne_zero period_function_space (r1 v₀).1)
  change (f.pow l).cont_diff_at_complex_linear_apply^[a] y = (f.pow l).cont_diff_at_complex_linear_apply^[b] y at cyc
  rw [map_mul, mul_ne_zero_iff] at hy
  have nb : ∀ i, eval (algebraMap κ L ∘ (f.pow l).cont_diff_at_complex_linear_apply^[i] y) Q ≠ 0 := fun i => by
    induction i with
    | zero => exact fun e => hy.2 ((mul_pow_add_sq_le v₀ y).2.1 (e.symm ▸ v₀.local_rank_bound_of_over _))
    | succ i ih => rw [Function.iterate_succ_apply']; exact fun e => ih ((ev _).2 (w.adjoin_generator_comparison arithmetic_analytic_parametrization_base_change _ ((ev _).1 e)))
  have fin : (⋃ i < a, {v | eval ((f.pow l).cont_diff_at_complex_linear_apply^[i] y) (r v) = 0}).Finite := (Set.finite_lt_nat a).biUnion fun i _ =>
    ((finite_support_place_exponents _).union (Q.support.finite_toSet.biUnion fun α _ => finite_support_place_exponents (Q.coeff α))).subset fun v wed_100 =>
      or_iff_not_imp_left.2 fun c => by
        obtain ⟨α, h1, h2⟩ := add_le_mul_add_div v
        have := (v.domain_condition_iff_valuation_le (nb i)).1 ((mul_pow_add_sq_le v _).2.2 wed_100)
        rw [not_not.1 c] at this
        exact Set.mem_biUnion h1 (show v.valuation_pow_degree_le_of_total_degree_le _ ≠ 0 by omega)
  have le_mul_pow_zero : eval (algebraMap κ L ∘ y) Q ≠ 0 := nb 0
  obtain ⟨α, hα⟩ : ∃ α, Transcendental κ (eval (algebraMap κ L ∘ y) Q / Q.coeff α) := not_forall.1 fun h => not_countable_image_ball (by
    rintro _ ⟨α, β, rfl⟩
    rw [linear_projection_smul_map aQ, coeff_map, coeff_map, ← map_div₀, ← div_div_div_cancel_left' _ _ le_mul_pow_zero, div_eq_mul_inv (_ / _)]
    exact mem_closure_empty_iff_algebraic.2 (((h β).mul (h α).inv).algebraMap))
  obtain ⟨v, wed_100⟩ := zero _ hα
  have a0 : Q.coeff α ≠ 0 := fun e => by simp [e] at wed_100
  rw [v.ord_div le_mul_pow_zero a0] at wed_100
  obtain ⟨E, e1, e2, spe_100⟩ := trdeg_quotient_succ_le_of_lt y (r v) (r1 v).1 ((mul_pow_add_sq_le v y).2.1 ((v.domain_condition_iff_valuation_le le_mul_pow_zero).2 (by
    have := (v.domain_condition_iff_valuation_le a0).1 (r2 v α); omega)))
  have it : ∀ i z, eval z E = 0 → eval ((f.pow l).cont_diff_at_complex_linear_apply^[i] z) (r ((exists_residue_specialization ψ)^[i] v)) = 0 := fun i z h => by
    induction i with
    | zero => exact eq_zero_of_pairing_vanishes e2 h
    | succ i ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply']; exact step _ _ ih
  have low : ∀ i, ∃ j < a, (f.pow l).cont_diff_at_complex_linear_apply^[i] y = (f.pow l).cont_diff_at_complex_linear_apply^[j] y := fun i => by
    induction i with
    | zero => exact ⟨0, by omega, rfl⟩
    | succ i ih =>
      obtain ⟨j, h, e⟩ := ih
      rw [Function.iterate_succ_apply', e, ← Function.iterate_succ_apply' (f.pow l).cont_diff_at_complex_linear_apply]
      exact (Nat.succ_le_of_lt h).eq_or_lt.elim (fun c => ⟨b, lt, c.symm ▸ cyc⟩) fun c => ⟨_, c, rfl⟩
  refine ⟨E, e1, adjoin_embedding_of_generators arithmetic_analytic_parametrization_base_change e1 ((r1 v).integral_condition_of_dvd e2) (Finset.prod_ne_zero_iff.2 fun v (_ : v ∈ fin.toFinset) => (r1 v).1)
    (Set.infinite_range_of_injective (mul_right_injective₀ analytic_at_of_local_condition.ne')) ?_, fun d => hy.1 (eq_zero_of_pairing_vanishes d spe_100)⟩
  rintro _ ⟨i, rfl⟩
  haveI := (Ideal.span_singleton_prime e1.ne_zero).2 e1
  refine Ideal.mem_span_singleton.1 ((IsPrime.vanishingIdeal_zeroLocus (K := κ) _).le fun z hz => ?_)
  obtain ⟨j, h, e⟩ := low i
  rw [DifferentialLieComparison.aeval_pull, DifferentialLieComparison.pow_apply_eq_iterate_1, Function.iterate_mul, ← funext (f.pow_apply_eq_iterate_1 (L := κ) l)]
  exact eq_zero_of_pairing_vanishes (Finset.dvd_prod_of_mem _ (fin.mem_toFinset.2 (Set.mem_biUnion h (show eval _ _ = 0 from e ▸ it i y spe_100))))
    (it i z (hz E (Ideal.mem_span_singleton_self E)))

end
end AlgebraicCoordinates_1.W
