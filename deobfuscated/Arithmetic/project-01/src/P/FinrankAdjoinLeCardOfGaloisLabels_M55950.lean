import P.PolynomialExpressionBoundMapOfMonomial_M55432
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AlgebraicCoordinates_1.DominatesAckermann
open MvPolynomial IntermediateField E291425 Matrix AlgebraicCoordinates_1.admissible_local_sections AlgebraicCoordinates_1.W
open ValuedFieldExtensions_6 (exists_intermediate_field_with_indep_generators trdeg_of_independent_coordinate_polynomials eval_eq_zero_of_mapped_theta_vanishing)
open AlgebraicCoordinates_1.MarkedFrame (GeneratedFunctionAlgebra filtered_span_condition polynomial_system_over_subfield Lift TorusCoordinateRealization polynomial_descent_of_iterate continuous_differential_condition)
noncomputable section
variable {κ k Ω W : Type} [Field κ] [Field k] [Field Ω] [Field W] [Algebra κ Ω] [Algebra κ W]

structure IntegralRealizationStep (G : DifferentialLieComparison κ 2) (m : ℕ) (ι : Fin 3 → GeneratedDegreeBound Ω 1) (q : GeneratedDegreeBound Ω 2) (m' : ℕ) (ι' : Fin 3 → GeneratedDegreeBound Ω 1) (q' : GeneratedDegreeBound Ω 2)
    (Φ : DifferentialLieComparison Ω 1) : Prop where
  pr : IntegralFieldRealization m ι q
  integral_realization : IntegralFieldRealization m' ι' q'
  app : ∃ c : Ω, c ≠ 0 ∧ ∀ t : Fin 2 → Ω, field_range_le_of_ratios_generate ι' (Φ.cont_diff_at_complex_linear_apply t) = c • G.cont_diff_at_complex_linear_apply (field_range_le_of_ratios_generate ι t)

section
variable {G : DifferentialLieComparison κ 2} {m m' m₂ m₂' : ℕ} {ι ι' ι₂ ι₂' : Fin 3 → GeneratedDegreeBound Ω 1} {q q' q₂ q₂' r : GeneratedDegreeBound Ω 2} {Φ Φ₂ : DifferentialLieComparison Ω 1}

theorem IntegralRealizationStep.on (h : IntegralRealizationStep G m ι q m' ι' q' Φ) (t : Fin 2 → Ω) : eval (G.cont_diff_at_complex_linear_apply (field_range_le_of_ratios_generate ι t)) q' = 0 := by
  obtain ⟨c, c0, e⟩ := h.app
  have := DominatesAckermann.on h.integral_realization dvd_rfl (Φ.cont_diff_at_complex_linear_apply t)
  rw [e] at this
  exact (mul_eq_zero.1 ((aeval_smul_of_homogeneous_3 h.integral_realization.hom.2 c _).symm.trans this)).resolve_left (pow_ne_zero _ c0)

variable [IsAlgClosed Ω]

theorem IntegralRealizationStep.finrank_adjoin_le_card_of_galois_labels (h : IntegralRealizationStep G m ι q m' ι' q' Φ) : Φ.d * m' = m * G.d := by
  obtain ⟨c, -, e⟩ := h.app
  obtain ⟨i, hi⟩ := h.integral_realization.ex
  refine (Φ.is_homogeneous_pull (h.integral_realization.hom.1 i)).inj_right ?_ ((map_ne_zero_iff _ Φ.pull_injective).2 hi)
  rw [show Φ.pull (ι' i) = C c * bind₁ ι (map (algebraMap κ Ω) (G.F i)) from MvPolynomial.funext fun t => by
    rw [eval_pull, map_mul, eval_C]
    exact (congrFun (e t) i).trans (congrArg (c * ·) ((witt_lift_and_cartier_image t _).trans (aeval_map_algebraMap Ω _ _)).symm)]
  exact (((G.hom i).map _).aeval ι h.pr.hom.1).C_mul c

theorem IntegralRealizationStep.prime_degree_bounds_map_cast_int_matrix (h : IntegralRealizationStep G m ι q m' ι' q' Φ) {n : ℕ} (hr : r.IsHomogeneous n)
    (z : ∀ t, eval (G.cont_diff_at_complex_linear_apply (field_range_le_of_ratios_generate ι t)) r = 0) : q' ∣ r := by
  obtain ⟨c, -, e⟩ := h.app
  refine (h.integral_realization.galois_prime_set_estimate hr).1 ((map_eq_zero_iff _ Φ.pull_injective).1 (MvPolynomial.funext fun t => ?_))
  rw [eval_pull, map_zero]
  exact (witt_lift_and_cartier_image _ r).trans (by rw [e, aeval_smul_of_homogeneous_3 hr]; exact mul_eq_zero_of_right _ (z t))

theorem power_series_map_of_derivations [CharZero Ω] (homogeneous_descent_of_ratio_generation : ratio_multiplier_intermediate_valuation_condition) (h₁ : IntegralRealizationStep G m ι q m' ι' q' Φ) (h₂ : IntegralRealizationStep G m₂ ι₂ q₂ m₂' ι₂' q₂' Φ₂) (d : q ∣ q₂) :
    m = m₂ ∧ ∃ M : Matrix (Fin 2) (Fin 2) Ω, M.det ≠ 0 ∧ (∀ t : Fin 2 → Ω, field_range_le_of_ratios_generate ι₂ t = field_range_le_of_ratios_generate ι (M *ᵥ t)) ∧
      (∀ t : Fin 2 → Ω, eval t Φ₂.exists_section_derivative_matrix = 0 → eval (M *ᵥ t) Φ.exists_section_derivative_matrix = 0) ∧ ∃ (M' : Matrix (Fin 2) (Fin 2) Ω) (c : Ω),
        M'.det ≠ 0 ∧ (∀ t : Fin 2 → Ω, field_range_le_of_ratios_generate ι' t = field_range_le_of_ratios_generate ι₂' (M' *ᵥ t)) ∧ ∀ t : Fin 2 → Ω, M' *ᵥ Φ.cont_diff_at_complex_linear_apply (M *ᵥ t) = c • Φ₂.cont_diff_at_complex_linear_apply t := by
  obtain ⟨rfl, M, hM, e⟩ := sta_101 homogeneous_descent_of_ratio_generation h₁.pr h₂.pr d
  obtain ⟨rfl, M', hM', e'⟩ := sta_101 homogeneous_descent_of_ratio_generation h₂.integral_realization h₁.integral_realization (h₂.prime_degree_bounds_map_cast_int_matrix h₁.integral_realization.hom.2 fun t => e t ▸ h₁.on _)
  obtain ⟨c₁, z₁, a₁⟩ := h₁.app
  obtain ⟨c₂, z₂, a₂⟩ := h₂.app
  obtain ⟨D, padic_field_derivation, hD⟩ := inj h₂.integral_realization
  obtain ⟨Θ, hΘ⟩ : ∃ Θ, Θ = (polynomial_expression_bound_map_of_monomials M hM).differential_lie_comparison (Φ.differential_lie_comparison (polynomial_expression_bound_map_of_monomials M' hM')) := ⟨_, rfl⟩
  have ap : ∀ t : Fin 2 → Ω, Θ.cont_diff_at_complex_linear_apply t = M' *ᵥ Φ.cont_diff_at_complex_linear_apply (M *ᵥ t) := fun t => by
    rw [hΘ, DifferentialLieComparison.composition_apply, DifferentialLieComparison.composition_apply, linear_fraction_apply, linear_fraction_apply]
  have dg : Θ.d = Φ₂.d := hΘ ▸ ((one_mul _).trans (mul_one _)).trans
    (Nat.eq_of_mul_eq_mul_right h₁.integral_realization.localized_indicator_weight_sub_eq (h₁.finrank_adjoin_le_card_of_galois_labels.trans h₂.finrank_adjoin_le_card_of_galois_labels.symm))
  have z : Φ₂.pull D * (Θ.F 0 * Φ₂.F 1 - Θ.F 1 * Φ₂.F 0) = 0 := MvPolynomial.funext fun t => by
    rw [map_zero, map_mul, map_sub, map_mul, map_mul, eval_pull]
    exact hD Ω (Φ₂.cont_diff_at_complex_linear_apply t) (Θ.cont_diff_at_complex_linear_apply t) (c₁ / c₂) (div_ne_zero z₁ z₂) (by
      rw [ap, ← e', a₁, a₂, e, smul_smul, div_mul_cancel₀ _ z₂])
  obtain ⟨c, hc⟩ := proportional_of_torsion Φ₂ (G := Θ.F) (dg ▸ Θ.hom 0) (sub_eq_zero.1 ((mul_eq_zero.1 z).resolve_left
    ((map_ne_zero_iff _ Φ₂.pull_injective).2 padic_field_derivation)))
  refine ⟨rfl, M, hM, e, fun t z => ?_, M', c, hM', e', fun t => (ap t).symm.trans (_root_.funext fun i => ?_)⟩
  · have j : Θ.exists_section_derivative_matrix = C c ^ 2 * Φ₂.exists_section_derivative_matrix := by
      rw [DifferentialLieComparison.exists_section_derivative_matrix, DifferentialLieComparison.exists_section_derivative_matrix, det_fin_two, det_fin_two]
      simp only [of_apply]
      rw [hc, hc, pderiv_C_mul, pderiv_C_mul, pderiv_C_mul, pderiv_C_mul]
      ring
    have := congrArg (eval t) j
    rw [map_mul, z, mul_zero, hΘ, DifferentialLieComparison.section_derivative_comp, DifferentialLieComparison.section_derivative_comp, map_mul, eval_pull, map_mul, eval_pull, linear_fraction_apply] at this
    exact (mul_eq_zero.1 ((mul_eq_zero.1 this).resolve_right (section_derivative_eval_ne_zero _ _))).resolve_left (section_derivative_eval_ne_zero _ _)
  · have := congrArg (eval t) (hc i)
    rwa [map_mul, eval_C] at this
end

variable {f : DifferentialLieComparison κ 2} {b : ℕ} {m : ℕ → ℕ} {ι : ℕ → Fin 3 → GeneratedDegreeBound Ω 1} {q : ℕ → GeneratedDegreeBound Ω 2} {φ : ℕ → DifferentialLieComparison Ω 1}

theorem bounded_realization_chain_shift (h : BoundedRealizationChain f b m ι q φ) (j : ℕ) :
    BoundedRealizationChain f b (fun s => m (j + s)) (fun s => ι (j + s)) (fun s => q (j + s)) fun s => φ (j + s) :=
  ⟨fun _ => h.pr _, fun _ => h.step _⟩

variable [IsAlgClosed Ω]

theorem integral_realization_step_pow (h : BoundedRealizationChain f b m ι q φ) (n : ℕ) : IntegralRealizationStep (f.pow n) (m 0) (ι 0) (q 0) (m n) (ι n) (q n) (comp φ n) := by
  refine ⟨(h.pr 0).2, (h.pr n).2, ?_⟩
  induction n with
  | zero => exact ⟨1, one_ne_zero, fun t => by
      rw [one_smul, f.pow_apply_eq_iterate_1]; exact congrArg _ (_root_.funext fun i => aeval_X t i)⟩
  | succ n ih =>
    obtain ⟨c, c0, e⟩ := ih
    obtain ⟨c', e'⟩ := h.step n
    have k : ∀ s : Fin 2 → Ω, field_range_le_of_ratios_generate (ι (n + 1)) ((φ n).cont_diff_at_complex_linear_apply s) = c' • f.cont_diff_at_complex_linear_apply (field_range_le_of_ratios_generate (ι n) s) := fun s => _root_.funext fun i => by
      have := congrArg (aeval s) (e' i)
      rwa [DifferentialLieComparison.aeval_pull, map_mul, aeval_C, witt_lift_and_cartier_image, aeval_map_algebraMap] at this
    refine ⟨c' * c ^ f.d, mul_ne_zero (fun z => ?_) (pow_ne_zero _ c0), fun t => ?_⟩
    · exact (φ n).linear_apply_ne_zero (one_ne_zero (α := Fin 2 → Ω)) ((h.pr (n + 1)).2.nz _ fun i =>
        (congrFun (k 1) i).trans (by rw [z, zero_smul]; rfl))
    · rw [admissible_local_sections.comp, DifferentialLieComparison.composition_apply, k, e, f.eval_homogeneous_smul, smul_smul, DifferentialLieComparison.pow_succ_composition, DifferentialLieComparison.composition_apply]

theorem initial_point_mem_open_of_bounded_chain [IsAlgClosed κ] (h : BoundedRealizationChain f b m ι q φ) : point_lies_in_open f b (q 0) :=
  ⟨(h.pr 0).2.prime, (gram_form_eq_quadratic_of_sum (h.pr 0).2).1, fun i => ⟨q i, (gram_form_eq_quadratic_of_sum (h.pr i).2).1, (gram_form_eq_quadratic_of_sum (h.pr i).2).2.trans_le (h.pr i).1,
    dvd_of_common_eval_zero (h.pr 0).2 (MvPolynomial.funext fun t => (witt_lift_and_cartier_image t _).trans ((aeval_map_subtype_rename _ _ _).trans (((integral_realization_step_pow h i).on t).trans
      (map_zero _).symm)))⟩⟩

theorem linear_apply_eq_mapped_matrix_mul_vec [IsAlgClosed k] [Algebra Ω W] (ρ : k →+* Ω) {L : Matrix (Fin 2) (Fin 2) k} (h : L.det ≠ 0) (s : Fin 2 → W) :
    (local_number_field_estimate ρ (polynomial_expression_bound_map_of_monomials L h)).cont_diff_at_complex_linear_apply s = L.map ((algebraMap Ω W).comp ρ) *ᵥ s :=
  _root_.funext fun i => by simp [base_change_polynomial_eq_map, polynomial_expression_bound_map_of_monomials, DifferentialLieComparison.cont_diff_at_complex_linear_apply, mulVec, dotProduct]

variable [CharZero Ω] [IsAlgClosed W] (homogeneous_descent_of_ratio_generation : ratio_multiplier_intermediate_valuation_condition)
include homogeneous_descent_of_ratio_generation

theorem map_polynomial_family (e : Ω →ₐ[κ] W) (h : BoundedRealizationChain f b m ι q φ) : BoundedRealizationChain f b m (fun j i => map (e : Ω →+* W) (ι j i))
    (fun j => map (e : Ω →+* W) (q j)) fun j => local_number_field_estimate (e : Ω →+* W) (φ j) :=
  ⟨fun j => ⟨(h.pr j).1, integral_realization_map_1 homogeneous_descent_of_ratio_generation _ (h.pr j).2⟩, fun j => (h.step j).elim fun c hc => ⟨e c, fun i => by
    have := congrArg (map (e : Ω →+* W)) (hc i)
    rwa [DifferentialLieComparison.pull, map_bind₁, map_mul, map_C, map_bind₁, MvPolynomial.map_map, e.comp_algebraMap] at this⟩⟩

theorem addition_formula_derivatives [IsAlgClosed κ] [IsAlgClosed k] [CharZero k] [CharZero W] [Algebra Ω W] [IsScalarTower κ Ω W] (ρ : k →+* Ω)
    {φ : ℕ → DifferentialLieComparison k 1} (h : BoundedRealizationChain f b m ι q fun j => local_number_field_estimate ρ (φ j)) {n : ℕ} {M₀ : Matrix (Fin 2) (Fin 2) Ω} (h0 : M₀.det ≠ 0)
    (h3 : ∀ v ∈ ({![1, 0], ![0, 1], ![1, 1]} : Set (Fin 2 → Ω)), eval (M₀ *ᵥ v) (comp (fun j => local_number_field_estimate ρ (φ j)) n).exists_section_derivative_matrix = 0)
    {w t : Fin 2 → W} (hw : AlgebraicIndependent Ω w) (ht : t = (polynomial_expression_bound_map_of_monomials M₀ h0).cont_diff_at_complex_linear_apply w) (j : ℕ) :
    ∃ U : Set W, U.Finite ∧ ∀ (Ψ : W →ₐ[κ] W) (a : W), a ≠ 0 → Ψ ∘ field_range_le_of_ratios_generate (ι 0) t = a • (f.pow j).cont_diff_at_complex_linear_apply (field_range_le_of_ratios_generate (ι 0) t) →
      map (algebraMap Ω W) (q 0) ∣ up W (f.pow j) (exists_map_of_cone_preserving Ψ (map (algebraMap Ω W) (q 0))) →
      Ψ (w 0 / w 1) ∈ U ∧ ∃ Θ : DifferentialLieComparison k 1, Θ.d = (f.pow j).d ∧ ∃ c : W, c ≠ 0 ∧ Ψ ∘ w = c • (local_number_field_estimate ρ Θ).cont_diff_at_complex_linear_apply t := by
  obtain ⟨𝓝, fin, h_arg_4237⟩ := norm ((algebraMap Ω W).comp ρ) (comp (fun s => φ (j + s)) n).section_derivative_matrix_homogeneous (DifferentialLieComparison.section_derivative_matrix_ne_zero _)
  obtain ⟨y, hy⟩ : ∃ y : Fin 2 → W, y = (local_number_field_estimate ρ (comp φ j)).cont_diff_at_complex_linear_apply t := ⟨_, rfl⟩
  refine ⟨_, fin.image fun L => (L.map ((algebraMap Ω W).comp ρ) *ᵥ y) 0 / (L.map ((algebraMap Ω W).comp ρ) *ᵥ y) 1,
    fun Ψ a a0 hx hq => ?_⟩
  have H : BoundedRealizationChain f b m (fun j i => map (algebraMap Ω W) (ι j i)) (fun j => map (algebraMap Ω W) (q j))
    fun j => local_number_field_estimate (algebraMap Ω W) (local_number_field_estimate ρ (φ j)) := map_polynomial_family homogeneous_descent_of_ratio_generation (IsScalarTower.toAlgHom κ Ω W) h
  obtain ⟨e, he⟩ : ∃ e, e = (Ψ : W →+* W).comp (algebraMap Ω W) := ⟨_, rfl⟩
  have H' : BoundedRealizationChain f b m (fun j i => map e (ι j i)) (fun j => map e (q j)) fun j => local_number_field_estimate e (local_number_field_estimate ρ (φ j)) :=
    he ▸ map_polynomial_family homogeneous_descent_of_ratio_generation (Ψ.comp (IsScalarTower.toAlgHom κ Ω W)) h
  have S := integral_realization_step_pow H j
  have pi : ∀ j (s : Fin 2 → W), field_range_le_of_ratios_generate (fun l => map (algebraMap Ω W) (ι j l)) s = field_range_le_of_ratios_generate (ι j) s := fun j s =>
    _root_.funext fun l => aeval_map_algebraMap W s _
  obtain ⟨em, M, hM, e1, automorphy_factor_norm_bounds, -⟩ := power_series_map_of_derivations homogeneous_descent_of_ratio_generation (integral_realization_step_pow (bounded_realization_chain_shift H j) n) (integral_realization_step_pow H' n) (S.prime_degree_bounds_map_cast_int_matrix ((h.pr 0).2.hom.2.map e) fun s => by
    have := on S.pr hq s
    rwa [aeval_map_subtype_rename, MvPolynomial.map_map, ← he] at this)
  beta_reduce at em e1 automorphy_factor_norm_bounds
  rw [differential_comparison_comp, section_derivative_matrix_map, differential_comparison_comp (algebraMap Ω W), differential_comparison_comp ρ fun s => φ (j + s), section_derivative_matrix_map, section_derivative_matrix_map, MvPolynomial.map_map] at automorphy_factor_norm_bounds
  have r := fun v wed_100 => automorphy_factor_norm_bounds (M₀.map e *ᵥ (e ∘ v)) (Eq.trans (congrArg (eval · _) (_root_.funext (e.map_mulVec M₀ v)).symm)
    ((eval_frobenius_scaling e _ _).trans ((congrArg e (h3 v wed_100)).trans (map_zero e))))
  obtain ⟨L, l1, analytic_at_of_local_condition, ν, hν⟩ := h_arg_4237 (M * M₀.map e) (by
    rw [det_mul, ← e.mapMatrix_apply, ← e.map_det]; exact mul_ne_zero hM ((_root_.map_ne_zero e).2 h0)) (by
    have c : ∀ a b : Ω, e ∘ ![a, b] = ![e a, e b] := fun a b => _root_.funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
    rintro _ (rfl | rfl | rfl) <;> rw [← mulVec_mulVec]
    · simpa only [c, map_one, map_zero] using r _ (.inl rfl)
    · simpa only [c, map_one, map_zero] using r _ (.inr (.inl rfl))
    · simpa only [c, map_one, map_zero] using r _ (.inr (.inr rfl)))
  obtain ⟨c, c0, hc⟩ := S.app
  have shifted_commutator_sandwich_eq_zero := hc t
  beta_reduce at shifted_commutator_sandwich_eq_zero
  rw [pi, pi, differential_comparison_comp, differential_comparison_comp, base_change_preserves_linear_evaluation, ← hy] at shifted_commutator_sandwich_eq_zero
  have mul_106 : field_range_le_of_ratios_generate (ι j) (M *ᵥ (Ψ ∘ t)) = Ψ ∘ field_range_le_of_ratios_generate (ι 0) t := (pi j _).symm.trans ((e1 _).symm.trans (_root_.funext fun l =>
    (eval_map _ _ _).trans (he ▸ (map_aeval t (Ψ : W →+* W) _).symm)))
  obtain ⟨D, padic_field_derivation, hD⟩ := inj (h.pr j).2
  have yi : AlgebraicIndependent Ω y := hy ▸ algebraic_independent_comparison _ (ht ▸ algebraic_independent_comparison _ hw)
  obtain ⟨μ, hμ⟩ := exists_bounded_integral_realization (u := y) (v := M *ᵥ (Ψ ∘ t)) (fun z => yi.ne_zero 0 (congrFun z 0)) ((mul_eq_zero.1 (hD W y _ (a / c)
    (div_ne_zero a0 c0) (by rw [mul_106, hx, shifted_commutator_sandwich_eq_zero, smul_smul, div_mul_cancel₀ _ c0]))).resolve_left
      fun z => padic_field_derivation (yi.eq_zero_of_aeval_eq_zero _ z))
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : Ψ ∘ t = M₀.map e *ᵥ (Ψ ∘ w) := _root_.funext fun l => by
    rw [ht, linear_fraction_action_eq_matrix_mul_vec, he]; exact (Ψ : W →+* W).map_mulVec _ _ _
  have scaled_product_le_scaled_sq : Ψ ∘ w = (ν * μ) • L.map ((algebraMap Ω W).comp ρ) *ᵥ y := by
    rw [mul_smul, ← mulVec_smul _ μ, ← hμ, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc, ← smul_mulVec, hν, one_mulVec]
  have n0 : ν * μ ≠ 0 := left_ne_zero_of_mul ((congrFun scaled_product_le_scaled_sq 0).symm.trans_ne ((_root_.map_ne_zero Ψ).2 (hw.ne_zero 0)))
  refine ⟨⟨L, l1, ?_⟩, (comp φ j).differential_lie_comparison (polynomial_expression_bound_map_of_monomials L analytic_at_of_local_condition), ?_, _, n0, by rw [local_estimate_comparison, DifferentialLieComparison.composition_apply, ← hy, linear_apply_eq_mapped_matrix_mul_vec, scaled_product_le_scaled_sq]⟩
  · rw [map_div₀]
    exact (mul_div_mul_left _ _ n0).symm.trans (congrArg₂ (· / ·) (congrFun scaled_product_le_scaled_sq 0) (congrFun scaled_product_le_scaled_sq 1)).symm
  · have := (integral_realization_step_pow h j).finrank_adjoin_le_card_of_galois_labels
    rw [differential_comparison_comp, show m j = m 0 from em, mul_comm (m 0)] at this
    exact (mul_one _).trans (Nat.eq_of_mul_eq_mul_right (h.pr 0).2.localized_indicator_weight_sub_eq this)

end
end AlgebraicCoordinates_1.DominatesAckermann
