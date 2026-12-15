import P.ExistsCommonAlgebraicGermScaling_M80438
import P.ExistsFiniteFiberOffExceptionalSet_M42865
import P.EvalEqZeroOfMappedThetaVanishing_M81562

set_option autoImplicit false
set_option linter.deprecated false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace PolynomialMethods.M.IntegralPolynomial
open MvPolynomial Matrix K K.P AckermannBounds_1 finite_scale_index finite_scale_index.valuation_polynomial_data_1 finite_scale_index.valuation_polynomial_data_1.CompatibleLevelOperators finite_scale_index.IntegralValuations finite_scale_index.exists_large_orbit_image_subset
open scoped finite_scale_index.valuation_polynomial_data_1.constantZero_1
variable {T : CompatibleLevelOperators} {m : T.PadicComplexRealization} {ξ : T.X} {F : ℕ → ℕ}
theorem evaluation_via_optional_variable (x : T.X) (P : MvPolynomial m.κ Alg_100) : aeval (smul_mixed_monomial_inl m x) P = T.ev x (aeval m.z P) := (comp_aeval_apply _ _ _).symm
theorem spec (h : GeneralPosition_1 ξ) (w) (u : w ∈ Set.range (smul_mixed_monomial_inl m)) (P : MvPolynomial m.κ Alg_100) (z : aeval (smul_mixed_monomial_inl m ξ) P = 0) : aeval w P = 0 := by
  obtain ⟨x, rfl⟩ := u
  rw [evaluation_via_optional_variable, (map_eq_zero_iff _ h).1 ((evaluation_via_optional_variable ξ P).symm.trans z), map_zero]
theorem is_integral_int_cast_complex (m : T.PadicComplexRealization) : (aeval (R := Alg_100) m.z).toRingHom.IsIntegral := fun a => by
  obtain ⟨P, p, q, r⟩ := m.alg_hom_eq_of_separable_pow a
  obtain ⟨Q, rfl, -, k⟩ := Polynomial.lifts_and_natDegree_eq_and_monic ((Polynomial.lifts_iff_coeff_lifts
    (f := (aeval (R := Alg_100) m.z).toRingHom) P).2 fun n => (Algebra.adjoin_range_eq_range_aeval _ _).le ((m.full _).1 (r n).1)) p
  exact ⟨Q, k, (Polynomial.eval_map _ _).symm.trans q⟩
variable (g : GradedFractionGenerators F)
include g
theorem val (id : minimal_prime_count_and_generator_bounds) : prime_field_principle (mem_succ_of_bounded_iteration F) := fun T m R h ξ x f d gen fx n r => by
  let s := product_coordinate_model_of_automorphic_norm g h.1
  have : ScaleDominates s (Fintype.card m.κ) 1 := ⟨h.2.1.trans (s.up (i := 0))⟩
  have lc := exists_column_choice_for_det_product (s := s) (τ := Unit) (c := fun _ => T.ev ξ f / T.ev ξ d) g id (o097893 s _ _) (o097893 s _ _) (expression_bound_condition_mono h.2.2.2.2.2 (s.up (i := 0))) ⟨ξ, rfl⟩ (spec gen)
    fun _ => (r ()).imp fun _ q => ⟨closed_projective_embedding_mono q.1 (s.up (i := 0)), q.2⟩
  have n' : T.ev ξ d ≠ 0 := fun z => n (by rw [(map_eq_zero_iff _ gen).1 z, map_zero])
  have := fun Q : {Q // ZeroFreePolydisc (s.arithmetic_function_family_of_intertwining 12) Q ∧ eval (Sum.elim (smul_mixed_monomial_inl m ξ) fun _ : Unit => T.ev ξ f / T.ev ξ d) Q = 0} => (PadicComplexValuation.reindex_bounded_family (s := s) (generated_degree_bound_of_zero_free Q.2.1)).comp
  refine exists_bounded_degree_coefficients (s := s) g (fun w => ∀ Q : {Q // ZeroFreePolydisc (s.arithmetic_function_family_of_intertwining 12) Q ∧ eval (Sum.elim (smul_mixed_monomial_inl m ξ) fun _ : Unit => T.ev ξ f / T.ev ξ d) Q = 0},
    eval (Sum.elim w.1 fun _ => w.2) Q.1 = 0) 99 (fun ⟨_, a, z⟩ => ?_) (Set.Finite.countable ?_)
  · obtain ⟨Q, rfl⟩ := lift a
    obtain ⟨u, N, e⟩ := exists_valuation_extension_adjoin (L := ℂ) m.z f d Q
    refine (eval_map _ _ _).trans ((e _ n).trans ?_)
    rw [(map_eq_zero_iff _ gen).1 ((div_eq_zero_iff.1 ((e _ n').symm.trans ((eval_map _ _ _).symm.trans z))).resolve_right
      (pow_ne_zero _ n')), map_zero, zero_div]
  obtain ⟨p, p1, p2⟩ := is_integral_int_cast_complex m f
  obtain ⟨H, rfl⟩ := (Algebra.adjoin_range_eq_range_aeval _ _).le ((m.full _).1 fx)
  have e : ∀ (x : T.X) (y : ℂ), aeval (Sum.elim (smul_mixed_monomial_inl m x) fun _ : Unit => y) (p.eval₂ (rename .inl).toRingHom (rename .inl H * X (.inr ()))) =
      p.eval₂ ((T.ev x).toRingHom.comp (aeval m.z).toRingHom) (T.ev x (aeval m.z H) * y) := fun x y =>
    (Polynomial.hom_eval₂ _ _ (aeval (R := Alg_100) (Sum.elim (smul_mixed_monomial_inl m x) fun _ : Unit => y)).toRingHom _).trans (congrArg₂ (p.eval₂ · ·)
      (RingHom.ext fun P => (aeval_rename _ _ _).trans (evaluation_via_optional_variable x P))
      ((map_mul _ _ _).trans (congrArg₂ _ ((aeval_rename _ _ _).trans (evaluation_via_optional_variable x H)) (aeval_X _ _))))
  have z := lc _ ((e ξ _).trans ((congrArg (p.eval₂ _) (mul_div_cancel₀ (T.ev ξ f) n')).trans
    ((Polynomial.hom_eval₂ _ _ (T.ev ξ).toRingHom f).symm.trans (by rw [p2, map_zero]))))
  exact ((Polynomial.finite_setOf_isRoot (p1.map _).ne_zero).preimage (mul_right_injective₀ n).injOn).subset fun y u =>
    (Polynomial.eval_map _ _).trans ((e x y).symm.trans ((eval_map _ _ _).symm.trans ((Ideal.span_le (I := RingHom.ker
      (eval (Sum.elim (smul_mixed_monomial_inl m x) fun _ => y)))).2 (fun Q v => u ⟨Q, v⟩) z)))
omit g in
theorem algebraic_over_coordinate_adjoin {x I τ} (n : T.ev x (m.z (I 0) * m.J I) ≠ 0) (t : relation_witness_compatible m x I τ) (f : T.R) :
    IsAlgebraic (Algebra.adjoin Alg_100 (Set.range (m.z ∘ I))) f := by
  obtain ⟨-, -, -, -, k⟩ := constantZero_1.exists_chart_for_parameter_fiber m I fun z => n (by rw [z, map_zero])
  refine is_algebraic_of_mul_le_span_pow T.ι local_inclusion_injective (algebraicIndependent_iff.2 fun P z => map_injective _ (algebraMap Alg_100 ℂ).injective
    (MvPolynomial.funext fun w => ?_)) fun D d z => ?_
  · have : ((coeToMvPowerSeries.algHom ℂ).restrictScalars Alg_100).comp (aeval fun b => C (smul_mixed_monomial_inl m x (I b)) + X b) = τ.comp (aeval (m.z ∘ I)) :=
      MvPolynomial.algHom_ext fun b => by simp [t.2, smul_mixed_monomial_inl]
    have := congrArg ((aeval fun b => w b - smul_mixed_monomial_inl m x (I b)).restrictScalars Alg_100) 
      (show aeval (fun b => C (smul_mixed_monomial_inl m x (I b)) + X b) P = 0 by simpa [z] using AlgHom.congr_fun this P)
    rw [comp_aeval_apply] at this
    simpa [aeval_def] using this
  · have d' : residue_derivation_compatible T.ι (D ∘ T.ι) := ⟨fun a b => (congrArg D (map_add _ a b)).trans (d.1 _ _), fun a b => (congrArg D (map_mul _ a b)).trans (d.2 _ _)⟩
    obtain ⟨ψ, e⟩ := d'.hom
    exact d'.hypersurface_bound_of_jacobian (A := m.A ⊤ ⊤) local_inclusion_injective (fun a => (e _).2.symm.trans (congrArg TrivSqZeroExt.snd (m.generated_subring_le
      (S := ψ.eqLocus ((TrivSqZeroExt.inlHom _ _).comp T.ι)) (fun c _ => TrivSqZeroExt.ext (e _).1 ((e _).2.trans (constantZero_1.derivation_algebraic_eq_zero_2 d c)))
      (fun i => TrivSqZeroExt.ext (e _).1 ((e _).2.trans (k D d z i))) a.2))) (m.is_integral_over_top f).isAlgebraic
theorem exists_unique_power_series_lift (exists_injective_aeval_in_adjoin : subst_hom_valuation_extension F) (exists_uniform_residue_bound : local_field_valuation_condition_2 F) (exists_pullback_graph_subgroup : graded_vanishing_filtration_bound_1 F) : intermediate_field_ideal_condition_2 (mem_succ_of_bounded_iteration F) := fun T m R h x I τ f b xs n t sf => by
  classical
  let s := product_coordinate_model_of_automorphic_norm g h.1
  have : ScaleDominates s (Fintype.card m.κ) 0 := ⟨h.2.1⟩
  have : ScaleDominates s T.n 0 := ⟨h.2.2.2.1⟩
  have := finite_closure_of_mul_sub_mul (s := s) g
  obtain ⟨ξ, gen⟩ := (exists_injective_aeval_in_adjoin T m R h).2.1
  have := (HasBoundedRelationComplexity.reindex_bounded_family (s := s) (R := s.arithmetic_function_family_of_intertwining 1) (exists_pullback_graph_subgroup T m R h Unit (fun _ => f) (o097893 s _ 0) fun _ => sf)).comp
  obtain ⟨P, p1, p2, y, projection_eq_of_bracket_eq_zero⟩ := exists_bounded_degree_coefficients (s := s) g (fun w : (Fin (T.n + 1) → ℂ) × ℂ => ∃ v : m.κ → ℂ,
    (v, fun _ : Unit => w.2) ∈ Set.range (fun x => (smul_mixed_monomial_inl m x, fun _ : Unit => T.ev x f)) ∧ v ∘ I = w.1) 20 ⟨_, ⟨ξ, rfl⟩, rfl⟩
    ((exi_113 (algebraic_over_coordinate_adjoin n t f) gen).countable.mono (by
      rintro y ⟨v, ⟨x, e⟩, u⟩
      obtain rfl : smul_mixed_monomial_inl m x = v := congrArg Prod.fst e
      exact ⟨T.ev x, fun a v => AlgHom.eqOn_adjoin_iff.2 (by rintro _ ⟨i, rfl⟩; exact congrFun u i) v, congrFun (congrArg Prod.snd e) ()⟩)) (by decide) ()
  refine exists_glued_residue_data (s := s) g (o097893 s _ _) (y := smul_mixed_monomial_inl m x ∘ I) (fun i => is_dependent_over_set_mono_1 (xs (I i.1, ())) (s.up (i := 0))) (t.1 f ▸ projector_data_of_scale_dominance (s := s) (j := 1) g
    (fun i => is_dependent_over_set_mono_1 (xs i) (s.up (i := 0))) (((exists_uniform_residue_bound T m R h f).2 sf).1 x)) p1 projection_eq_of_bracket_eq_zero ?_ (b, ())
  obtain ⟨P, rfl⟩ := lift p1
  have : aeval (Sum.elim (fun i => m.z (I i.1)) fun _ => f) P = 0 := (map_eq_zero_iff _ gen).1 ((comp_aeval_apply _ _ _).trans
    ((congrArg (aeval · P) (funext (by rintro (_ | _) <;> rfl))).trans ((eval_map _ _ _).symm.trans p2)))
  rw [aeval_map_algebraMap, ← map_zero τ, ← this, comp_aeval_apply]
  exact congrArg (aeval · P) (funext (Sum.rec (fun i => (t.2 _).symm) fun _ => rfl))
theorem aev_100 (id : minimal_prime_count_and_generator_bounds) (definable_coordinate_bounds : parametrization_local_valuation_hypothesis F) : coordinate_ratio_analyticity_and_matrix_ode (mem_succ_of_bounded_iteration F) := fun T m R h ξ e t t' gen he r => by
  classical
  let s := product_coordinate_model_of_automorphic_norm g h.1
  by_cases d0 : (of fun a b => T.d a (t b)).det = 0
  · unfold CompatibleLevelOperators.compact_chart_density_gluing
    rw [d0, zero_pow T.kpos.ne', mul_zero, map_zero, mul_zero, div_zero, map_zero]
    exact fun _ => ⟨X (.inr ()), zero_free_polydisc_variable (exists_rescaled_parameter_bounds (s.definable_vector_combination 99)) _, eval_X _, 1, (eval_X _).trans_ne one_ne_zero⟩
  have : ScaleDominates s (Fintype.card m.κ) 1 := ⟨h.2.1.trans (s.up (i := 0))⟩
  have : ScaleDominates s T.n 0 := ⟨h.2.2.2.1⟩
  have : ScaleDominates s T.k 0 := ⟨h.2.2.2.2.1⟩
  have := finite_closure_of_mul_sub_mul (s := s) g
  let E : T.Ω →ₐ[Alg_100] ℂ := ⟨e, fun c => (he _).trans ((T.ev ξ).commutes c)⟩
  let c : m.κ ⊕ Fin T.n ⊕ Fin T.n → T.Ω := Sum.elim (T.ι ∘ m.z) (T.φ ∘ Sum.elim t t')
  have r' : ∀ j, ArithmeticProjectorData ℂ (s.arithmetic_function_family_of_intertwining j) (smul_mixed_monomial_inl m ξ) fun l => e (c (.inr l)) := fun j => by
    rintro ⟨b | b, -⟩
    exacts [(r (b, .inl ())).imp fun _ q => ⟨closed_projective_embedding_mono q.1 (s.up (i := 0)), q.2⟩, (r (b, .inr ())).imp fun _ q => ⟨closed_projective_embedding_mono q.1 (s.up (i := 0)), q.2⟩]
  have aeval_tower_eq_eval_map : ∀ P : MvPolynomial _ Alg_100, eval (Sum.elim (smul_mixed_monomial_inl m ξ) fun l => e (c (.inr l))) (map (algebraMap Alg_100 ℂ) P) = E (aeval c P) := fun P =>
    (eval_map _ _ _).trans ((congrArg (aeval · P) (funext (Sum.rec (fun i => (he _).symm) fun _ => rfl))).trans
      (comp_aeval_apply _ E P).symm)
  have lc := exists_column_choice_for_det_product (s := s) g id (o097893 s _ _) (o097893 s _ _) (expression_bound_condition_mono h.2.2.2.2.2 (s.up (i := 0))) ⟨ξ, rfl⟩ (spec gen) (r' 1)
  generalize hN : (of fun a b => T.d a (t b)) = N at d0
  have ex : ∀ a, ∃ D, residue_derivation_compatible (RingHom.id _) D ∧ ∀ y, D (T.φ y) = T.φ (N⁻¹ a ⬝ᵥ fun l => T.d l y) := fun a => by
    obtain ⟨ψ, p⟩ := residue_derivation_compatible.hom (i := T.φ) (δ := fun y => T.φ (N⁻¹ a ⬝ᵥ fun l => T.d l y))
      ⟨fun u v => by simp [dotProduct, mul_add, Finset.sum_add_distrib], fun u v => by
        simp [dotProduct, mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_comm, mul_left_comm]⟩
    exact (exists_linear_combination_witness T.φ.injective ψ fun y => (p y).1).imp fun D q => ⟨q.1, fun y => (q.2 y).trans (p y).2⟩
  choose D d1 d2 using ex
  have := fun (Q : {Q // ZeroFreePolydisc (s.arithmetic_function_family_of_intertwining 12) Q ∧ eval (Sum.elim (smul_mixed_monomial_inl m ξ) fun l => e (c (.inr l))) Q = 0}) l =>
    (PadicComplexValuation.reindex_bounded_family (s := s) (generated_degree_bound_of_zero_free (period_mul_vec_eq_zero Q.2.1 l))).comp
  have first_factor_relation_of_product : ∀ a (Q : {Q // ZeroFreePolydisc (s.arithmetic_function_family_of_intertwining 12) Q ∧ eval (Sum.elim (smul_mixed_monomial_inl m ξ) fun l => e (c (.inr l))) Q = 0}),
      ∑ l, e (D a (c l)) * eval (Sum.elim (smul_mixed_monomial_inl m ξ) fun l => e (c (.inr l))) (pderiv l Q.1) = 0 := fun a ⟨_, u, z⟩ => by
    obtain ⟨Q, rfl⟩ := lift u
    have := congrArg e (value_direct_sum_ge_log_card (d1 a) (constantZero_1.derivation_algebraic_eq_zero_2 (d1 a)) c Q)
    rw [(map_eq_zero E).1 ((aeval_tower_eq_eval_map Q).symm.trans z), (d1 a).exists_bounded_local_ideal_expansion, map_zero, map_sum] at this
    exact (Finset.sum_congr rfl fun l _ => by rw [pderiv_map, aeval_tower_eq_eval_map, map_mul]; rfl).trans this.symm
  have t1 : ∀ a b, e (D a (c (.inr (.inl b)))) = (1 : Matrix _ _ ℂ) a b := fun a b => by
    have := congrFun₂ (nonsing_inv_mul N (Ne.isUnit d0)) a b
    rw [show c (.inr (.inl b)) = T.φ (t b) from rfl, d2, show (N⁻¹ a ⬝ᵥ fun l => T.d l (t b)) = (N⁻¹ * N) a b by rw [← hN]; rfl, this]
    simp [one_apply, apply_ite]
  refine definable_coordinate_bounds _ _ (s.arithmetic_function_family_of_intertwining 98) (s.definable_vector_combination _) (o097893 s _ _) (o097893 s _ _) _ _ _ (r' 98) (exists_bounded_degree_coefficients (s := s) g
    (fun w : ((m.κ → ℂ) × (Fin T.n ⊕ Fin T.n → ℂ)) × ℂ => ∃ V : Fin T.n → m.κ ⊕ Fin T.n ⊕ Fin T.n → ℂ,
      (∀ a (Q : {Q // ZeroFreePolydisc (s.arithmetic_function_family_of_intertwining 12) Q ∧ eval (Sum.elim (smul_mixed_monomial_inl m ξ) fun l => e (c (.inr l))) Q = 0}),
        ∑ l, V a l * eval (Sum.elim w.1.1 w.1.2) (pderiv l Q.1) = 0) ∧ (∀ a b, V a (.inr (.inl b)) = (1 : Matrix _ _ ℂ) a b) ∧
      w.2 = (of fun a b => V a (.inr (.inr b))).det ^ T.k) 98 ⟨fun a l => e (D a (c l)), first_factor_relation_of_product, t1, ?_⟩
    ((Set.countable_singleton ((of fun a b => e (D a (c (.inr (.inr b))))).det ^ T.k)).mono ?_))
  · rw [CompatibleLevelOperators.compact_chart_density_gluing, CompatibleLevelOperators.compact_chart_density_gluing, hN, mul_div_mul_left _ _ ((map_ne_zero_iff _ local_inclusion_injective).2 T.denominator_ne_zero_and_spec.1), ← map_div₀, mul_div_mul_left _ _ T.h.ne_zero,
      ← div_pow, div_eq_inv_mul, ← Ring.inverse_eq_inv, ← det_nonsing_inv, ← det_mul, map_pow, map_pow, RingHom.map_det, RingHom.map_det]
    exact congrArg (·.det ^ _) (Matrix.ext fun a b => congrArg e (d2 a (t' b)).symm)
  · rintro _ ⟨V, v1, v2, rfl⟩
    refine congrArg (·.det ^ _) (Matrix.ext fun a b => sub_eq_zero.1 (matrix_abs_value_polynomial_direction E c (fun l => V a l - e (D a (c l))) (fun P z => ?_) (.inr (.inr b))
      fun D' d k => constantZero_1.map_coefficients_of_algebra_compatibility (hN ▸ d0 :) d (fun b => k (.inr (.inl b)) (sub_eq_zero.2 ((v2 a b).trans (t1 a b).symm))) _))
    simp only [← aeval_tower_eq_eval_map, ← pderiv_map]
    have := lc P ((eval_map _ _ _).symm.trans ((aeval_tower_eq_eval_map P).trans (by rw [z, map_zero])))
    generalize map (algebraMap Alg_100 ℂ) P = Q at this
    refine And.right (a := eval (Sum.elim (smul_mixed_monomial_inl m ξ) fun l => e (c (.inr l))) Q = 0) ?_
    induction this using Submodule.span_induction with
    | mem Q u => exact ⟨u.2, by simp only [sub_mul, Finset.sum_sub_distrib]; exact sub_eq_zero.2 ((v1 a ⟨Q, u⟩).trans (first_factor_relation_of_product a ⟨Q, u⟩).symm)⟩
    | zero => simp
    | add _ _ _ _ p q => simp only [map_add, mul_add, Finset.sum_add_distrib, p.1, p.2, q.1, q.2, add_zero, and_self]
    | smul u _ _ p => simp only [smul_eq_mul, pderiv_mul, map_add, map_mul, p.1, mul_zero, zero_add, mul_left_comm _ (eval _ u),
        ← Finset.mul_sum, p.2, and_self]
theorem prime_field_principle_of_iteration : prime_field_principle (mem_succ_of_bounded_iteration F) := val g box_parametrization_principle.eval_eq_zero_of_mapped_theta_vanishing
theorem analytic_polynomial_bound_of_valuation (definable_coordinate_bounds : parametrization_local_valuation_hypothesis F) : coordinate_ratio_analyticity_and_matrix_ode (mem_succ_of_bounded_iteration F) := aev_100 g box_parametrization_principle.eval_eq_zero_of_mapped_theta_vanishing definable_coordinate_bounds

end PolynomialMethods.M.IntegralPolynomial
