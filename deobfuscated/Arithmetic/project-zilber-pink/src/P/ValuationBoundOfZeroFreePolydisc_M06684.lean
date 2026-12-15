import P.ExistsBoundedMonomialRepresentation_M04964
import P.ExistsCommonAlgebraicGermScaling_M80438
import P.FieldRangeLeOfRatiosGenerate_M81188
import P.FieldRangeLeOfRatiosGenerate_M97992
import P.IsIntegralOfPrimeLocalTests_M16811
import P.FgAdjoinAndIsTranscendenceBasis_M94744
import P.ExistsResidueSpecialization_M84293

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.M.IntegralPolynomialRelations_1
open MvPolynomial PolynomialMethods.K AckermannBounds_1 finite_scale_index finite_scale_index.valuation_polynomial_data_1 finite_scale_index.valuation_polynomial_data_1.CompatibleLevelOperators.PadicComplexRealization PolynomialMethods.NumberFieldPolynomials_5
open finite_scale_index.valuation_polynomial_data_1.CompatibleLevelOperators hiding X ext
variable {T : CompatibleLevelOperators} {m : T.PadicComplexRealization} {R : ℕ} {ι : Type} {b : ι → T.R}
set_option synthInstance.maxSize 9999 in
set_option synthInstance.maxHeartbeats 400000 in
theorem valuation_bound_of_zero_free_polydisc {κ : Type} [Fintype κ] (B : ContainsSpecialLinear_1 R) (n : Fintype.card κ ≤ R) {G : (κ → ℂ) → Prop} (g : bounded_automorphy_condition R G) {P : ι → MvPolynomial κ ℂ}
    (p : ∀ I, ZeroFreePolydisc R (P I)) (s : Finset κ) : expression_bound_condition complex_automorphic_norm (A 1 R) fun O (_ : Unit) => ¬ ∃ u, G u ∧ (∀ i, u i ∈ O.1 ∧ (i ∈ s → O.1.valuation (u i) = 1)) ∧
      ∀ I, ¬ O.1.valuation (eval u (P I)) = 1 := by
  classical
  have : ScaleDominates (det_102 B) (Fintype.card κ) 0 := ⟨n⟩
  have := (HasBoundedRelationComplexity.reindex_bounded_family (s := det_102 B) g).commuting_span_involution_bound.comp
  have := fun I => PadicComplexValuation.flat_step_of_bounded_projectors (s := det_102 B) (p I)
  exact bounded_relation_estimate B
theorem exists_unit_valuation_family [Fintype ι] (h : integer_exponent_data m R) (s : ∀ I, GermExpressionBound m R (b I)) (n : ∀ x, ∃ I, T.ev x (b I) ≠ 0) :
    Ab (A 1 R) fun _ V => (∀ I, b I ∈ m.A V ⊤) ∧ ∀ x, m.WittCoordinateLift V x → ∃ I, V.valuation (T.ev x (b I)) = 1 := by
  choose P p e using s
  have ev : ∀ x I, T.ev x (b I) = eval (smul_mixed_monomial_inl m x) (map (algebraMap Alg_100 ℂ) (P I)) := fun x I => by rw [e, comp_aeval_apply, eval_map]; rfl
  obtain ⟨N, p0, o⟩ := integer_exponent_data.B.exists_valuation_unit_coordinates (m := m) b (fun I => (m.full _).2 ((Algebra.adjoin_range_eq_range_aeval _ _).ge ⟨_, (e I).symm⟩)) n
  refine fun q hq l V v => ⟨fun I => ?_, fun x k => by_contra fun z => ?_⟩
  · rw [e, (P I).as_sum, map_sum]
    exact sum_mem fun μ _ => by
      rw [aeval_monomial]
      exact mul_mem (derivation_variable_mem_supported _ (algebraic_eventually_mem_valuation_ring (K.P.dependent_map (algebraMap Alg_100 ℂ) ((p I).2 μ)) q hq ((polynomial_sum_range_bound le_rfl).trans_lt l) V v :))
        (prod_mem fun i _ => pow_mem (m.coordinate_mem_of_irreducible_chart _ _) _)
  obtain ⟨c, c1, c2⟩ := (witt_coordinate_lift_iff.1 k).2
  refine box_parametrization_principle.valuation_bound_of_derivation_basis _ (fun O _ => ¬ ∃ u, u ∈ Set.range (smul_mixed_monomial_inl m) ∧ (∀ i, u i ∈ O ∧ (i ∈ c.support → O.valuation (u i) = 1)) ∧
    ∀ I, ¬ O.valuation (eval u (map (algebraMap Alg_100 ℂ) (P I))) = 1) (exi_138 h.1) (valuation_bound_of_zero_free_polydisc h.1 h.2.1 h.2.2.2.2.2 (fun I => ⟨le_trans (Finset.sup_mono
      (support_map_subset (algebraMap Alg_100 ℂ) (P I))) (p I).1, fun μ => by rw [coeff_map]; exact K.P.dependent_map _ ((p I).2 μ)⟩) _) (fun n => ?_) q hq l V v
    ⟨_, ⟨x, rfl⟩, fun i => ⟨k.1 i, c2 i⟩, fun I t => z ⟨I, ev x I ▸ t⟩⟩
  obtain ⟨q, hq, l, O, v, -⟩ := Z.IntegralPolynomialRelations_1.height_data_reindex 1 (N + n) one_pos
  refine ⟨q, hq, by omega, O, v, ?_⟩
  rintro ⟨_, ⟨x, rfl⟩, u, z⟩
  obtain ⟨I, t⟩ := (o q hq (Nat.not_dvd_of_pos_of_lt p0 (by omega)) O v).2 x (witt_coordinate_lift_iff.2 ⟨fun i => (u i).1, c, c1, fun i => (u i).2⟩)
  exact z I (ev x I ▸ t)
set_option synthInstance.maxSize 9999 in
set_option synthInstance.maxHeartbeats 400000 in
theorem projective_parameter_transfer (B : ContainsSpecialLinear_1 R) {Y : Type} {U : Set Y} {r r' a a' : ℕ} {θ : Y → Fin r → ℂ} {θ' : Y → Fin r' → ℂ} {f : ι → Fin a → Fin r}
    {f' : m.κ → Fin a' → Fin r'} {π : T.X → Y} (p : ∀ x, π x ∈ U) (exists_injective_matrix_extension : ∀ y ∈ U, ∃ x, ∀ u : ℂˣ, π (u • x) = y) (fx : ∀ I, b I ∈ T.exists_base_coordinates_of_galois_stable_line m.Γ)
    (v : ∀ x, ∃ s ≠ 0, ∀ I, T.ev x (b I) = s * ∏ k, θ (π x) (f I k)) (v' : ∀ x, ∃ s ≠ 0, ∀ i, smul_mixed_monomial_inl m x i = s * ∏ k, θ' (π x) (f' i k))
    (g : bounded_automorphy_condition R (joint_value_condition U θ' θ)) (l : r ≤ R ∧ r' ≤ R ∧ a ≤ R ∧ a' ≤ R ∧ Fintype.card m.κ ≤ R) (ξ I J) :
    ArithmeticProjectorData ℂ (A 2 (A 1 R)) (smul_mixed_monomial_inl m ξ) (T.ev ξ (b I) / T.ev ξ (b J)) := by
  have k : ∀ x (s : ℂ), s ≠ 0 → T.ev x (b I) / T.ev x (b J) = (∏ k, (s • θ (π x)) (f I k)) / ∏ k, (s • θ (π x)) (f J k) := fun x s n => by
    obtain ⟨c, c0, q⟩ := v x
    simp [q, Finset.prod_mul_distrib, mul_div_mul_left, c0, n]
  refine ((box_parametrization_principle.polynomial_methods_valuation_extension_principle (m.κ → ℂ) ℂ _ (exi_138 B) (polynomial_sum_range_bound (by simpa [smooth_transition_chain_rule, WeightedAutomorphyFactor.ι] using l.2.2.2.2)) (P.exists_rescaled_parameter_bounds (exi_138 B) (k := 1)) (fun _ u => ∃ p q s, joint_value_condition U θ' θ (p, q) ∧
    ¬ s = 0 ∧ (∀ i, u.1 i = s * ∏ k, p (f' i k)) ∧ (∏ k, q (f J k) = 0 → u.2 = 0) ∧ (¬ ∏ k, q (f J k) = 0 → u.2 * ∏ k, q (f J k) = ∏ k, q (f I k)))
      ?_ () _ _ ?_).2 ((Set.countable_singleton (T.ev ξ (b I) / T.ev ξ (b J))).mono ?_)).1
  · generalize joint_value_condition U θ' θ = G at g
    have : ScaleDominates (det_102 B) r 0 := ⟨l.1⟩
    have : ScaleDominates (det_102 B) r' 0 := ⟨l.2.1⟩
    have : ScaleDominates (det_102 B) a 0 := ⟨l.2.2.1⟩
    have : ScaleDominates (det_102 B) a' 0 := ⟨l.2.2.2.1⟩
    have : ScaleDominates (det_102 B) (Fintype.card m.κ) 0 := ⟨l.2.2.2.2⟩
    have := (HasBoundedRelationComplexity.reindex_bounded_family (s := det_102 B) g).comp
    exact bounded_relation_estimate B
  · obtain ⟨s, n, w⟩ := v' ξ
    exact ⟨_, _, s, ⟨_, p ξ, 1, 1, one_ne_zero, one_ne_zero, rfl⟩, n, fun i => (w i).trans (by rw [one_smul]),
      fun z => (k ξ 1 one_ne_zero).trans (div_eq_zero_iff.2 (.inr z)), fun z => (eq_div_iff z).1 (k ξ 1 one_ne_zero)⟩
  rintro d ⟨_, _, s, ⟨y, o, t', t, n', n, ⟨⟩⟩, s0, q, z, z'⟩
  obtain ⟨x, w⟩ := exists_injective_matrix_extension y o
  obtain ⟨c, c0, w'⟩ := v' x
  obtain ⟨u, e⟩ : ∃ u : ℂˣ, smul_mixed_monomial_inl m ξ = smul_mixed_monomial_inl m (u • x) := ⟨Units.mk0 _ (div_ne_zero (mul_ne_zero s0 (pow_ne_zero a' n')) c0),
    _root_.funext fun i => (q i).trans (Eq.trans (by
      rw [show T.ev x _ = _ from w' i, ← one_smul ℂˣ x, w, ← mul_assoc, Units.val_mk0, div_mul_cancel₀ _ c0]
      simp [Finset.prod_mul_distrib, mul_assoc]) (eval_chart_coordinate _ x i).symm)⟩
  replace e : ∀ I, T.ev ξ (b I) = T.ev (u • x) (b I) := fun I => by
    obtain ⟨P, i⟩ := (aeval m.z).mem_range.1 ((Algebra.adjoin_range_eq_range_aeval _ _).le ((m.full _).1 (fx I)))
    rw [← i, comp_aeval_apply, comp_aeval_apply]; exact congrArg (aeval · P) e
  rw [Set.mem_singleton_iff, e, e, k _ t n, w]
  exact (em _).elim (fun y => (z y).trans (div_eq_zero_iff.2 (.inr y)).symm) fun y => (eq_div_iff y).2 (z' y)
theorem card_self_prod_le {n : ℕ} (B : ContainsSpecialLinear_1 R) : IteratedIdealBounds R (1 : transform_compatible n ℚ) := fun i j => by
  rw [Matrix.one_apply]; split_ifs
  exacts [Int.cast_one (R := ℚ) ▸ exists_int_eq_coordinate (by exact_mod_cast P.exists_rescaled_parameter_bounds B (k := 1)) (P.exists_rescaled_parameter_bounds B), zero_is_dependent (P.exists_rescaled_parameter_bounds B)]
end PolynomialMethods.M.IntegralPolynomialRelations_1
namespace finite_scale_index.integer_exponent_data.B
open Matrix finite_scale_index.valuation_polynomial_data_1 finite_scale_index.valuation_polynomial_data_1.CompatibleLevelOperators finite_scale_index.valuation_polynomial_data_1.CompatibleLevelOperators.PadicComplexRealization MvPolynomial finite_scale_index.admissible_weight PolynomialMethods PolynomialMethods.NumberFieldPolynomials_5
open integral_matrix_polynomial_bound (WeightedPullbackData trdeg_of_independent_coordinate_polynomials pairing_condition_of_abs_det_le intermediate_field_of_polynomial_hypotheses PadicComplexValuation ScaledLaurentMonomialData admissible_real_coordinates has_normalized_inverse_data GermExpressionBound arithmetic_function_family_of_intertwining)
theorem differential_extension_of_valuation {F : ℕ → ℕ} (g : GradedFractionGenerators F) (fl : finite_scale_index.F.CanonicalHeights_1) (exists_rational_intertwiner_of_weight_vanishing : analytic_differential_condition_101) (analytic_integral_condition_holds : analytic_integral_condition_1) (evr_100 : polynomial_valuation_principle_2) (fr : continuous_measure_condition) (ta : valuative_polynomial_condition) {S : DerivationEmbeddingInvariance} (nm : ExplicitInequalities_1 F S) (differential_system_pairing : M.simultaneous_projective_realization F S)
    (hk : M.differential_integrality_condition_3 F S) (sp : M.polynomial_valuation_condition_12 F) (sr : M.local_coordinate_bound_of_large_subset F) (exists_injective_aeval_in_adjoin : M.subst_hom_valuation_extension F) (invariant_form_period : M.exists_common_algebraic_germ_scaling F) : M.unit_valuation_locus_realization (mem_succ_of_bounded_iteration F) S := by
  rintro D _ M T o m R ⟨I, rfl⟩
  obtain ⟨B, -, ⟨p0, t0, analytic_at_of_local_condition⟩, ms, d, h⟩ := I.sz
  have is := I.is
  have exi_119 : PolynomialMethods.Ari_100 3 R := ⟨three_pos, dvd_rfl, K.P.exists_rescaled_parameter_bounds B.1⟩
  have e : ∀ x, o.pr x = field_range_le_of_ratios_generate (D' := D) o 1 x := fun x => (trace_one_ne_zero_of_finite_extension _).symm
  obtain ⟨T', o', q⟩ := differential_system_pairing D R 2 (fun _ => D) (fun _ => 1) ![3, M] two_pos (K.P.exists_rescaled_parameter_bounds B.1) B
    (Fin.forall_fin_two.2 ⟨⟨⟨d, h⟩, B, exi_119⟩, ⟨d, h⟩, B, p0, t0, analytic_at_of_local_condition⟩)
  obtain ⟨m₃, I₃⟩ : ∃ m, PolynomialMethods.M.GeneratedFunctionAlgebra (F R) o' 1 (S.C D) 3 m := q 0
  obtain ⟨m', I'⟩ : ∃ m, PolynomialMethods.M.GeneratedFunctionAlgebra (F R) o' 1 (S.C D) M m := q 1
  have transfer_invariant_valuation_predicate := nm.transfer_invariant_valuation_predicate D D 1 0 M 3 R B B ⟨p0, t0, analytic_at_of_local_condition⟩ exi_119 (PolynomialMethods.M.IntegralPolynomialRelations_1.card_self_prod_le B.1) (fun _ => AckermannBounds_1.zero_is_dependent (K.P.exists_rescaled_parameter_bounds B.1)) ⟨fun x => by simp,
    ⟨by simp [ad], eq_bot_iff.2 (Submodule.span_le.2 (by
      rintro _ ⟨x, -, x', b, rfl⟩
      obtain rfl : x' = 0 := (show D.subobject_of_weighted_submodule 0 ≤ ⊥ from sInf_le ⟨fun _ _ _ t => t ▸ mulVec_zero _, zero_mem _⟩) b
      exact mulVec_zero _))⟩, fun y k => by rwa [add_zero, show exists_positive_trace_ratio 1 *ᵥ y = y from trace_one_ne_zero_of_finite_extension y]⟩
  have integral_and_residue_independent := (hk _ _ _ _ _ _ _ _ I₃).1 _ _ _ m' 1 1 I' (PolynomialMethods.M.IntegralPolynomialRelations_1.card_self_prod_le I'.sz.1.1) (by rw [map_one])
  have cm := (hk _ _ _ _ _ _ _ _ I).2
  obtain ⟨⟨add_le_mul_add_div, ⟨w, tez_100, -, wei_121, twm_100, -, analytic_tensor_entry⟩, -⟩, i₃, i', s₃, s'⟩ := And.intro (nm.nm D 3 R B exi_119) (And.intro I₃.is (And.intro I'.is
    (And.intro I₃.sz.2.2.2.1 I'.sz.2.2.2.1)))
  clear I I₃ I' q
  generalize S.C D = C at *
  obtain ⟨A', l', polynomial_model_element, al⟩ := (evr_100 T' D D o' 1 C m₃ ⟨d, h⟩ i₃).2.2.2.2 M p0 t0
  obtain ⟨_, _, c₃⟩ := filtered_coefficients_zero exists_rational_intertwiner_of_weight_vanishing h i₃
  obtain ⟨A₃, l₃⟩ := exists_signed_level_realization (D' := D) o 1 3
  have := exists_rational_intertwiner_of_weight_vanishing T D D o 1 C M m 3 w ⟨d, h⟩ p0 t0 is three_pos dvd_rfl ⟨wei_121, fun j f => ⟨analytic_tensor_entry j f, fun ⟨P, a, b⟩ =>
    analytic_on_complex_ball.complex_intermediate_field_bound.tripotent_decomposition_congr fl (analytic_matrix_data.K.homogeneous_eval_weight twm_100 a) b⟩⟩ A₃ l₃
  obtain ⟨w, rfl⟩ := Nat.exists_eq_add_one.2 wei_121
  obtain ⟨a, complex_linear_part_basis⟩ := Nat.exists_eq_add_one.2 T.kpos
  have a1 := (complex_linear_part_basis.ge.trans ms.1.2.2.2.2.1).trans (g.m768693 R)
  rw [complex_linear_part_basis] at this
  obtain ⟨b₀, s, q, -⟩ := this
  have ne := fun x => Function.ne_iff.1 ((C.base 3 three_pos dvd_rfl).1.model.ne _ (combined_coordinates_mem_range (o := o) h x))
  have v₀ : ∀ x, is_projective_tensor_power (fun I => T.ev x (b₀ I)) (C.θ 3 (field_range_le_of_ratios_generate o 1 x)) := fun x => ⟨s x, ((q fun _ => (ne x).choose).2.2 x).1, fun I => ((q I).2.2 x).2⟩
  have fx := fun I γ k => (q I).2.1 γ ((l₃ γ).2 (((is.norm_kronecker_eq_mul γ).1 k).imp fun _ => And.imp_left fun s => fib_100.generated_le_of_subset t0 s))
  obtain ⟨ξ, exists_uniform_factorial_threshold⟩ := (exists_injective_aeval_in_adjoin T m R ms.1).2.1
  obtain ⟨r1, a', a2, f', v'⟩ := PolynomialMethods.M.IntegralPolynomialRelations_1.exists_bounded_monomial_representation is (ms.1.2.1.trans (g.m768693 R))
  have B' : ContainsSpecialLinear_1 (F R) := B.1.trans (g.m768693 R)
  obtain ⟨c, c0, cont_diff_at_smul_fderiv_apply⟩ := invariant_form_period T m _ (ms.1.up (polynomial_sum_range_bound (polynomial_sum_range_bound (g.m768693 R)))) _ b₀ ξ _ (polynomial_sum_range_bound (polynomial_sum_range_bound tez_100)) (polynomial_sum_range_bound (by simpa using exists_uniform_valuation_bound_of_is_algebraic (j := 0) B' add_le_mul_add_div a1)) exists_uniform_factorial_threshold (fun I => ⟨fx I, (q I).1,
    PolynomialMethods.M.IntegralPolynomialRelations_1.projective_parameter_transfer B' (f := id) (π := o.pr) lie_action_mem (fun y k => ⟨o.sec y, fun u => ((o.im.2 _ _).2 ⟨u, rfl⟩).symm.trans (o.sc y k).1⟩) fx
      (fun x => by simp only [add_zero]; exact v₀ x) v' transfer_invariant_valuation_predicate ⟨add_le_mul_add_div, r1, a1, a2, ms.1.2.1.trans (g.m768693 R)⟩ ξ I⟩)
    fun x => let ⟨l, n⟩ := ne x; ⟨_, ((v₀ x).eval_ne_zero_iff_eventually l).2 n⟩
  obtain ⟨b, dg, vr, cont_diff_at_smul_fderiv_apply⟩ : ∃ b : (Fin (a + 1) → Fin (C.r 3)) → T.R, (∀ I, T.ideal_tuple_condition (w + 1) (b I) ∧ True) ∧ (∀ x, is_projective_tensor_power (fun I => T.ev x (b I)) (C.θ 3 (field_range_le_of_ratios_generate o 1 x))) ∧
      ∀ I, PolynomialMethods.M.GermExpressionBound m (F (F (F R))) (b I) := ⟨fun I => c • b₀ I, fun I => ⟨by simpa [Algebra.smul_def] using total_degree_mul_le_of_add_le (algebra_map_mem_level_zero c) (q I).1, trivial⟩,
    fun x => let ⟨s, n, e⟩ := v₀ x; ⟨c * s, mul_ne_zero (fun z => c0 (Subtype.ext z)) n, fun I => (map_smul _ _ _).trans
      ((congrArg (c.1 * ·) (e I)).trans (mul_assoc _ _ _).symm)⟩, fun I => (cont_diff_at_smul_fderiv_apply I).up (g.mono ((iterate_bound_add.trans_le (level_bound_mono (by omega))).trans (g.le _)))⟩
  simp only [ValuationLinearAlgebra.subgroup_domain_condition_1, e, Set.mem_setOf_eq]
  refine ⟨fun y k s => (cm y k s).imp fun _ => And.imp_right (·.up (g.homogeneous_relation_matrix 1)), fun p hp z V lt _ => ?_⟩
  have g_of_lefschetz_and_symmetric_operators := sp T m R ms p hp ((g.homogeneous_relation_matrix 1).trans_lt z) V lt
  have valuation_derivation_estimate_1 := sp T' m₃ _ s₃ p hp ((g.homogeneous_relation_matrix 2).trans_lt z) V lt
  have un := PolynomialMethods.M.IntegralPolynomialRelations_1.exists_unit_valuation_family (ms.1.up ((g.m768693 _).trans ((g.m768693 _).trans (g.m768693 _)))) cont_diff_at_smul_fderiv_apply (fun x => let ⟨l, n⟩ := ne x; ⟨_, ((vr x).eval_ne_zero_iff_eventually l).2 n⟩) p hp
    ((((level_bound_mono (by omega)).trans (g.le _)).trans (g.homogeneous_relation_matrix 4)).trans_lt z) V lt
  have iso := ((sr T' m₃ _ (s₃.1.up (g.m768693 _))).1 m' 1 (s'.1.up (g.m768693 _)) integral_and_residue_independent).2.2.2 p hp ((g.homogeneous_relation_matrix 3).trans_lt z) V lt
  have nd := al p hp (PolynomialMethods.M.eventually_mem_of_pos g R D.n p0 B.2.1.1 analytic_at_of_local_condition B.1 p hp ((g.homogeneous_relation_matrix 1).trans_lt z) V lt)
  replace c₃ := c₃ p ⟨V, lt⟩ valuation_derivation_estimate_1
  have c : FilteredCoefficientConditions o 1 C m ⟨V, lt⟩ w b := ⟨⟨d, h⟩, eval_coordinate_ne_zero h p0 t0 is exists_rational_intertwiner_of_weight_vanishing, g_of_lefschetz_and_symmetric_operators, fun I => ⟨(dg I).1, un.1 I⟩, vr, un.2, fun x => by
    obtain ⟨x', r⟩ := exists_projective_preimage h o' (combined_coordinates_mem_range (o := o) h x)
    rw [exists_theta_valuation_chart h p0 t0 is, ← r, ← exists_theta_valuation_chart h p0 t0 i', ← c₃.compatible_lift_of_unit_eval]
    exact exists_congr fun t => by simpa only [one_smul] using iso.2 (t • x')⟩
  refine ⟨g_of_lefschetz_and_symmetric_operators, fun x => (c.compatible_lift_of_unit_eval x).symm, fun k P hP x r ⟨i, s⟩ => ?_, ?_, fun N j A co l exists_unique_adic_variable_lift => ?_⟩
  · obtain ⟨j, f, ist_101, ite_101, ite_102, fou_104⟩ := c.exists_finite_valuation_neighborhood analytic_integral_condition_holds three_pos dvd_rfl (normalized_inverse_theta_ratios hP i) (S := D.norm_kronecker_eq_mul M) is.norm_kronecker_eq_mul (fun _ s => fib_100.generated_le_of_subset t0 s)
      ⟨g_of_lefschetz_and_symmetric_operators, m.op.1, le_rfl, c.double_pair_ring_condition ta⟩ r s
    exact ⟨j, f, ist_101, ite_101, ite_102, fun x' r t u => ⟨i, fou_104 x' r t u⟩⟩
  · rintro rfl
    obtain ⟨_, _, z⟩ := filtered_coefficients_zero exists_rational_intertwiner_of_weight_vanishing h is
    exact ⟨dist_le_of_rare_residue_error (z p _ g_of_lefschetz_and_symmetric_operators) analytic_integral_condition_holds ta is.norm_kronecker_eq_mul, fun _ _ => valuation_unit_criterion (z p _ g_of_lefschetz_and_symmetric_operators)⟩
  have n0 : 0 < N := Nat.pos_of_ne_zero fun z => hp.ne_one (by simpa [z] using co)
  have p1 := Nat.mul_pos p0 n0
  replace l : subgroup_transform_condition o 1 (arithmetic_function_family_of_intertwining ⟨V, lt⟩ D (M * N) j) A := fun g => by simpa only [Matrix.one_mul, Matrix.mul_one] using l g
  have le := le_group_of_transport is.norm_kronecker_eq_mul (Dvd.intro _ rfl) l
  obtain ⟨ist_101, ite_101, ite_102⟩ := c.coordinate_field_condition_matrix analytic_integral_condition_holds fr ta p0 t0 is.norm_kronecker_eq_mul p1 (Dvd.intro _ rfl) l exists_unique_adic_variable_lift
  obtain ⟨derivation_coordinate_eq_sum, deriv_eq_sub_base_value, -⟩ := c₃.coordinate_field_condition_matrix analytic_integral_condition_holds fr ta three_pos dvd_rfl i₃.norm_kronecker_eq_mul p0 t0 (valuation_condition_transport l') (ta _ _ _ _ valuation_derivation_estimate_1 _ polynomial_model_element nd)
  refine ⟨fun y y' s => ⟨?_, fun γ k s => ite_101 y γ (deriv_eq_sub_base_value y γ k (ite_102 _ _ s)).1 s⟩, c.period_lattice_iff_smul p1 (t0.mul_right _) analytic_integral_condition_holds l le exists_unique_adic_variable_lift, fun i F norm_sq_mul_pow_le_sum_of_squares x =>
    c.exists_finite_valuation_neighborhood analytic_integral_condition_holds (Nat.mul_pos three_pos n0) (Dvd.intro _ rfl) norm_sq_mul_pow_le_sum_of_squares l (fun _ s => fib_100.generated_le_of_subset (mul_dvd_mul_right t0 N) s.1)
      ⟨g_of_lefschetz_and_symmetric_operators, (c.fg_adjoin_and_is_transcendence_basis p1 l).2.1, le, exists_unique_adic_variable_lift⟩⟩
  obtain ⟨γ, k, s⟩ := derivation_coordinate_eq_sum _ _ s
  obtain ⟨γ', k', s⟩ := ist_101 _ _ s
  exact ⟨γ' * γ, mul_mem (fib_100.generated_le_of_subset t0 k') k, (local_approximation_bound.matrix_mul_action_eq_comp_apply γ' γ y).symm ▸ s⟩

end finite_scale_index.integer_exponent_data.B
