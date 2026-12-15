import P.ExistsContinuousPolynomialDividedDiffe_M88438
import P.EvalTwoRelationOfAlgebraicCoefficients_M94746
import P.UnlikelyIntersectionHeightOfDegreeAndZ_M09161
import P.RelIndexBoundAndFiniteCover_M60658

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.PolynomialPresentation.bounded_span_condition
open finite_scale_index MvPolynomial IntegralExtensionTheory PolynomialMethods.PadicComplexRealization PolynomialMethods.K NumberFieldPolynomials_5 Q.H
open PolynomialSpan_4.AnalyticPolynomial_2 (image_period_growth_eq aeval_option_map_of_fixed)

theorem total_degree_substitution_bound {σ τ : Type} {R : ℕ} {P : σ → MvPolynomial τ ℂ} (h : ∀ i, (P i).totalDegree ≤ R) (H : MvPolynomial σ ℂ) :
    (bind₁ P H).totalDegree ≤ R * H.totalDegree := by
  conv_lhs => rw [H.as_sum, map_sum]
  refine totalDegree_finsetSum_le fun d m => ?_
  rw [bind₁_monomial]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finset_prod _ _).trans (le_trans (Finset.sum_le_sum fun i _ =>
    (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (h i))) ?_)
  rw [← Finset.sum_mul, mul_comm]
  exact Nat.mul_le_mul_left _ (le_totalDegree m)
theorem valuation_specialization_of_integral_generator (x : ℕ) : A 9 (exists_integral_lift_of_integer x) ≤ exists_integral_lift_of_integer (x + 1) := by
  have : ∀ j m y, ack m (y + j) ≤ ack (m + j) y := fun j => j.rec (fun _ _ => le_rfl) fun j i m y =>
    (ack_succ_right_le_ack_succ_left m (y + j)).trans ((i _ y).trans_eq (by rw [Nat.add_right_comm, Nat.add_assoc m j]))
  exact (J.iterate_ack_le_succ_1 6 9 _).trans ((this 9 7 _).trans ((ack_mono_left _ (by decide)).trans_eq (ack_succ_succ 19 (x + 9)).symm))
theorem derivation_bound_of_galois {x y : ℕ} (h : x < y) : exists_integral_lift_of_integer x + 1 ≤ exists_integral_lift_of_integer y := ack_strictMono_right 20 (Nat.add_lt_add_right h 9)
attribute [local irreducible] A exists_integral_lift_of_integer
variable (lv : finite_scale_index.F.CanonicalHeights_1) (fr : RationalBoxApproximation.weighted_irreducibility_automorphism_condition) (ho : RationalBoxApproximation.analytic_differential_condition_7) (exists_valuation_comparison_family : RationalBoxApproximation.dehomogenization_coeff_spec_1) (exists_bezout_on_zero_locus : B.finite_encoding_bound) (n1 : SiegelGeometry.F.exists_symplectic_action_with_shift)
include lv fr ho
theorem homogeneous_gluing_base_change {D : IsHypersurfacePresentation} {r k : ℕ} {θ : Fin r → DifferentialGeneratingSystem D.L D.y₀ → ℂ} {Γ} (le : Γ ≤ D.norm_kronecker_eq_mul 1) (h : ∀ i, IsForm_1 D.L D.y₀ Γ k (θ i)) :
    ∃ φ, ∀ y ∈ D.X, con_100 D.L D.y₀ θ {y} = IntegralExtensionTheory.PeriodGrowthBounds {y} φ := by
  obtain ⟨d, d0, has_deriv_at_linear_exp_action, up', -⟩ := RationalBoxApproximation.PadicComplexRealization.coordinate_extensionality lv fr ho le
  choose φ _ p2 using fun i => up' _ _ (h i)
  have wei_121 := fun y F h => pow_ne_zero k (d0 y F h)
  have map_ring_bifiltration_exp_mul_exp : ∀ y F, IntegralDifferentialBasis D.L D.y₀ y F → (φ · y) = d F ^ k • (θ · F) := fun y F h => funext fun i => (p2 i y F h).symm.trans (mul_comm _ _)
  refine ⟨fun y i => φ i y, fun y u => Set.ext fun x => ⟨?_, ?_⟩⟩
  · rintro ⟨_, rfl, F, h, s, s0, e⟩
    exact ⟨_, rfl, _, div_ne_zero s0 (wei_121 _ F h), by beta_reduce; rw [map_ring_bifiltration_exp_mul_exp _ F h, smul_smul, div_mul_cancel₀ _ (wei_121 _ F h)]; exact e⟩
  · rintro ⟨_, rfl, s, s0, e⟩
    exact (has_deriv_at_linear_exp_action _ u).elim fun F h => ⟨_, rfl, F, h, _, mul_ne_zero s0 (wei_121 _ F h), by beta_reduce at e; rw [e, map_ring_bifiltration_exp_mul_exp _ F h, smul_smul]; rfl⟩
include exists_valuation_comparison_family exists_bezout_on_zero_locus n1
theorem fin : complex_family_condition := fun eventually_one_le_weighted_norm_sq exists_ring_maps_with_nilpotent_images separating_coordinates_smul n L J M s m sl M0 lie_word_functional_list l Γ reindex_sigma_of_admissible r' Θ h_loc_4676 m₀ => by
  obtain ⟨R, maximal_valuation_difference, k, B, r, θ, ζ, 𝒬, scaled_observable_preserves_invariant_tensors, local_congruence_of_intertwining, bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := exists_ring_maps_with_nilpotent_images n L J M s m sl M0 lie_word_functional_list l Γ reindex_sigma_of_admissible r' Θ h_loc_4676 m₀
  obtain ⟨block_diagonal_adjoint, el⟩ := separating_coordinates_smul n L J M R m ⟨sl.1.trans k, fun a b c => (sl.2 a b c).trans (Int.ofNat_le.2 k)⟩ M0 lie_word_functional_list (l.trans k) r θ ζ local_congruence_of_intertwining
  have m1 : norm_kronecker_eq_mul L J M ≤ norm_kronecker_eq_mul L J 1 := fun _ u => RationalBoxApproximation.mem_unit_bound_of_transformation (D := ⟨n, L, J, m⟩) lv (RationalBoxApproximation.algebraic_adjoin_of_dimension_gap (M := M) lv u)
  obtain ⟨φ, c1⟩ := local_congruence_of_intertwining.form.elim fun _ u => homogeneous_gluing_base_change (D := ⟨n, L, J, m⟩) lv fr ho m1 u.2.2.1
  obtain ⟨Z, c2⟩ := scaled_observable_preserves_invariant_tensors.form.elim fun _ u => homogeneous_gluing_base_change (D := ⟨n, L, J, m⟩) lv fr ho (inf_le_right.trans m1) u.2.2.1
  have map_zeta_ratio_inv_action : ∀ y ∈ prime_quotient_substitution_relations L J, Z y ∈ con_100 L J Θ {y} := fun y u => (c2 y u).ge ⟨y, rfl, 1, one_ne_zero, (one_smul _ _).symm⟩
  have eva_104 : ∀ y ∈ prime_quotient_substitution_relations L J, ∀ x ∈ con_100 L J Θ {y}, ∀ P ∈ 𝒬, ∃ t : ℂ, exists_ball_eventually_regular P x = t • φ y := fun y u x w P p =>
    ((definable_formula_exists_arrays y u x w).1 P p).elim (fun e => ⟨0, e.trans (zero_smul _ _).symm⟩) fun e => by
      obtain ⟨_, rfl, t, -, e⟩ := (c1 y u).le e
      exact ⟨t, e⟩
  have hc : ∀ j (G : MvPolynomial (Fin r) ℂ), (homogeneousComponent j G).IsHomogeneous j := homogeneousComponent_isHomogeneous
  have im : ∀ y ∈ prime_quotient_substitution_relations L J, ∀ G, (∀ x ∈ con_100 L J θ {y}, eval x G = 0) ↔
      ∀ P ∈ 𝒬, ∀ j ≤ G.totalDegree, ∀ x ∈ con_100 L J Θ {y}, eval (exists_ball_eventually_regular P x) (homogeneousComponent j G) = 0 := fun y u G => by
    refine ⟨fun h P p j o x w => (eva_104 y u x w P p).elim fun t e => ?_, fun h x w => ?_⟩
    · rw [e, is_admissible_matrix.homogeneous_ideal_vanishes_smul (hc j G), (exists_branched_fibers_and_pullback G _).1 (fun s z => h _ ((c1 y u).ge ⟨y, rfl, s, z, rfl⟩)) j o, mul_zero]
    obtain ⟨P, p, a⟩ := (definable_formula_exists_arrays y u _ (map_zeta_ratio_inv_action y u)).2
    obtain ⟨t, e⟩ := eva_104 y u _ (map_zeta_ratio_inv_action y u) P p
    obtain ⟨_, rfl, s, z, rfl⟩ := (c1 y u).le w
    refine (exists_branched_fibers_and_pullback G _).2 (fun j o => ?_) s z
    have := h P p j o _ (map_zeta_ratio_inv_action _ u)
    rw [e, is_admissible_matrix.homogeneous_ideal_vanishes_smul (hc j G)] at this
    exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ (left_ne_zero_of_smul (e ▸ a)))
  have exists_ordered_matrix_weights : BoundedFormSystem L J Θ (Γ ⊓ norm_kronecker_eq_mul L J M) (exists_integral_lift_of_integer s) ζ := ⟨scaled_observable_preserves_invariant_tensors.card.trans maximal_valuation_difference.le, scaled_observable_preserves_invariant_tensors.form.imp fun _ u => ⟨u.1, u.2.1.trans maximal_valuation_difference.le, u.2.2⟩, scaled_observable_preserves_invariant_tensors.ne,
    scaled_observable_preserves_invariant_tensors.sep, scaled_observable_preserves_invariant_tensors.alg.imp fun _ u => ⟨u.1, polynomial_expression_bound_mono u.2.1 maximal_valuation_difference.le, u.2.2⟩, scaled_observable_preserves_invariant_tensors.eqn.imp fun _ => Exists.imp fun _ u => ⟨fun P p => polynomial_expression_bound_mono (u.1 P p) maximal_valuation_difference.le, u.2⟩⟩
  suffices h : _ ∧ _ from ⟨ζ, exists_ordered_matrix_weights, h.1, h.2, polynomial_span_degree_estimate (D := ⟨n, L, J, m⟩) lv fr ho exists_valuation_comparison_family exists_bezout_on_zero_locus n1 eventually_one_le_weighted_norm_sq sl.1 M0 reindex_sigma_of_admissible exists_ordered_matrix_weights h.1 h.2⟩
  have exi_122 : 65536 ≤ R := B
  refine ⟨fun V c => ⟨eventually_one_le_weighted_norm_sq n L J r' Θ _ _ ζ Γ V scaled_observable_preserves_invariant_tensors inf_le_left c, fun δ d e K e0 f z arithmetic_analytic_parametrization_base_change => ?_⟩, fun Γ' a S => ⟨fun ω c => ?_, (el Γ' a S).2⟩⟩
  · have transfer_of_algebraic_independent_images := fun P p i d => IntermediateField.adjoin_simple_le_iff.2 z ((bracket_quadratic_form_le P p i).2 d)
    have commuting_span_involution_bound : SeparatingFormFamily L J θ (Γ ⊓ norm_kronecker_eq_mul L J M) Θ K R := ⟨scaled_observable_preserves_invariant_tensors.form.imp fun _ u => ⟨u.2.1, u.2.2.1⟩, scaled_observable_preserves_invariant_tensors.sep, fun σ fx y u => by
      obtain ⟨𝓔, 𝓧, -, eq⟩ := scaled_observable_preserves_invariant_tensors.eqn
      have w := fun P x => aeval_option_map_of_fixed (ι := Fin r') σ (fx ζ z) x P
      obtain ⟨y₀, a, b⟩ := map_zeta_ratio_inv_action y u
      have h0 := eq.le ⟨y₀, Set.singleton_subset_iff.2 u a, b⟩
      obtain ⟨y', u', b'⟩ : σ ∘ Z y ∈ con_100 L J Θ (prime_quotient_substitution_relations L J) := eq.ge ⟨fun P p => (w P _).trans (by rw [h0.1 P p, map_zero]),
        h0.2.imp fun P p => ⟨p.1, (w P _).trans_ne ((map_ne_zero σ).2 p.2)⟩⟩
      obtain ⟨x, hx, t, t0, e⟩ : σ ∘ Z y ∈ IntegralExtensionTheory.PeriodGrowthBounds {y'} Z := (c2 y' u').le ⟨y', rfl, b'⟩
      rw [show x = y' from hx] at e
      obtain ⟨P, p, o⟩ := (definable_formula_exists_arrays y u _ (map_zeta_ratio_inv_action y u)).2
      obtain ⟨a, e1⟩ := eva_104 y u _ (map_zeta_ratio_inv_action y u) P p
      obtain ⟨b, e2⟩ := eva_104 y' u' _ ⟨y', rfl, b'⟩ P p
      have spe_100 : exists_ball_eventually_regular P (σ ∘ Z y) = σ ∘ exists_ball_eventually_regular P (Z y) := funext fun i => by
        have : MvPolynomial.map σ.toRingHom (P i) = P i := MvPolynomial.ext _ _ fun d => (coeff_map _ _ _).trans (fx _ (transfer_of_algebraic_independent_images P p i d))
        exact (congrArg (eval (σ ∘ Z y)) this.symm).trans ((eval_map _ _ _).trans (eval₂_comp σ.toRingHom (Z y) (P i)).symm)
      have a0 := (map_ne_zero σ).2 (left_ne_zero_of_smul (e1 ▸ o))
      have exi_122 : b ≠ 0 := fun v => o (_root_.funext fun i => σ.injective ((congrFun (spe_100.symm.trans e2) i).trans (by simp [v])))
      refine ⟨_, u', (congrArg _ (c1 _ u)).trans ((image_period_growth_eq σ (div_ne_zero exi_122 a0) (_root_.funext fun i => ?_)).trans (c1 _ u').symm),
        (congrArg _ (c2 _ u)).trans ((image_period_growth_eq σ t0 e).trans (c2 _ u').symm)⟩
      have := congrFun (spe_100.symm.trans e2) i
      rw [e1] at this
      rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff a0, mul_comm]
      exact (map_mul σ _ _).symm.trans this⟩
    obtain ⟨a1, a2, a3⟩ := ArithmeticPolynomials_9.AnalyticPolynomial_2.weierstrass_bound_mono block_diagonal_adjoint (lt_of_lt_of_le (by omega) (le_integral_lift R)) (bounded_analytic_chart_of_prime.mono maximal_valuation_difference.le) Γ
      ⟨reindex_sigma_of_admissible.1, reindex_sigma_of_admissible.2.imp fun _ t => ⟨t.1.trans k, t.2⟩⟩ V c r' Θ δ d e K e0 f z commuting_span_involution_bound arithmetic_analytic_parametrization_base_change
    have def_101 : ∀ e, (R : ℝ) * characteristic_locus n (exists_integral_lift_of_integer R) δ e ≤ characteristic_locus n (exists_integral_lift_of_integer (exists_integral_lift_of_integer s)) δ e := fun e => by
      exact_mod_cast ArithmeticPolynomials_9.AnalyticPolynomial_2.characteristic_locus_step_bound n δ e (le_integral_lift R) le_rfl (derivation_bound_of_galois maximal_valuation_difference)
    have ist_100 : ∀ e, (characteristic_locus n (exists_integral_lift_of_integer R) δ e : ℝ) ≤ characteristic_locus n (exists_integral_lift_of_integer (exists_integral_lift_of_integer s)) δ e := fun e =>
      (le_mul_of_one_le_left (Nat.cast_nonneg _) (Nat.one_le_cast.2 (by omega))).trans (def_101 e)
    have d0 := Real.rpow_nonneg d.cast_nonneg (1 / (e : ℝ))
    refine ⟨a1, a2.trans (mul_le_mul_of_nonneg_right (ist_100 e) d0), fun W o => ⟨?_, (a3 W o).2.imp fun _ s => ⟨s.1, s.2.imp fun _ q =>
      ⟨fun x m i => (q.1 x m i).trans (pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) d.cast_nonneg) (mul_le_mul_of_nonneg_right (ist_100 1) d.cast_nonneg) _), q.2⟩⟩⟩⟩
    obtain ⟨Y, ⟨𝒢, g1, g2⟩, c⟩ := (a3 W o).1
    refine ⟨Y, ⟨{H | ∃ G ∈ 𝒢, ∃ P ∈ 𝒬, ∃ j ≤ G.totalDegree, H = bind₁ P (homogeneousComponent j G)}, ?_, g2.trans (Set.ext fun y =>
      and_congr_right fun u => ⟨fun h => ?_, fun h G g => (im y u G).2 fun P p j o x w =>
        (is_admissible_matrix.eval_bind_2 _ _ _).symm.trans (h _ ⟨G, g, P, p, j, o, rfl⟩ x w)⟩)⟩, c⟩ <;> rintro _ ⟨G, g, P, p, j, o, rfl⟩
    · refine ⟨(Nat.cast_le.2 ((total_degree_substitution_bound (fun i => (bracket_quadratic_form_le P p i).1.1) _).trans (Nat.mul_le_mul_left _ ((hc j G).totalDegree_le.trans o)))).trans ?_,
        compatible_iff_mem_range.1 (local_compatibility_bind (homogeneous_component_mem_local_compatibility j (compatible_iff_mem_range.2 (g1 G g).2)) fun i => compatible_iff_mem_range.2 (transfer_of_algebraic_independent_images P p i))⟩
      rw [Nat.cast_mul]
      exact (mul_le_mul_of_nonneg_left (g1 G g).1 R.cast_nonneg).trans ((mul_assoc _ _ _).ge.trans (mul_le_mul_of_nonneg_right (def_101 e) d0))
    · exact fun x w => (is_admissible_matrix.eval_bind_2 _ _ _).trans ((im y u G).1 (h G g) P p j o x w)
  obtain ⟨η, ⟨P₀, p⟩, 𝓔, x, y⟩ := (el Γ' a S).1 ω c
  have E : A 9 (exists_integral_lift_of_integer (ω + R)) ≤ exists_integral_lift_of_integer (ω + exists_integral_lift_of_integer s) := (valuation_specialization_of_integral_generator _).trans (bounded_analytic_chart_of_prime.mono (by omega))
  have padic_root_of_unity_specialization : R ≤ exists_integral_lift_of_integer (ω + R) := le_add_self.trans (le_integral_lift _)
  beta_reduce at p x ⊢
  generalize exists_integral_lift_of_integer (ω + R) = N, exists_integral_lift_of_integer (ω + exists_integral_lift_of_integer s) = E' at E padic_root_of_unity_specialization p x ⊢
  have BN : ContainsSpecialLinear_1 N := B.trans padic_root_of_unity_specialization
  have B' := exi_138 (j := 4) BN
  obtain ⟨-, -, ξ, a1, -, -, a3, -⟩ := box_parametrization_principle.exists_bounded_conjugate_fields _ {z | is_dependent_over_set (A 4 N) z} B' fun _ h => h
  have e : A 1 (A 4 N) ≤ A 1 (A 4 N) := le_rfl
  have e' : A 5 (A 4 N) ≤ E' := iterate_bound_add.le.trans E
  refine ⟨ξ, frame_root_cubic_eq_zero (AckermannBounds_1.is_dependent_over_set_mono_1 a1 ((NumberFieldPolynomials_5.up e).trans e')), {H | PolynomialExpressionBound E' H ∧ ∀ v ∈ mem_of_iterate_smul_relation (norm_kronecker_eq_mul L J M) S, ∀ x ∈ con_100 L J Θ {v},
    aeval (fun o => o.elim ξ x) H = 0}, fun _ => And.left, Set.ext fun v => ⟨fun h => ⟨(y.le h).1, fun H g => g.2 v h⟩, fun h =>
      y.ge ⟨h.1, fun G g => ?_⟩⟩⟩
  obtain ⟨G', g1, g2⟩ := exists_zero_free_specialization BN (local_congruence_of_intertwining.card.trans padic_root_of_unity_specialization) (IntegralExtensionTheory.PolynomialEvaluation_10.dependent_of_bounded_polynomial_root BN p.1 p.2.1 p.2.2) (x G g)
  refine fun x₁ o₁ => (g2 x₁).symm.trans ((im v h.1 G').2 (fun P p' j o w w' => ?_) x₁ o₁)
  obtain ⟨Q, s1, s2⟩ := exists_prime_vanishing_ideal_1 (exi_138 (j := 3) BN) ((Fintype.card_fin r').trans_le (polynomial_sum_range_bound (scaled_observable_preserves_invariant_tensors.card.trans padic_root_of_unity_specialization)))
    ((Fintype.card_fin r).trans_le (polynomial_sum_range_bound (local_congruence_of_intertwining.card.trans padic_root_of_unity_specialization))) (fun i => zero_free_polydisc_mono (bracket_quadratic_form_le P p' i).1 (polynomial_sum_range_bound padic_root_of_unity_specialization)) (H := homogeneousComponent j G')
    ⟨(hc j G').totalDegree_le.trans (o.trans g1.1), fun d => by
      rw [coeff_homogeneousComponent]
      split_ifs
      exacts [g1.2 d, AckermannBounds_1.zero_is_dependent (algebraic_relation_of_cofinite_specializations BN (by decide))]⟩
  obtain ⟨H, h1, h2⟩ := weighted_product_pos_and_bound box_parametrization_principle.arithmetic_valuation_condition_holds a3 (R := E') ((NumberFieldPolynomials_5.up (NumberFieldPolynomials_5.ad B' e (polynomial_sum_range_bound le_rfl))).trans e') ((NumberFieldPolynomials_5.up (exists_bounded_conjugate_cocharacter B' (trace_mul_nilpotent_eq_zero B' e) (NumberFieldPolynomials_5.up e))).trans e')
    (zero_free_polydisc_mono s1 iterate_bound_add.le)
  exact (s2 w).symm.trans ((h2 w).1 (h.2 H ⟨h1, fun t u z z' => (h2 z).2 ((s2 z).trans ((im t (y.le u).1 G').1
    (fun x o => (g2 x).trans ((y.le u).2 G g x o)) P p' j o z z'))⟩ w w'))
end PolynomialMethods.PolynomialPresentation.bounded_span_condition
