import P.PolynomialFiltrationCondition_M76546
import P.DyadicDegreeBounds_M97312
import P.ContDiffAndPolynomialOfLinearGenerator_M90223
import P.OneMatrixAction_M12715

set_option autoImplicit false
set_option synthInstance.maxSize 9999
noncomputable section
namespace PolynomialMethods.ArithmeticPolynomials_9.AnalyticPolynomial_2
open finite_scale_index PolynomialMethods.K PolynomialMethods.U.CoordinateComplexityBounds PolynomialMethods.F.adjoint_translation_formula IntegralExtensionTheory Matrix

theorem characteristic_locus_step_bound {c x κ κ' : ℕ} (n δ e : ℕ) (h : c ≤ κ') (h' : x ≤ characteristic_locus n κ' δ e) (l : κ' + 1 ≤ κ) : c * x ≤ characteristic_locus n κ δ e := by
  have u : ∀ m x, exists_ring_maps_with_nilpotent_images m x < exists_ring_maps_with_nilpotent_images m (x + 1) := fun m x => m.rec x.lt_succ_self fun _ => Nat.pow_lt_pow_right one_lt_two
  have v : ∀ m x, exists_ring_maps_with_nilpotent_images (m + 2) x * exists_ring_maps_with_nilpotent_images (m + 2) x ≤ exists_ring_maps_with_nilpotent_images (m + 2) (x + 1) := fun m x => by
    change 2 ^ 2 ^ exists_ring_maps_with_nilpotent_images m x * 2 ^ 2 ^ exists_ring_maps_with_nilpotent_images m x ≤ 2 ^ 2 ^ exists_ring_maps_with_nilpotent_images m (x + 1)
    rw [← pow_add, ← two_mul, ← pow_succ']
    exact Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos (u m x))
  exact (Nat.mul_le_mul (h.trans (le_add_self.trans (F.adjoint_translation_formula.term_le_fibre_bound _ _))) h').trans ((v (n ^ 2 + 97) _).trans (valuation_refinement_mono_1 _ (by omega)))
theorem weierstrass_bound_mono {n r M s a b : ℕ} {L : IntegralLieBracket n} {J} {θ : Fin r → DifferentialGeneratingSystem L J → ℂ} {ζ C} (h : uniform_complex_degree_bound L J θ M s ζ C a) (p : 0 < a) (l : a ≤ b) :
    uniform_complex_degree_bound L J θ M s ζ C b := fun Γ u V w r' Θ δ d e K e0 k z c c' => let ⟨a1, a2, a3⟩ := h Γ u V w r' Θ δ d e K e0 k z c c'
  ⟨a1, a2, fun W o => ⟨(a3 W o).1, (a3 W o).2.imp fun _ s => ⟨s.1, s.2.imp fun _ q => ⟨fun x m i => (q.1 x m i).trans (by
    rw [← Nat.cast_mul]
    rcases (C δ 1 * d).eq_zero_or_pos with y | y
    · rw [y, Nat.cast_zero, zero_pow p.ne']; positivity
    · exact pow_le_pow_right₀ (Nat.one_le_cast.2 y) l), q.2⟩⟩⟩⟩
theorem rel_index_bound_and_finite_cover {D : IsHypersurfacePresentation} (M : ℕ) {Γ : Subgroup (matrix_transformation_group D.n)} (h : ∀ γ ∈ Γ, real_matrix_condition D.L D.y₀ γ) :
    ∃ Λ, D.norm_kronecker_eq_mul M ≤ Λ ∧ Λ ≤ D.norm_kronecker_eq_mul 1 ∧ ∀ T, mem_of_iterate_smul_relation (D.norm_kronecker_eq_mul M) (mem_of_iterate_smul_relation Γ T) = mem_of_iterate_smul_relation Λ T := by
  have one : ∀ γ, γ ∈ D.norm_kronecker_eq_mul 1 ↔ real_matrix_condition D.L D.y₀ γ := fun γ => ((L.canonical_heights D 1).1 γ).trans (and_iff_left fun i j => by simp)
  have le : D.norm_kronecker_eq_mul M ≤ D.norm_kronecker_eq_mul 1 := fun β b => (one β).2 (((L.canonical_heights D M).1 β).1 b).1
  have nm : ∀ γ ∈ Γ, ∀ β ∈ D.norm_kronecker_eq_mul M, γ * β * γ⁻¹ ∈ D.norm_kronecker_eq_mul M := fun γ a β b => ((L.canonical_heights D M).1 _).2
    ⟨(one _).1 (mul_mem (mul_mem ((one γ).2 (h γ a)) (le b)) (inv_mem ((one γ).2 (h γ a)))), fun i j => by
      rw [show (γ * β * γ⁻¹).1 - 1 = γ.1 * (β.1 - 1) * γ⁻¹.1 by
        rw [mul_sub, sub_mul, mul_one, Units.mul_inv, Units.val_mul, Units.val_mul], mul_apply]
      refine Finset.dvd_sum fun k _ => Dvd.dvd.mul_right ?_ _
      rw [mul_apply]
      exact Finset.dvd_sum fun l _ => ((((L.canonical_heights D M).1 β).1 b).2 l k).mul_left _⟩
  have am : ∀ (a b : matrix_transformation_group D.n) x, arithmeticAction_1 (a * b) x = arithmeticAction_1 a (arithmeticAction_1 b x) := fun a b x =>
    (congrArg (· *ᵥ x) (L.lift_mul_eq_lift_add a b)).trans (mulVec_mulVec ..).symm
  refine ⟨{ carrier := {g | ∃ γ ∈ Γ, g * γ⁻¹ ∈ D.norm_kronecker_eq_mul M}
            mul_mem' := fun ⟨γ, u, p⟩ ⟨δ, v, q⟩ => ⟨γ * δ, mul_mem u v, by simpa [mul_assoc] using mul_mem p (nm γ u _ q)⟩
            one_mem' := ⟨1, one_mem _, by simp⟩
            inv_mem' := fun ⟨γ, u, p⟩ => ⟨γ⁻¹, inv_mem u, by simpa [mul_assoc] using nm γ⁻¹ (inv_mem u) _ (inv_mem p)⟩ },
    fun β b => ⟨1, one_mem _, by simpa using b⟩, fun g ⟨γ, u, p⟩ => by simpa using mul_mem (le p) ((one γ).2 (h γ u)), fun T => Set.ext fun y =>
      ⟨fun ⟨β, b, _, ⟨γ, u, x, m, rfl⟩, e⟩ => ⟨β * γ, ⟨γ, u, by simpa using b⟩, x, m, e.trans (am ..).symm⟩,
        ?_⟩⟩
  rintro ⟨g, ⟨γ, u, p⟩, x, m, e⟩
  exact ⟨_, p, _, ⟨γ, u, x, m, rfl⟩, by rw [e, ← am, inv_mul_cancel_right]⟩

theorem top : polynomial_filtration_condition_2 := fun sp fr exists_uniform_adjoint_residual_bound cont_diff_at_smul_fderiv_apply mv tr field_tower_polynomial_criterion exists_unique_adic_variable_lift cm F ok pow_100 eq n L J M s m sl M0 lie_word_functional_list l r θ ζ local_congruence_of_intertwining => by
  have g := ok.transfer_invariant_valuation_predicate.1.toGradedFractionGenerators
  have b : ContainsSpecialLinear_1 (s + 65536) := le_add_self
  have o : ∀ i, s ≤ (product_coordinate_model_of_automorphic_norm g b).arithmetic_function_family_of_intertwining i := fun i => le_self_add.trans ((product_coordinate_model_of_automorphic_norm g b).up (Nat.zero_le i))
  have exists_bounded_lie_data_of_finite_index : ∀ i, projective_point_field_condition L ((product_coordinate_model_of_automorphic_norm g b).arithmetic_function_family_of_intertwining i) := fun i => ⟨sl.1.trans (o i), fun a j k => (sl.2 a j k).trans (Int.ofNat_le.2 (o i))⟩
  obtain ⟨J', derivation_coordinate_eq_sum, deriv_eq_sub_base_value⟩ := ok.frame_residual n L _ b (exists_bounded_lie_data_of_finite_index 0) J m
  obtain ⟨θ', local_congruence_of_intertwining, back⟩ := mv n L J m J' derivation_coordinate_eq_sum M s r θ ζ local_congruence_of_intertwining
  refine back _ _ _ ?_
  clear back
  obtain ⟨D, rfl, e, e'⟩ : ∃ D : IsHypersurfacePresentation, D.n = n ∧ D.L ≍ L ∧ D.y₀ ≍ J' := ⟨⟨n, L, J', connectedComponentIn_subset _ _ derivation_coordinate_eq_sum⟩, rfl, .rfl, .rfl⟩
  subst e e'
  have sd : HeightGrowthBounds D ((product_coordinate_model_of_automorphic_norm g b).arithmetic_function_family_of_intertwining 1) := ⟨(product_coordinate_model_of_automorphic_norm g b).definable_vector_combination 1, exists_bounded_lie_data_of_finite_index 1, deriv_eq_sub_base_value⟩
  have lv : Ari_100 M ((product_coordinate_model_of_automorphic_norm g b).arithmetic_function_family_of_intertwining 1) := ⟨M0, lie_word_functional_list, l.trans (o 1)⟩
  obtain ⟨S, N, not_countable_image_ball⟩ := exists_explicit_unit_ratio_bounds ok.dyadic_quadratic_valuation_bound
  have e2 := (product_coordinate_model_of_automorphic_norm g b).resolution_step_of_smooth 1
  have u0 : fixed_subfield ((product_coordinate_model_of_automorphic_norm g b).arithmetic_function_family_of_intertwining 1) ≤ (product_coordinate_model_of_automorphic_norm g b).arithmetic_function_family_of_intertwining 2 := (ok.transfer_invariant_valuation_predicate.1.pair_eq_code_of_equality _).trans e2.ge
  obtain ⟨n1, ⟨k₀, power_growth_estimate_of_le_pow, bs⟩, -, eight_mul_sq_le_add_three_cube, -⟩ := N.nm D M _ sd lv
  have : ScaleDominates (product_coordinate_model_of_automorphic_norm g b) ((S.C D).r M) 2 := ⟨n1.trans u0⟩
  have : ScaleDominates (product_coordinate_model_of_automorphic_norm g b) r 0 := ⟨local_congruence_of_intertwining.card.trans (o 0)⟩
  obtain ⟨Θ, k, a, shifted_commutator_sandwich_eq_zero, ch, ist_101, bounded_polynomial_projection⟩ := exists_uniform_adjoint_residual_bound D M k₀ _ _ r θ' _ ζ M0 lie_word_functional_list bs ((product_coordinate_model_of_automorphic_norm g b).definable_vector_combination 2) (power_growth_estimate_of_le_pow.trans u0) (projective_image_criterion_mono local_congruence_of_intertwining (o 2))
  have : ScaleDominates (product_coordinate_model_of_automorphic_norm g b) k 2 := ⟨shifted_commutator_sandwich_eq_zero⟩
  obtain ⟨α, a1, a2, a3⟩ := G.exists_theta_orbit_separator (D := D) (E := D) (fun i => i) (fun _ _ => rfl) (fun _ u => u) sd.1
  have gp := N.transfer_invariant_valuation_predicate D D α 0 M M _ sd sd lv lv a1 (fun _ => dependent_of_idempotent sd.1 (mul_zero (0 : ℝ))) a2
  simp only [a3] at gp
  have exists_gl_of_dyadic_inverse : bounded_automorphy_condition ((product_coordinate_model_of_automorphic_norm g b).arithmetic_function_family_of_intertwining 9) (· ∈ PeriodGrowthBounds D.X ((S.C D).θ M)) := P.expression_bound_condition_mono ((((HasBoundedRelationComplexity.reindex_bounded_family (s := product_coordinate_model_of_automorphic_norm g b) (P.expression_bound_condition_mono gp u0)).comp _
    (fun x => (x, x)) _).symplectic_similitude_restriction fun _ x => ⟨fun ⟨y, m, s, s0, e⟩ => ⟨y, m, s, s, s0, s0, Prod.ext e e⟩,
      fun ⟨y, m, s, _, s0, _, e⟩ => ⟨y, m, s, s0, congrArg Prod.fst e⟩⟩).h) ((product_coordinate_model_of_automorphic_norm g b).up (by decide))
  have B := ((S.C D).base M M0 lie_word_functional_list).1
  obtain ⟨a', x1, deformed_anticommutator⟩ := cont_diff_at_smul_fderiv_apply D M _ _ _ M0 lie_word_functional_list B _ k a ch.hom.1 ch.hom.2 ist_101 _ ((product_coordinate_model_of_automorphic_norm g b).definable_vector_combination 9) (o097893 _ _ _) (o097893 _ _ _) (o097893 _ _ _) exists_gl_of_dyadic_inverse
    (P.expression_bound_condition_mono bounded_polynomial_projection (specializes_of_normalized_monomials g b 2 7 le_rfl))
  obtain ⟨-, -, ξ, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype, unit_equation_ratio_height_le, -⟩ := K.box_parametrization_principle.exists_bounded_conjugate_fields ((product_coordinate_model_of_automorphic_norm g b).arithmetic_function_family_of_intertwining 19) {z | is_dependent_over_set ((product_coordinate_model_of_automorphic_norm g b).arithmetic_function_family_of_intertwining 19) z} ((product_coordinate_model_of_automorphic_norm g b).definable_vector_combination 19) fun _ => id
  have four_tuple_coordinates : ∀ z, is_dependent_over_set ((product_coordinate_model_of_automorphic_norm g b).arithmetic_function_family_of_intertwining 19) z → z ∈ IntermediateField.adjoin ℚ {ξ} := fun z h => unit_equation_ratio_height_le ▸ IntermediateField.subset_adjoin _ _ h
  have valuation_specialization_of_integral_generator := G.transport_le_integral_lift_bound g ok.transfer_invariant_valuation_predicate.2 s b
  have blm_100 : 65536 ≤ (product_coordinate_model_of_automorphic_norm g b).arithmetic_function_family_of_intertwining 2 := (product_coordinate_model_of_automorphic_norm g b).definable_vector_combination 2
  have exists_limit_polynomial_system := ok.exists_limit_polynomial_system D _ M _ sd (not_countable_image_ball D) lv
  have complex_of_rooted_direction_system := ok.complex_of_rooted_direction_system D _ M _ sd (not_countable_image_ball D) lv
  beta_reduce at exists_limit_polynomial_system complex_of_rooted_direction_system
  rw [show F ((product_coordinate_model_of_automorphic_norm g b).arithmetic_function_family_of_intertwining 1) = (product_coordinate_model_of_automorphic_norm g b).arithmetic_function_family_of_intertwining 2 from e2.symm] at exists_limit_polynomial_system complex_of_rooted_direction_system
  have ch' : HomogeneousConePresentation D _ θ' Θ k (k₀ - 1) a' := ⟨ch.cone, ⟨ch.hom.1, fun m => (x1 m).1⟩, fun y u => G.div_eq_of_homogeneous_elimination_1 (ch.par y u) (deformed_anticommutator y u), ch.inv⟩
  have sc := sp S D M M0 lie_word_functional_list ξ (four_tuple_coordinates _ (dependent_mono_1 eight_mul_sq_le_add_three_cube (u0.trans (product_coordinate_model_of_automorphic_norm g b).up)))
  have : ScaleDominates (product_coordinate_model_of_automorphic_norm g b) s 0 := ⟨o 0⟩
  have : ScaleDominates (product_coordinate_model_of_automorphic_norm g b) M 0 := ⟨l.trans (o 0)⟩
  have : ScaleDominates (product_coordinate_model_of_automorphic_norm g b) D.n 0 := ⟨(exists_bounded_lie_data_of_finite_index 0).1⟩
  have : ScaleDominates (product_coordinate_model_of_automorphic_norm g b) k₀ 2 := ⟨power_growth_estimate_of_le_pow.trans u0⟩
  refine ⟨weierstrass_bound_mono (field_tower_polynomial_criterion D M s r θ' ζ ((product_coordinate_model_of_automorphic_norm g b).arithmetic_function_family_of_intertwining 2) ((product_coordinate_model_of_automorphic_norm g b).arithmetic_function_family_of_intertwining 10) _ _ _ M0 lie_word_functional_list local_congruence_of_intertwining (e2 ▸ (pow_100 D _ sd).2.2 1 one_pos (o097893 _ _ _)) (o097893 _ _ _) (by omega)
    (tr D M _ _ _ M0 lie_word_functional_list B r θ' Θ k _ a' ξ ((product_coordinate_model_of_automorphic_norm g b).arithmetic_function_family_of_intertwining 20) _ _ ch' (o097893 _ _ _) (o097893 _ _ _) (o097893 _ _ _) (o097893 _ _ _) (dependent_mono_1 map_zeta_ratio_inv_action (specializes_of_normalized_monomials g b 19 1 le_rfl))
      (fun m i => four_tuple_coordinates _ (dependent_mono_1 ((x1 m).2.2 i) (specializes_of_normalized_monomials g b 9 10 le_rfl))) (fun σ f y u => (sc.exists_independent_descent σ f y u).imp fun _ c => c.1.2)
      (fr D M _ _ _ M0 lie_word_functional_list B ξ _ _ determinant_product_equations_of_fintype.tower_top.isAlgebraic sc exists_limit_polynomial_system complex_of_rooted_direction_system (by omega) (o097893 _ _ _)))
    fun δ e => characteristic_locus_step_bound (κ' := (product_coordinate_model_of_automorphic_norm g b).arithmetic_function_family_of_intertwining 30) _ δ e (o097893 _ _ _) (DualDerivationBasis.dyadic_degree_bounds _ δ e (o097893 _ _ _) (product_coordinate_model_of_automorphic_norm g b).up (o097893 _ _ _) (o097893 _ _ _))
      ((o097893 (product_coordinate_model_of_automorphic_norm g b) _ 99).trans valuation_specialization_of_integral_generator)) (by omega) ((o097893 (product_coordinate_model_of_automorphic_norm g b) _ 99).trans valuation_specialization_of_integral_generator), fun Γ ar T => ⟨fun ω ⟨E, c, d, t⟩ => ?_, cm D M Γ M0 ar T⟩⟩
  have b' : ContainsSpecialLinear_1 (ω + s + 65536) := le_add_self
  have up : ∀ i, (product_coordinate_model_of_automorphic_norm g b).arithmetic_function_family_of_intertwining i ≤ (product_coordinate_model_of_automorphic_norm g b').arithmetic_function_family_of_intertwining i := fun i => g.mono.iterate i (show s + 65536 ≤ ω + s + 65536 by omega)
  have o' : ω ≤ (product_coordinate_model_of_automorphic_norm g b').arithmetic_function_family_of_intertwining 1 := (show ω ≤ ω + s + 65536 by omega).trans ((product_coordinate_model_of_automorphic_norm g b').up (Nat.zero_le 1))
  have zero_free_polydisc_iff_ring_bifiltration : ∀ {σ} {P : MvPolynomial σ ℂ} {x y}, ZeroFreePolydisc x P → x ≤ y → ZeroFreePolydisc y P := fun p l => ⟨p.1.trans l, fun i => dependent_mono_1 (p.2 i) l⟩
  obtain ⟨Λ, u, v, w⟩ := rel_index_bound_and_finite_cover M ar.1
  obtain ⟨𝒢, g1, g2⟩ := eq D _ M _ (height_growth_bounds_mono_1 sd (up 1)) (not_countable_image_ball D) ⟨M0, lie_word_functional_list, lv.2.2.trans (up 1)⟩ Λ u v (mem_of_iterate_smul_relation (D.norm_kronecker_eq_mul M) T)
    ⟨E, fun a h i => (c a h i).trans (Nat.cast_le.2 o'), d, (congrArg _ t).trans (w _)⟩
  obtain ⟨η, ⟨P, p⟩, 𝓔, x, y⟩ := exists_unique_adic_variable_lift D _ r _ θ' Θ k _ a' ((product_coordinate_model_of_automorphic_norm g b').arithmetic_function_family_of_intertwining 20) _ ch' ((product_coordinate_model_of_automorphic_norm g b').definable_vector_combination 20) ((o097893 _ _ 20).trans (up 20))
    ((o097893 _ _ 20).trans (up 20)) ((o097893 _ _ 20).trans (up 20)) (fun m => zero_free_polydisc_iff_ring_bifiltration (x1 m).2 ((specializes_of_normalized_monomials g b 9 11 le_rfl).trans (up 20)))
    (P.expression_bound_condition_mono exists_gl_of_dyadic_inverse ((o097893 _ _ 20).trans (up 20))) ⟨𝒢, fun P h => zero_free_polydisc_iff_ring_bifiltration (g1 P h) (((product_coordinate_model_of_automorphic_norm g b').resolution_step_of_smooth 1).ge.trans (product_coordinate_model_of_automorphic_norm g b').up), g2⟩
  have e := ((specializes_of_normalized_monomials (k := 60) g b' 20 7 le_rfl).trans (product_coordinate_model_of_automorphic_norm g b').up).trans (G.transport_le_integral_lift_bound g ok.transfer_invariant_valuation_predicate.2 (ω + s) b')
  have z : ∀ {σ} {P : MvPolynomial σ ℤ}, PolynomialExpressionBound _ P → PolynomialExpressionBound _ P := fun u => ⟨u.1.trans e, fun m => (u.2 m).trans (Nat.cast_le.2 e)⟩
  exact ⟨η, ⟨P, p.1, z p.2.1, p.2.2⟩, 𝓔, fun P h => z (x P h), y⟩

end PolynomialMethods.ArithmeticPolynomials_9.AnalyticPolynomial_2
