import P.FiniteReductionBounds_M39514
import P.ExistsExponentialCountingParameters_M67857
import P.PrimeQuotientEstimate_M01167
import P.BlockMatrixCommutatorEq_M17472

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.F.adjoint_translation_formula
open finite_scale_index finite_scale_index.IsHypersurfacePresentation PolynomialMethods.U.Pol_101

theorem eventually_analytic_orbit_relation {n r M R k : ℕ} {L : IntegralLieBracket n} {J J' : Fin n → ℝ} (m : J' ∈ prime_quotient_substitution_relations L J) {θ' : Fin r → DifferentialGeneratingSystem L J' → ℂ} {ζ C c} (a : ProjectiveImageCriterion L J' θ' M R ζ)
    (b : derivation_scalar_integrality L J' θ' M ζ C k) (d : coefficient_growth_condition L J' θ' M c) : ∃ θ : Fin r → DifferentialGeneratingSystem L J → ℂ, ProjectiveImageCriterion L J θ M R ζ ∧ derivation_scalar_integrality L J θ M ζ C k ∧ coefficient_growth_condition L J θ M c := by
  have h := quotient_relations_eq L m
  have h' := mollify_congr L m
  obtain ⟨θ, p, q⟩ : ∃ θ, level_set_condition L (prime_quotient_substitution_relations L J) (mollify_support_and_fderiv L J) (norm_kronecker_eq_mul L J) θ M R ζ ∧
      evaluation_image L (prime_quotient_substitution_relations L J) (mollify_support_and_fderiv L J) θ = evaluation_image L (prime_quotient_substitution_relations L J') (mollify_support_and_fderiv L J') θ' := by
    rw [← h, ← h', ← kronecker_norm_invariant h]
    exact ⟨θ', (projective_image_criterion_1 L).1 a, rfl⟩
  refine ⟨θ, (projective_image_criterion_1 L).2 p, ?_⟩
  unfold derivation_scalar_integrality subgroup_growth_condition height_region_condition coefficient_growth_condition has_bounded_height_1 at *
  rw [show con_100 L J θ = con_100 L J' θ' from q, ← h, ← kronecker_norm_invariant h, ← closed_invariant h h', ← domain_pair_invariant h h', ← valuation_extension_invariant h h',
    ← dyadic_derivation_invariant h, ← subgroup_growth_eq h]
  exact ⟨b, d⟩
theorem triple_iterate_le_of_ack_bound {F : ℕ → ℕ} (g : GradedFractionGenerators F) (h : ∀ R, ContainsSpecialLinear_1 R → F R ≤ ack 18 R) (s : ℕ) : F (F (F (s + 65536))) ≤ exists_integral_lift_of_integer s := by
  have b : ContainsSpecialLinear_1 (s + 65536) := le_add_self
  have evr_100 : ContainsSpecialLinear_1 (F (s + 65536)) := b.trans (PolynomialMethods.J.id_le_prime_power_window g _)
  have u : s + 65536 ≤ ack 20 (s + 5) := by
    have := PolynomialMethods.J.geometric_bound_le_ack (m := 19) (i := 3) (by decide) (by decide) (s + 4)
    have := lt_ack_right (19 + 1) (s + 4)
    rw [ack_succ_succ]
    refine le_trans ?_ (ack_mono_left _ (show 2 ≤ 19 by decide))
    simp only [ack_two]
    omega
  have k : ∀ {x y}, x ≤ ack 20 y → ack 18 x ≤ ack 20 (y + 1) := fun l =>
    (ack_le_ack (by decide) l).trans_eq (ack_succ_succ 19 _).symm
  exact (h _ (evr_100.trans (PolynomialMethods.J.id_le_prime_power_window g _))).trans ((k ((h _ evr_100).trans (k ((h _ b).trans (k u))))).trans (PolynomialMethods.J.valuation_matrix_aeval 20 (by omega)))
theorem polynomial_filtration : Q.polynomial_filtration_condition_2 := fun sp fr cm F ok scaled_det_eq_of_mem_span eq => by
  intro n L J M s m cont_diff_at_smul_fderiv_apply M0 lie_word_functional_list l
  have g := ok.transfer_invariant_valuation_predicate.1.toGradedFractionGenerators
  have b : ContainsSpecialLinear_1 (s + 65536) := le_add_self
  have r := PolynomialMethods.J.id_le_prime_power_window g
  have exists_bounded_lie_data_of_finite_index : ∀ {x}, s ≤ x → projective_point_field_condition L x := fun o => ⟨cont_diff_at_smul_fderiv_apply.1.trans o, fun a j k => (cont_diff_at_smul_fderiv_apply.2 a j k).trans (Int.ofNat_le.2 o)⟩
  obtain ⟨J', derivation_coordinate_eq_sum, deriv_eq_sub_base_value⟩ := ok.frame_residual n L _ b (exists_bounded_lie_data_of_finite_index le_self_add) J m
  obtain ⟨D, rfl, e, e'⟩ : ∃ D : IsHypersurfacePresentation, D.n = n ∧ D.L ≍ L ∧ D.y₀ ≍ J' := ⟨⟨n, L, J', connectedComponentIn_subset _ _ derivation_coordinate_eq_sum⟩, rfl, .rfl, .rfl⟩
  subst e e'
  have sd : HeightGrowthBounds D (F (s + 65536)) := ⟨b.trans (r _), exists_bounded_lie_data_of_finite_index (le_self_add.trans (r _)), deriv_eq_sub_base_value⟩
  have l : Ari_100 M (F (s + 65536)) := ⟨M0, lie_word_functional_list, l.trans (le_self_add.trans (r _))⟩
  obtain ⟨S, N, not_countable_image_ball⟩ := exists_explicit_unit_ratio_bounds ok.dyadic_quadratic_valuation_bound
  obtain ⟨a, a1, q, θ, ζ, z, local_congruence_of_intertwining, t, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero⟩ := scaled_det_eq_of_mem_span D _ M _ sd (not_countable_image_ball D) l
  have k := valuation_specialization_of_integral_generator g ok.transfer_invariant_valuation_predicate.2 s
  have k' := le_integral_lift (exists_integral_lift_of_integer s)
  have b' : 65536 ≤ F (F (s + 65536)) := sd.1.trans (r _)
  obtain ⟨θ', u⟩ := eventually_analytic_orbit_relation derivation_coordinate_eq_sum (projective_image_criterion_mono (b := exists_integral_lift_of_integer s) local_congruence_of_intertwining (by omega)) (fin sp fr M0 lie_word_functional_list z local_congruence_of_intertwining t (ok.exists_limit_polynomial_system D _ M _ sd (not_countable_image_ball D) l)
    (ok.complex_of_rooted_direction_system D _ M _ sd (not_countable_image_ball D) l) (by omega) ((N.nm D M _ sd l).r.trans (ok.transfer_invariant_valuation_predicate.1.pair_eq_code_of_equality _)) (k.trans k') (by omega))
    (c := fun ω => exists_integral_lift_of_integer (ω + s)) fun Γ u v T => ⟨fun ω ⟨B, c, d⟩ => by
      have o : F (s + 65536) ≤ F (ω + s + 65536) := g.mono (by omega)
      have o' : ω ≤ F (ω + s + 65536) := le_trans (by omega) (r _)
      obtain ⟨η, ⟨P, p⟩, 𝓔, x, y⟩ := prime_dvd_of_deriv_eq_zero_of_residue_eq_zero _ T (b'.trans (g.mono o)) (eq D _ M _ (prime_finset_condition_6.height_growth_bounds_mono_2 o sd) (not_countable_image_ball D) ⟨M0, lie_word_functional_list, l.2.2.trans o⟩ Γ u v T
        ⟨B, fun a h i => (c a h i).trans (Nat.cast_le.2 o'), d⟩)
      have e := (g.le _).trans (triple_iterate_le_of_ack_bound g ok.transfer_invariant_valuation_predicate.2 (ω + s))
      have z : ∀ {σ} {P : MvPolynomial σ ℤ}, PolynomialExpressionBound _ P → PolynomialExpressionBound _ P := fun u => ⟨u.1.trans e, fun m => (u.2 m).trans (Nat.cast_le.2 e)⟩
      exact ⟨η, ⟨P, p.1, z p.2.1, p.2.2⟩, 𝓔, fun P h => z (x P h), y⟩, cm D M Γ M0 u v T⟩
  exact ⟨q, θ', ζ, u⟩

end PolynomialMethods.F.adjoint_translation_formula
