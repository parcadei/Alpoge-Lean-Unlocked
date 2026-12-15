import P.HeightGrowthBoundsMono_M77963
import P.ExistsSquareDecompositionOfQuartic_M76120
import P.ExistsIntermediateFieldWithIndepGenera_M95694
import P.ExistsExpLowerBoundThetaHeight_M23213
import P.DefinableFormulaBlockMatrixData_M25579

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace PolynomialMethods.multivariate_polynomial_condition_29.PolynomialMatrix
open finite_scale_index finite_scale_index.Z finite_scale_index.H Matrix K Filter Real
variable {F : ℕ → ℕ} {S : DerivationEmbeddingInvariance} {D : IsHypersurfacePresentation} {α : transform_compatible D.n ℚ} {R r b : ℕ} {y : complex_coordinate_condition D.n ℝ}

theorem bounded_complexity_of_uniform_implication (𝒯 : Finset (Finset (Fin r))) {G : (Fin r → ℂ) × (Fin r → ℂ) → Prop} (B : ContainsSpecialLinear_1 R) (l : r ≤ R) (h : bounded_automorphy_condition R G) :
    (PointedDifferentialAlgebra (A 60 R) fun p : ℝ × ℝ => ∀ u, G u → Gen_100 𝒯 p.1 u.2 → Gen_100 𝒯 p.2 u.1) ∧ PointedDifferentialAlgebra (A 60 R) fun t : ℝ => ∀ u, G u → Gen_100 𝒯 t u.2 := by
  have := box_parametrization_principle.local_height_condition_holds_3.coordinate_row_pairing B
  have : ScaleDominates (coordinate_row_pairing B) r 0 := ⟨l⟩
  have := (HasBoundedRelationComplexity.reindex_bounded_family (s := coordinate_row_pairing B) h).siegel_lattice_integrality.comp
  exact ⟨quotient_mem_of_not_exceptional (coordinate_row_pairing B) 60, unary_relation_complexity_bound (coordinate_row_pairing B) 60⟩
theorem exists_map_of_cone_preserving (h : D.OrderedFamilyIso D α) : ThetaOrbitSeparation D D α 0 := by
  refine ⟨h.2.2.1, ⟨by simp [ad], Submodule.span_eq_bot.2 fun _ ⟨_, _, x, u, o⟩ => ?_⟩, fun y m => (add_zero (exists_positive_trace_ratio α *ᵥ y)).symm ▸ h.2.2.2 y m⟩
  have b : D.Sub ⊥ := fun _ _ b hb => by rw [(Submodule.mem_bot ℚ).1 hb, mulVec_zero]; exact zero_mem _
  rw [o, (Submodule.mem_bot ℚ).1 ((sInf_le ⟨b, zero_mem _⟩ : D.subobject_of_weighted_submodule 0 ≤ ⊥) u), mulVec_zero]
theorem ad_eigenvector_blocks : exists_positive_trace_ratio (0 : transform_compatible D.n ℚ) = 0 := Matrix.map_zero _ Rat.cast_zero
theorem arithmetic_family_of_base (B : ContainsSpecialLinear_1 R) : Ari_100 3 R := ⟨by decide, dvd_rfl, le_trans (by decide) B⟩
theorem analytic_sequence_action_eq {K : ℝ} (o : 0 ≤ K) (h : ∀ i j, |(α i j : ℝ)| ≤ K) : ‖aeval_preserves_congruence D α y‖ ≤ D.n * (K * ‖y‖) :=
  (pi_norm_le_iff_of_nonneg (by positivity)).2 (PolynomialDifferentials_2.abs_mul_vec_apply_le (M := α.map Rat.cast) h y)
variable (C : D.LevelIndexedCoordinateFamily)
theorem polynomial_sum_range_bound : D.Base 3 (C.θ 3) (C.𝒯 3) := (C.base 3 (by decide) dvd_rfl).1
theorem localized_indicator_weight_sub_eq (h : y ∈ D.X) : 0 < paired_compatibility_data (C.𝒯 3) (C.θ 3 y) := by
  obtain ⟨T, m, n⟩ := (polynomial_sum_range_bound C).model.exists_bounded_eliminant_of_invariant_family y h
  exact Finset.sum_pos' (fun _ _ => by positivity) ⟨T, m, Finset.prod_pos fun i a => div_pos
    (norm_pos_iff.2 (Finset.prod_ne_zero_iff.1 n i a)) (norm_pos_iff.2 ((polynomial_sum_range_bound C).model.ne y h))⟩
theorem low (scaled_det_eq_of_mem_span : H.signed_level_action_growth_bounds) (sys : valuative_matrix_condition_2) (analytic_local_factorization : theta_exponential_bounds) (h : D.OrderedFamilyIso D α) (t : ℝ) :
    ∃ c : ℝ, ∀ y ∈ D.X, 0 ≤ t → exp (-t) ≤ exists_valuation_witnesses C (aeval_preserves_congruence D α y) → exp (-c) ≤ exists_valuation_witnesses C y := by
  obtain ⟨c, scaled_det_eq_of_mem_span⟩ := scaled_det_eq_of_mem_span D C
  obtain ⟨c', o, lw⟩ := PolynomialDifferentials_2.exists_exp_lower_bound_theta_height sys analytic_local_factorization (polynomial_sum_range_bound C)
  obtain ⟨a, M, 𝒜, M0, -, lv, fa⟩ := Ari_100.differential_condition_of_modular_data D (∏ p : _ × _, (α⁻¹ p.1 p.2).den) (Finset.prod_pos fun _ _ => Rat.den_pos _)
  obtain ⟨-, ⟨q, -, lv⟩, -⟩ := lv M M0 dvd_rfl
  obtain ⟨K, k⟩ := Finite.exists_le fun p : _ × _ × _ => |(𝒜 p.1 p.2.1 p.2.2 : ℝ)|
  refine ⟨c' * (1 + D.n * (|K| * (c * (1 + t)))), fun y m t0 e => ?_⟩
  obtain ⟨γ, g, n⟩ := scaled_det_eq_of_mem_span _ (Ari_100.mul_vec_apply_mem_subring h m) t t0 e
  obtain ⟨i, δ, d, e⟩ := fa _ (PolynomialDifferentials_2.bounded_polynomial_mul_transform ⟨Ari_100.ordered_family_iso_inv h, fun i j => Finset.dvd_prod_of_mem (fun p : _ × _ => (α⁻¹ p.1 p.2).den) (Finset.mem_univ (i, j))⟩ (holds_after_finite_extension.NaturalScalarFamilyCondition.admissible_of_mem_level (inv_mem g)))
  have m' := Ari_100.mul_vec_apply_mem_subring (lv i).1.1 (holds_after_finite_extension.NaturalScalarFamilyCondition.matrix_action_mem_of_maps_le (holds_after_finite_extension.NaturalScalarFamilyCondition.admissible_of_mem_level g) (Ari_100.mul_vec_apply_mem_subring h m))
  have e' : y = arithmeticAction_1 δ (aeval_preserves_congruence D (𝒜 i) (arithmeticAction_1 γ (aeval_preserves_congruence D α y))) := by
    rw [← Ari_100.eval_mul_arithmetic_action δ, ← Ari_100.paired_matrix_action_mul, ← e, ← PolynomialDifferentials_2.eval_mul_arithmetic_action, mul_assoc, show inv_height_bound_iff_mul_mem γ⁻¹ * inv_height_bound_iff_mul_mem γ = 1 from (L.lift_mul_inv_and_inv_mul (R := ℚ) γ).2, mul_one,
      ← Ari_100.paired_matrix_action_mul, nonsing_inv_mul _ (Ari_100.is_unit_det_of_ordered_family_iso h), Ari_100.one_action_eq]
  refine (exp_le_exp.2 (neg_le_neg ?_)).trans ((lw _ m').trans_eq ((PolynomialDifferentials_2.theta_height_invariant (polynomial_sum_range_bound C) m' d).symm.trans (congrArg _ e'.symm)))
  have := (analytic_sequence_action_eq (abs_nonneg K) fun a b => (k (i, a, b)).trans (le_abs_self K)).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left n (abs_nonneg K)) D.n.cast_nonneg)
  gcongr
theorem ev (c : ℝ) : ∀ᶠ s in atTop, ∀ x, exp (-c) ≤ x → (r : ℝ) ≤ s * x := (eventually_ge_atTop (r * exp c)).mono fun s l x h =>
  le_trans (by rw [mul_assoc, ← exp_add, add_neg_cancel, exp_zero, mul_one]) (mul_le_mul l h (exp_pos _).le (le_trans (by positivity) l))
theorem le_iterate_succ (g : GradedFractionGenerators F) (s : ContainsSpecialLinear_1 R) (j : ℕ) {x : ℕ} (h : x ≤ AckermannBounds_1.exists_uniform_valuation_bound_of_is_algebraic (AckermannBounds_1.exists_uniform_valuation_bound_of_is_algebraic (F^[j] R))) : x ≤ F^[j + 1] R :=
  h.trans ((AckermannBounds_1.special_linear_small_rank (k := 2) (s.trans (J.iterate_le_succ_level g j.zero_le R))).trans (iterate_mono_3 g R))

theorem weighted_transform_of_iteration (scaled_det_eq_of_mem_span : H.signed_level_action_growth_bounds) (sys : valuative_matrix_condition_2) (analytic_local_factorization : theta_exponential_bounds) (g : GradedFractionGenerators F) (nm : ExplicitInequalities_1 F S) : weighted_polynomial_atlas_transform (mem_succ_of_bounded_iteration F) S := fun D R b s l α a y m => by
  have n := nm.nm D 3 R s (arithmetic_family_of_base s.1)
  have B := (height_growth_bounds_iterate g s 1).1
  have G := nm.transfer_invariant_valuation_predicate D D α 0 3 3 R s s (arithmetic_family_of_base s.1) (arithmetic_family_of_base s.1) a.2 (fun _ => AckermannBounds_1.zero_is_dependent (le_trans (by decide) s.1)) (exists_map_of_cone_preserving a.1)
  simp only [add_zero] at G
  set C := S.C D
  have o := localized_indicator_weight_sub_eq C (Ari_100.mul_vec_apply_mem_subring a.1 m)
  have h_loc_21239 : (C.r 3 : ℝ) ≤ (F^[9] R : ℕ) := Nat.cast_le.2 (n.r.trans (J.iterate_le_succ_level g (a := 1) (by omega) R))
  have k := polynomial_threshold_of_mono (NumberFieldPolynomials_5.exi_138 B) (bounded_complexity_of_uniform_implication (C.𝒯 3) B n.r G).1 (fun t => ?_) (fun t t' u _ l h v e d => h v e (generated_in_degree_mono l d))
    (b := F^[9] R) (NumberFieldPolynomials_5.iterate_bound_add.le.trans (iterate_mono_3 g R)) (by positivity) (fin o ((le n.one o).trans h_loc_21239) ((le_iterate_succ g s.1 9 (AckermannBounds_1.mat_101
      (le_trans (by nlinarith) (AckermannBounds_1.reduced_gram_coordinate_bound _)) (AckermannBounds_1.mat_101 le_rfl le_rfl))).trans (iterate_le_of_le_ninety_nine g l))) _
    ⟨y, m, 1, 1, one_ne_zero, one_ne_zero, rfl⟩ ((generated_in_degree_smul_iff one_ne_zero).2 (generated_in_degree_of_le n.one o (h_loc_21239.trans (div_mul_cancel₀ _ o.ne').ge)))
  · have k := degree_pos_and_product_ge_one ((polynomial_sum_range_bound C).model.ne y m) ((generated_in_degree_smul_iff one_ne_zero).1 k)
    rw [← inv_div, inv_pow]
    exact (inv_le_iff_one_le_mul₀' k.1).2 k.2
  · obtain ⟨c, h⟩ := low C scaled_det_eq_of_mem_span sys analytic_local_factorization a.1 t
    filter_upwards [ev (r := C.r 3) c]
    rintro u e _ ⟨x, m, v, v', z, z', rfl⟩ d
    have k := degree_pos_and_product_ge_one ((polynomial_sum_range_bound C).model.ne _ (Ari_100.mul_vec_apply_mem_subring a.1 m)) ((generated_in_degree_smul_iff z').1 d)
    exact (generated_in_degree_smul_iff z).2 (generated_in_degree_of_le n.one (localized_indicator_weight_sub_eq C m) (e _ (h x m k.1.le (ex_le_exp_mul k.1 k.2))))

theorem lo (g : GradedFractionGenerators F) (nm : ExplicitInequalities_1 F S) (nu : nilpotent_period_map_det_norm_criterion F S) (he : weighted_polynomial_atlas_transform F S) (torsion_vanishing_of_degree_bound : analytic_differential_criterion F) (iso : square_corner_polynomial_hypothesis F) (cm : complex_matrix_function_condition F) (eventually_one_le_weighted_norm_sq : matrix_norm_bound_1 F) (cn : analytic_matrix_data F) :
    galois_integral_coordinate (mem_succ_of_bounded_iteration F) S := fun D R b s l y m => by
  have n := nm.nm D 3 R s (arithmetic_family_of_base s.1)
  obtain ⟨k, shifted_commutator_sandwich_eq_zero, -, -, exists_valuation_comparison_family, -⟩ := n.bs
  obtain ⟨z, analytic_action_of_algebraic_data, norm_sub_real_le_one_add_im, zc⟩ := cm.at g s 0 1
  obtain ⟨γ, hγ, a, cs, t, t0, x, exp_ad_of_small_fixed_vector, tr⟩ := eventually_one_le_weighted_norm_sq.at g s 0 1 (by omega) y m
  have auxiliary_polynomial_substitution_1 := (cn.at g s 1 2 (by omega) a cs).sys y m γ (holds_after_finite_extension.NaturalScalarFamilyCondition.admissible_of_mem_level hγ) ⟨t, t0, x, exp_ad_of_small_fixed_vector, tr⟩
  replace nu := nu.at g s 0 1
  have s1 := height_growth_bounds_iterate g s 1
  have B := fun j => (height_growth_bounds_iterate g s j).1
  have G := nm.transfer_invariant_valuation_predicate D D 0 z 3 3 _ s1 s1 (arithmetic_family_of_base s1.1) (arithmetic_family_of_base s1.1) (fun _ _ => AckermannBounds_1.zero_is_dependent (le_trans (by decide) s1.1)) norm_sub_real_le_one_add_im
    ⟨fun _ => by simp, ⟨by rw [ad_eigenvector_blocks, mul_zero], zc⟩, fun _ _ => by rw [ad_eigenvector_blocks, zero_mulVec, zero_add]; exact analytic_action_of_algebraic_data.1⟩
  simp only [ad_eigenvector_blocks, zero_mulVec, zero_add] at G
  set C := S.C D
  have u : ∀ i j, i ≤ j → F^[i] R ≤ F^[j] R := fun i j h => J.iterate_le_succ_level g h R
  have u' : ∀ i j, i ≤ j → ((F^[i] R : ℕ) : ℝ) ≤ (F^[j] R : ℕ) := fun i j h => Nat.cast_le.2 (u i j h)
  have evr_100 : ∀ j, 1 ≤ F^[j] R := fun j => le_trans (by decide) (B j)
  have h_loc_21239 : (C.r 3 : ℝ) ≤ (F^[9] R : ℕ) := (Nat.cast_le.2 n.r).trans (u' 1 9 (by omega))
  have filtration_height_data : x ∈ polar_bilinear_form D (F^[1] R) := by obtain ⟨ρ, l, e⟩ := cs.K; exact weierstrass_bound_mono l (e ▸ exp_ad_of_small_fixed_vector)
  have d := prime_of_automorphism_compatibility (NumberFieldPolynomials_5.exi_138 (B 2)) (bounded_complexity_of_uniform_implication (C.𝒯 3) (B 2) (n.r.trans (u 1 2 (by omega))) G).2 (((ev (r := C.r 3) (-log _)).mono fun v e => by
    rintro _ ⟨-, -, _, _, -, z', rfl⟩
    exact (generated_in_degree_smul_iff z').2 (generated_in_degree_of_le n.one (localized_indicator_weight_sub_eq C analytic_action_of_algebraic_data.1) (e _ (by rw [neg_neg, exp_log (localized_indicator_weight_sub_eq C analytic_action_of_algebraic_data.1)]))))) (b := F^[9] R) (NumberFieldPolynomials_5.iterate_bound_add.le.trans (iterate_mono_3 g R)) le_rfl _
    ⟨y, m, 1, 1, one_ne_zero, one_ne_zero, rfl⟩
  replace d := degree_pos_and_product_ge_one ((polynomial_sum_range_bound C).model.ne z analytic_action_of_algebraic_data.1) ((generated_in_degree_smul_iff one_ne_zero).1 d)
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = (F^[9] R : ℕ) * ((F^[9] R : ℕ) * ((F^[9] R : ℕ) + 2)) := ⟨_, rfl⟩
  have P : ∀ j ≤ 9, ∀ w : complex_coordinate_condition D.n ℝ, ‖w‖ ≤ (F^[1] R : ℕ) + 1 → exi_101 (F^[j] R) w ≤ exp p := fun j h w e =>
    hp ▸ valuation_bound_polynomial_eval (by positivity) (u' j 9 h) (by linarith [u' 1 9 (by omega)])
  have Q : ∀ w ∈ polar_bilinear_form D (F^[1] R), 1 ≤ exp p * ‖C.θ 3 w‖ := fun w e =>
    (nu w e.1).2.trans (mul_le_mul_of_nonneg_right (P 1 (by omega) w (e.2.trans (lt_add_one _).le)) (norm_nonneg _))
  obtain ⟨i, m768693, hi⟩ := exi_119 n.one (ex_le_exp_mul d.1 d.2) (Q z analytic_action_of_algebraic_data) h_loc_21239
  obtain ⟨α, a1, a2, a3⟩ : ∃ α, tangent_size D (F^[2] R) α ∧ ‖aeval_preserves_congruence D α x - x‖ ≤ 1 / (F^[1] R : ℕ) ∧
      exp (-((F^[9] R : ℕ) + (F^[9] R : ℕ) + p + p + 1)) ≤ ‖C.θ 3 (aeval_preserves_congruence D α x) i‖ := by
    by_contra! c
    have := hi.trans ((torsion_vanishing_of_degree_bound.at g s 1 2 (by omega) k shifted_commutator_sandwich_eq_zero _ _ (exists_valuation_comparison_family i) x filtration_height_data (fun α a b => (c α a b).le) z analytic_action_of_algebraic_data.1).trans
      (mul_le_mul_of_nonneg_left (P 2 (by omega) z (analytic_action_of_algebraic_data.2.trans (lt_add_one _).le)) (exp_pos _).le))
    rw [← exp_add, exp_le_exp] at this
    linarith
  have le_one_sub_inv_mul : ‖aeval_preserves_congruence D α x‖ ≤ (F^[1] R : ℕ) + 1 := (norm_le_insert' _ x).trans
    (add_le_add filtration_height_data.2 (a2.trans ((one_div _).trans_le (Nat.cast_inv_le_one _))))
  obtain ⟨j, exists_uniform_theta_exponent, hj⟩ := exi_119 n.one (exists_quartic_decomposition (exists_square_decomposition_of_quartic m768693 a3 ((nu _ (Ari_100.mul_vec_apply_mem_subring a1.1 filtration_height_data.1)).1.trans (P 1 (by omega) _ le_one_sub_inv_mul)))
    (he.at g s 2 9 (by omega) α a1 x filtration_height_data.1) (evr_100 9)) (Q x filtration_height_data) h_loc_21239
  have ValuedPolynomialMaps := B 9
  obtain ⟨β, c1, c2⟩ := iso.at g s (9 + 1) 11 (by omega) k (shifted_commutator_sandwich_eq_zero.trans (u 1 _ (by omega))) _ 1 a (bounded_projection_data_mono cs (u 1 _ (by omega))) (exists_valuation_comparison_family j)
    (fun w e => (norm_le_pi_norm _ j).trans ((nu w e).1.trans ((annihilator_bound_mono (u 1 _ (by omega))).trans (one_mul _).ge))) x exp_ad_of_small_fixed_vector
    (exists_double_option_extension hj ((pow_le_pow_of_exponent_bound (Nat.ofNat_le_cast.2 ValuedPolynomialMaps) hp).trans (Nat.cast_pow _ 5).ge) (le_iterate_succ g s.1 9 (AckermannBounds_1.pow_le_span_bounded_monomials
      (le_trans (le_trans (by decide) ValuedPolynomialMaps) ((AckermannBounds_1.translated_subobject_le _).trans le_self_add))
      ((AckermannBounds_1.pow_le_span_bounded_monomials le_self_add (le_trans (le_trans (by decide) ValuedPolynomialMaps) le_self_add)).trans le_self_add)))) t t0 _ tr
  have e1 : ((F^[11] R : ℕ) : ℝ) + 1 ≤ (F^[11 + 1] R : ℕ) := by
    exact_mod_cast le_iterate_succ g s.1 11 (le_trans (le_trans (by nlinarith) (AckermannBounds_1.reduced_gram_coordinate_bound _)) (AckermannBounds_1.translated_subobject_le _))
  have e2 := (analytic_sequence_action_eq (y := arithmeticAction_1 γ y) (Nat.cast_nonneg _) fun i j => le_trans (by simpa using (box_parametrization_principle.arithmetic_valuation_condition_holds _ _ (K.P.dependent_map (Rat.castHom ℂ) (c1.2 i j))).1) e1).trans
    (mul_le_mul_of_nonneg_right ((Nat.cast_le.2 s.2.1.1).trans (u' 0 (11 + 1) (by omega))) (by positivity))
  rw [one_mul] at c2
  have spe_100 := exists_quartic_decomposition (exists_square_decomposition_of_quartic exists_uniform_theta_exponent (le_trans (exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (u' 11 (11 + 1) (by omega)) (by positivity)))) c2)
    ((nu _ (Ari_100.mul_vec_apply_mem_subring c1.1 tr.1)).1.trans (valuation_bound_polynomial_eval (by positivity) (u' 1 (11 + 1) (by omega)) (add_le_add le_rfl e2)))) (he.at g s 11 (11 + 1) (by omega) β c1 _ tr.1) (evr_100 _)
  refine (exp_le_exp.2 (neg_le_neg ((power_growth_estimate_of_le_pow (Nat.ofNat_le_cast.2 (B _)) (norm_nonneg y) (auxiliary_polynomial_substitution_1.trans
    (mul_le_mul_of_nonneg_right (u' 2 _ (by omega)) (by positivity)))).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))))).trans
    (spe_100.trans_eq (PolynomialDifferentials_2.theta_height_invariant (polynomial_sum_range_bound C) m hγ))
  exact_mod_cast (le_iterate_succ g s.1 (11 + 1) ((AckermannBounds_1.pow_le_span_bounded_monomials le_self_add (le_trans (le_trans (by decide) (B _)) le_self_add)).trans (AckermannBounds_1.translated_subobject_le _))).trans (iterate_le_of_le_ninety_nine g l)

end PolynomialMethods.multivariate_polynomial_condition_29.PolynomialMatrix
