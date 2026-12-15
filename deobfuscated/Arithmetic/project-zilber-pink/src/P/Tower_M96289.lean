import P.CoefficientPropertyOfFiniteExpansion_M96401
import P.MatrixCompatibility_M31950

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.is_adjoint_weight_basis.AnalyticMatrixFamily
open Matrix int_102 PolynomialRelations_8
open W (aeval_eq_zero_iff_of_prime_relation bifiltration_and_deriv_compatibility_of_over BoundedCentralizerWitness ThetaLevelHypotheses rational_matrix_bound_2 valuative_differential_condition bounded_presentation_embedding)
open polynomial_differentiation_condition_1 (auxiliary_matrix_minor LieEndomorphismCompatibility AffineLieMorphism pairing_condition_of_abs_det_le substitution_intermediate_valuation_condition)
variable {m X Y B : ℕ} {D D₀ : IsHypersurfacePresentation} {ρ : Fin D.n → transform_compatible m ℚ} {ψ a : transform_compatible m ℚ} {z : transform_compatible m ℝ} {t : Fin 2 → transform_compatible D.n ℚ} {e : Fin 2 → transform_compatible m ℚ}
  {y : complex_coordinate_condition D.n ℝ} {q : ℚ} {α : transform_compatible D.n ℚ} {γ : matrix_transformation_group D.n} {ι : Matrix (Fin D.n) (Fin D₀.n) ℚ}
theorem lie_representation_data_mono (R : LieRepresentationData ρ ψ a z y t e X q) (l : X ≤ Y) : LieRepresentationData ρ ψ a z y t e Y q :=
  let ⟨b, c, d, f, g, h⟩ := R.den
  { R with
    cut := ⟨R.cut.1, R.cut.2.1, R.cut.2.2.1.trans (Nat.cast_le.2 l), R.cut.2.2.2⟩
    den := ⟨fun k => support_bound_mono (b k) l, support_bound_mono c l, support_bound_mono d l, f, g.trans (Nat.cast_le.2 l), fun i => ⟨support_bound_mono (h i).1 l, support_bound_mono (h i).2 l⟩⟩
    fraction_field_evaluation := ⟨R.fraction_field_evaluation.1, R.fraction_field_evaluation.2.1, fun v => (R.fraction_field_evaluation.2.2 v).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 l) (Int_101.quadratic_form_nonneg_of_mem R.cut.2.1 v))⟩ }
theorem projective_box_chart_criterion {m₀ ρ₀ h_loc_16503 a₀ z₀ e₀} (h : ProjectiveBoxChart (m₀ := m₀) ρ ψ a z ι ρ₀ h_loc_16503 a₀ z₀ e₀ e X) (l : X ≤ Y) : ProjectiveBoxChart ρ ψ a z ι ρ₀ h_loc_16503 a₀ z₀ e₀ e Y :=
  h.imp fun _ k => ⟨fun b => ⟨(k.1 b).1, fun d => support_bound_mono ((k.1 b).2.1 d) l, (k.1 b).2.2⟩, k.2⟩
theorem theta_separation_mono (h : bounded_presentation_embedding D₀ D ι X X) (l : X ≤ Y) : bounded_presentation_embedding D₀ D ι Y Y :=
  ⟨support_bound_mono h.1 l, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1.trans (Nat.cast_le.2 l), h.2.2.2.2.2⟩
theorem lie_compatibility_left_mul (split_frame_polynomial_bound : differential_integrality_property) (s : valuative_differential_condition D) (h : γ ∈ D.norm_kronecker_eq_mul 3) (n : LieEndomorphismCompatibility D B α) : LieEndomorphismCompatibility D B (pairing_condition_of_abs_det_le γ * α) := by
  choose A hA using (((L.canonical_heights D 3).1 γ).1 h).2
  refine ⟨Int_101.ordered_family_iso_mul_1 (sum_imaginary_smul_eq h) n.1, over_mul _ α ▸ polynomial_differentiation_condition_1.A.bounded_centralizer_mul_mem (split_frame_polynomial_bound D _ 1 s (sum_imaginary_smul_eq h) (Nat.coprime_one_left 3) ?_) n.2.1,
    one_mul B ▸ auxiliary_minor_mul (Int_101.aeval_mul_pow_mem_int_range _) n.2.2⟩
  convert (IsIntegral.of_finite ℤ (of A)).map (Int.castRingHom ℚ).mapMatrix.toIntAlgHom using 1
  ext i j
  have := congrArg (Int.cast : ℤ → ℚ) (hA i j)
  simp only [Matrix.sub_apply, Matrix.one_apply] at this
  push_cast at this
  simp [pairing_condition_of_abs_det_le, Matrix.one_apply, this]
theorem theta_bound_of_reduced_periods (split_frame_polynomial_bound : differential_integrality_property) (s : valuative_differential_condition D) (B : ℕ) (t : transform_compatible D.n ℚ) : ∃ α : transform_compatible D.n ℚ → transform_compatible D.n ℚ, ∀ l, AffineLieMorphism D B t l → LieEndomorphismCompatibility D B (α l) ∧
    l * α l = α l * t ∧ ∀ γ ∈ D.norm_kronecker_eq_mul 3, ∃ γ' ∈ D.norm_kronecker_eq_mul 3, pairing_condition_of_abs_det_le γ * α l = pairing_condition_of_abs_det_le γ' * α (pairing_condition_of_abs_det_le γ * l * pairing_condition_of_abs_det_le γ⁻¹) := by
  let P := fun l α => LieEndomorphismCompatibility D B α ∧ ∃ γ ∈ D.norm_kronecker_eq_mul 3, l * (pairing_condition_of_abs_det_le γ * α) = pairing_condition_of_abs_det_le γ * α * t
  have c : ∀ γ (M : transform_compatible D.n ℚ), pairing_condition_of_abs_det_le γ⁻¹ * (pairing_condition_of_abs_det_le γ * M) = M := fun γ M => by rw [← mul_assoc, (inverse_factor_mul_eq_one γ).2, one_mul]
  have p : ∀ l, ∀ γ ∈ D.norm_kronecker_eq_mul 3, P (pairing_condition_of_abs_det_le γ * l * pairing_condition_of_abs_det_le γ⁻¹) = P l := fun l γ h => funext fun α => propext (and_congr_right fun _ =>
    ⟨fun ⟨δ, u, v⟩ => ⟨γ⁻¹ * δ, mul_mem (inv_mem h) u, by simpa only [coordinate_map_mul_vec, mul_assoc, c] using congrArg (pairing_condition_of_abs_det_le γ⁻¹ * ·) v⟩,
      fun ⟨δ, u, v⟩ => ⟨γ * δ, mul_mem h u, by simpa only [coordinate_map_mul_vec, mul_assoc, c] using congrArg (pairing_condition_of_abs_det_le γ * ·) v⟩⟩)
  have k : ∀ l, AffineLieMorphism D B t l → P l (Classical.epsilon (P l)) := fun l ⟨α, u, v⟩ => Classical.epsilon_spec (p := P l)
    ⟨α, u, 1⁻¹ * 1, mul_mem (inv_mem (one_mem _)) (one_mem _), by rwa [coordinate_map_mul_vec, mul_assoc, c]⟩
  choose! δ u v using fun l h => (k l h).2
  exact ⟨fun l => pairing_condition_of_abs_det_le (δ l) * Classical.epsilon (P l), fun l h => ⟨lie_compatibility_left_mul split_frame_polynomial_bound s (u l h) (k l h).1, v l h, fun γ m =>
    ⟨γ * δ l * (δ _)⁻¹, mul_mem (mul_mem m (u l h)) (inv_mem (u _ (affine_lie_morphism_conj polynomial_differentiation_condition_1.A.exists_generic_point_of_prime split_frame_polynomial_bound s m h))), by
      simp only [p l γ m]; simp only [coordinate_map_mul_vec, mul_assoc, c]⟩⟩⟩
theorem tower_1 (C : ℕ) : ∃ (u : ℕ → ℕ) (c : ℕ), C ≤ c ∧ Monotone u ∧ (∀ Y, C ≤ u Y ∧ Y + Y ≤ u Y ∧ Y * (Y * Y) * Y ≤ u Y ∧
    u (u (u (u Y))) ≤ (Y + 2) ^ c) ∧ ∀ {A Y c'}, A ≤ Y + Y → c' ≤ C → (A + 2) ^ c' ≤ u Y := by
  have p : ∀ {Y Y' a : ℕ}, Y' ≤ (Y + 2) ^ a → (Y' + Y' + 2) ^ (C + 4) ≤ (Y + 2) ^ ((a + 2) * (C + 4)) := fun {Y Y' a} h => by
    have : 0 < (Y + 2) ^ a := by positivity
    rw [pow_mul, pow_add (Y + 2) a]
    exact Nat.pow_le_pow_left (by nlinarith [Nat.zero_le (Y * Y), Nat.zero_le ((Y + 2) ^ a * (Y * Y + 4 * Y))]) _
  refine ⟨fun Y => (Y + Y + 2) ^ (C + 4), _, ?_, fun a b h => Nat.pow_le_pow_left (by omega) _, fun Y => ⟨le_trans (by omega) (Int_101.translated_subobject_le _ _),
    le_trans (by omega) (Nat.le_self_pow (by omega) _), le_trans ?_ (Nat.pow_le_pow_right (i := 4) (by omega) (by omega)),
    p (p (p (p (a := 1) (by rw [pow_one]; omega))))⟩, fun h k => (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))⟩
  · exact le_trans (by omega) (Nat.le_mul_of_pos_left _ (by omega))
  · exact le_trans (le_of_eq (by ring)) (Nat.pow_le_pow_left (show Y ≤ _ by omega) 4)
theorem integral_differential_of_frame_bound (split_frame_polynomial_bound : differential_integrality_property) (auxiliary_polynomial_substitution_1 : substitution_intermediate_valuation_condition) (chart_linear_comp_eq_transition : signed_level_modular_matrix_condition) (norm_leading_coeff_mul_le : matrix_differential_condition_3) (uniform_points_of_dehomogenization_2 : algebraic_dependence_condition_2) (minimal_polynomial_of_modularity : polynomial_minpoly_condition) (prime_power_move_estimate : polynomial_support_condition_2) (exists_bounded_polynomial_constant : intermediate_field_polynomial_condition_85) (pushout_pushout : integral_differentiability_condition) (variable_degree_and_coeff_le : PolynomialMatrixIntegrals.matrix_compatibility) :
    integral_differential_condition_4 := by
  rintro D₀ y₀ t₀ ⟨m₀, ρ₀, h_loc_16503, a₀, z₀, e₀, exists_limit_polynomial_system⟩
  choose H φ₀ c₀ y' s₀ h1 h2 H₁ φ₁ c₁ e₁ h4 h5 abv_100 h7 using exists_limit_polynomial_system.sub
  refine ⟨⟨H, φ₀, c₀, y', s₀, fun i => ⟨h1 i, h2 i, fun j => ⟨_, _, _, h4 i j⟩⟩⟩, fun n => ?_⟩
  obtain ⟨c1, q, norm_leading_coeff_mul_le⟩ := norm_leading_coeff_mul_le _ _ _ _ _ _ _ _ _ exists_limit_polynomial_system (chart_linear_comp_eq_transition _ _ _ _ _ _ _ _ _ exists_limit_polynomial_system) n
  obtain ⟨η, eta_pos, minimal_polynomial_of_modularity⟩ := minimal_polynomial_of_modularity _ _ _ _ _ _ _ _ _ exists_limit_polynomial_system
  obtain ⟨c2, _, -, pushout_pushout⟩ := pushout_pushout _ _ _ exists_limit_polynomial_system.cut n
  choose curve_point_vanishing_of_fiber_hypotheses uniform_points_of_dehomogenization_2 using uniform_points_of_dehomogenization_2 n
  choose integer_ring_criterion_of_saturation exists_bounded_polynomial_constant using exists_bounded_polynomial_constant
  choose curve_point_bound_of_auxiliary_bounds auxiliary_polynomial_substitution_1 using sym auxiliary_polynomial_substitution_1
  choose valuation_extension_of_approximation variable_degree_and_coeff_le using fun i j => variable_degree_and_coeff_le _ _ _ _ _ _ _ _ _ i _ _ _ _ _ j _ _ _ _ exists_limit_polynomial_system (h1 i) (h2 i) (h4 i j) (h5 i j) (abv_100 i j) (h7 i j) n
  obtain ⟨C, hC⟩ := Finite.exists_le fun x : Fin (m₀ * n + 1) × Fin 2 × Fin 2 =>
    c1 + c2 + curve_point_vanishing_of_fiber_hypotheses x.1 + integer_ring_criterion_of_saturation x.1 + curve_point_bound_of_auxiliary_bounds x.1 + valuation_extension_of_approximation x.2.1 x.2.2 + (2 * (x.1 * (1 + x.1) + x.1) + 6) + 8 * x.1
  obtain ⟨u, c, has_scaled_derivative_denominators, local_congruence_of_intertwining, u1, mem_subfield_of_algebraic_sequence⟩ := tower_1 C
  refine ⟨c, q, η, eta_pos, fun D ι X t B s l eval_eq_zero_of_aeval_eq_zero_of_indep ex => ?_⟩
  obtain ⟨m, ρ, ψ, a, z, e, R, transcendence_basis_specialization_step⟩ := norm_leading_coeff_mul_le D ι X t s l eval_eq_zero_of_aeval_eq_zero_of_indep ex
  replace hC := fun i j => hC (⟨m, Nat.lt_succ_of_le ((Nat.le_mul_of_pos_right m (Nat.pos_of_ne_zero fun z => exists_limit_polynomial_system.cut.exists_limit_polynomial_system.1.1
    (funext fun i => (i.cast z).elim0))).trans (transcendence_basis_specialization_step.elim fun _ k => k.2.le.trans (Nat.mul_le_mul_left _ l)))⟩, i, j)
  have hc := hC 0 0
  simp only at hC hc
  obtain ⟨-, -, valuation_bound_weighted_family, pushout_pushout⟩ := pushout_pushout D ι X t s l eval_eq_zero_of_aeval_eq_zero_of_indep ex
  have mixed_anticommutator_eq_scaled_delta := (u1 (X + B)).2.1
  have y2 := (u1 (u (X + B))).2.1
  have h_le_4472 := (u1 (u (u (X + B)))).2.1
  have distinguished_value_2 := (u1 (u (X + B))).1
  have fin : ∀ T {k}, k ≤ C → (u (u (u (X + B))) + 2) ^ k ≤ (X + B + T + 2) ^ c := fun T k h => (mem_subfield_of_algebraic_sequence (Nat.le_add_right _ _) h).trans
    ((local_congruence_of_intertwining (local_congruence_of_intertwining (local_congruence_of_intertwining (local_congruence_of_intertwining (Nat.le_add_right _ T))))).trans (u1 _).2.2.2)
  replace R := lie_representation_data_mono R (mem_subfield_of_algebraic_sequence (Y := X + B) (by omega) (by omega))
  replace transcendence_basis_specialization_step := projective_box_chart_criterion transcendence_basis_specialization_step (mem_subfield_of_algebraic_sequence (Y := X + B) (by omega) (by omega))
  replace eval_eq_zero_of_aeval_eq_zero_of_indep := theta_separation_mono eval_eq_zero_of_aeval_eq_zero_of_indep (show X ≤ u (X + B) by omega)
  have p := R.pair.1
  obtain ⟨-, -, h_arg_6486, h_arg_1287⟩ := uniform_points_of_dehomogenization_2 m D _ _ _ _ _ _ _ _ _ l R
  obtain ⟨w, tez_100, prime_power_move_estimate⟩ := (prime_power_move_estimate n m).choose_spec D _ _ _ _ _ _ _ _ _ l R valuation_bound_weighted_family
  obtain ⟨g', exists_congruent_lift_of_small_coordinates, σ, Z, map_zeta_ratio_inv_action, exists_bounded_polynomial_constant⟩ := exists_bounded_polynomial_constant m ψ a _ w p.cm.1 p.cm.2.1 p.cm.2.2.1 p.cm.2.2.2.1 R.den.2.1 R.den.2.2.1 R.den.2.2.2.1
    R.den.2.2.2.2.1 tez_100 ⟨_, zero_free_polydisc_iff_ring_bifiltration R R.cut.2.1, (matrix_relation_of_mem R R.cut.2.1).trans (mul_neg _ _)⟩
  obtain ⟨g, hg⟩ := exists_even_dot_product (p.inv 0).2.2.2.1 p.cm.1 p.cm.2.1 (p.inv 0).2.2.2.2.1
  have rk : ∀ i, (e i).rank = 2 * g := Fin.forall_fin_two.2 ⟨by omega, by rw [← p.cross.1]; omega⟩
  have rational_coordinate_map_2 := rank_le_width (e 0)
  choose α hα using fun i => theta_bound_of_reduced_periods split_frame_polynomial_bound s B (t i)
  have key : ∀ i l, AffineLieMorphism D B (t i) l → ∃ e' S S', PeriodUniformization ρ ψ a (bifiltration_and_deriv_compatibility_of_over (α i l)) (e i) e' ∧ rational_matrix_bound_2 (u (u (X + B))) e' ∧ (∀ γ ∈ D.norm_kronecker_eq_mul 3,
      pairing_condition_of_abs_det_le γ * α i l * t i * (α i l)⁻¹ = α i l * t i * (α i l)⁻¹ * pairing_condition_of_abs_det_le γ → PeriodUniformization ρ ψ a (bifiltration_and_deriv_compatibility_of_over (pairing_condition_of_abs_det_le γ * α i l)) (e i) e') ∧
      Ari_100 ρ ψ a e' z e (aeval_eq_zero_iff_of_prime_relation ι y₀) q i l ∧ ControlledFiberMap (g := g + g') (g' := g') ψ e' S S' ∧ auxiliary_matrix_minor (u (u (u (X + B)))) S ∧ auxiliary_matrix_minor (u (u (u (X + B)))) S' :=
    fun i l h => by
    obtain ⟨e', evr_100, blm_100, def_100⟩ := h_arg_6486 B _ i (hα i l h).1
    have o := ((pushout_pushout i).2.2.2.2 B l h).1
    have V := arithmetic_function_family_of_intertwining R (hα i l h).1 (hα i l h).2.1 ⟨⟨isUnit_det_of_right_inverse (Int_101.exists_graded_family_model o).e, (Int_101.exists_graded_family_model o).h⟩, o.2.2.2⟩ evr_100
    replace blm_100 := support_bound_mono blm_100 (mem_subfield_of_algebraic_sequence (Y := u (X + B)) (by omega) (by omega))
    obtain ⟨S, S', F, d, d'⟩ := auxiliary_polynomial_substitution_1 m ψ e' g g' _ p.cm.1 p.cm.2.1 (support_bound_mono R.den.2.1 (by omega)) (support_bound_mono R.den.2.2.1 (by omega)) blm_100 V.id.1
      V.id.2.1 (V.id.2.2.2.trans (rk i))
    exact ⟨e', S, S', evr_100, blm_100, def_100, V, F, support_bound_mono d (mem_subfield_of_algebraic_sequence (by omega) (by omega)), support_bound_mono d' (mem_subfield_of_algebraic_sequence (by omega) (by omega))⟩
  choose! e' S S' shifted_commutator_sandwich_eq_zero mul_106 ad_mul_vec_eq_inclusion_mul_ad_mul_projection V F scaled_product_le_scaled_sq connected_invariant_open_comparison using key
  refine ⟨g + g', by omega, α, fun i l k => exists_rational_intertwiner_of_weight_vanishing (S i l) (S' i l) (ρ k, 0), fun i l => uniform_points_of_uniform_bounds ρ z (S i l) (S' i l) (σ i), fun l T x h k => ?_,
    fun i l h => ⟨(hα i l h).1, (hα i l h).2.1, ?_, fun γ admissible_polynomial_family_estimate T y f k => ?_, fun H' φ ι' s' B' j l' evr_100 blm_100 def_100 par_102 auxiliary_height_bound polynomial_matrix_data_1 => ?_⟩⟩
  · have hx : ∀ i, x ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over (l i)) := fun i => ⟨k.1.1.1, k.2.1 i⟩
    have r := minimal_polynomial_of_modularity D ι _ t m ρ ψ a z e q eval_eq_zero_of_aeval_eq_zero_of_indep ex R transcendence_basis_specialization_step B T (fun i => α i (l i)) l (fun i => e' i (l i)) x
      (fun i => ⟨(hα i _ (h i)).1, (hα i _ (h i)).2.1, shifted_commutator_sandwich_eq_zero i _ (h i)⟩) k
    choose f f1 using fun i => ((V i _ (h i)).mv x (hx i)).1
    obtain ⟨φ, φ', a1, a2, a3, le_one_sub_inv_mul, iterate_two_pow_le_ack⟩ := exists_bounded_polynomial_constant _ _ (fun i => e' i (l i)) _ (zero_free_polydisc_iff_ring_bifiltration R k.1.1.1) (commute_real_coordinate_matrix p (.refl _) (commute_of_representation p x).symm).symm
      (compatible_neg_iff_skew_adjoint.1 (real_coordinate_skew p x)) (fun i => let ⟨_, b, c, d, _⟩ := (V i _ (h i)).mv x (hx i); let ⟨b', c', d', _⟩ := (V i _ (h i)).id
        ⟨b', c', d', mul_106 i _ (h i), c.symm, b, d⟩) (by rw [(V _ _ (h 0)).id.2.2.2, (V _ _ (h 1)).id.2.2.2, rk, rk]) r (prime_power_move_estimate f _ x f1 r)
    have eval_product_coeff_relation : ∀ i, fromBlocks (e' i (l i)) 0 0 (1 : SiegelGeometry.upper_half_plane_relation g' ℚ) * fromBlocks (e' i (l i)) 0 0 1 = fromBlocks (e' i (l i)) 0 0 1 :=
      fun i => by simp [fromBlocks_multiply, (V i _ (h i)).id.1]
    have b := mem_subfield_of_algebraic_sequence (A := u (X + B) + u (u (X + B))) (Y := u (u (X + B))) (c' := integer_ring_criterion_of_saturation m) (by omega) (by omega)
    refine ⟨_, exists_bounded_period_matrix R (V _ _ (h 0)) (F _ _ (h 0)) (map_zeta_ratio_inv_action 0).1 (V _ _ (h 1)) (F _ _ (h 1)) (map_zeta_ratio_inv_action 1).1 (hx 0) (hx 1) (scaled_product_le_scaled_sq _ _ (h 1)) (connected_invariant_open_comparison _ _ (h 0))
      (support_bound_mono a1 b) a2 (by rw [a3, ← mul_assoc, ← mul_assoc, eval_product_coeff_relation]) (by rw [a3, mul_assoc, eval_product_coeff_relation]) le_one_sub_inv_mul ?_
      (iterate_two_pow_le_ack.trans (by exact_mod_cast b)) (fin T (by omega))⟩
    rw [matrix_pair_compatibility_1, mul_assoc, mul_nonsing_inv_cancel_left _ _ (by
      rw [det_fromBlocks_zero₂₁, ← J_transpose, det_transpose]; exact p.cm.2.1.isUnit.mul (isUnit_det_J _ _))]
  · obtain ⟨def_101, ist_100, matrix_criterion_of_valuation_reduction⟩ := (pushout_pushout i).2.2.2.2 B l h
    have := mem_subfield_of_algebraic_sequence (A := X + B) (Y := X + B) (c' := c2) (by omega) (by omega)
    have b := mem_subfield_of_algebraic_sequence (A := u (X + B)) (Y := u (u (X + B))) (c' := integer_ring_criterion_of_saturation m) (by omega) (by omega)
    exact commuting_span_involution_bound R (V i l h) (F i l h) (map_zeta_ratio_inv_action i).1 ⟨def_101, ist_100, support_bound_mono matrix_criterion_of_valuation_reduction (by omega)⟩ (scaled_product_le_scaled_sq i l h) (connected_invariant_open_comparison i l h) (by omega) (map_zeta_ratio_inv_action i).2.1
      (fun A v => ⟨((map_zeta_ratio_inv_action i).2.2 A v).1.trans (by exact_mod_cast b), ((map_zeta_ratio_inv_action i).2.2 A v).2⟩) (fin 0 (by omega))
  · have h' := affine_lie_morphism_conj polynomial_differentiation_condition_1.A.exists_generic_point_of_prime split_frame_polynomial_bound s admissible_polynomial_family_estimate h
    obtain ⟨γ', m', v⟩ := (hα i l h).2.2 γ admissible_polynomial_family_estimate
    obtain ⟨A, a1, a2, a3, le_one_sub_inv_mul⟩ := h_arg_1287 γ admissible_polynomial_family_estimate
    have o := Int_101.ordered_iso_mul_inv (hα i _ h').1.1
    have b := mem_subfield_of_algebraic_sequence (A := u (X + B)) (Y := u (X + B)) (c' := curve_point_vanishing_of_fiber_hypotheses m) (by omega) (by omega)
    have := ad_mul_vec_eq_inclusion_mul_ad_mul_projection i _ h' γ' m' (by
      rw [← (hα i _ h').2.1, mul_assoc _ (α i _) _⁻¹, o, mul_one, ← v, mul_assoc (pairing_condition_of_abs_det_le γ) (α i l), ← (hα i l h).2.1, ← mul_one (pairing_condition_of_abs_det_le γ'), ← o,
        ← mul_assoc (pairing_condition_of_abs_det_le γ'), ← v]
      simp only [mul_assoc, ← mul_assoc (pairing_condition_of_abs_det_le γ⁻¹), (inverse_factor_mul_eq_one γ).2, one_mul])
    rw [← v, over_mul] at this
    have hy := action_mem_conjugate_level admissible_polynomial_family_estimate (show y ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l) from ⟨k.1, f⟩)
    rw [← induced_action_eq_arithmetic_action] at hy ⊢
    exact recursive_weight_bound R (V i l h) (F i l h) (map_zeta_ratio_inv_action i).1 (V i _ h') (F i _ h') ⟨k.1, f⟩ hy (scaled_product_le_scaled_sq i _ h') (connected_invariant_open_comparison i l h) (support_bound_mono (mul_106 i l h) (by omega)) a1
      ((add_le_add_left a2 _).trans (by exact_mod_cast (by omega : (u (X + B) + 2) ^ curve_point_vanishing_of_fiber_hypotheses m + (g' + g') ≤ u (u (u (X + B)))))) a3
      (fun x => (le_one_sub_inv_mul x).trans (by rw [← induced_action_eq_arithmetic_action]; rfl)) (shifted_commutator_sandwich_eq_zero i l h) this (fin T (by omega))
  obtain ⟨d₀, d0, d1, variable_degree_and_coeff_le⟩ := variable_degree_and_coeff_le i j D ι (u (u (X + B)) + B') t m ρ ψ a z e q _ l _ H' φ ι' s' l' ‹_› (theta_separation_mono eval_eq_zero_of_aeval_eq_zero_of_indep (by omega)) ex
    (lie_representation_data_mono R (by omega)) (projective_box_chart_criterion transcendence_basis_specialization_step (by omega)) ⟨(hα i l h).1.1, (hα i l h).1.2.1, support_bound_mono (hα i l h).1.2.2 (by omega)⟩ (hα i l h).2.1
    (shifted_commutator_sandwich_eq_zero i l h) (support_bound_mono (mul_106 i l h) (by omega)) evr_100 blm_100 def_100 (theta_separation_mono par_102 (by omega)) auxiliary_height_bound (affine_lie_morphism_mono_1 polynomial_matrix_data_1 (by omega))
  obtain ⟨d, d2, d3⟩ := coefficient_property_of_finite_expansion R (V i l h) (F i l h) (map_zeta_ratio_inv_action i).1 (scaled_product_le_scaled_sq i l h) (connected_invariant_open_comparison i l h) ((Set.image_mono fun _ v => And.left v).trans evr_100.prime_degree_bounds_map_cast_int_matrix.le) d0
    fun N G n0 => variable_degree_and_coeff_le N G _ n0 rfl
  have v1 := local_congruence_of_intertwining (local_congruence_of_intertwining (Nat.le_add_right (X + B) B'))
  have v2 := (u1 (X + B + B')).2.1
  have v3 := (u1 (u (X + B + B'))).2.1
  have le_mul_pow_succ_of_div_le := (u1 (u (u (X + B + B')))).1
  have := hC i j
  exact ⟨d, d2.trans ((Nat.mul_le_mul (Nat.mul_le_mul (d1.trans (mem_subfield_of_algebraic_sequence (by omega) (by omega))) (Nat.mul_le_mul (local_congruence_of_intertwining v1) (local_congruence_of_intertwining v1)))
    (by omega)).trans ((u1 _).2.2.1.trans (u1 _).2.2.2)), d3⟩

end finite_scale_index.is_adjoint_weight_basis.AnalyticMatrixFamily
