import P.IsTermEvalSection_M82696
import P.AevalPreservesCongruence_M22433
import P.ExistsSectionDerivativeMatrix_M71544
import P.DefinableFormulaBlockMatrixData_M25579

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace PolynomialMethods.weight_submonoid.ValuedIntermediatePolynomial
open Matrix MvPolynomial finite_scale_index finite_scale_index.IsHypersurfacePresentation PolynomialMethods.K
open finite_scale_index.H (aeval_preserves_congruence)
open finite_scale_index.weight_submonoid (exists_rational_intertwiner_of_weight_vanishing intermediate_field_of_polynomial_hypotheses DomainScaleBound)
open finite_scale_index.weight_submonoid.P (family_action_mul quartic_height_invariant automorphic_evaluation_eq ordered_iso_apply_mem automorphy_factor_ne_zero_of_iso coordinate_decomposition tripotent_decomposition_pow)
open finite_scale_index.Z.Ari_100 (matrix_degree_condition_1 affine_relation_arithmetic_action exists_witness_of_equiv_pullbacks exists_entry_sub_one_eq_mul congruence_subgroup_decomposition ordered_family_iso_mul_1 ordered_family_iso_inv is_unit_det_of_ordered_family_iso smul_mem_of_den_dvd)
open finite_scale_index.fib_100.Ab (tripotent_decomposition_transfer)
open PolynomialMethods.AdjointGeneratingTriple (EventuallyRingHom FilteredCoefficientConditions auxiliary_matrix_minor Val complex_coordinate_families_condition indicator_transform_le_smul map_mul_eq_trace_mul stage_bound_mono_1 height_growth_bounds_mono is_dependent_over_set_mono bounded_automorphy_mono_3)
variable {D : IsHypersurfacePresentation} {α : transform_compatible D.n ℚ} {q k n r M Z : ℕ} {f : complex_coordinate_condition D.n ℝ → ℂ} {θ g : complex_coordinate_condition D.n ℝ → Fin r → ℂ} {y : complex_coordinate_condition D.n ℝ} {F : ℕ → ℕ} {S : DerivationEmbeddingInvariance}
  (lv : finite_scale_index.F.CanonicalHeights_1) (it : RationalBoxApproximation.intermediate_field_valuation_bound_6) (cn : analytic_on_complex_ball.smooth_continuity_condition_2) (sl : fib_100.SL)

theorem homogeneous_relation_matrix {κ : Type} [Fintype κ] (i₀ : κ) (x : κ → ℂ) : ∃ i, ‖x‖ ≤ ‖x i‖ :=
  have : Nonempty κ := ⟨i₀⟩
  (Finite.exists_max fun i => ‖x i‖).imp fun _ h => (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 h
theorem is_algebraic_map_of_int {z : ℚ} (h : is_dependent_over_set Z z) : is_dependent_over_set Z (z : ℝ) := h.imp fun P u => ⟨u.1, u.2.1, u.2.2.1,
  (Polynomial.aeval_algHom_apply (Rat.castHom ℝ).toIntAlgHom z P).trans (by rw [u.2.2.2, map_zero])⟩
def admissible_weight_valuation_bound_1 (θ g : complex_coordinate_condition D.n ℝ → Fin r → ℂ) (n : ℕ) (x : complex_coordinate_condition D.n ℝ) (p : Fin r × Fin r) : ℂ := θ x p.1 ^ n * g x p.2
theorem eventually_ring_hom_of_weight_bound (B : ContainsSpecialLinear_1 Z) (l : n ≤ Z) (a : EventuallyRingHom Z (θ y)) (b : EventuallyRingHom Z (g y)) : EventuallyRingHom (A 2 Z) (admissible_weight_valuation_bound_1 θ g n y) := by
  obtain ⟨a0, s, s0, a⟩ := a
  obtain ⟨exi_122, t, t0, b⟩ := b
  obtain ⟨i, u⟩ := Function.ne_iff.1 a0
  obtain ⟨j, v⟩ := Function.ne_iff.1 exi_122
  refine ⟨Function.ne_iff.2 ⟨(i, j), mul_ne_zero (pow_ne_zero n u) v⟩, s ^ n * t, mul_ne_zero (pow_ne_zero n s0) t0, fun p => ?_⟩
  rw [admissible_weight_valuation_bound_1, mul_mul_mul_comm, ← mul_pow]
  exact valuation_matrix_aeval B (exists_ball_eventually_regular B (j := 0) (a p.1) l) (PolynomialMethods.weight_submonoid.exists_polynomial_circuit_coefficients (b p.2))
theorem matrix_minor_weight_estimate (W : RationalBoxApproximation.DifferentialHeightData D 3 θ k) {c : ℝ} (h : ∀ y ∈ D.X, ∃ j, ‖θ y‖ ≤ |c| * ‖g y j‖) : auxiliary_matrix_minor D ((n + 1) * k) (admissible_weight_valuation_bound_1 θ g n) := by
  refine ⟨Nat.mul_pos n.succ_pos W.1, fun j f m => ?_⟩
  rw [mul_comm _ k, mul_assoc] at m
  obtain ⟨P, p, e⟩ := (W.2 _ f).1 m
  obtain ⟨C, b⟩ := AdjointGeneratingTriple.ArithmeticCoordinates_1.hb p
  refine ⟨|C| * |c| ^ j, fun y u => ?_⟩
  obtain ⟨l, v⟩ := h y u
  obtain ⟨i, w⟩ := homogeneous_relation_matrix l (θ y)
  have t : ‖θ y‖ ^ (n + 1) ≤ |c| * ‖admissible_weight_valuation_bound_1 θ g n y‖ := by
    have := norm_le_pi_norm (admissible_weight_valuation_bound_1 θ g n y) (i, l)
    rw [admissible_weight_valuation_bound_1, norm_mul, norm_pow] at this
    rw [pow_succ]
    exact (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) w n) v (norm_nonneg _) (by positivity)).trans
      ((mul_left_comm _ _ _).trans_le (mul_le_mul_of_nonneg_left this (abs_nonneg c)))
  rw [e y u, mul_assoc, ← mul_pow]
  refine (b _).trans (mul_le_mul (le_abs_self C) ?_ (by positivity) (abs_nonneg C))
  rw [pow_mul]
  exact pow_le_pow_left₀ (by positivity) t j
theorem prime_power_window_specialization (count_le_succ_height_mul_pi : finite_scale_index.F.lie_trace_nondegeneracy) (lie_compatible_arithmetic_action : finite_scale_index.F.continuous_polynomial_condition_36) (polynomial_continuity_condition_holds_1 : finite_scale_index.F.polynomial_continuity_condition_4) (z : ContainsSpecialLinear_1 Z) (n : D.n ≤ Z) (h : D.OrderedFamilyIso D α) (s : IteratedIdealBounds Z α) (c : FilteredCoefficientConditions D Z y) :
    FilteredCoefficientConditions D (A 1 Z) (aeval_preserves_congruence D α y) := by
  obtain ⟨-, -, a, b, -⟩ := lie_compatible_arithmetic_action D D _ _ y h (L.lie_compatible_of_small_range (count_le_succ_height_mul_pi D ⊤ y ⟨c.1.1, fun _ _ _ _ => trivial, fun _ _ => L.mem_derivation_residue_set_top⟩).2.2.2.2.1)
  exact ⟨((polynomial_continuity_condition_holds_1 D).2.1 _ (ordered_iso_apply_mem h c.1.1)).2 ((congrArg (D.dyadic_quadratic_valuation_bound · _) b).trans (a.trans (((polynomial_continuity_condition_holds_1 D).2.1 y c.1.1).1 c.1))),
    AdjointGeneratingTriple.ArithmeticCoordinates_1.aeval_preserves_congruence z n (fun x => is_algebraic_map_of_int (s x.1 x.2.1)) c.2⟩
theorem co (G : GradedFractionGenerators F) (nm : ExplicitInequalities_1 F S) (sd : HeightGrowthBounds D Z) (l : Ari_100 M Z) (c : FilteredCoefficientConditions D Z y) : bounded_automorphy_condition (F (F Z)) (coordinate_map_condition D ((S.C D).θ M)) := by
  have z : exists_positive_trace_ratio (0 : transform_compatible D.n ℚ) = 0 := Matrix.map_zero _ Rat.cast_zero
  have d := nm.transfer_invariant_valuation_predicate D D 0 y M M Z sd sd l l (fun _ _ => AckermannBounds_1.zero_is_dependent (l.1.trans_le l.2.2)) c.2
    ⟨fun x => by simp, ⟨by rw [z, Matrix.mul_zero], c.1.2⟩, fun x _ => by rw [z, zero_mulVec, zero_add]; exact c.1.1⟩
  simp only [z, zero_mulVec, zero_add] at d
  have r := (nm.nm D M Z sd l).r
  have B : ContainsSpecialLinear_1 (F Z) := sd.1.trans (indicator_transform_le_smul G Z)
  generalize (S.C D).θ M = θ at *
  have := box_parametrization_principle.number_field_valuation_condition_holds_6.coordinate_row_pairing B
  have : ScaleDominates (coordinate_row_pairing B) ((S.C D).r M) 0 := ⟨r⟩
  have := (HasBoundedRelationComplexity.reindex_bounded_family (s := coordinate_row_pairing B) d).comp
  have e : bounded_automorphy_condition (A 9 (F Z)) fun x : Fin ((S.C D).r M) → ℂ => ∃ a, joint_value_condition D.X θ (fun _ => θ y) (x, a) := quotient_mem_of_not_exceptional (coordinate_row_pairing B) 9
  have e' : (fun x : Fin ((S.C D).r M) → ℂ => ∃ a, joint_value_condition D.X θ (fun _ => θ y) (x, a)) = coordinate_map_condition D θ := _root_.funext fun x => propext
    ⟨fun ⟨_, u, m, s, _, a, _, b⟩ => ⟨u, m, s, a, congrArg Prod.fst b⟩,
      fun ⟨u, m, s, a, b⟩ => ⟨_, u, m, s, 1, a, one_ne_zero, Prod.ext b rfl⟩⟩
  rw [e'] at e
  exact bounded_automorphy_mono_3 e (G.le _)

include lv it in
theorem norm_sq_mul_pow_le_sum_of_squares {𝒯} (B : D.Base 3 θ 𝒯) (W : RationalBoxApproximation.DifferentialHeightData D 3 θ k) (p : 0 < M) (m : D.OrthogonalTripotentDecomposition M k f) : ∃ c : ℝ, ∀ y ∈ D.X, ‖f y‖ ≤ c * ‖θ y‖ := by
  have L := polynomial_differentiation_condition_1.J.field_tower_polynomial_criterion (D := D) lv p
  obtain ⟨P, o, e⟩ := it D 3 _ θ 𝒯 (by decide) dvd_rfl B k 1 _ f m.1 W ⟨L.1, ⟨L.2.1.ne'⟩⟩ fun γ i y u => by
    rw [mul_one]; exact m.2 γ i.1 y u
  refine (AdjointGeneratingTriple.ArithmeticCoordinates_1.norm_leading_coeff_mul_le o 1).imp fun c h y u => ?_
  have ρ := norm_pos_iff.2 (B.model.ne y u)
  have := h _ (by rw [norm_smul, norm_inv, Complex.norm_real, norm_norm, inv_mul_cancel₀ ρ.ne']) _ (e (‖θ y‖ : ℂ)⁻¹ y u)
  rwa [pow_one, norm_mul, norm_inv, Complex.norm_real, norm_norm, inv_mul_le_iff₀' ρ] at this
include cn sl
theorem sum_norm_powers_bound (h : D.OrderedFamilyIso D α) (a : q • α ∈ matrix_degree_condition_1 D.n) (a' : q • α⁻¹ ∈ matrix_degree_condition_1 D.n) (m : D.OrthogonalTripotentDecomposition 3 k f) : D.OrthogonalTripotentDecomposition (3 * q ^ 2) k (finite_scale_index.weight_submonoid.sq_le_sum_norm_pow_sq α k f) := by
  obtain ⟨M, -, s⟩ := (sl D α h).1 3 three_pos
  refine ⟨(s k f m).1, fun γ i y u => ?_⟩
  obtain ⟨S, s, e⟩ := affine_relation_arithmetic_action h a a' dvd_rfl (exists_entry_sub_one_eq_mul i)
  obtain ⟨δ, d, e'⟩ := exists_witness_of_equiv_pullbacks (ordered_family_iso_mul_1 (ordered_family_iso_mul_1 h (congruence_subgroup_decomposition i)) (ordered_family_iso_inv h)) s e
  have e1 := family_action_mul cn (α := α) (k := k) (f := f) (congruence_subgroup_decomposition i) u
  have e2 := family_action_mul cn (α := inv_height_bound_iff_mul_mem δ) (k := k) (f := f) h u
  rw [quartic_height_invariant] at e1 e2
  rw [e', mul_assoc, nonsing_inv_mul _ (is_unit_det_of_ordered_family_iso h), mul_one, e1] at e2
  have spe_100 : finite_scale_index.weight_submonoid.sq_le_sum_norm_pow_sq α k (analytic_on_complex_ball.height_estimate_of_quartic_duplication D δ k f) y = finite_scale_index.weight_submonoid.sq_le_sum_norm_pow_sq α k f y := congrArg (· / _) (automorphic_evaluation_eq cn m d (ordered_iso_apply_mem h u))
  exact ((div_eq_iff (pow_ne_zero k (analytic_on_complex_ball.P.valuation_subring_coordinate_criterion cn (holds_after_finite_extension.NaturalScalarFamilyCondition.admissible_of_mem_level i) u).1)).1 (e2.trans spe_100)).trans (mul_comm _ _)
include lv it
theorem low {𝒯} (B : D.Base 3 θ 𝒯) (W : RationalBoxApproximation.DifferentialHeightData D 3 θ k) (h : D.OrderedFamilyIso D α) :
    ∃ c : ℝ, ∀ y ∈ D.X, ∃ j, ‖θ y‖ ≤ |c| * ‖finite_scale_index.weight_submonoid.sq_le_sum_norm_pow_sq α k (θ · j) y‖ := by
  obtain ⟨M, p, s⟩ := (sl D _ (ordered_family_iso_inv h)).1 3 three_pos
  choose c hc using fun i => norm_sq_mul_pow_le_sum_of_squares lv it (f := finite_scale_index.weight_submonoid.sq_le_sum_norm_pow_sq α⁻¹ k (θ · i)) B W p (s k _ (coordinate_decomposition W i))
  obtain ⟨C, l⟩ := Finite.exists_le c
  refine ⟨C, fun y u => ?_⟩
  obtain ⟨i₀, -⟩ := Function.ne_iff.1 (B.model.ne y u)
  obtain ⟨i, a⟩ := homogeneous_relation_matrix i₀ (θ y)
  obtain ⟨j, b⟩ := homogeneous_relation_matrix i₀ (θ (aeval_preserves_congruence D α y))
  have e := family_action_mul cn (α := α⁻¹) (k := k) (f := (θ · i)) h u
  rw [nonsing_inv_mul _ (is_unit_det_of_ordered_family_iso h), ← show inv_height_bound_iff_mul_mem (1 : matrix_transformation_group D.n) = 1 from Matrix.map_one _ Int.cast_zero Int.cast_one, quartic_height_invariant,
    automorphic_evaluation_eq cn (coordinate_decomposition W i) (one_mem _) u] at e
  refine ⟨j, a.trans ((congrArg norm e).trans_le ?_)⟩
  change ‖finite_scale_index.weight_submonoid.sq_le_sum_norm_pow_sq α⁻¹ k (θ · i) (aeval_preserves_congruence D α y) / D.automorphy_factor_pow_ne_zero_and_continuous (intermediate_field_of_polynomial_hypotheses α) y ^ k‖ ≤ |C| * ‖θ (aeval_preserves_congruence D α y) j / D.automorphy_factor_pow_ne_zero_and_continuous (intermediate_field_of_polynomial_hypotheses α) y ^ k‖
  rw [norm_div, norm_div, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right ((hc i _ (ordered_iso_apply_mem h u)).trans (mul_le_mul ((l i).trans (le_abs_self C)) b (norm_nonneg _) (abs_nonneg C)))
    (norm_nonneg _)

variable (ho : RationalBoxApproximation.analytic_differential_condition_7) (count_le_succ_height_mul_pi : finite_scale_index.F.lie_trace_nondegeneracy) (lie_compatible_arithmetic_action : finite_scale_index.F.continuous_polynomial_condition_36) (polynomial_continuity_condition_holds_1 : finite_scale_index.F.polynomial_continuity_condition_4) (matrix_reduction_of_auxiliary_bounds : holds_after_finite_extension.differential_continuity_condition_36) (G : GradedFractionGenerators F) (nm : ExplicitInequalities_1 F S)
include ho count_le_succ_height_mul_pi lie_compatible_arithmetic_action polynomial_continuity_condition_holds_1 G nm
theorem filtered_coefficient_height_estimate (exists_ring_realization_of_stabilizer : AnalyticCoordinates.adjoint_projector_polynomial_family_condition F) (va : AnalyticCoordinates.prime_field_principle F S) {B Y : ℕ} (sd : HeightGrowthBounds D B) (W : RationalBoxApproximation.DifferentialHeightData D 3 ((S.C D).θ 3) k) (shifted_commutator_sandwich_eq_zero : k ≤ B) (r1 : (S.C D).r 3 ≤ B)
    (c : FilteredCoefficientConditions D B y) (l : q ≤ B) (p : 0 < q) (d : DomainScaleBound D q α) (s : IteratedIdealBounds B α) (prime_exponent : F^[30] B ≤ Y) : local_section_family (S.C D) k Y y α := by
  have u := indicator_transform_le_smul G
  have up : ∀ j ≤ 30, F^[j] B ≤ Y := fun j e => (map_mul_eq_trace_mul G e B).trans prime_exponent
  have : ScaleDominates (det_102 sd.1) q 0 := ⟨l⟩
  have exists_uniform_length_of_degree_growth : Ari_100 (3 * q ^ 2) (F B) := ⟨by positivity, dvd_mul_right _ _, AdjointGeneratingTriple.ArithmeticCoordinates_1.uniform_lie_comparison G (bound_of_contains_special_linear sd.1 _)⟩
  have exi_119 : Ari_100 3 B := ⟨by decide, dvd_rfl, le_trans (by decide) sd.1⟩
  have f1 := fun i => sum_norm_powers_bound cn sl d.1.1 (smul_mem_of_den_dvd d.1.2) (smul_mem_of_den_dvd d.2.1.2) (coordinate_decomposition W i)
  generalize 3 * q ^ 2 = M at exists_uniform_length_of_degree_growth f1
  have s1 := height_growth_bounds_mono sd (u B)
  have N := nm.nm D M _ s1 exists_uniform_length_of_degree_growth
  obtain ⟨k', mul_106, bs⟩ := N.bs
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero bs.2.1.ne'
  have blm_100 := (u B).trans (u _)
  have def_100 := blm_100.trans (u _)
  have differential_field_condition_11 : ContainsSpecialLinear_1 (F (F B)) := le_trans sd.1 blm_100
  have : ScaleDominates (det_102 differential_field_condition_11) n 0 := ⟨n.le_succ.trans mul_106⟩
  have : ScaleDominates (det_102 differential_field_condition_11) k 0 := ⟨shifted_commutator_sandwich_eq_zero.trans blm_100⟩
  have : ScaleDominates (det_102 differential_field_condition_11) ((S.C D).r M) 0 := ⟨N.r⟩
  have : ScaleDominates (det_102 differential_field_condition_11) ((S.C D).r 3) 0 := ⟨r1.trans blm_100⟩
  have sz : n + 1 + (S.C D).r M + k + (S.C D).r 3 * (S.C D).r 3 ≤ F (F (F B)) := AdjointGeneratingTriple.ArithmeticCoordinates_1.uniform_lie_comparison G (bound_of_contains_special_linear differential_field_condition_11 _)
  have map_ring_bifiltration_exp_mul_exp : F ≤ F^[3] := fun x => map_mul_eq_trace_mul G (j := 1) (k := 3) (by decide) x
  have h_loc_22997 : Val F D (F B) ((S.C D).θ M) := va D M _ s1 exists_uniform_length_of_degree_growth
  have v3 : Val F D B ((S.C D).θ 3) := va D 3 B sd exi_119
  have pair_eq_code_of_equality := fun i => tripotent_decomposition_transfer lv exists_uniform_length_of_degree_growth.2.1 (coordinate_decomposition W i)
  have T : ∀ g : _ → Fin _ → ℂ, (∀ j, D.OrthogonalTripotentDecomposition M k (g · j)) → (∃ c : ℝ, ∀ y ∈ D.X, ∃ j, ‖(S.C D).θ 3 y‖ ≤ |c| * ‖g y j‖) →
      (∀ Z ≥ B, ∀ x, FilteredCoefficientConditions D Z x → EventuallyRingHom (F (F Z)) (g x)) → ∀ i, complex_coordinate_families_condition D (is_dependent_over_set Y) k ((S.C D).θ M) fun x j => admissible_weight_valuation_bound_1 ((S.C D).θ 3) g n x (i, j) := by
    rintro g fg ⟨c, hc⟩ eq_of_power_products_eq i
    obtain ⟨t, P, t0, h⟩ := AdjointGeneratingTriple.ArithmeticCoordinates_1.fiberwise_minor_estimate lv (fun D M a b => ⟨_, _, _, ((S.C D).base M a b).1⟩) it ho (AdjointGeneratingTriple.graded_fraction_generators_iterate G (j := 3) (by decide)) D B
      (AdjointGeneratingTriple.FilteredSectionBounds.mono map_ring_bifiltration_exp_mul_exp le_rfl (exists_ring_realization_of_stabilizer D B sd).1) _ def_100 M (n + 1) _ _ k _ (admissible_weight_valuation_bound_1 ((S.C D).θ 3) g n) (AdjointGeneratingTriple.arithmetic_family_mono_3 exists_uniform_length_of_degree_growth ((u _).trans (u _))) (by simpa using sz)
      (AdjointGeneratingTriple.base_point_free_section_bound bs) (AdjointGeneratingTriple.Val.mono map_ring_bifiltration_exp_mul_exp ((u _).trans (u _)) h_loc_22997)
      (fun p => by rw [add_one_mul]; exact finite_scale_index.fib_100.Ab.tripotent_decomposition_mul (tripotent_decomposition_pow (pair_eq_code_of_equality p.1) n) (fg p.2)) (matrix_minor_weight_estimate W hc) fun Z z x m =>
        (eventually_ring_hom_of_weight_bound (le_trans sd.1 ((def_100.trans z).trans ((u Z).trans (u _)))) ((n.le_succ.trans mul_106).trans (G.mono (G.mono (def_100.trans z))))
          ((v3 Z (def_100.trans z) x m).mono (u _)) (eq_of_power_products_eq Z (def_100.trans z) x m)).mono ((stage_bound_mono_1 (by decide) _).trans (G.le _))
    exact ⟨t, fun j => P (i, j), t0, fun j => ⟨(h _).1, fun m => is_dependent_over_set_mono ((h _).2.1 m) (up 30 le_rfl), (h (i, j)).2.2⟩⟩
  have b := ((S.C D).base 3 (by decide) dvd_rfl).1
  refine ⟨M, n + 1, exists_uniform_length_of_degree_growth.1, exists_uniform_length_of_degree_growth.2.1, (AdjointGeneratingTriple.base_point_free_section_bound bs).2, (le_trans (by omega) sz).trans (up 3 (by decide)), f1,
    bounded_automorphy_mono_3 (co G nm s1 exists_uniform_length_of_degree_growth (c.mono (u B))) (up 3 (by decide)), (h_loc_22997 _ le_rfl y (c.mono (u B))).mono (up 2 (by decide)),
    (v3 B le_rfl y c).mono (up 1 (by decide)), fun i => ⟨T _ pair_eq_code_of_equality ⟨1, fun y m => ?_⟩ (fun Z z x m => (v3 Z z x m).mono (u _)) i,
      T (fun x j => finite_scale_index.weight_submonoid.sq_le_sum_norm_pow_sq α k (exists_rational_intertwiner_of_weight_vanishing (S.C D) j) x) f1 (low lv it cn sl b W d.1.1) (fun Z z x m => ?_) i⟩⟩
  · simpa only [abs_one, one_mul] using homogeneous_relation_matrix i _
  · have z' := height_growth_bounds_mono sd z
    have := AdjointGeneratingTriple.ArithmeticCoordinates_1.tensor_action_mul_1 (v3 _ (z.trans (u Z)) _ ((prime_power_window_specialization count_le_succ_height_mul_pi lie_compatible_arithmetic_action polynomial_continuity_condition_holds_1 z'.1 z'.2.1.1 d.1.1 (AdjointGeneratingTriple.iterated_ideal_bounds_mono s z) m).mono (AdjointGeneratingTriple.ArithmeticCoordinates_1.uniform_lie_comparison G le_rfl)))
      (inv_ne_zero (pow_ne_zero k (automorphy_factor_ne_zero_of_iso cn d.1.1 m.1.1)))
    simp only [← div_eq_inv_mul] at this
    exact this
variable (cm : multivariate_polynomial_condition_29.complex_matrix_function_condition F) (exists_ring_realization_of_stabilizer : AnalyticCoordinates.adjoint_projector_polynomial_family_condition F) (va : AnalyticCoordinates.prime_field_principle F S) (wr : AnalyticCoordinates.coordinate_field_condition_of_cone_coeffs F S)
include matrix_reduction_of_auxiliary_bounds cm exists_ring_realization_of_stabilizer va wr
theorem dedekind_bound_of_triple_iterate {H : ℕ → ℕ} (hH : ∀ x, F^[30] x ≤ H x) {R R' : ℕ} (sd : HeightGrowthBounds D R) (l : F (F (F R)) ≤ R') : graded_family_bound H (S.C D) R' := by
  have u := indicator_transform_le_smul G
  have exists_square_decomposition_of_quartic := (u _).trans l
  have l1 := (u _).trans exists_square_decomposition_of_quartic
  have analytic_at_of_local_condition := (u _).trans l1
  have exi_119 : ∀ x, ContainsSpecialLinear_1 x → Ari_100 3 x := fun x b => ⟨by decide, dvd_rfl, le_trans (by decide) b⟩
  have s1 := height_growth_bounds_mono sd (u R)
  have N := nm.nm D 3 R sd (exi_119 R sd.1)
  obtain ⟨k, shifted_commutator_sandwich_eq_zero, bs⟩ := N.bs
  obtain ⟨c, -⟩ := matrix_reduction_of_auxiliary_bounds D
  obtain ⟨y, m, a, e⟩ := cm D R _ sd le_rfl
  have exists_residue_unit_generator : FilteredCoefficientConditions D (F R) y := ⟨⟨m.1, e⟩, a⟩
  obtain ⟨t, Q, t0, h⟩ := wr D 3 _ s1 (exi_119 _ s1.1) c k shifted_commutator_sandwich_eq_zero bs
  have cN : c.N ≤ D.n := by simpa using LinearMap.finrank_le_finrank_of_injective (f := c.B.mulVecLin) c.op.2.2.2.1
  have : ScaleDominates (det_102 s1.1) c.N 0 := ⟨cN.trans s1.2.1.1⟩
  have : ScaleDominates (det_102 s1.1) k 0 := ⟨shifted_commutator_sandwich_eq_zero⟩
  have : ScaleDominates (det_102 s1.1) ((S.C D).r 3) 0 := ⟨N.r⟩
  refine ⟨height_growth_bounds_mono sd analytic_at_of_local_condition, AdjointGeneratingTriple.uniform_size_condition_mono ((exists_ring_realization_of_stabilizer D R sd).1.gen R le_rfl 3 (exi_119 R sd.1)) l1, is_dependent_over_set_mono N.ζ l1, bounded_automorphy_mono_3 (co G nm s1 (exi_119 _ s1.1) exists_residue_unit_generator) l, c, k, t⁻¹, y,
    (AdjointGeneratingTriple.base_point_free_section_bound bs).2, (AdjointGeneratingTriple.ArithmeticCoordinates_1.uniform_lie_comparison G (bound_of_contains_special_linear s1.1 _)).trans exists_square_decomposition_of_quartic, ⟨inv_ne_zero t0, fun I => ⟨Q I, by rw [mul_comm]; exact (h I).1,
      fun ν => is_dependent_over_set_mono ((h I).2.1 ν) exists_square_decomposition_of_quartic, fun x v => (congrArg (t⁻¹ * ·) ((h I).2.2 x v)).trans (inv_mul_cancel_left₀ t0 _)⟩⟩, exists_residue_unit_generator.mono l1,
    fun B b q lq α p d s => filtered_coefficient_height_estimate lv it cn sl ho count_le_succ_height_mul_pi lie_compatible_arithmetic_action polynomial_continuity_condition_holds_1 G nm exists_ring_realization_of_stabilizer va (height_growth_bounds_mono sd (analytic_at_of_local_condition.trans b)) (AdjointGeneratingTriple.base_point_free_section_bound bs).2 (shifted_commutator_sandwich_eq_zero.trans (l1.trans b))
      (N.r.trans (l1.trans b)) (exists_residue_unit_generator.mono (l1.trans b)) lq p d s (hH B)⟩
theorem section_of_specialization (D : IsHypersurfacePresentation) (R : ℕ) (sd : HeightGrowthBounds D R) : graded_family_bound (mem_succ_of_bounded_iteration^[3] F) (S.C D) (mem_succ_of_bounded_iteration^[3] F R) := by
  rw [AdjointGeneratingTriple.iterate_shift_le_ack]
  exact dedekind_bound_of_triple_iterate lv it cn sl ho count_le_succ_height_mul_pi lie_compatible_arithmetic_action polynomial_continuity_condition_holds_1 matrix_reduction_of_auxiliary_bounds G nm cm exists_ring_realization_of_stabilizer va wr (map_mul_eq_trace_mul G (by norm_num)) sd (map_mul_eq_trace_mul G (j := 3) (by norm_num) R)

end PolynomialMethods.weight_submonoid.ValuedIntermediatePolynomial
