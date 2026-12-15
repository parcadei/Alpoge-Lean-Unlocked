import P.FormalPointLift_M42851
import P.MatrixBoundsOfEntrywiseApprox_M43356
import P.IsIntegralOfPrimeLocalTests_M79204
import P.ContDiffAtSmulFderivApply_M33808
import P.ExistsUniformAdjointResidualBound_M70619
import P.ConjugateProjectorIntertwining_M42012
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.PadicLieComparison.polynomial_base
open Matrix finite_scale_index.RankedValueSpace finite_scale_index.RankedValueSpace.K finite_scale_index.PadicLieComparison.Q Filter Topology
open multivariate_polynomial_analytic_hypothesis (Pad_200 sum_sq_norm_inner_matrix_mul_vec_eq)
open integral_matrix_polynomial_bound (WeightedPullbackData trdeg_of_independent_coordinate_polynomials intermediate_field_of_polynomial_hypotheses)
open W (BoundedAlgebraicInteger LieFactorIsomorphism bounded_presentation_embedding)
open idempotent_component_hom.Q (theta_bound_apply abs_entry_le_row_bound valuation_le_inv_of_integral_mul small_conjugates_bound)
variable {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {p d k : ℕ} {α β : transform_compatible D.n ℚ} {f : complex_coordinate_condition D.n ℝ → ℂ} {x y y' : complex_coordinate_condition D.n ℝ} {v v' : Pad_200 p}

theorem exists_algebraic_integer_bound {a : ℂ} (h : IsIntegral ℤ a) : ∃ B, BoundedAlgebraicInteger B a := by
  obtain ⟨P, m, e⟩ := id h
  obtain ⟨b, hb⟩ := ((P.rootSet_finite ℂ).image norm).bddAbove
  exact ⟨b, h, fun σ => (hb ⟨_, (Polynomial.mem_rootSet_of_ne m.ne_zero).2 ((Polynomial.aeval_algHom_apply σ.toRingHom.toIntAlgHom a P).trans
    ((congrArg σ e).trans (map_zero σ))), rfl⟩).trans (by linarith [_root_.Real.add_one_le_exp b])⟩
theorem hypersurface_bound_of_jacobian (weighted_projectors_mul_inverse : SiegelGeometry.F.complex_automorphism_orbit_laws) (polynomial_continuity_condition_holds_1 : F.polynomial_continuity_condition_4) (polynomial_elimination_of_local_criteria : F.polynomial_elimination_condition_11) (C : D.LevelIndexedCoordinateFamily) : idempotent_component_hom.NaturalScalarFamilyCondition C := by
  obtain ⟨y, -, cm⟩ := Set.Nonempty.of_closure ⟨_, (polynomial_continuity_condition_holds_1 D).2.2 ⊤ D.y₀ ⟨analytic_on_complex_ball.P.exists_bounded_polynomial_coefficients, fun _ _ _ _ => trivial, L.mem_derivation_residue_set_top⟩⟩
  have n := (C.base 3 three_pos dvd_rfl).1.model.ne y cm.1
  obtain ⟨j, hj⟩ := Function.ne_iff.1 n
  choose a a0 ha using fun i => ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 (mem_algebraicClosure_iff.1
    (fib_100.int_102.theta_ratio_algebraic weighted_projectors_mul_inverse polynomial_continuity_condition_holds_1 polynomial_elimination_of_local_criteria C three_pos dvd_rfl cm i j))).exists_integral_multiple
  choose B hB using fun i => exists_algebraic_integer_bound (a := (∏ i, a i : ℤ) / C.θ 3 y j * C.θ 3 y i) (by
    obtain ⟨c, e⟩ := Finset.dvd_prod_of_mem a (Finset.mem_univ i)
    convert (ha i).zsmul c using 1
    rw [e, zsmul_eq_mul, zsmul_eq_mul]; push_cast; ring)
  obtain ⟨b, hb⟩ := (Set.finite_range B).bddAbove
  exact ⟨y, cm.1, b, n, _, div_ne_zero (Int.cast_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun i _ => a0 i)) hj,
    fun i => W.IntegralLinearIndependence.mono (hB i) (hb ⟨i, rfl⟩)⟩
theorem val_173 (v : Pad_200 p) (d0 : 0 < d) (h : d < p) : v.ν d = 1 := by
  have i : ∀ a : ℤ, v.ν a ≤ 1 := fun a => valuation_le_inv_of_integral_mul v isIntegral_algebraMap
  obtain ⟨a, b, e⟩ := Nat.isCoprime_iff_coprime.2 ((Nat.coprime_of_lt_prime d0.ne' h v.hp.1))
  have := v.nonarchimedean_sum_le_one_mul (a * p) (b * d)
  rw [show (a * p + b * d : ℂ) = 1 by exact_mod_cast e, map_one, map_mul, map_mul, v.hp.2] at this
  refine (i d).antisymm ((le_max_iff.1 this).elim (fun q => absurd q (mul_lt_one_of_nonneg_of_lt_one_right (i a) (by positivity)
    (inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.2 v.hp.1.one_lt))).not_ge) fun q => q.trans (mul_le_of_le_one_left (v.ν.nonneg _) (i b)))
theorem bound_le_norm_mul_pow (definable_vector_combination : polynomial_differential_condition_15.unit_valuation_locus_realization) (v : Pad_200 p) (h : D.DifferentiablePointGerm f) {A : ℝ} (b : ∀ y ∈ D.X, v.ν (f y) ≤ A) (m : y ∈ D.X) (m' : y' ∈ D.X) : f y = f y' := by
  obtain ⟨β, hβ⟩ := (definable_vector_combination D).1
  obtain ⟨cd, c⟩ := polynomial_differential_condition_15.K.ex definable_vector_combination hβ
  rcases (c.ana_103 h).is_constant_or_isOpen c.commuting_span_involution_bound.isPreconnected with ⟨w, e⟩ | o
  · rw [← (c.inv y m).2, ← (c.inv y' m').2]; exact (e _ (c.inv y m).1).trans (e _ (c.inv y' m').1).symm
  have p1 : (1 : ℝ) < p := Nat.one_lt_cast.2 v.hp.1.one_lt
  have t := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (x := (p : ℂ)⁻¹) (by
    rw [norm_inv, Complex.norm_natCast]; exact inv_lt_one_of_one_lt₀ p1)).const_add (f y)
  obtain ⟨n, ⟨z, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩, q⟩ := ((t.eventually ((o _ le_rfl c.op).mem_nhds ⟨_, (c.inv y m).1, by
    simp only [(c.inv y m).2, add_zero]⟩)).and ((tendsto_pow_atTop_atTop_of_one_lt p1).eventually_gt_atTop (A + A))).exists
  have := v.ν.sub_le_add (f (polynomial_differential_condition_15.field_range_le_of_ratios_generate D β z)) (f y)
  rw [show f _ = _ from determinant_product_equations_of_fintype, add_sub_cancel_left, map_pow, map_inv₀, v.hp.2, inv_inv, ← show f _ = _ from determinant_product_equations_of_fintype] at this
  exact absurd (this.trans (add_le_add (b _ (c.mem z map_zeta_ratio_inv_action).1) (b y m))) q.not_ge
theorem algebraic_relation_of_cofinite_specializations (definable_vector_combination : polynomial_differential_condition_15.unit_valuation_locus_realization) (h : D.DifferentiablePointGerm f) {A : ℝ} {n : ℕ} (b : ∀ y ∈ D.X, v.ν (f y) * sum_sq_norm_inner_matrix_mul_vec_eq C v y ^ n ≤ A) (m : y ∈ D.X) (m' : y' ∈ D.X) :
    v.ν (f y) * sum_sq_norm_inner_matrix_mul_vec_eq C v y ^ n ≤ v.ν (f y') * sum_sq_norm_inner_matrix_mul_vec_eq C v y' ^ n := by
  obtain ⟨-, i, e⟩ := coordinate_bound_pos_and_attained (C := C) v m
  have l : ∀ y, v.ν (f y * C.θ 3 y i ^ n) ≤ v.ν (f y) * sum_sq_norm_inner_matrix_mul_vec_eq C v y ^ n := fun y => by
    rw [map_mul, map_pow]; exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (v.ν.nonneg _) (theta_value_le_factorial_bound v y i) _) (v.ν.nonneg _)
  rw [e, ← map_pow, ← map_mul, bound_le_norm_mul_pow definable_vector_combination v (f := fun y => f y * C.θ 3 y i ^ n) ((polynomial_differential_condition_15.K.period_comparison_family D).mul_mem h ((polynomial_differential_condition_15.K.period_comparison_family D).pow_mem
    ((C.base 3 three_pos dvd_rfl).1.integral_of_derivation_valuation_bounds i).1 n)) (fun y q => (l y).trans (b y q)) m m']
  exact l y'
theorem factorial_bound_absorption (definable_vector_combination : polynomial_differential_condition_15.unit_valuation_locus_realization) (h : D.DifferentiablePointGerm f) {R : complex_coordinate_condition D.n ℝ → ℝ} {A δ : ℝ} {e e' : ℕ} (δ0 : 0 < δ) (b : ∀ y ∈ D.X, 0 < R y ∧ R y ≤ A ∧ 1 ≤ A * R y ∧
    δ * (v.ν (f y) * R y * sum_sq_norm_inner_matrix_mul_vec_eq C v y ^ e) ≤ sum_sq_norm_inner_matrix_mul_vec_eq C v y ^ e' ∧ δ * sum_sq_norm_inner_matrix_mul_vec_eq C v y ^ e' ≤ v.ν (f y) * R y * sum_sq_norm_inner_matrix_mul_vec_eq C v y ^ e) (m : y ∈ D.X) (m' : y' ∈ D.X) :
    δ ^ 2 * R y ≤ R y' := by
  have n := fun y q (l : ℕ) => pow_pos (coordinate_bound_pos_and_attained (C := C) (x := y) v q).1 l
  have exists_preimage_of_mem_degree_zero := (b y m).1.trans_le (b y m).2.1
  have r := (b y m).1
  have r' := (b y' m').1
  have can : ∀ {a b c : ℝ}, 0 < c → a * c ≤ b * c → a ≤ b := fun h k => le_of_mul_le_mul_right k h
  rcases le_total e' e with i | i <;> obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le i <;> simp only [pow_add] at b
  · have c : ∀ y ∈ D.X, δ * (v.ν (f y) * sum_sq_norm_inner_matrix_mul_vec_eq C v y ^ l * R y) ≤ 1 ∧ δ ≤ v.ν (f y) * sum_sq_norm_inner_matrix_mul_vec_eq C v y ^ l * R y := fun y q =>
      ⟨can (n y q e') (by linarith [(b y q).2.2.2.1]),
        can (n y q e') (by linarith [(b y q).2.2.2.2])⟩
    have k := algebraic_relation_of_cofinite_specializations definable_vector_combination h (A := A / δ) (fun y q => (le_div_iff₀ δ0).2 (by
      nlinarith [mul_le_mul_of_nonneg_left (c y q).1 exists_preimage_of_mem_degree_zero.le, mul_le_mul_of_nonneg_left (b y q).2.2.1
        (mul_nonneg (mul_nonneg (v.ν.nonneg (f y)) (n y q l).le) δ0.le)])) m' m
    nlinarith [mul_le_mul_of_nonneg_left ((c y' m').2.trans (mul_le_mul_of_nonneg_right k r'.le)) (mul_pos δ0 r).le,
      mul_le_mul_of_nonneg_right (c y m).1 r'.le]
  · have pair_eq_code_of_equality : ∀ y ∈ D.X, f y ≠ 0 := fun y q z => by
      have := (b y q).2.2.2.2
      rw [z, map_zero, zero_mul, zero_mul] at this
      exact this.not_gt (mul_pos δ0 (mul_pos (n y q _) (n y q _)))
    have c : ∀ y ∈ D.X, δ * R y ≤ v.ν (f y)⁻¹ * sum_sq_norm_inner_matrix_mul_vec_eq C v y ^ l ∧ δ * (v.ν (f y)⁻¹ * sum_sq_norm_inner_matrix_mul_vec_eq C v y ^ l) ≤ R y := fun y q => by
      have := v.ν.pos (pair_eq_code_of_equality y q)
      rw [map_inv₀, le_inv_mul_iff₀ this, mul_left_comm δ, inv_mul_le_iff₀ this]
      exact ⟨can (n y q e) (by linarith [(b y q).2.2.2.1]),
        can (n y q e) (by linarith [(b y q).2.2.2.2])⟩
    obtain ⟨β, hβ⟩ := (definable_vector_combination D).1
    obtain ⟨cd, o⟩ := polynomial_differential_condition_15.K.ex definable_vector_combination hβ
    have k := algebraic_relation_of_cofinite_specializations definable_vector_combination (f := fun y => (f y)⁻¹) (o.integral_of_derivation_valuation_bounds.2 ((o.integral_of_derivation_valuation_bounds.1 h).inv fun z q => pair_eq_code_of_equality _ (o.mem z q).1)) (A := A / δ)
      (fun y q => (le_div_iff₀' δ0).2 ((c y q).2.trans (b y q).2.1)) m m'
    rw [pow_two, mul_assoc]
    exact (mul_le_mul_of_nonneg_left ((c y m).1.trans k) δ0.le).trans (c y' m').2

variable (C v k α y) in
def valuation_filtration_piece : ℝ := sum_sq_norm_inner_matrix_mul_vec_eq C v (trdeg_of_independent_coordinate_polynomials α y) / (v.ν (D.automorphy_factor_pow_ne_zero_and_continuous (intermediate_field_of_polynomial_hypotheses α) y) ^ k * sum_sq_norm_inner_matrix_mul_vec_eq C v y)
variable (cn : analytic_on_complex_ball.smooth_continuity_condition_2)
include cn
theorem factorial_exponential_estimate (h : WeightedPullbackData D D d α) (m : y ∈ D.X) : 0 < v.ν (D.automorphy_factor_pow_ne_zero_and_continuous (intermediate_field_of_polynomial_hypotheses α) y) ^ k * sum_sq_norm_inner_matrix_mul_vec_eq C v y :=
  mul_pos (pow_pos (v.ν.pos (automorphy_factor_of_weighted_pullback cn h m).1) k) (coordinate_bound_pos_and_attained v m).1
theorem normalized_evaluation_eq_valuation_div (h : WeightedPullbackData D D d α) (m : y ∈ D.X) : (∀ i, v.ν (Q.sq_le_sum_norm_pow_sq k α (C.θ 3 · i) y) / sum_sq_norm_inner_matrix_mul_vec_eq C v y ≤ valuation_filtration_piece C k α y v) ∧
    ∃ i, valuation_filtration_piece C k α y v = v.ν (Q.sq_le_sum_norm_pow_sq k α (C.θ 3 · i) y) / sum_sq_norm_inner_matrix_mul_vec_eq C v y := by
  simp only [Q.sq_le_sum_norm_pow_sq, map_div₀, map_pow, div_div, valuation_filtration_piece]
  exact ⟨fun i => div_le_div_of_nonneg_right (theta_value_le_factorial_bound v _ i) (factorial_exponential_estimate cn h m).le,
    (coordinate_bound_pos_and_attained v (x := trdeg_of_independent_coordinate_polynomials α y) (h.2.1.2 y m)).2.imp fun i e => by rw [e]⟩
theorem valuation_piece_pos (h : WeightedPullbackData D D d α) (m : y ∈ D.X) : 0 < valuation_filtration_piece C k α y v := div_pos (coordinate_bound_pos_and_attained v (h.2.1.2 y m)).1 (factorial_exponential_estimate cn h m)
theorem definable_coordinate_bounds (h : WeightedPullbackData D D d α) (h' : WeightedPullbackData D D d β) (m : y ∈ D.X) (m' : x ∈ D.X) (e : ∀ i j, v.ν (Q.sq_le_sum_norm_pow_sq k α (C.θ 3 · i) y / C.θ 3 y j) =
    v'.ν (Q.sq_le_sum_norm_pow_sq k β (C.θ 3 · i) x / C.θ 3 x j)) : valuation_filtration_piece C k α y v ≤ valuation_filtration_piece C k β x v' := by
  simp only [map_div₀] at e
  obtain ⟨i, a⟩ := (normalized_evaluation_eq_valuation_div (C := C) (k := k) (v := v) cn h m).2
  obtain ⟨b, i', a'⟩ := normalized_evaluation_eq_valuation_div (C := C) (k := k) (v := v') cn h' m'
  obtain ⟨-, j, c⟩ := coordinate_bound_pos_and_attained (C := C) v' m'
  have := valuation_piece_pos (C := C) (k := k) (v := v') cn h' m'
  rw [a', c, ← e] at this
  rw [a]
  refine le_trans (div_le_div_of_nonneg_left (v.ν.nonneg _) ((v.ν.nonneg _).lt_of_ne fun z => ?_) (theta_value_le_factorial_bound v y j)) (e i j ▸ c ▸ b i)
  rw [← z, div_zero] at this; exact this.false
theorem norm_sq_mul_pow_le_sum_of_squares (sl : fib_100.SL) (galois_valuation_estimate : substitution_valuation_extension_condition) (w : RationalBoxApproximation.DifferentialHeightData D 3 (C.θ 3) k) (h : WeightedPullbackData D D d α) : ∃ A, ∀ y ∈ D.X, valuation_filtration_piece C k α y v ≤ A ∧ 1 ≤ A * valuation_filtration_piece C k α y v := by
  have u : ∀ α, WeightedPullbackData D D d α → ∃ A, ∀ y ∈ D.X, valuation_filtration_piece C k α y v ≤ A := fun α h => by
    obtain ⟨M, m, s⟩ := (sl D _ (ordered_family_iso_of_weighted_pullback h)).1 3 three_pos
    choose c c0 hc using fun i => ((galois_valuation_estimate D C p v k (M * 3) w (by omega) (dvd_mul_left _ _)).1 1 (Q.sq_le_sum_norm_pow_sq k α (C.θ 3 · i))).2
      (by rw [mul_one]; exact orthogonal_decomposition_of_dvd (s k _ (differential_height_coordinate w i)) (dvd_mul_right _ _))
    obtain ⟨A, a⟩ := (Set.finite_range fun i => (v.ν (c i))⁻¹).bddAbove
    refine ⟨A, fun y q => (normalized_evaluation_eq_valuation_div cn h q).2.elim fun i e => e.trans_le (le_trans ?_ (a ⟨i, rfl⟩))⟩
    rw [div_le_iff₀ (coordinate_bound_pos_and_attained v q).1, le_inv_mul_iff₀ (v.ν.pos (c0 i)), ← map_mul, ← pow_one (sum_sq_norm_inner_matrix_mul_vec_eq C v y)]
    exact (hc i).2.1 y q
  obtain ⟨A, a⟩ := u α h
  obtain ⟨B, b⟩ := u _ (exists_left_inverse_pullback h)
  refine ⟨max A B, fun y q => ⟨(a y q).trans (le_max_left _ _), le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
    ((b (trdeg_of_independent_coordinate_polynomials α y) (h.2.1.2 y q)).trans (le_max_right _ _)) (valuation_piece_pos cn h q).le)⟩⟩
  have c := congrArg (v.ν · ^ k) ((automorphy_factor_of_weighted_pullback cn h q).2 α⁻¹)
  simp only [inv_mul_of_weighted_pullback h, transform_single_one, analytic_on_complex_ball.P.automorphy_factor_one cn q, map_one, one_pow, map_mul, mul_pow] at c
  rw [valuation_filtration_piece, valuation_filtration_piece, ← action_iff_mul_action, inv_mul_of_weighted_pullback h, trace_one_ne_zero_of_finite_extension, div_mul_div_comm, mul_mul_mul_comm, ← c, one_mul, mul_comm,
    div_self (mul_pos (coordinate_bound_pos_and_attained v (x := trdeg_of_independent_coordinate_polynomials α y) (h.2.1.2 y q)).1 (coordinate_bound_pos_and_attained v q).1).ne']
omit cn in
theorem transcendence_basis_specialization_step (fn : galois_level_hom_compatibility) {τ x' u u' B} (h : WeightedPullbackData D D d β) (b : multivariate_polynomial_analytic_hypothesis.pairing_condition_of_abs_det_le B = (d : ℚ) • β) (m : C.GaloisLevelCompatibility τ y x u) (m' : C.GaloisLevelCompatibility τ (trdeg_of_independent_coordinate_polynomials β y) x' u') :
    ∃ α A, WeightedPullbackData D D d α ∧ ScaledFiltrationCompatibility u u' β α ∧ multivariate_polynomial_analytic_hypothesis.pairing_condition_of_abs_det_le A = (d : ℚ) • α ∧ ∀ N, 0 < N → ConjugatePeriodLattice N (u' N * B) (A * u N) := by
  have co : ∀ {τ y x u}, C.GaloisLevelCompatibility τ y x u → fib_100.representation_sequence_condition u := fun m => (C.wf _ _ _ _ m).2.2.2.1
  have exists_uniform_adjoint_residual_bound : ∀ {y x u}, C.GaloisLevelCompatibility τ y x u → ∃ w, fib_100.representation_sequence_condition w ∧ fib_100.rational_matrix_bound_base u * fib_100.rational_matrix_bound_base w = 1 := fun m => (C.inv _ _ _ _ m).imp fun w k =>
    ⟨co k.1, mul_eq_one_comm.1 ((fib_100.surjective_intertwiner_comp_automorphism _ _).symm.trans ((fib_100.map_ad_mul_transform k.2).trans fib_100.assemble_one_eq_one))⟩
  have it : ∀ {y x u y' x' u' α β B}, C.GaloisLevelCompatibility τ y x u → C.GaloisLevelCompatibility τ y' x' u' → fib_100.rational_matrix_bound_base u' * fib_100.map_mod_principal β = fib_100.map_mod_principal α * fib_100.rational_matrix_bound_base u → multivariate_polynomial_analytic_hypothesis.pairing_condition_of_abs_det_le B = (d : ℚ) • β →
      ∃ A, multivariate_polynomial_analytic_hypothesis.pairing_condition_of_abs_det_le A = (d : ℚ) • α := fun {_ _ _ _ _ _ _ _ B} m m' l b => by
    obtain ⟨w, tez_100, twm_100⟩ := exists_uniform_adjoint_residual_bound m
    exact (fib_100.exists_integral_matrix_lift (((co m').mul (.const B)).mul tez_100) (by
      rw [fib_100.surjective_intertwiner_comp_automorphism, fib_100.surjective_intertwiner_comp_automorphism, fib_100.parabolic_lie_automorphism_transform, show fib_100.pairing_condition_of_abs_det_le B = _ from b, map_smul, map_smul, mul_smul_comm, l, smul_mul_assoc, mul_assoc, twm_100,
        mul_one])).imp fun _ => Eq.symm
  obtain ⟨α, a1, a2, -⟩ := fn D D C C τ β y x x' u u' h.2.1 m m'
  obtain ⟨α', c1, c2, -⟩ := fn D D C C τ β⁻¹ (trdeg_of_independent_coordinate_polynomials β y) x' x u' u (exists_left_inverse_pullback h).2.1 m' (show C.GaloisLevelCompatibility τ (trdeg_of_independent_coordinate_polynomials β⁻¹ (trdeg_of_independent_coordinate_polynomials β y)) x u by
    rwa [← action_iff_mul_action, inv_mul_of_weighted_pullback h, trace_one_ne_zero_of_finite_extension])
  have l := (fib_100.scaled_compatibility_iff_intertwines (co m) (co m')).1 a2
  have l' := (fib_100.scaled_compatibility_iff_intertwines (co m') (co m)).1 c2
  obtain ⟨w, -, twm_100⟩ := exists_uniform_adjoint_residual_bound m'
  have e : α * α' = 1 := fib_100.rational_matrix_cast_injective (by
    rw [fib_100.map_mod_principal_mul, ← mul_one (fib_100.map_mod_principal α'), ← twm_100, ← mul_assoc (fib_100.map_mod_principal α'), ← l', ← mul_assoc, ← mul_assoc, ← l, mul_assoc (fib_100.rational_matrix_bound_base u'), ← fib_100.map_mod_principal_mul,
      mul_inv_eq_one_of_weighted_pullback h, fib_100.map_rat_matrix_one, mul_one, twm_100])
  obtain rfl := inv_eq_right_inv e
  obtain ⟨A, a⟩ := it m m' l b
  exact ⟨α, A, weighted_pullback_self_iff.2 ⟨h.1, e, a1, c1, ⟨A, a⟩, (weighted_pullback_self_iff.1 h).2.2.2.2.2.elim fun _ => it m' m l'⟩, a2, a, (fib_100.lattice_congruence_iff_reduction_eq (co m) (co m')).2 (by
    rw [show fib_100.pairing_condition_of_abs_det_le B = _ from b, show fib_100.pairing_condition_of_abs_det_le A = _ from a, map_smul, map_smul, mul_smul_comm, smul_mul_assoc, l])⟩
theorem height_bound_of_valuation_bounds (fn : galois_level_hom_compatibility) (nm : H.matrix_descent_1) (w : ∀ i, D.OrthogonalTripotentDecomposition 3 k fun y => C.θ 3 y i) : ∃ ζ : ℂ, IsAlgebraic ℚ ζ ∧ ∀ (τ : ℂ ≃+* ℂ) d β, τ ζ = ζ →
    τ (C.ζ 3) = C.ζ 3 → WeightedPullbackData D D d β → ∃ α, WeightedPullbackData D D d α ∧ ∀ y ∈ D.X, ∃ x ∈ D.X, ∀ i j,
      τ (Q.sq_le_sum_norm_pow_sq k β (C.θ 3 · i) y / C.θ 3 y j) = Q.sq_le_sum_norm_pow_sq k α (C.θ 3 · i) x / C.θ 3 x j := (nm D C k w).imp fun ζ z => ⟨z.1, fun τ d β t t' h => by
  obtain ⟨B, b⟩ := (weighted_pullback_self_iff.1 h).2.2.2.2.1
  have M0 : 0 < 3 * d ^ 2 := mul_pos three_pos (pow_pos h.1 2)
  obtain ⟨x₀, u, m, -⟩ := (C.ex 3 τ three_pos dvd_rfl t').1 _ analytic_on_complex_ball.P.exists_bounded_polynomial_coefficients
  obtain ⟨A₀, -, l⟩ := C.lin _ _ _ _ _ M0 (dvd_mul_right _ _) m
  obtain ⟨u', -, i⟩ := C.inv _ _ _ _ m
  have k : ∀ y ∈ D.X, ∃ α A, WeightedPullbackData D D d α ∧ multivariate_polynomial_analytic_hypothesis.pairing_condition_of_abs_det_le A = (d : ℚ) • α ∧ ConjugatePeriodLattice (3 * d ^ 2) A (u (3 * d ^ 2) * B * u' (3 * d ^ 2)) ∧ ∃ x ∈ D.X, ∀ i j,
      τ (Q.sq_le_sum_norm_pow_sq k β (C.θ 3 · i) y / C.θ 3 y j) = Q.sq_le_sum_norm_pow_sq k α (C.θ 3 · i) x / C.θ 3 x j := fun y q => by
    obtain ⟨x, s, s1, s2⟩ := (l y q).1
    obtain ⟨x', r, r1, r2⟩ := (l (trdeg_of_independent_coordinate_polynomials β y) (h.2.1.2 y q)).1
    obtain ⟨α, A, a1, a2, a3, le_one_sub_inv_mul⟩ := transcendence_basis_specialization_step fn h b s1 r1
    refine ⟨α, A, a1, a3, ?_, x, (C.wf _ _ _ _ s1).2.1, fun i j => by
      simp only [Q.sq_le_sum_norm_pow_sq, div_div]; exact z.2 τ y x x' s r β α t (ordered_family_iso_of_weighted_pullback h) (ordered_family_iso_of_weighted_pullback a1) s1 r1 a2 i j⟩
    have e1 := fib_100.local_conjugacy_of_period_lattice.1 (le_one_sub_inv_mul _ M0)
    have e2 := fib_100.local_conjugacy_of_period_lattice.1 (i _ M0)
    simp only [Matrix.map_mul, fib_100.local_conjugacy_of_period_lattice.1 s2, fib_100.local_conjugacy_of_period_lattice.1 r2, fib_100.local_conjugacy_of_period_lattice, Matrix.map_one _ (map_zero _) (map_one _)] at e1 e2 ⊢
    rw [e1, mul_assoc, mul_eq_one_comm.1 e2, mul_one]
  obtain ⟨α, A, a1, a2, a3, -⟩ := k _ analytic_on_complex_ball.P.exists_bounded_polynomial_coefficients
  refine ⟨α, a1, fun y q => ?_⟩
  obtain ⟨α', A', c1, c2, curve_point_vanishing_of_fiber_hypotheses, x, integer_ring_criterion_of_saturation, curve_point_bound_of_auxiliary_bounds⟩ := k y q
  obtain ⟨γ, g, rfl⟩ := mab_100 c1 a1 c2 a2 (fib_100.conjugate_period_lattice_trans curve_point_vanishing_of_fiber_hypotheses (fib_100.is_symm_congr a3))
  exact ⟨x, integer_ring_criterion_of_saturation, fun i j => by rw [curve_point_bound_of_auxiliary_bounds, weighted_pullback_invariant cn (w i) g a1 integer_ring_criterion_of_saturation]⟩⟩

end finite_scale_index.PadicLieComparison.polynomial_base
