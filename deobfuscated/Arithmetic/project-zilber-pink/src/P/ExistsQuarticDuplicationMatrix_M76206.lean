import P.AffineMapIntertwines_M43876
import P.IntegerCoordinateCondition_M44484
import P.PairedCoreCondition_M99833
import P.ExistsResidueSpecialization_M95536
import P.BoundedComplexityPolynomialLocus_M76477
import P.ContDiffAtSmulFderivApply_M33808

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.is_adjoint_weight_basis.analytic_line_restriction
open Matrix Complex finite_scale_index.L finite_scale_index.polynomial_differentiation_condition_1 finite_scale_index.polynomial_differentiation_condition_1.A
open W (BoundedCentralizerWitness valuative_differential_condition bounded_presentation_embedding aeval_eq_zero_iff_of_prime_relation TaggedMatrixPreservation Int)
open analytic_on_complex_ball (smooth_continuity_condition_2 local_parameter wit_100)
open analytic_on_complex_ball.P (exists_bounded_polynomial_coefficients)
open N (ProductFieldAutomorphism real_pair_transform_condition)
open Z.PolynomialDifferentials_2 (lift_satisfies_family_condition product_automorphism_of_real_1 real_pair_transform_of_mul_vec)

theorem entry_le_of_scaled_matrix {A κ : Type} [Fintype κ] {Y : Set A} {k : ℕ} {a : A → ℂ} {b : A → κ → ℂ} (h : Int Y Set.univ k a b) :
    ∃ C : ℝ, ∀ y ∈ Y, ‖a y‖ ≤ C * ‖b y‖ ^ k := by
  obtain ⟨P, m, p, e⟩ := h
  let c := 1 + ∑ i ∈ Finset.range P.natDegree, ∑ μ ∈ (P.coeff i).support, ‖(P.coeff i).coeff μ‖
  have c1 : 1 ≤ c := le_add_of_nonneg_right (by positivity)
  refine ⟨_ * c, fun y hy => (W.IntegralCoordinates_3.coordinate_derivative_of_simple_root (Finset.range P.natDegree) id (fun i => MvPolynomial.eval (b y) (P.coeff i)) P.natDegree
    (c * ‖b y‖ ^ k) (a y) (by positivity) (fun _ => Finset.mem_range.1) (fun i hi => ?_) ?_).trans_eq (mul_assoc _ _ _).symm⟩
  · rw [MvPolynomial.eval_eq, mul_pow, ← pow_mul']
    refine (norm_sum_le_of_le _ (n := fun μ => ‖(P.coeff i).coeff μ‖ * ‖b y‖ ^ ((P.natDegree - i) * k)) fun μ t => ?_).trans ?_
    · rw [norm_mul, norm_prod, ← (p i).1 (MvPolynomial.mem_support_iff.1 t), Finsupp.weight_apply, Finsupp.sum,
        ← Finset.prod_pow_eq_pow_sum]
      gcongr with j
      simpa using pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm (b y) j) _
    · rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (((Finset.single_le_sum (f := fun i => ∑ μ ∈ (P.coeff i).support, ‖(P.coeff i).coeff μ‖)
        (fun _ _ => by positivity) hi).trans (le_add_of_nonneg_left zero_le_one)).trans
          (le_self_pow₀ c1 (Nat.sub_ne_zero_of_lt (Finset.mem_range.1 hi)))) (by positivity)
  · rw [← e y hy, Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, m.coeff_natDegree, map_one, one_mul, add_comm]; rfl
variable {H D : IsHypersurfacePresentation} {φ : Matrix (Fin D.n) (Fin H.n) ℚ} {N X : ℕ}
theorem complex_linear_combination_smul (a : D.CompactDomainData) (t : ℂ) (z : Fin a.m → ℂ) : a.complex_linear_combination_1 (t • z) = t • a.complex_linear_combination_1 z := by
  simp only [IsHypersurfacePresentation.CompactDomainData.complex_linear_combination_1, Finset.smul_sum, Pi.smul_apply, smul_assoc]
theorem derivative_ad_linear_combination (a : D.CompactDomainData) (z : Fin a.m → ℂ) : Isr_100 (fun t => D.e2 (a.complex_linear_combination_1 ((t : ℂ) • z))) (ad D.L ℂ (a.complex_linear_combination_1 z)) :=
  ⟨by simp [complex_linear_combination_smul, analytic_on_complex_ball.Y.e_two_zero, -zero_smul, zero_smul ℂ (a.complex_linear_combination_1 z)], fun s t => by simp only [ofReal_add, add_smul, exponential_linear_add], fun l => by
    convert (((hasDerivAt_id (0 : ℝ)).smul_const (l (ad D.L ℂ (a.complex_linear_combination_1 z)))).const_add (l 1)).add ((hasDerivAt_pow 2 (0 : ℝ)).smul_const
      (l ((2 : ℂ)⁻¹ • ad D.L ℂ (a.complex_linear_combination_1 z) ^ 2))) using 1
    · funext t
      dsimp only
      rw [complex_linear_combination_smul, IsHypersurfacePresentation.e2, ad_smul_of_comm_ring, coe_smul, smul_pow, smul_comm, map_add, map_add, map_smul, map_smul]; rfl
    · simp⟩
abbrev matrix_root_coroot_axioms (φ : Matrix (Fin D.n) (Fin H.n) ℚ) : RootCorootAxioms D.n := (⊤ : RootCorootAxioms H.n).map φ.mulVecLin
variable (s' : valuative_differential_condition H) (s : valuative_differential_condition D) (b : bounded_presentation_embedding H D φ N X)
include s' s b
theorem chart_fiber_eq : D.lie_subspace_compatible (matrix_root_coroot_axioms φ) (exists_positive_trace_ratio φ *ᵥ H.y₀) ∧ D.analytic_sequence_of_auxiliary_hypotheses (matrix_root_coroot_axioms φ) (exists_positive_trace_ratio φ *ᵥ H.y₀) = (exists_positive_trace_ratio φ).mulVec '' H.X := by
  obtain ⟨h, e, -⟩ := centralizer_vanishing_criterion s' s b
  refine ⟨lie_compatible_of_small_range ⟨b.2.2.2.1 _ exists_bounded_polynomial_coefficients, by rintro _ ⟨u, -, rfl⟩ _ ⟨v, -, rfl⟩; exact ⟨_, trivial, (intertwine_mul_vec (b.2.2.1 u).symm v).symm⟩,
    map_mem_of_generators_mem φ ▸ ⟨_, mem_derivation_residue_set_top, rfl⟩⟩, Set.ext fun x => ⟨fun ⟨m, k⟩ => ?_, ?_⟩⟩
  · obtain ⟨v, -, k⟩ := (map_mem_of_generators_mem φ).le k
    obtain rfl : exists_positive_trace_ratio φ *ᵥ (v + H.y₀) = x := (mulVec_add _ _ _).trans (add_eq_of_eq_sub k)
    exact ⟨_, h.adjoin_generator_comparison (by positivity) (by rwa [add_zero]), rfl⟩
  · rintro ⟨y, m, rfl⟩
    exact ⟨b.2.2.2.1 y m, map_mem_of_generators_mem φ ▸ ⟨y - H.y₀, mem_derivation_residue_set_top, map_sub _ _ _⟩⟩
theorem trace_ratio_eq {Z : complex_coordinate_condition H.n ℂ} {x y : complex_coordinate_condition H.n ℝ} (m : y ∈ H.X) : D.PeriodUniformization ((exists_positive_trace_ratio φ).map ofReal *ᵥ Z) (exists_positive_trace_ratio φ *ᵥ x) (exists_positive_trace_ratio φ *ᵥ y) ↔ H.PeriodUniformization Z x y := by
  have h := (centralizer_vanishing_criterion s' s b).1
  simpa only [add_zero, real_pair_transform_condition, IsHypersurfacePresentation.PeriodUniformization] using h.trdeg_of_independent_coordinate_polynomials (x := x) (h.e2 Z) (by rw [block_coordinates_eq_real, map_zero, mulVec_zero]) m
theorem pull (sl : analytic_on_complex_ball.analytic_matrix_condition) (a : D.CompactDomainData) (n : ∀ j, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (a.N j) ∈ matrix_root_coroot_axioms φ) : ∃ (a' : H.CompactDomainData) (ζ : (Fin a.m → ℂ) → Fin a'.m → ℂ),
    ∀ z, (exists_positive_trace_ratio φ).map ofReal *ᵥ a'.complex_linear_combination_1 (ζ z) = a.complex_linear_combination_1 z ∧ ((∀ j, 0 ≤ (z j).im) → ∀ j, 0 ≤ (ζ z j).im) := by
  choose v _ wed_100 using n
  obtain ⟨d, d0, hd⟩ := subring_contains_differential_values (of v)
  choose n hn using fun i j => Subring.mem_bot.1 (hd i j)
  obtain ⟨ψ, l⟩ := exists_analytic_local_left_inverse b.2.1
  have e : ∀ j, φ *ᵥ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (n j) = prime_dvd_of_deriv_eq_zero_of_residue_eq_zero ((d : ℤ) • a.N j) := fun j => by
    rw [show prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (n j) = (d : ℚ) • v j from funext (hn j), mulVec_smul, show φ *ᵥ v j = _ from wed_100 j]
    exact funext fun i => by simp [prime_dvd_of_deriv_eq_zero_of_residue_eq_zero]
  let f := fun k => (Int.castRingHom ℚ).mapMatrix (m := Fin k)
  have w : ∀ j, f _ ((d : ℤ) • ad D.L ℤ (a.N j)) * φ = φ * f _ (ad H.L ℤ (n j)) := fun j => by
    rw [← ad_smul_of_comm_ring, ← analytic_on_complex_ball.Y.ad_int_cast_2, ← analytic_on_complex_ball.Y.ad_int_cast_2]
    exact (congrArg (ad D.L ℚ · * φ) (e j)).symm.trans (b.2.2.1 _).symm
  have cm : ∀ k (A : transform_compatible k ℤ) x, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (A *ᵥ x) = f k A *ᵥ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero x := fun k A x => funext fun i => RingHom.map_mulVec (Int.castRingHom ℚ) A x i
  have map_zeta_ratio_inv_action : ∀ z : Fin a.m → ℂ, (exists_positive_trace_ratio φ).map ofReal *ᵥ (∑ j, z j • fun i => (n j i : ℂ)) = a.complex_linear_combination_1 ((d : ℂ) • z) := fun z => by
    rw [mulVec_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mulVec_smul, show (fun i => (n j i : ℂ)) = block_mem_lie_algebra_iff (cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (n j))) from funext fun i => by simp [block_mem_lie_algebra_iff, cartier_operator_of_perfect_field, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero], ← complexify_mul_vec_1, lifted_matrix_mul_vec, e]
    exact funext fun i => by simp [block_mem_lie_algebra_iff, cartier_operator_of_perfect_field, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero, mul_left_comm, mul_assoc]
  refine ⟨⟨a.m, n, ∅, ⟨isCompact_empty, Set.empty_subset _⟩, Fintype.linearIndependent_iff.2 fun g t j => ?_, fun i j k => ⟨?_, ?_⟩,
    fun z p x m => ?_, ⟨0, fun _ _ _ => False.elim⟩⟩, fun z => (d : ℂ)⁻¹ • z, fun z => ⟨(map_zeta_ratio_inv_action _).trans (by
      rw [smul_inv_smul₀ (Nat.cast_ne_zero.2 d0.ne')]), fun p j => by simpa using mul_nonneg (by positivity) (p j)⟩⟩
  · have := map_zeta_ratio_inv_action fun j => g j
    rw [show ∑ j, _ = (0 : complex_coordinate_condition H.n ℂ) from funext fun i => by simpa using congrArg (Int.cast : ℤ → ℂ) (congrFun t i), mulVec_zero,
      complex_linear_combination_smul, eq_comm, smul_eq_zero_iff_right (Nat.cast_ne_zero.2 d0.ne')] at this
    exact Fintype.linearIndependent_iff.1 a.ind g (funext fun i => Int.cast_injective (α := ℂ) (by
      simpa [IsHypersurfacePresentation.CompactDomainData.complex_linear_combination_1] using congrFun this i)) j
  · have := intertwine_mul_vec (w i) (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (n j))
    rw [e, ← cm, ← cm, smul_mulVec, mulVec_smul, (a.adjoint_commutator_estimate i j k).1] at this
    replace this := congrArg (ψ *ᵥ ·) this
    simp only [mulVec_mulVec, l, one_mulVec, smul_zero, show prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (0 : complex_coordinate_condition D.n ℤ) = 0 from funext fun _ => Int.cast_zero,
      mulVec_zero] at this
    exact funext fun i => Int.cast_eq_zero.1 (congrFun this.symm i)
  · have := congrArg (ψ * ·) (intertwine_mul (intertwine_mul (w i) (w j)) (w k))
    simp only [← map_mul, smul_mul_smul_comm, (a.adjoint_commutator_estimate i j k).2, smul_zero, map_zero, ← Matrix.mul_assoc, l, Matrix.mul_zero,
      Matrix.zero_mul, one_mul] at this
    exact Matrix.ext fun i j => Int.cast_eq_zero.1 (congrFun₂ this.symm i j)
  · obtain ⟨y, t⟩ := a.pos ((d : ℂ) • z) (fun j => by simpa using mul_nonneg d.cast_nonneg (p j)) _ (b.2.2.2.1 x m)
    obtain ⟨-, -, -, -, k, -⟩ := sl D a _ _ (chart_fiber_eq s' s b).1 fun j => ⟨v j, trivial, wed_100 j⟩
    obtain ⟨y, m', rfl⟩ := (chart_fiber_eq s' s b).2.le (k _ _ y ((chart_fiber_eq s' s b).2.ge ⟨x, m, rfl⟩) t)
    exact ⟨y, (trace_ratio_eq s' s b m').1 (by rw [map_zeta_ratio_inv_action]; exact t)⟩
theorem exists_quartic_duplication_matrix (cn : smooth_continuity_condition_2) (k : zilber_pink_height_conjecture) (split_frame_polynomial_bound : differential_integrality_property) : ∃ u ∈ H.affine_pullback_mem, (fun y => (u y)⁻¹) ∈ H.affine_pullback_mem ∧ ∀ x ∈ H.X, u x ≠ 0 ∧
    (∀ γ ∈ D.norm_kronecker_eq_mul 3, ∀ γ', real_matrix_condition H.L H.y₀ γ' → pairing_condition_of_abs_det_le γ * φ = φ * pairing_condition_of_abs_det_le γ' → arithmeticAction_1 γ (exists_positive_trace_ratio φ *ᵥ x) = exists_positive_trace_ratio φ *ᵥ arithmeticAction_1 γ' x ∧
      u (arithmeticAction_1 γ' x) * D.automorphy_factor_pow_ne_zero_and_continuous (local_parameter D γ) (exists_positive_trace_ratio φ *ᵥ x) = H.automorphy_factor_pow_ne_zero_and_continuous (local_parameter H γ') x ^ (D.n / H.n) * u x) ∧ ∀ (a : D.CompactDomainData) (a' : H.CompactDomainData) z z' y,
      (exists_positive_trace_ratio φ).map ofReal *ᵥ a'.complex_linear_combination_1 z' = a.complex_linear_combination_1 z → (∀ j, 0 ≤ (z' j).im) → H.PeriodUniformization (a'.complex_linear_combination_1 z') x y →
        u y * D.automorphy_factor_pow_ne_zero_and_continuous (D.e2 (a.complex_linear_combination_1 z)) (exists_positive_trace_ratio φ *ᵥ x) = H.automorphy_factor_pow_ne_zero_and_continuous (H.e2 (a'.complex_linear_combination_1 z')) x ^ (D.n / H.n) * u x := by
  obtain ⟨h, -, un⟩ := centralizer_vanishing_criterion s' s b
  obtain ⟨u, u1, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero⟩ := exists_affine_pullback_unit_bound h cn k
  have norm_bound_operator_action : ((1 : ℕ) : ℝ) * (D.n / H.n : ℕ) = (D.n / H.n : ℕ) := by simp
  refine ⟨u, u1, mem_subfield_of_algebraic_sequence, fun x m => ⟨(triple_sub_one_mul_eq_zero x m).1, fun γ g γ' g' e => ?_, fun a a' z z' y e p t => ?_⟩⟩
  · have a := ((canonical_heights D 3).1 γ).1 g
    have i : exists_congruent_lift_of_small_coordinates ℝ γ * exists_positive_trace_ratio φ = exists_positive_trace_ratio φ * exists_congruent_lift_of_small_coordinates ℝ γ' := by rw [← integral_matrix_cast_eq, ← integral_matrix_cast_eq, ← matrix_transform_mul_1, e, matrix_transform_mul_1]
    obtain ⟨G, l⟩ := h.norm_leading_coeff_mul_le.lift cn rfl norm_bound_operator_action (exists_prime_le_of_derivative_det_not_mem split_frame_polynomial_bound s' b.2.1 b.2.2.1 g e fun _ => analytic_on_complex_ball.Y.arithmetic_action_mem_of_mem g')
    obtain ⟨G', l'⟩ := (identity_affine_lie_embedding (finite_family_of_mem_centralizer one_mem_bounded_centralizer)).lift (a := 1) (b := 1) cn (by simp) (by simp)
      (exists_prime_le_of_derivative_det_not_mem (φ := 1) split_frame_polynomial_bound s (by simp) (by simp) g (by simp) fun _ => analytic_on_complex_ball.Y.arithmetic_action_mem_of_mem a.1)
    obtain rfl : G' = exists_congruent_lift_of_small_coordinates ℝ γ := by simpa using l'.differential_subsystem_condition.1
    obtain rfl : G = exists_congruent_lift_of_small_coordinates ℝ γ := sub_eq_zero.1 (un _ (fun T t => intertwining_sub (l.cm T t) (l'.cm T t)) (by
      rw [Matrix.sub_mul, i]; exact sub_eq_zero.2 l.differential_subsystem_condition.1))
    have c := (triple_sub_one_mul_eq_zero x m).2.2 _ (arithmeticAction_1 γ' x) (product_automorphism_of_real_1 l'.bounded_relation_complexity_of_section_coordinate.1.1) (mul_vec_affine_eq ⟨i, mulVec_zero _⟩ x ▸ real_pair_transform_of_mul_vec l'.bounded_relation_complexity_of_section_coordinate.1 (h.mem x m))
    rw [local_parameter_eq_complexification, local_parameter_eq_complexification, ← add_zero (exists_positive_trace_ratio φ *ᵥ x), c, add_zero]
    exact ⟨intertwine_mul_vec i x, congrArg (· * _) ((pow_one _).symm.trans (add_zero (exists_positive_trace_ratio φ *ᵥ x) ▸ l.j x m :))⟩
  · have r : ∀ (t : ℂ) y, H.PeriodUniformization (a'.complex_linear_combination_1 (t • z')) x y → real_pair_transform_condition D (D.e2 (a.complex_linear_combination_1 (t • z))) (exists_positive_trace_ratio φ *ᵥ x + 0) (exists_positive_trace_ratio φ *ᵥ y + 0) := fun t y k => by
      rw [add_zero, add_zero, complex_linear_combination_smul, ← e, ← mulVec_smul, ← complex_linear_combination_smul]; exact (trace_ratio_eq s' s b k.1).2 k
    have := h.norm_leading_coeff_mul_le.exists_integral_curve_on_compact cn rfl norm_bound_operator_action (G := fun t => D.e2 (a.complex_linear_combination_1 ((t : ℂ) • z))) (e ▸ derivative_ad_linear_combination a z :) (derivative_ad_linear_combination a' z') m fun t t0 =>
      ⟨analytic_on_complex_ball.Y.product_automorphism_of_coordinates (D := D) zilber_pink_height_bound_holds_2 a _, analytic_on_complex_ball.Y.product_automorphism_of_coordinates zilber_pink_height_bound_holds_2 a' _, (a'.pos ((t : ℂ) • z') (fun j => by
        simpa using mul_nonneg t0.1 (p j)) x m).imp fun y k => ⟨k, (analytic_on_complex_ball.P.rebase_carrier _).ge (r _ y k).1, (r _ y k).2⟩⟩
    have c := (triple_sub_one_mul_eq_zero x m).2.2 _ y (analytic_on_complex_ball.Y.product_automorphism_of_coordinates zilber_pink_height_bound_holds_2 a _) (r 1 y ((one_smul ℂ z').symm ▸ t))
    rw [ofReal_one, pow_one] at this
    simpa only [one_smul, add_zero] using c.trans (congrArg (· * _) this)
omit s' s b in
theorem differential_integrality_of_adic_lift (cn : smooth_continuity_condition_2) (k : zilber_pink_height_conjecture) (split_frame_polynomial_bound : differential_integrality_property) (red : valuation_reduction_principle) (witt_linear_map : F.multivariate_polynomial_data_condition) (h_loc_2298 : analytic_on_complex_ball.analytic_matrix_hypothesis) (bp : analytic_on_complex_ball.linear_relations_analytic_matrix_condition) (sl : analytic_on_complex_ball.analytic_matrix_condition) (matrix_lattice_of_coprime_level : analytic_on_complex_ball.finite_family_type)
    (fg : differential_integrality_1) (exists_adic_lift_of_saturated : paired_core_condition_1) (D H : IsHypersurfacePresentation) (φ : Matrix (Fin D.n) (Fin H.n) ℚ) (N X : ℕ) (s : valuative_differential_condition D) (s' : valuative_differential_condition H) (b : bounded_presentation_embedding H D φ N X) :
    ∃ j : complex_coordinate_condition H.n ℝ → ℂ, (∀ y ∈ H.X, j y ≠ 0) ∧ H.DifferentiablePointGerm j ∧ (∀ M M' w f, 3 ∣ M → (∀ γ' ∈ H.norm_kronecker_eq_mul M', ∃ γ ∈ D.norm_kronecker_eq_mul M, pairing_condition_of_abs_det_le γ * φ = φ * pairing_condition_of_abs_det_le γ') →
      D.OrthogonalTripotentDecomposition M w f → H.OrthogonalTripotentDecomposition M' (D.n / H.n * w) fun y => j y ^ w * f (aeval_eq_zero_iff_of_prime_relation φ y)) ∧ ∀ M w r (z : complex_coordinate_condition D.n ℝ → Fin r → ℂ) Δ M' k f,
        TaggedMatrixPreservation D M w z Δ → 0 < M' → H.OrthogonalTripotentDecomposition M' (D.n / H.n * w * k) f → Int H.X Set.univ k f fun y => j y ^ w • z (aeval_eq_zero_iff_of_prime_relation φ y) := by
  obtain ⟨h, e0, -⟩ := centralizer_vanishing_criterion s' s b
  obtain ⟨u, u1, ⟨-, SeparatingPolynomialData, eventually_one_le_weighted_norm_sq, mem_subfield_of_algebraic_sequence⟩, triple_sub_one_mul_eq_zero⟩ := exists_quartic_duplication_matrix s' s b cn k split_frame_polynomial_bound
  generalize D.n / H.n = e at *
  have lm : ∀ {M M' γ}, M ∣ M' → γ ∈ D.norm_kronecker_eq_mul M' → γ ∈ D.norm_kronecker_eq_mul M := fun d => by
    apply Subgroup.closure_mono fun γ h => ?_
    exact ⟨h.1, fun i j => (Int.natCast_dvd_natCast.2 d).trans (h.2 i j)⟩
  have law : ∀ M w f, 3 ∣ M → D.OrthogonalTripotentDecomposition M w f → ∀ γ ∈ D.norm_kronecker_eq_mul M, ∀ M', ∀ γ' ∈ H.norm_kronecker_eq_mul M', pairing_condition_of_abs_det_le γ * φ = φ * pairing_condition_of_abs_det_le γ' → ∀ y ∈ H.X,
      u (arithmeticAction_1 γ' y) ^ w * f (exists_positive_trace_ratio φ *ᵥ arithmeticAction_1 γ' y) = H.automorphy_factor_pow_ne_zero_and_continuous (local_parameter H γ') y ^ (e * w) * (u y ^ w * f (exists_positive_trace_ratio φ *ᵥ y)) := fun M w f d a γ g M' γ' g' t y m => by
    obtain ⟨p, r⟩ := (triple_sub_one_mul_eq_zero y m).2.1 γ (lm d g) γ' (((canonical_heights H M').1 _).1 g').1 t
    rw [← p, a.2 γ g (exists_positive_trace_ratio φ *ᵥ y) (b.2.2.2.1 y m), pow_mul, ← mul_assoc, ← mul_assoc, ← mul_pow, ← mul_pow, ← r]; rfl
  have exists_valuation_comparison_family : ∀ M M' w f, 3 ∣ M → (∀ γ' ∈ H.norm_kronecker_eq_mul M', ∃ γ ∈ D.norm_kronecker_eq_mul M, pairing_condition_of_abs_det_le γ * φ = φ * pairing_condition_of_abs_det_le γ') → D.OrthogonalTripotentDecomposition M w f →
      H.OrthogonalTripotentDecomposition M' (e * w) fun y => u y ^ w * f (aeval_eq_zero_iff_of_prime_relation φ y) := fun M M' w f d l a => ⟨analytic_on_complex_ball.P.mem_of_eq_on_domain ((analytic_on_complex_ball.P.intertwining_condition H).mul_mem (pow_mem u1 w)
        (h.affine_pullback_mem k a.1)) fun y _ => by simp [aeval_eq_zero_iff_of_prime_relation, exists_positive_trace_ratio], fun γ' g' y m => let ⟨γ, g, t⟩ := l γ' g'; law M w f d a γ g M' γ' g' t y m⟩
  refine ⟨u, fun y m => (triple_sub_one_mul_eq_zero y m).1, u1.1, exists_valuation_comparison_family, fun M w r z Δ M' k f E M0 F => ?_⟩
  obtain ⟨-, FreeGradedGenerators, lie_word_functional_list, wei_121, -⟩ := E.pos
  obtain ⟨c, exists_adic_lift_of_saturated⟩ := exists_adic_lift_of_saturated D.n
  obtain ⟨q, q0, -, exists_adic_lift_of_saturated⟩ := exists_adic_lift_of_saturated D H φ (N + X + (scaled_mul_mem_filtration H.L ℤ).det.natAbs) le_rfl s s' ⟨Int_101.matrix_condition_mono b.1 (by omega), b.2.1, b.2.2.1,
    b.2.2.2.1, b.2.2.2.2.1.trans (by omega), b.2.2.2.2.2⟩ (by rw [Int.abs_eq_natAbs]; omega)
  refine (fg H _ _ (e * w) _ _ s' (AnalyticMatrixFamilies.field_tower_polynomial_criterion (mul_pos FreeGradedGenerators q0) (lie_word_functional_list.mul_right q)) (mul_pos e0 wei_121) (fun i => PolynomialRelations_8.filtered_section_one_iff.2 (exists_valuation_comparison_family M _ w _ lie_word_functional_list
    (fun γ' g => (exists_adic_lift_of_saturated M γ' g).imp fun _ p => ⟨lm (dvd_mul_left _ _) p.1, p.2⟩) (E.exists_valuation_comparison_family i))) fun k f F => ?_).2 _ _ k f
      (AnalyticMatrixFamilies.field_tower_polynomial_criterion (mul_pos three_pos M0) (dvd_mul_right _ _)) (PolynomialRelations_8.filtered_section_one_iff.2 (polynomial_differential_condition_15.K.orthogonal_decomposition_of_dvd F (dvd_mul_left _ _)))
  obtain ⟨K, K0, hK⟩ := exists_bounded_stabilizer_lift s' b.2.1 b.2.2.1
  obtain ⟨n, ws⟩ := chart_fiber_eq s' s b
  obtain ⟨𝒞, f1, f2, map_ring_bifiltration_exp_mul_exp⟩ := analytic_on_complex_ball.Y.exists_finite_compact_cover red witt_linear_map cn h_loc_2298 bp D (M * K) _ _ (mul_pos FreeGradedGenerators K0) n
  rw [ws] at f2 map_ring_bifiltration_exp_mul_exp
  have key : ∀ a ∈ 𝒞, ∃ C : ℝ, ∀ y ∈ H.X, exists_positive_trace_ratio φ *ᵥ y ∈ a.set → ‖f y‖ ≤ C * ‖u y ^ w • z (exists_positive_trace_ratio φ *ᵥ y)‖ ^ k := fun a ha => by
    obtain ⟨a1, a2, k₀, G, com_109, extend_with_witnesses, ε, ε0, G2⟩ := map_ring_bifiltration_exp_mul_exp a ha
    obtain ⟨a', ζ, p⟩ := pull s' s b sl a a2
    have c1 : IsCompact ((exists_positive_trace_ratio φ).mulVec ⁻¹' a.K) := (LinearMap.isClosedEmbedding_of_injective (f := (exists_positive_trace_ratio φ).mulVecLin)
      (LinearMap.ker_eq_bot.2 h.inj)).isCompact_preimage a.exists_finite_valuation_cover_2.1
    have c2 : (exists_positive_trace_ratio φ).mulVec ⁻¹' a.K ⊆ H.X := fun x m => let ⟨y, t, r⟩ := a1 m; h.inj r ▸ t
    obtain ⟨η, eta_pos, O, -, finite_witnesses_for_derivation_defect_drop, -, analytic_subfield_condition⟩ := matrix_lattice_of_coprime_level H 3 a' _ three_pos c1 c2
    obtain ⟨Θ, t1, t2, -⟩ := analytic_subfield_condition _ f F
    obtain ⟨T, hT⟩ := ((isCompact_closedBall 0 1).prod (c1.image_of_continuousOn (((hypersurface_analytic_matrix_condition H).1 _ exists_bounded_polynomial_coefficients).1.mono
      c2))).exists_bound_of_continuousOn (t1.continuousOn.mono (Set.prod_mono (Metric.closedBall_subset_ball
        (Real.one_lt_exp_iff.2 (by positivity))) finite_witnesses_for_derivation_defect_drop))
    obtain ⟨R, hR⟩ := c1.isBounded.exists_norm_le
    obtain ⟨C, hC⟩ := entry_le_of_scaled_matrix (E.int _ k₀ _ (mul_pos FreeGradedGenerators K0) (polynomial_differential_condition_15.K.orthogonal_decomposition_pow extend_with_witnesses w))
    refine ⟨|T| * ((|SeparatingPolynomialData| * (1 + |R|) ^ eventually_one_le_weighted_norm_sq) ^ w * (1 + |C| / ε ^ w)) ^ k, fun y m ⟨t, t0, x, x1, tr⟩ => ?_⟩
    obtain ⟨x, deformed_anticommutator, rfl⟩ := a1 x1
    have i0 : ∀ j, 0 ≤ (I * t j).im := fun j => by simpa using t0 j
    obtain ⟨p1, p2⟩ := p fun j => I * t j
    have exists_transformed_matrix_data := (trace_ratio_eq s' s b m).1 (p1 ▸ tr :)
    have evr_100 := G2 _ x1 _ _ i0 tr
    have blm_100 := congrArg norm ((div_eq_iff (triple_sub_one_mul_eq_zero x deformed_anticommutator).1).2 ((triple_sub_one_mul_eq_zero x deformed_anticommutator).2.2 a a' _ _ y p1 (p2 i0) exists_transformed_matrix_data))
    have def_100 : ‖(u x)⁻¹‖ ≤ |SeparatingPolynomialData| * (1 + |R|) ^ eventually_one_le_weighted_norm_sq := (mem_subfield_of_algebraic_sequence x deformed_anticommutator).trans (by
      gcongr
      exacts [le_abs_self _, (hR x x1).trans (le_abs_self R)])
    have par_102 := hC _ tr.1
    rw [← t2 x deformed_anticommutator (finite_witnesses_for_derivation_defect_drop ⟨x, x1, rfl⟩) _ y (fun j => (neg_lt_zero.2 eta_pos).trans_le (p2 i0 j)) exists_transformed_matrix_data, norm_mul, pow_mul, pow_mul, norm_pow,
      norm_pow, ← blm_100, div_eq_mul_inv, norm_mul, norm_mul, mul_assoc |T|, ← mul_pow, norm_smul, norm_pow]
    have complex_block_matrix := norm_nonneg (D.automorphy_factor_pow_ne_zero_and_continuous (D.e2 (a.complex_linear_combination_1 fun j => I * t j)) (exists_positive_trace_ratio φ *ᵥ x))
    generalize ‖D.automorphy_factor_pow_ne_zero_and_continuous _ _‖ = J at evr_100 complex_block_matrix ⊢
    have auxiliary_height_bound : J ^ w ≤ (1 + |C| / ε ^ w) * ‖z (exists_positive_trace_ratio φ *ᵥ y)‖ := le_of_pow_le_pow_left₀ com_109.ne' (by positivity) (by
      rw [mul_pow, pow_right_comm]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right ((le_add_of_nonneg_left zero_le_one).trans (le_self_pow₀
        (le_add_of_nonneg_right (by positivity)) com_109.ne')) (by positivity))
      rw [div_mul_eq_mul_div, le_div_iff₀' (by positivity), ← mul_pow]
      exact (pow_le_pow_left₀ (by positivity) evr_100 w).trans ((norm_pow _ _).ge.trans (par_102.trans (by gcongr; exact le_abs_self C))))
    refine mul_le_mul ((hT _ ⟨mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => ?_), x, x1, rfl⟩).trans
      (le_abs_self T)) (pow_le_pow_left₀ (by positivity) ?_ k) (by positivity) (abs_nonneg T)
    · dsimp only
      rw [SiegelGeometry.ex, norm_exp, Real.exp_le_one_iff, show (2 * (3 : ℕ) : ℂ) = (6 : ℝ) by norm_num]
      simpa using mul_nonneg Real.two_pi_pos.le (div_nonneg (p2 i0 j) (by norm_num : (0 : ℝ) ≤ 6))
    · rw [mul_pow, mul_pow]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left auxiliary_height_bound (by positivity)) (pow_le_pow_left₀ (norm_nonneg _) def_100 w) (by positivity)
        (by positivity)).trans_eq (by ring)
  choose! C hC using key
  obtain ⟨B, hB⟩ := (f1.image C).bddAbove
  refine ⟨B, fun y m => ?_⟩
  obtain ⟨γ, g, st, a, ha, t⟩ := f2 _ ⟨y, m, rfl⟩
  obtain ⟨γ', g', l⟩ := hK γ (lm (dvd_mul_left _ _) g) st
  have i := (((canonical_heights H 3).1 _).1 g').1
  have := (hC a ha _ (analytic_on_complex_ball.Y.arithmetic_action_mem_of_mem i m) (((triple_sub_one_mul_eq_zero y m).2.1 γ (lm (lie_word_functional_list.mul_right K) g) γ' i l).1 ▸ t)).trans
    (mul_le_mul_of_nonneg_right (hB ⟨a, ha, rfl⟩) (by positivity))
  rw [F.2 γ' g' y m, show u _ ^ w • z _ = H.automorphy_factor_pow_ne_zero_and_continuous (local_parameter H γ') y ^ (e * w) • u y ^ w • z (exists_positive_trace_ratio φ *ᵥ y) from funext fun j =>
    law M w _ lie_word_functional_list (E.exists_valuation_comparison_family j) γ (lm (dvd_mul_right _ _) g) 3 γ' g' l y m, norm_smul, mul_pow, mul_left_comm, norm_mul, pow_mul,
    norm_pow] at this
  exact le_of_mul_le_mul_left this (pow_pos (norm_pos_iff.2 (pow_ne_zero _ (analytic_on_complex_ball.P.valuation_subring_coordinate_criterion cn i m).1)) k)
omit s' s b
variable (cn : smooth_continuity_condition_2) (k : zilber_pink_height_conjecture) (split_frame_polynomial_bound : differential_integrality_property) (red : valuation_reduction_principle) (witt_linear_map : F.multivariate_polynomial_data_condition) (h_loc_2298 : analytic_on_complex_ball.analytic_matrix_hypothesis) (bp : analytic_on_complex_ball.linear_relations_analytic_matrix_condition) (sl : analytic_on_complex_ball.analytic_matrix_condition) (matrix_lattice_of_coprime_level : analytic_on_complex_ball.finite_family_type)
  (fg : differential_integrality_1) (exists_adic_lift_of_saturated : paired_core_condition_1)
include cn k split_frame_polynomial_bound red witt_linear_map h_loc_2298 bp sl matrix_lattice_of_coprime_level fg exists_adic_lift_of_saturated
theorem integer_index_bound : integer_coordinate_condition_1 := fun D H φ N X s s' b => (differential_integrality_of_adic_lift cn k split_frame_polynomial_bound red witt_linear_map h_loc_2298 bp sl matrix_lattice_of_coprime_level fg exists_adic_lift_of_saturated D H φ N X s s' b).imp fun _ => And.right
theorem is_algebraic_of_trdeg_eq : prime_power_window_integral_polynomial_condition := fun n => (exists_adic_lift_of_saturated n).imp fun _ l D H φ N a s s' b d => by
  obtain ⟨q, q0, bracket_quadratic_form_le, t⟩ := l D H φ N a s s' b d
  obtain ⟨j, derivation_coordinate_eq_sum, deriv_eq_sub_base_value, tensor_valuation_bound, coordinate_ratio_bound⟩ := differential_integrality_of_adic_lift cn k split_frame_polynomial_bound red witt_linear_map h_loc_2298 bp sl matrix_lattice_of_coprime_level fg exists_adic_lift_of_saturated D H φ N N s s' b
  exact ⟨q, j, q0, bracket_quadratic_form_le, deriv_eq_sub_base_value, derivation_coordinate_eq_sum, fun M w f F => tensor_valuation_bound _ _ w f (dvd_mul_right 3 M) (t M) (polynomial_differential_condition_15.K.orthogonal_decomposition_of_dvd F (dvd_mul_left _ _)), coordinate_ratio_bound⟩
end finite_scale_index.is_adjoint_weight_basis.analytic_line_restriction
