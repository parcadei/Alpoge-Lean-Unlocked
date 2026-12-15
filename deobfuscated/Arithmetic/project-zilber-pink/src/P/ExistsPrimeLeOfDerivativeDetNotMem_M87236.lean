import P.ExistsAdjoinCoeffsOfValuationCover_M99347
import P.AlgebraicRelationOfCofiniteSpecializat_M39994

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.is_adjoint_weight_basis.analytic_line_restriction
open Matrix Complex finite_scale_index.L finite_scale_index.polynomial_differentiation_condition_1 finite_scale_index.polynomial_differentiation_condition_1.A
open W (BoundedCentralizerWitness valuative_differential_condition ThetaLevelHypotheses bifiltration_and_deriv_compatibility_of_over aeval_eq_zero_iff_of_prime_relation)
open analytic_on_complex_ball (differential_height_family_condition sum_100 smooth_continuity_condition_2 local_parameter)
open analytic_on_complex_ball.P (exists_bounded_polynomial_coefficients)
open Z.PolynomialDifferentials_2 (lift_satisfies_family_condition)

variable {H D : IsHypersurfacePresentation} {φ : Matrix (Fin D.n) (Fin H.n) ℚ} {z : complex_coordinate_condition D.n ℝ} {q : ℚ} {l : transform_compatible D.n ℚ} {γ : matrix_transformation_group D.n} {γ' : matrix_transformation_group H.n}
theorem exists_analytic_local_left_inverse {a b : ℕ} {φ : Matrix (Fin a) (Fin b) ℚ} (r : φ.rank = b) : ∃ ψ : Matrix (Fin b) (Fin a) ℚ, ψ * φ = 1 := by
  obtain ⟨s, e⟩ := φ.mulVecLin.exists_leftInverse_of_injective (Submodule.finrank_eq_zero.1 (by
    have := φ.mulVecLin.finrank_range_add_finrank_ker
    rw [Module.finrank_fin_fun, show Module.finrank ℚ _ = b from r] at this
    omega))
  exact ⟨LinearMap.toMatrix' s, mulVec_injective (funext fun v => by
    rw [← mulVec_mulVec, LinearMap.toMatrix'_mulVec, one_mulVec]; exact LinearMap.congr_fun e v)⟩
theorem quadratic_form_eq_neg_trace (D : IsHypersurfacePresentation) : exists_positive_trace_ratio (scaled_mul_mem_filtration D.L ℚ) = scaled_mul_mem_filtration D.L ℝ := Matrix.ext fun _ _ => Rat.cast_intCast _
theorem integral_matrix_cast_eq {n : ℕ} (γ : matrix_transformation_group n) : exists_positive_trace_ratio (pairing_condition_of_abs_det_le γ) = exists_congruent_lift_of_small_coordinates ℝ γ := Matrix.ext fun _ _ => Rat.cast_intCast _
theorem local_parameter_eq_complexification (γ : matrix_transformation_group D.n) : local_parameter D γ = (exists_congruent_lift_of_small_coordinates ℝ γ).map ofReal := Matrix.ext fun _ _ => (ofReal_intCast _).symm
theorem mem_level_of_point {y : complex_coordinate_condition D.n ℝ} (hy : y ∈ D.X) {M : ℕ} (g : γ ∈ D.norm_kronecker_eq_mul M) : γ ∈ (analytic_on_complex_ball.P.norm_leading_coeff_mul_le hy).norm_kronecker_eq_mul M :=
  let p := ((canonical_heights D M).1 γ).1 g
  Subgroup.subset_closure ⟨⟨p.1.1, (orbit_eq_of_mem hy).symm ▸ p.1.2⟩, p.2⟩
theorem affine_lie_embedding_of_similitude (r : φ.rank = H.n) (a : ∀ x, φ * ad H.L ℚ x = ad D.L ℚ (φ *ᵥ x) * φ) (c : ∀ x, ad D.L ℝ z *ᵥ cartier_operator_of_perfect_field (φ *ᵥ x) = 0)
    (m : ∀ y ∈ H.X, exists_positive_trace_ratio φ *ᵥ y + z ∈ D.X) (k : φᵀ * scaled_mul_mem_filtration D.L ℚ * φ = q • scaled_mul_mem_filtration H.L ℚ) : AffineLieEmbedding H D (exists_positive_trace_ratio φ) z q where
  hom x := by
    induction (mem_derivation_residue_set_top : x ∈ _) using Submodule.span_induction with
    | mem x b =>
      obtain ⟨x, -, rfl⟩ := b
      rw [lifted_matrix_mul_vec, ad_rat_cast_2, ad_rat_cast_2, ← matrix_transform_mul_1, ← a, matrix_transform_mul_1]
    | zero => simp [ad_zero_2]
    | add x z _ _ a b => rw [mulVec_add, ad_add_3, ad_add_3, intertwines_add a b]
    | smul c x _ a => rw [mulVec_smul, ad_smul_of_comm_ring, ad_smul_of_comm_ring, intertwine_smul c a]
  prime_dvd_of_deriv_eq_zero_of_residue_eq_zero := Matrix.ext fun i j => by simpa [cartier_operator_of_perfect_field, exists_positive_trace_ratio, mul_apply, mulVec, dotProduct, Pi.single_apply] using congrFun (c (Pi.single j 1)) i
  mem := m
  inj := let ⟨ψ, e⟩ := exists_analytic_local_left_inverse r
    Function.LeftInverse.injective (g := (exists_positive_trace_ratio ψ).mulVec) fun v => by rw [mulVec_mulVec, ← matrix_transform_mul_1, e, trace_ratio_one, one_mulVec]
  scaled_mul_mem_filtration := by
    rw [← quadratic_form_eq_neg_trace, ← quadratic_form_eq_neg_trace, show (exists_positive_trace_ratio φ)ᵀ = exists_positive_trace_ratio φᵀ from rfl, ← matrix_transform_mul_1, ← matrix_transform_mul_1, k]
    exact Matrix.ext fun _ _ => Rat.cast_mul _ _
theorem affine_lie_embedding_of_filtration (s : RationalLieEmbedding D l H φ z) (k : φᵀ * scaled_mul_mem_filtration D.L ℚ * φ = q • scaled_mul_mem_filtration H.L ℚ) : AffineLieEmbedding H D (exists_positive_trace_ratio φ) z q :=
  affine_lie_embedding_of_similitude s.hom.2.1 (fun x => (s.hom.2.2 x).1) (fun x => (s.hom.2.2 x).2) (fun y m => (s.prime_degree_bounds_map_cast_int_matrix.subset ⟨y, m, rfl⟩).1) k
theorem scaling_factor_pos (s : RationalLieEmbedding D l H φ z) (k : φᵀ * scaled_mul_mem_filtration D.L ℚ * φ = q • scaled_mul_mem_filtration H.L ℚ) : 0 < q := by
  obtain ⟨q', p, k'⟩ := s.scaled_mul_mem_filtration
  have : NeZero H.n := ⟨(Int_101.valuation_eq_uniformizer_pow_2 s.hom.1).ne'⟩
  rwa [smul_left_injective ℚ (fun e => killing_det_ne_zero (R := ℚ) H.mem (by rw [e, det_zero])) (k.symm.trans k')]
theorem exists_prime_le_of_derivative_det_not_mem (split_frame_polynomial_bound : differential_integrality_property) (s : valuative_differential_condition H) (r : φ.rank = H.n) (a : ∀ x, φ * ad H.L ℚ x = ad D.L ℚ (φ *ᵥ x) * φ) (m : γ ∈ D.norm_kronecker_eq_mul 3)
    (e : pairing_condition_of_abs_det_le γ * φ = φ * pairing_condition_of_abs_det_le γ') (p : ∀ y ∈ H.X, arithmeticAction_1 γ' y ∈ H.X) : exists_congruent_lift_of_small_coordinates ℝ γ' ∈ BoundedCentralizerWitness H := by
  obtain ⟨ψ, i⟩ := exists_analytic_local_left_inverse r
  have c : ∀ A B : transform_compatible H.n ℚ, φ * A = φ * B → A = B := fun A B k => by
    rw [← one_mul A, ← i, Matrix.mul_assoc, k, ← Matrix.mul_assoc, i, one_mul]
  obtain ⟨B, hB⟩ := prime_power_modulus_comparison m
  refine integral_matrix_cast_eq γ' ▸ split_frame_polynomial_bound H (pairing_condition_of_abs_det_le γ') 1 s ⟨Int_101.exists_adjoin_coeffs_of_valuation_cover.2 (.of_mul_eq_one _ (lift_mul_inv_and_inv_mul γ').1), rfl, fun x => c _ _ ?_, fun y k => (congrArg (· *ᵥ y)
    (integral_matrix_cast_eq γ')).symm ▸ p y k⟩ (by decide) ?_
  · rw [← intertwine_mul e (a x).symm, ← intertwine_mul (a _).symm e, ← intertwine_mul_vec e]
    exact congrArg (· * φ) (mul_ad_eq_ad_mul (((canonical_heights D 3).1 γ).1 m).1 _)
  · refine ⟨B.charpoly, B.charpoly_monic, c _ _ ?_⟩
    have k : ∀ P : Polynomial ℤ, Polynomial.aeval (B.map (Int.castRingHom ℚ)) P * φ =
        φ * Polynomial.aeval ((((1 : ℕ) : ℚ) / 3) • (pairing_condition_of_abs_det_le γ' - 1)) P := fun P => by
      induction P using Polynomial.induction_on with
      | C a => rw [Polynomial.aeval_C, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
          Matrix.smul_mul, intertwines_one, Matrix.mul_smul]
      | add _ _ u v => rw [map_add, map_add, intertwines_add u v]
      | monomial _ _ u =>
        rw [pow_succ, ← mul_assoc, map_mul, map_mul _ (_ * _), Polynomial.aeval_X, Polynomial.aeval_X]
        refine intertwine_mul u ((congrArg (· * φ) (Matrix.ext fun i j => ?_)).trans (intertwine_smul _ (intertwining_sub e intertwines_one)))
        simp [pairing_condition_of_abs_det_le, hB, one_apply, -zsmul_eq_mul]
    refine (k _).symm.trans ?_
    rw [show B.map _ = (Int.castRingHom ℚ).mapMatrix.toIntAlgHom B from rfl, Polynomial.aeval_algHom_apply, aeval_self_charpoly]
    simp
theorem lift_intertwining_and_commutation (s : RationalLieEmbedding D l H φ z) (m : γ ∈ D.norm_kronecker_eq_mul 3) (e : pairing_condition_of_abs_det_le γ * φ = φ * pairing_condition_of_abs_det_le γ') (f : pairing_condition_of_abs_det_le γ * l = l * pairing_condition_of_abs_det_le γ) {y : complex_coordinate_condition H.n ℝ} (hy : y ∈ H.X) :
    (exists_congruent_lift_of_small_coordinates ℝ γ * exists_positive_trace_ratio φ = exists_positive_trace_ratio φ * exists_congruent_lift_of_small_coordinates ℝ γ' ∧ exists_congruent_lift_of_small_coordinates ℝ γ *ᵥ z = z) ∧ arithmeticAction_1 γ' y ∈ H.X := by
  obtain ⟨q, -, k⟩ := s.scaled_mul_mem_filtration
  have h := affine_lie_embedding_of_filtration s k
  have a := (((canonical_heights D 3).1 γ).1 m).1
  have e' : exists_congruent_lift_of_small_coordinates ℝ γ * exists_positive_trace_ratio φ = exists_positive_trace_ratio φ * exists_congruent_lift_of_small_coordinates ℝ γ' := by rw [← integral_matrix_cast_eq, ← integral_matrix_cast_eq, ← matrix_transform_mul_1, e, matrix_transform_mul_1]
  have f' : exists_positive_trace_ratio l * exists_congruent_lift_of_small_coordinates ℝ γ = exists_congruent_lift_of_small_coordinates ℝ γ * exists_positive_trace_ratio l := by rw [← integral_matrix_cast_eq, ← matrix_transform_mul_1, ← f, matrix_transform_mul_1]
  obtain ⟨x, hx, t⟩ := s.prime_degree_bounds_map_cast_int_matrix.superset (show exists_congruent_lift_of_small_coordinates ℝ γ *ᵥ (exists_positive_trace_ratio φ *ᵥ y + z) ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l) from ⟨(lift_satisfies_family_condition a).2 _ (h.mem y hy),
    (intertwine_mul_vec f' _).trans (congrArg _ (s.prime_degree_bounds_map_cast_int_matrix.subset ⟨y, hy, rfl⟩).2)⟩)
  replace t : exists_positive_trace_ratio φ *ᵥ (x - exists_congruent_lift_of_small_coordinates ℝ γ' *ᵥ y) = exists_congruent_lift_of_small_coordinates ℝ γ *ᵥ z - z := by
    rw [mulVec_sub, ← intertwine_mul_vec e', sub_eq_sub_iff_add_eq_add, ← mulVec_add, add_comm z]; exact t
  have u : x - exists_congruent_lift_of_small_coordinates ℝ γ' *ᵥ y = 0 := eq_zero_of_ad_eq_zero H.mem (homogeneous_relation_matrix fun v => h.inj (by
    rw [← intertwine_mul_vec (h.hom _), t, ad_sub_1, sub_mulVec, mulVec_mulVec v (ad _ _ z), h.prime_dvd_of_deriv_eq_zero_of_residue_eq_zero, ← one_mulVec v, ← (lift_mul_inv_and_inv_mul γ').1, ← mulVec_mulVec,
      ← intertwine_mul_vec e', intertwine_mul_vec (mul_ad_eq_ad_mul a z).symm, mulVec_mulVec _ (ad _ _ z), h.prime_dvd_of_deriv_eq_zero_of_residue_eq_zero]
    simp))
  rw [u, mulVec_zero] at t
  exact ⟨⟨e', sub_eq_zero.1 t.symm⟩, (sub_eq_zero.1 u ▸ hx :)⟩
theorem up (k : zilber_pink_height_conjecture) (s : RationalLieEmbedding D l H φ z) (i : D.OrderedFamilyIso D l) (opposite_eigenvalues_mul_eq_one : l * l = 1) {f : complex_coordinate_condition H.n ℝ → ℂ} (a : H.DifferentiablePointGerm f) :
    ∃ F, D.DifferentiablePointGerm F ∧ ∀ y ∈ H.X, f y = F (aeval_eq_zero_iff_of_prime_relation φ y + z) := by
  obtain ⟨q, -, t⟩ := s.scaled_mul_mem_filtration
  have h := affine_lie_embedding_of_filtration s t
  obtain ⟨ψ, e⟩ := exists_analytic_local_left_inverse s.hom.2.1
  obtain ⟨F, p, r⟩ := a
  have frame_residual := s.prime_degree_bounds_map_cast_int_matrix.subset ⟨_, exists_bounded_polynomial_coefficients, rfl⟩
  have I : Is D.L D.L (exists_positive_trace_ratio l) (exists_positive_trace_ratio l) := ⟨by rw [← matrix_transform_mul_1, opposite_eigenvalues_mul_eq_one, trace_ratio_one], hom_intertwines_ad i.2.2⟩
  have c : ∀ x, D.co (exists_positive_trace_ratio φ *ᵥ H.y₀ + z) (exists_positive_trace_ratio l *ᵥ x) = (exists_positive_trace_ratio l).map ofReal *ᵥ D.co (exists_positive_trace_ratio φ *ᵥ H.y₀ + z) x := fun x =>
    (congrArg (D.co · _) frame_residual.2).symm.trans (I.co _ x)
  have b : ∀ y ∈ H.X, (exists_positive_trace_ratio ψ).map ofReal *ᵥ D.co (exists_positive_trace_ratio φ *ᵥ H.y₀ + z) (exists_positive_trace_ratio φ *ᵥ y + z) = H.co H.y₀ y := fun y m => by
    rw [h.co exists_bounded_polynomial_coefficients m, mulVec_mulVec, ← of_real_matrix_mul_1, ← matrix_transform_mul_1, e, trace_ratio_one]; simp
  let T := ((exists_positive_trace_ratio ψ).map ofReal).mulVecLin ∘ₗ ((2 : ℂ)⁻¹ • (LinearMap.id + ((exists_positive_trace_ratio l).map ofReal).mulVecLin))
  refine ⟨_, ((k D _ frame_residual.1).1 _).2 ⟨F ∘ T, p.comp (LinearMap.toContinuousLinearMap T).differentiableOn ?_, fun _ _ => rfl⟩,
    fun y m => (r y m).trans (congrArg F ((b y m).symm.trans (congrArg _ ?_)))⟩
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨w, hw, o⟩ := R.maps_ball_of_dense_sphere frame_residual.1 ⟨x, hx, rfl⟩ ⟨_, i.2.2.2 x hx, c x⟩ (a := 2⁻¹) (b := 2⁻¹) (by norm_num) (by norm_num) (by norm_num)
    replace o : D.co (exists_positive_trace_ratio φ *ᵥ H.y₀ + z) w = (2 : ℂ)⁻¹ • (D.co (exists_positive_trace_ratio φ *ᵥ H.y₀ + z) x + (exists_positive_trace_ratio l).map ofReal *ᵥ D.co (exists_positive_trace_ratio φ *ᵥ H.y₀ + z) x) :=
      o.trans (funext fun i => by simp [mul_add]; rfl)
    obtain ⟨y, m, rfl⟩ := s.prime_degree_bounds_map_cast_int_matrix.superset ⟨hw, R.coordinates_injective frame_residual.1 (i.2.2.2 w hw) hw ((c w).trans ((by
      rw [o, mulVec_smul, mulVec_add, mulVec_mulVec, I.aeval_tower_eq_eval_map, one_mulVec, add_comm] : _ = D.co (exists_positive_trace_ratio φ *ᵥ H.y₀ + z) w)))⟩
    exact ⟨y, m, (b y m).symm.trans (congrArg _ o)⟩
  · have := c (exists_positive_trace_ratio φ *ᵥ y + z)
    rw [show exists_positive_trace_ratio l *ᵥ (exists_positive_trace_ratio φ *ᵥ y + z) = exists_positive_trace_ratio φ *ᵥ y + z from (s.prime_degree_bounds_map_cast_int_matrix.subset ⟨y, m, rfl⟩).2] at this
    change _ = (2 : ℂ)⁻¹ • (D.co (exists_positive_trace_ratio φ *ᵥ H.y₀ + z) (exists_positive_trace_ratio φ *ᵥ y + z) + _ *ᵥ D.co (exists_positive_trace_ratio φ *ᵥ H.y₀ + z) (exists_positive_trace_ratio φ *ᵥ y + z))
    rw [← this]; module
theorem exp_smul_mem_of_tendsto (cn : smooth_continuity_condition_2) (k : zilber_pink_height_conjecture) (split_frame_polynomial_bound : differential_integrality_property) : integral_differential_hypothesis_1 := fun n q => by
  refine ⟨q.den * n.factorial, max 1 q.num.natAbs * n.factorial, by positivity, by positivity, fun D H l φ z exi_145 _ i opposite_eigenvalues_mul_eq_one s t => ?_⟩
  have h := affine_lie_embedding_of_filtration s t
  have q0 := Rat.num_pos.2 (scaling_factor_pos s t)
  have norm_bound_operator_action : (q.den : ℝ) * q = (max 1 q.num.natAbs : ℕ) := by
    rw [max_eq_right (Int.natAbs_pos.2 q0.ne'), Nat.cast_natAbs, abs_of_pos q0]
    exact_mod_cast q.den_mul_eq_num
  obtain ⟨u, u1, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero⟩ := exists_affine_pullback_unit_bound h cn k
  refine ⟨fun f => ⟨up k s i opposite_eigenvalues_mul_eq_one, fun ⟨F, a, b⟩ => (h.integral_of_derivation_valuation_bounds k a).imp fun G c => ⟨c.1, fun y m => (b y m).trans (c.2 y m)⟩⟩,
    u ^ (q.den * n.factorial), pow_mem (S := analytic_on_complex_ball.P.intertwining_condition H) u1 _, analytic_on_complex_ball.P.mem_of_eq_on_domain (pow_mem (S := analytic_on_complex_ball.P.intertwining_condition H) mem_subfield_of_algebraic_sequence _)
      fun y _ => (inv_pow _ _).symm, fun y m => ⟨?_, fun γ g γ' e f => ?_⟩⟩
  · rw [pow_mul (sum_100 H y), ← h.norm_leading_coeff_mul_le.sum_100 cn rfl norm_bound_operator_action m, ← pow_mul, Pi.pow_apply, norm_pow, pow_right_comm, ← mul_pow, (triple_sub_one_mul_eq_zero y m).2.1]
    rfl
  have a := lift_satisfies_family_condition (((canonical_heights D 3).1 γ).1 g).1
  have b := lift_intertwining_and_commutation s g e f m
  have c := (triple_sub_one_mul_eq_zero y m).2.2 _ (arithmeticAction_1 γ' y) (Z.PolynomialDifferentials_2.product_automorphism_of_real_1 a.1) (mul_vec_affine_eq b.1 y ▸ Z.PolynomialDifferentials_2.real_pair_transform_of_mul_vec a (h.mem y m))
  have d := exists_galois_equivariant_injection (D := analytic_on_complex_ball.P.norm_leading_coeff_mul_le (h.mem _ exists_bounded_polynomial_coefficients)) h.norm_leading_coeff_mul_le cn rfl norm_bound_operator_action (mem_level_of_point _ g)
    (exists_prime_le_of_derivative_det_not_mem split_frame_polynomial_bound s.hom.1 s.hom.2.1 (fun x => (s.hom.2.2 x).1) g e fun y m => (lift_intertwining_and_commutation s g e f m).2) b.1 exi_145 m
  rw [local_parameter_eq_complexification, local_parameter_eq_complexification, Pi.pow_apply, Pi.pow_apply, ← mul_pow]
  exact (congrArg (· ^ _) c).trans ((mul_pow _ _ _).trans (congrArg (· * _) d))
end finite_scale_index.is_adjoint_weight_basis.analytic_line_restriction
