import P.AlgebraicIndependentOfAdjoinEqTop_M79938
import P.MatrixSubmoduleBoundCombined_M95602

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.fib_100.InvariantSubmodule
open Matrix finite_scale_index.L finite_scale_index.IsHypersurfacePresentation finite_scale_index.fib_100.bounded_integral_flat_relation
open finite_scale_index.local_approximation_bound (int_mul_vec_cast_rat bilinear_form_eq_trace)
open SiegelGeometry (real_matrix_of_int)
open SiegelGeometry.finite_place_chordal_distance_properties.T (real_matrix_of_int_mul_3 exi_114 exists_idempotent_of_prime_components count_1)
variable {n : ℕ} {D : IsHypersurfacePresentation} {U W : RootCorootAxioms D.n} {x y w z : complex_coordinate_condition D.n ℝ} {N : ℕ} {v : transform_compatible D.n ℤ} {t : complex_coordinate_condition D.n ℤ} {γ : matrix_transformation_group D.n}

theorem trace_real_matrix_of_int (A : transform_compatible n ℤ) : (real_matrix_of_int A).trace = (A.trace : ℤ) := by simp [trace, real_matrix_of_int]
theorem finite_span_pow_mul_and_finrank_le {A B : transform_compatible n ℤ} {a b : ℝ} (h : ∀ i j, |(A i j : ℝ)| ≤ a) (k : ∀ i j, |(B i j : ℝ)| ≤ b) (i j : Fin n) :
    |((A * B) i j : ℝ)| ≤ Fintype.card (Fin n) * (a * b) := MatrixSubmoduleGeometry.Z.abs_sum_smul_matrix_apply_le (h i) fun l => k l j
theorem auxiliary_polynomial_substitution_1 (h : y ∈ D.X) : (D.exists_exponential_summability y)ᵀ = D.exists_exponential_summability y := (local_approximation_bound.matrix_pos_def_of_mem h).1
theorem polynomial_sum_range_bound (s1 : SiegelGeometry.coordinate_degree_condition) (mul_vec_eq_zero_of_det_ne_zero : SiegelGeometry.TypeARootRelations) (det_102 : SiegelGeometry.obs_100) : series_evaluation_algebra := fun D P P' c hc => by
  obtain ⟨C, H⟩ := exi_114 (κ := Fin D.n) s1 mul_vec_eq_zero_of_det_ne_zero det_102 hc
  obtain ⟨p, hp⟩ := Finite.exists_le fun q : Fin D.n × Fin D.n => |(P'.1 q.1 q.2 : ℝ)|
  obtain ⟨p', hp'⟩ := Finite.exists_le fun q : Fin D.n × Fin D.n => |(P⁻¹.1 q.1 q.2 : ℝ)|
  refine ⟨Fintype.card (Fin D.n) * (Fintype.card (Fin D.n) * (p * (C * 2)) * p'),
    fun x x' A B ν ⟨hx, χ, w⟩ ⟨hx', χ', w'⟩ e n0 t i j => ?_⟩
  have b := H _ _ χ χ' (P'⁻¹.1 * A * P.1) (P⁻¹.1 * B * P'.1) (2 * ν) w w' (by positivity) (by
    have c : ∀ (γ : matrix_transformation_group D.n) (Z : transform_compatible D.n ℝ), real_matrix_of_int γ.1 * (real_matrix_of_int γ⁻¹.1 * Z) = Z := fun γ Z => by
      rw [← mul_assoc, show real_matrix_of_int γ.1 * real_matrix_of_int γ⁻¹.1 = 1 from (lift_mul_inv_and_inv_mul γ).1, one_mul]
    change (real_matrix_of_int P.1)ᵀ * _ * real_matrix_of_int P.1 * _ = ((real_matrix_of_int P'.1)ᵀ * _ * real_matrix_of_int P'.1 * _)ᵀ
    simp only [real_matrix_of_int_mul_3, mul_assoc, c]
    simp only [transpose_mul, transpose_transpose, auxiliary_polynomial_substitution_1 hx', mul_assoc]
    rw [← mul_assoc (D.exists_exponential_summability x), ← e, mul_assoc]) (by
    rw [← real_matrix_of_int_mul_3, trace_real_matrix_of_int, ← mul_assoc, trace_mul_comm]
    simp only [← mul_assoc, Units.mul_inv, one_mul, Units.mul_inv_cancel_right]
    linarith)
  have := finite_span_pow_mul_and_finrank_le (B := P⁻¹.1) (finite_span_pow_mul_and_finrank_le (A := P'.1) (fun i j => hp (i, j)) b) (fun i j => hp' (i, j)) i j
  rw [show P'.1 * (P'⁻¹.1 * A * P.1) * P⁻¹.1 = A by
    simp only [← mul_assoc, Units.mul_inv, one_mul, Units.mul_inv_cancel_right]] at this
  exact this.trans_eq (by ring)

theorem all {W : Submodule ℝ (complex_coordinate_condition n ℝ)} (h : ∀ i, cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (Pi.single i 1)) ∈ W) (w : complex_coordinate_condition n ℝ) : w ∈ W := by
  rw [pi_eq_sum_univ' w]
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
  convert h i using 1
  funext j; simp only [cartier_operator_of_perfect_field, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero, Pi.single_apply]; split_ifs <;> simp
theorem sum_mul_vec_smul (v : transform_compatible n ℤ) (a : complex_coordinate_condition n ℤ) : real_matrix_of_int v *ᵥ cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a) = cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (v *ᵥ a)) := by
  funext i; simp [real_matrix_of_int, cartier_operator_of_perfect_field, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero, mulVec, dotProduct]
theorem homogeneous_gradient_estimate (h : ∀ i, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (v *ᵥ Pi.single i 1) ∈ W) (w : complex_coordinate_condition D.n ℝ) : real_matrix_of_int v *ᵥ w ∈ derivation_residue_set W :=
  all (W := (derivation_residue_set W).comap (real_matrix_of_int v).mulVecLin) (fun i => by
    rw [Submodule.mem_comap, mulVecLin_apply, sum_mul_vec_smul]; exact rational_cast_mem_real_span (h i)) w
theorem faithful_killing_representation (o : D.lie_subspace_compatible U y) (m : w ∈ derivation_residue_set U) (k : ∀ z ∈ derivation_residue_set U, w ⬝ᵥ scaled_mul_mem_filtration D.L ℝ *ᵥ z = 0) : w = 0 := by_contra fun ne => by
  have := (local_approximation_bound.matrix_pos_def_of_mem o.1).dotProduct_mulVec_pos ne
  rw [star_trivial, bilinear_form_eq_trace, k _ (local_approximation_bound.mul_vec_mem_residue_set o m), neg_zero] at this
  exact this.false
section
variable (p : D.HomogeneousMetricData U N v)
include p
theorem ad_sq_sub_two_i_smul_ad_eq_zero : (0 : ℝ) < N := Nat.cast_pos.2 p.1
theorem analytic_composition_bound (w : complex_coordinate_condition D.n ℝ) : real_matrix_of_int v *ᵥ w ∈ derivation_residue_set U := homogeneous_gradient_estimate (fun _ => (p.2 _).1) w
theorem ana_101 (w : complex_coordinate_condition D.n ℝ) (hz : z ∈ derivation_residue_set U) : (real_matrix_of_int v *ᵥ w) ⬝ᵥ scaled_mul_mem_filtration D.L ℝ *ᵥ z = N * (w ⬝ᵥ scaled_mul_mem_filtration D.L ℝ *ᵥ z) := by
  rw [eq_comm, ← sub_eq_zero, ← smul_eq_mul, ← smul_dotProduct, ← sub_dotProduct]
  refine all (W := LinearMap.ker ((dotProductBilin ℝ ℝ).flip (scaled_mul_mem_filtration D.L ℝ *ᵥ z) ∘ₗ ((N : ℝ) • LinearMap.id - (real_matrix_of_int v).mulVecLin)))
    (fun i => ?_) w
  change ((N : ℝ) • cartier_operator_of_perfect_field _ - real_matrix_of_int v *ᵥ _) ⬝ᵥ _ = 0
  rw [sum_mul_vec_smul, show ∀ a b : complex_coordinate_condition D.n ℚ, (N : ℝ) • cartier_operator_of_perfect_field a - cartier_operator_of_perfect_field b = cartier_operator_of_perfect_field ((N : ℚ) • a - b) from fun a b => funext fun i => by simp [cartier_operator_of_perfect_field]]
  exact local_approximation_bound.map_mem_of_generators_mem (dotProductBilin ℝ ℝ (cartier_operator_of_perfect_field ((N : ℚ) • prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (Pi.single i 1) - prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (v *ᵥ Pi.single i 1))) ∘ₗ (scaled_mul_mem_filtration D.L ℝ).mulVecLin) ⊥
    (fun b m => (Submodule.mem_bot ℝ).2 ((local_approximation_bound.real_cast_bilinear_form _ b).trans (by rw [(p.2 _).2 b m, Rat.cast_zero]))) hz
variable (o : D.lie_subspace_compatible U y)
include o
theorem projection_eq_of_bracket_eq_zero (m : w ∈ derivation_residue_set U) : real_matrix_of_int v *ᵥ w = (N : ℝ) • w := sub_eq_zero.1 (faithful_killing_representation o (sub_mem (analytic_composition_bound p w) (Submodule.smul_mem _ _ m))
  fun _ k => by rw [sub_dotProduct, ana_101 p w k, smul_dotProduct, smul_eq_mul, sub_self])
theorem transpose_mul_form_eq_form_mul : (real_matrix_of_int v)ᵀ * D.exists_exponential_summability y = D.exists_exponential_summability y * real_matrix_of_int v := exists_endomorphism_of_transcendence_basis fun a b => by
  have k : ∀ a b, N * (a ⬝ᵥ D.exists_exponential_summability y *ᵥ real_matrix_of_int v *ᵥ b) = (real_matrix_of_int v *ᵥ a) ⬝ᵥ D.exists_exponential_summability y *ᵥ real_matrix_of_int v *ᵥ b := fun a b => by
    rw [bilinear_form_eq_trace, bilinear_form_eq_trace, ana_101 p a (local_approximation_bound.mul_vec_mem_residue_set o (analytic_composition_bound p b)), mul_neg]
  have s : ∀ a b, a ⬝ᵥ D.exists_exponential_summability y *ᵥ b = b ⬝ᵥ D.exists_exponential_summability y *ᵥ a := fun a b => by
    rw [dotProduct_mulVec, ← mulVec_transpose, auxiliary_polynomial_substitution_1 o.1, dotProduct_comm]
  refine mul_left_cancel₀ (ad_sq_sub_two_i_smul_ad_eq_zero p).ne' ?_
  rw [← mulVec_mulVec, ← mulVec_mulVec, k, dotProduct_mulVec a, vecMul_transpose, s _ b, k, s]
theorem closed_pair_orbit_bound : (((v * v).trace : ℤ) : ℝ) ≤ (D.n * N ^ 2 + 1 : ℕ) := by
  have q : real_matrix_of_int v * real_matrix_of_int v = (N : ℝ) • real_matrix_of_int v := Matrix.ext_of_mulVec_single fun i => by
    rw [← mulVec_mulVec, projection_eq_of_bracket_eq_zero p o (analytic_composition_bound p _), smul_mulVec]
  have := exists_idempotent_of_prime_components (P := (N : ℝ)⁻¹ • real_matrix_of_int v) (by rw [smul_mul_assoc, mul_smul_comm, q, inv_smul_smul₀ (ad_sq_sub_two_i_smul_ad_eq_zero p).ne'])
  rw [trace_smul, smul_eq_mul, inv_mul_le_iff₀ (ad_sq_sub_two_i_smul_ad_eq_zero p), Fintype.card_fin] at this
  rw [← trace_real_matrix_of_int, real_matrix_of_int_mul_3, q, trace_smul, smul_eq_mul]
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left this (ad_sq_sub_two_i_smul_ad_eq_zero p).le]
theorem pow_le_restrict_scalars (h : ∀ i, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (v *ᵥ Pi.single i 1) ∈ W) : U ≤ W := fun _ m =>
  mem_residue_set_iff.1 (((derivation_residue_set W).smul_mem_iff (ad_sq_sub_two_i_smul_ad_eq_zero p).ne').1 (projection_eq_of_bracket_eq_zero p o (rational_cast_mem_real_span m) ▸ homogeneous_gradient_estimate h _))
end
theorem conjugate_commutation_criterion {s C : ℝ} {m : ℕ} (h : s ≤ C * m) : s ≤ (⌈C⌉₊ * m : ℕ) :=
  h.trans (Nat.cast_mul (α := ℝ) _ m ▸ mul_le_mul_of_nonneg_right (Nat.le_ceil C) m.cast_nonneg)
theorem exists_quadratic_lattice_bound (separating_coordinates_smul : unlikely_intersection_height_bound) (P : matrix_transformation_group D.n) {c : ℝ} (hc : 0 < c) : ∃ C : ℕ, ∀ U y N, D.CompatibleValuationFamily P c y → D.lie_subspace_compatible U y → D.subalgebra_compatibility U N →
    finite_index_span_condition U (C * N ^ 2) ∧ ∃ v, D.HomogeneousMetricData U N v ∧ ∀ i j, |(v i j : ℝ)| ≤ (C * N ^ 2 : ℕ) := by
  obtain ⟨C, H⟩ := separating_coordinates_smul D P c hc
  refine ⟨⌈C⌉₊, fun U y N r o d => ?_⟩
  obtain ⟨v, b, h⟩ := H U y N r o d
  have b' := fun i j => conjugate_commutation_criterion (m := N ^ 2) ((b i j).trans_eq (by rw [Nat.cast_pow]))
  refine ⟨pow_le_restrict_scalars ⟨d.1, h⟩ o fun i => Submodule.subset_span ⟨(h _).1, _, rfl, fun j => ?_⟩, v, ⟨d.1, h⟩, b'⟩
  rw [show (v *ᵥ Pi.single i 1) j = v j i by simp]
  exact_mod_cast b' j i

theorem exists_bounded_annihilating_polynomials (a : ComplexVectorPairData D U t x) : ad D.L ℝ x *ᵥ cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t) = 0 := a.2 _ a.1 (ad_mul_vec_self_1 _)
theorem complex_vector_pair_unique (polynomial_continuity_2 : F.polynomial_continuity_condition_17) (o : D.lie_subspace_compatible U y) (m : x ∈ D.analytic_sequence_of_auxiliary_hypotheses U y) (a : ComplexVectorPairData D U t x) (b : ComplexVectorPairData D U t y) : x = y := by
  let Z := U ⊓ Submodule.comap (ad D.L ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t)).mulVecLin ⊥
  have z : ∀ w ∈ Z, ad D.L ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t) *ᵥ w = 0 := fun _ => And.right
  have h : ∀ w ∈ Z, ad D.L ℝ y *ᵥ cartier_operator_of_perfect_field w = 0 := fun w k => b.2 w k.1 (by rw [ad_mul_vec_eq_neg_swap, z w k, neg_zero])
  have e := ((polynomial_continuity_2 D ⊥ y (local_approximation_bound.bot_lie_subspace_properties o.1)).2.1 Z ⟨o.1, fun u k w l => ⟨o.2.1 u k.1 w l.1, (exists_section_derivative_matrix _ _ _).trans (by
      rw [z u k, z w l, ad_zero_2, zero_mulVec, mulVec_zero, add_zero])⟩, fun w k => by rw [h w k]; exact zero_mem _⟩
    fun _ k => ⟨k.1, local_approximation_bound.derivation_residue_set_mono_1 bot_le k.2⟩).2 (Nat.div_le_div_right (Submodule.finrank_mono fun w k => by
      have := ad_sq_eq_neg o.1 k.2
      rw [show ad D.L ℝ y *ᵥ w = 0 from ad_mem_of_mem_derivation_residue (W := ⊥) h w k.1, mulVec_zero, zero_eq_neg] at this
      exact this ▸ zero_mem _))
  refine sub_eq_zero.1 ((mul_vec_mem_of_generators (W := ⊥)).2 (fun w (k : w = 0) => k ▸ funext fun _ => Rat.cast_zero)
    (e.ge ⟨m.1, derivation_residue_inf.ge ⟨m.2, mem_residue_set_comap.2 ?_⟩⟩).2)
  rw [← ad_rat_cast_2, mulVec_sub, ad_mul_vec_eq_neg_swap _ x, ad_mul_vec_eq_neg_swap _ y, exists_bounded_annihilating_polynomials a, exists_bounded_annihilating_polynomials b, sub_self]
  exact zero_mem _
theorem vector_pair_action (h : real_matrix_condition D.L D.y₀ γ) (a : ComplexVectorPairData D U t x) : ComplexVectorPairData D (U.map (inv_height_bound_iff_mul_mem γ).mulVecLin) (γ.1 *ᵥ t) (arithmeticAction_1 γ x) := by
  refine ⟨⟨_, a.1, (int_mul_vec_cast_rat _ _).symm⟩, ?_⟩
  rintro _ ⟨b, m, rfl⟩ e
  rw [int_mul_vec_cast_rat] at e
  have e' : ad D.L ℝ x *ᵥ cartier_operator_of_perfect_field b = 0 := a.2 b m (by
    rw [← one_mulVec (ad D.L ℚ b *ᵥ _), ← (lift_mul_inv_and_inv_mul γ).2, ← mulVec_mulVec, (SurjectiveParabolicLieEndomorphism.exists_integral_commutator_expansion (mul_ad_eq_ad_mul h) b (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t)).trans e, mulVec_zero])
  rw [centralizes_rational_vector, mulVecLin_apply, local_approximation_bound.map_mul_vec_eq_mul_vec_map_1, local_approximation_bound.action_matrix_mul_vec]
  exact (SurjectiveParabolicLieEndomorphism.exists_integral_commutator_expansion (mul_ad_eq_ad_mul h) x (cartier_operator_of_perfect_field b)).symm.trans (by rw [e', mulVec_zero])
theorem form_matrix_transform (h : real_matrix_condition D.L D.y₀ γ) : (real_matrix_of_int γ.1)ᵀ * D.exists_exponential_summability (arithmeticAction_1 γ x) = D.exists_exponential_summability x * real_matrix_of_int γ⁻¹.1 := by
  change (exists_congruent_lift_of_small_coordinates ℝ γ)ᵀ * -(scaled_mul_mem_filtration D.L ℝ * affine_map_intertwines D.L (exists_congruent_lift_of_small_coordinates ℝ γ *ᵥ x)) = -(scaled_mul_mem_filtration D.L ℝ * affine_map_intertwines D.L x) * exists_congruent_lift_of_small_coordinates ℝ γ⁻¹
  rw [SurjectiveParabolicLieEndomorphism.affine_map_intertwines (mul_ad_eq_ad_mul h) (lift_mul_inv_and_inv_mul γ).1, mul_neg, neg_mul, ← mul_assoc, ← mul_assoc, ← mul_assoc, transpose_mul_form_mul_eq_1 h]
theorem ad_kernel_stable (h : ad D.L ℝ x *ᵥ cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t) = 0) : (real_matrix_of_int (ad D.L ℤ t))ᵀ * D.exists_exponential_summability x = D.exists_exponential_summability x * real_matrix_of_int (-ad D.L ℤ t) := by
  have c : Commute (ad D.L ℝ x) (ad D.L ℝ (cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t))) := sub_eq_zero.1 (by rw [← ad_mul_vec_eq_commutator, h, ad_zero_2])
  have e : real_matrix_of_int (ad D.L ℤ t) = ad D.L ℝ (cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t)) := by
    rw [ad_rat_cast_2, adjoint_int_cast]; exact Matrix.ext fun _ _ => (Rat.cast_intCast _).symm
  rw [show real_matrix_of_int (-ad D.L ℤ t) = -real_matrix_of_int (ad D.L ℤ t) from Matrix.ext fun _ _ => Int.cast_neg _, e, IsHypersurfacePresentation.exists_exponential_summability, neg_mul_neg, mul_neg,
    ← mul_assoc, transpose_ad_mul_eq_neg_mul_ad, neg_mul, neg_neg, mul_assoc, mul_assoc,
    ((Commute.one_left _).add_left ((c.pow_left 2).smul_left (2 : ℝ))).eq]

open Polynomial (C eval_add eval_mul eval_pow eval_C eval_X eval_ofNat eval_one)
theorem matrix_submodule_bound_combined (separating_coordinates_smul : unlikely_intersection_height_bound) (lv : F.CanonicalHeights_1) (count_le_succ_height_mul_pi : F.lie_trace_nondegeneracy) (polynomial_continuity_2 : F.polynomial_continuity_condition_17) (lie_normalizer_reduction_1 : F.lie_normalizer_reduction_2) (lie_compatible_arithmetic_action : F.continuous_polynomial_condition_36) (weighted_monomial_mem : tagged_matrix_inverse_separation_condition) (cont_diff_at_smul_fderiv_apply : stabilizer_lift_compatibility) (bs : series_evaluation_algebra) :
    AdjointGeneratingTriple := fun D P P' c hc => by
  obtain ⟨a, ha⟩ := cont_diff_at_smul_fderiv_apply D
  obtain ⟨C1, h1⟩ := exists_quadratic_lattice_bound separating_coordinates_smul P hc
  obtain ⟨card_common_zeros_le_of_not_dvd, h2⟩ := exists_quadratic_lattice_bound separating_coordinates_smul P' hc
  obtain ⟨vanishing_of_many_curve_points_2, h3⟩ := bs D P P' c hc
  obtain ⟨exists_small_kernel_vector_3, h4⟩ := bs D P' P' c hc
  obtain ⟨k, hk⟩ := exists_simple_lie_algebra_realization ((2 * (C card_common_zeros_le_of_not_dvd * .X ^ 2 + C ⌈exists_small_kernel_vector_3⌉₊ * (.X + 1) + C ⌈vanishing_of_many_curve_points_2⌉₊ * (C D.n * (((C C1 * .X ^ 2 + 2) ^ a + 2) ^ a) ^ 2 + 1)) + 1) ^
    Fintype.card (Fin 3 × Fin D.n × Fin D.n))
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat, eval_one] at hk
  refine ⟨k, fun y U X Y r inu_100 d => ?_⟩
  obtain ⟨-, -, ⟨u, hu, hz⟩, option_equiv_left_rename_some, -⟩ := count_le_succ_height_mul_pi D U y inu_100.1
  obtain ⟨N, nb, derivation_eq_on_transcendence_basis⟩ := (ha (D.exists_common_valuation_denominator U) _ ((ha U _ (h1 U y X r inu_100.1 d).1).2 ⊥ (show (⊥ : RootCorootAxioms D.n) ≤ _ from bot_le)).2).1 y option_equiv_left_rename_some
  obtain ⟨v, complex_coordinate_components⟩ := ((count_le_succ_height_mul_pi D _ y option_equiv_left_rename_some).2.1 N).1 derivation_eq_on_transcendence_basis
  obtain ⟨S, S1, paired_coordinate_locus_1⟩ := count_1 (card_common_zeros_le_of_not_dvd * X ^ 2 + ⌈exists_small_kernel_vector_3⌉₊ * (Y + 1) + ⌈vanishing_of_many_curve_points_2⌉₊ * (D.n * N ^ 2 + 1))
    (fun (d : Fin 3 × Fin D.n × Fin D.n → ℤ) (p : complex_coordinate_condition D.n ℝ) => ∃ V t, D.lie_subspace_compatible V p ∧ D.HomogeneousMetricData V X (of fun i j => d (0, i, j)) ∧
      ComplexVectorPairData D V t p ∧ ad D.L ℤ t = (of fun i j => d (1, i, j)) ∧ (N : ℝ) • p - real_matrix_of_int (of fun i j => d (2, i, j)) *ᵥ y ∈ derivation_residue_set V) (by
    rintro d p q ⟨V, t, a1, a2, a3, le_one_sub_inv_mul, iterate_two_pow_le_ack⟩ ⟨V', t', evr_100, blm_100, def_100, par_102, auxiliary_height_bound⟩
    obtain rfl := le_antisymm (pow_le_restrict_scalars a2 a1 fun _ => (blm_100.2 _).1) (pow_le_restrict_scalars blm_100 evr_100 fun _ => (a2.2 _).1)
    obtain rfl : t = t' := funext fun i => Int.cast_injective (α := ℚ) (congrFun (ad_injective_1 D.mem
      (by rw [adjoint_int_cast, adjoint_int_cast, le_one_sub_inv_mul, par_102] : ad D.L ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t) = ad D.L ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t'))) i)
    refine complex_vector_pair_unique polynomial_continuity_2 evr_100 ⟨a1.1, ((derivation_residue_set V).smul_mem_iff (ad_sq_sub_two_i_smul_ad_eq_zero complex_coordinate_components).ne').1 ?_⟩ a3 def_100
    simpa only [smul_sub, sub_sub_sub_cancel_right] using sub_mem iterate_two_pow_le_ack auxiliary_height_bound)
  refine ⟨S, S1.trans (le_trans ?_ (hk _)), fun t x m γ hγ pi hY r' => ?_⟩
  · have := X.le_add_right Y
    have := Y.le_add_left X
    have : N ≤ ((C1 * (X + Y) ^ 2 + 2) ^ a + 2) ^ a := nb.trans (by gcongr)
    gcongr
  have g := (((lv D 3).1 γ).1 hγ).1
  have h_loc_3758 := ((polynomial_continuity_2 D U y inu_100.1).1 x m).1
  have o' := (local_approximation_bound.trdeg_of_independent_coordinate_polynomials lv lie_compatible_arithmetic_action g h_loc_3758).1
  obtain ⟨-, v', h_loc_3365, evr_100⟩ := h2 _ _ X r' o' (local_approximation_bound.matrix_condition_map g d)
  have p' := vector_pair_action g pi
  have blm_100 := h4 _ _ _ _ (Y + 1 : ℕ) r' r' (ad_kernel_stable (exists_bounded_annihilating_polynomials p')) (by positivity) (by
    have : (γ.1 *ᵥ t) ⬝ᵥ scaled_mul_mem_filtration D.L ℤ *ᵥ γ.1 *ᵥ t = killing_pairing_ne_zero D t t := by
      conv_rhs => rw [killing_pairing_ne_zero, ← transpose_mul_form_mul_eq_1 g, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
      rfl
    rw [neg_mul, trace_neg, ← dot_killing_mul_vec_eq_trace_2, this]
    exact_mod_cast ((neg_le_abs _).trans hY).trans (Int.le_add_one le_rfl))
  have def_100 := h3 _ _ (γ.1 * v) (v * γ⁻¹.1) (D.n * N ^ 2 + 1 : ℕ) r r' (by
    rw [real_matrix_of_int_mul_3, real_matrix_of_int_mul_3, transpose_mul, mul_assoc, form_matrix_transform g, ← mul_assoc, transpose_mul_form_eq_form_mul complex_coordinate_components (count_le_succ_height_mul_pi D U x h_loc_3758).2.2.2.1, ← mul_assoc]
    refine congrArg (· * _) (exists_endomorphism_of_transcendence_basis fun a b => ?_)
    rw [← mulVec_mulVec, ← mulVec_mulVec, bilinear_form_eq_trace, bilinear_form_eq_trace, local_approximation_bound.affine_mul_vec_eq_of_residue option_equiv_left_rename_some m.2 (analytic_composition_bound complex_coordinate_components b)]) (by positivity) (by
    rw [mul_assoc, Units.inv_mul_cancel_left]
    exact closed_pair_orbit_bound complex_coordinate_components option_equiv_left_rename_some)
  refine paired_coordinate_locus_1 (fun q => ![v', ad D.L ℤ (γ.1 *ᵥ t), γ.1 * v] q.1 q.2.1 q.2.2) _ ?_ ⟨_, _, o', h_loc_3365, p', rfl, ?_⟩
  · rintro ⟨l, i, j⟩
    fin_cases l
    exacts [(evr_100 i j).trans (Nat.cast_le.2 (by omega)), (conjugate_commutation_criterion (blm_100 i j)).trans (Nat.cast_le.2 (by omega)),
      (conjugate_commutation_criterion (def_100 i j)).trans (Nat.cast_le.2 (by omega))]
  · have e := projection_eq_of_bracket_eq_zero complex_coordinate_components option_equiv_left_rename_some hz
    rw [mulVec_sub, faithful_killing_representation option_equiv_left_rename_some (analytic_composition_bound complex_coordinate_components u) fun z k => (ana_101 complex_coordinate_components u k).trans (mul_eq_zero_of_right _
      (((weighted_monomial_mem D).2 y inu_100.1.1).2.2 U ((lie_normalizer_reduction_1 D U y).2 inu_100).2.1 u hu z k)), sub_zero] at e
    change (N : ℝ) • real_matrix_of_int γ.1 *ᵥ x - real_matrix_of_int (γ.1 * v) *ᵥ y ∈ _
    rw [real_matrix_of_int_mul_3, ← mulVec_mulVec, ← mulVec_smul, ← mulVec_sub, e, ← smul_sub, ← sub_add]
    exact local_approximation_bound.mem_residue_set_map (Submodule.smul_mem _ _ (add_mem m.2 hu))

theorem valuation_bound_of_canonical_data {V : RootCorootAxioms D.n} (o : D.lie_subspace_compatible U x) (hy : y ∈ D.X) (hm : U ≤ D.subobject_of_weighted_submodule y) (m : x - y ∈ derivation_residue_set U) (a : D.SmallRangeSequence V x)
    (b : ∀ u ∈ V, ∀ u' ∈ V, ad D.L ℚ u *ᵥ u' ∈ D.subobject_of_weighted_submodule x) : D.SmallRangeSequence (U ⊔ V ⊓ transcendental_div_of_algebraic_independent D U U) y ∧
      ∀ u ∈ U ⊔ V ⊓ transcendental_div_of_algebraic_independent D U U, ∀ u' ∈ U ⊔ V ⊓ transcendental_div_of_algebraic_independent D U U, ad D.L ℚ u *ᵥ u' ∈ D.subobject_of_weighted_submodule y := by
  have key : ∀ W, U ≤ W → (∀ u ∈ V ⊓ transcendental_div_of_algebraic_independent D U U, ∀ u' ∈ V ⊓ transcendental_div_of_algebraic_independent D U U, ad D.L ℚ u *ᵥ u' ∈ W) →
      ∀ u ∈ U ⊔ V ⊓ transcendental_div_of_algebraic_independent D U U, ∀ u' ∈ U ⊔ V ⊓ transcendental_div_of_algebraic_independent D U U, ad D.L ℚ u *ᵥ u' ∈ W := fun W l k u p u' p' => by
    obtain ⟨c, hc, e, he, rfl⟩ := Submodule.mem_sup.1 p
    obtain ⟨c', hc', e', lie_bracket_eq_zero_of_ne, rfl⟩ := Submodule.mem_sup.1 p'
    rw [ad_add_3, add_mulVec, mulVec_add, mulVec_add, ad_mul_vec_eq_neg_swap e c']
    exact add_mem (l (add_mem (o.2.1 c hc c' hc') (mem_centralizer_bot_iff.1 lie_bracket_eq_zero_of_ne.2 c hc)))
      (add_mem (l (neg_mem (mem_centralizer_bot_iff.1 he.2 c' hc'))) (k e he e' lie_bracket_eq_zero_of_ne))
  refine ⟨⟨hy, key _ le_sup_left fun u p u' p' => Submodule.mem_sup_right ⟨a.2.1 u p.1 u' p'.1, mem_centralizer_bot_iff.2 fun c k => ?_⟩, ?_⟩,
    key _ hm fun u p u' p' => (sInf_le ⟨(small_range_sequence_of_det hy).2.1, ?_⟩ : D.subobject_of_weighted_submodule x ≤ D.subobject_of_weighted_submodule y) (b u p.1 u' p'.1)⟩
  · rw [exists_section_derivative_matrix, ad_mul_vec_eq_neg_swap u]
    exact add_mem (mem_centralizer_bot_iff.1 p'.2 _ (mem_centralizer_bot_iff.1 p.2 c k)) (neg_mem (mem_centralizer_bot_iff.1 p.2 _ (mem_centralizer_bot_iff.1 p'.2 c k)))
  · rw [← sub_sub_cancel x y]
    refine sub_mem (local_approximation_bound.derivation_residue_set_mono_1 le_sup_right (derivation_residue_inf.ge ⟨a.2.2, mem_real_span_of_rational_duals.2 fun φ => mem_centralizer_bot_iff.2 fun c k => ?_⟩))
      (local_approximation_bound.derivation_residue_set_mono_1 le_sup_left m)
    rw [ad_mul_vec_eq_neg_swap, ← linear_map_ad_mul_vec]
    exact neg_mem (mem_real_span_of_rational_duals.1 (o.2.2 c k) φ)
  · rw [← sub_add_cancel x y]
    exact add_mem (local_approximation_bound.derivation_residue_set_mono_1 hm m) (small_range_sequence_of_det hy).2.2

theorem polynomial_criterion_of_valuation_reduction (pow_100 : valuation_reduction_principle) (separating_coordinates_smul : unlikely_intersection_height_bound) (lv : F.CanonicalHeights_1) (polynomial_continuity_2 : F.polynomial_continuity_condition_17) (lie_compatible_arithmetic_action : F.continuous_polynomial_condition_36) (cont_diff_at_smul_fderiv_apply : stabilizer_lift_compatibility) (valuation_of_lie_reduction_1 : finite_prime_condition) : prime_local_pairing_lower_bounds := fun D => by
  obtain ⟨c, PP, hc, R⟩ := pow_100 D
  obtain ⟨a, ha⟩ := cont_diff_at_smul_fderiv_apply D
  choose C1 h1 using fun P : matrix_transformation_group D.n => exists_quadratic_lattice_bound separating_coordinates_smul P hc
  obtain ⟨k, hk⟩ := exists_simple_lie_algebra_realization ((((C (PP.sup C1) * .X ^ 2 + 2) ^ a + C (PP.sup C1) * .X ^ 2 + 2) ^ a + C (PP.sup C1) * .X ^ 2 + 2) ^ a)
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat] at hk
  refine ⟨k, fun U y x X N₁ o hm m d complex_of_rooted_direction_system => ?_⟩
  obtain ⟨γ, hγ, P, hP, r⟩ := R x m.1
  have g := (((lv D 3).1 γ).1 hγ).1
  have o' := (local_approximation_bound.trdeg_of_independent_coordinate_polynomials lv lie_compatible_arithmetic_action g ((polynomial_continuity_2 D U y o).1 x m).1).1
  have e := (lie_compatible_arithmetic_action D D _ U y ((lv D 1).2 γ g) o).2.2.2.1
  rw [local_approximation_bound.action_matrix_mul_vec] at e
  obtain ⟨V, a1, a2, d'⟩ := (((valuation_of_lie_reduction_1 D).2 x m.1).2 N₁ complex_of_rooted_direction_system).1 γ hγ
  obtain ⟨evr_100, blm_100⟩ := valuation_bound_of_canonical_data o' (local_approximation_bound.aeval_mem_valuation_subring_2 g o.1) (e ▸ Submodule.map_mono hm) ((local_approximation_bound.trdeg_of_independent_coordinate_polynomials lv lie_compatible_arithmetic_action g o).2.1.le ⟨x, m, rfl⟩).2 a1 a2
  have l := Finset.le_sup (f := C1) hP
  have s1 := mono (Y := PP.sup C1 * (X + N₁) ^ 2) (h1 P _ _ X r o' (local_approximation_bound.matrix_condition_map g d)).1 (by gcongr; omega)
  have s2 := mono (Y := PP.sup C1 * (X + N₁) ^ 2) (h1 P _ _ N₁ r (lie_compatible_of_small_range a1) d').1 (by gcongr; omega)
  obtain ⟨N, nb, exi_145⟩ := (ha _ _ (ana_100 (mono s1 (Nat.le_add_left _ _)) (mono ((ha _ _ (mono s2 (Nat.le_add_left _ _))).2 _
    (mono ((ha _ _ s1).2 _ s1).2 (Nat.le_add_right _ _))).1 (Nat.le_add_right _ _)))).1 _ (lie_compatible_of_small_range evr_100)
  have := (((valuation_of_lie_reduction_1 D).2 _ evr_100.1).2 N ⟨_, evr_100, blm_100, exi_145⟩).1 γ⁻¹ (inv_mem hγ)
  rw [← local_approximation_bound.matrix_mul_action_eq_comp_apply, inv_mul_cancel, local_approximation_bound.one_matrix_action] at this
  exact ⟨N, this, nb.trans (hk _)⟩

end finite_scale_index.fib_100.InvariantSubmodule
