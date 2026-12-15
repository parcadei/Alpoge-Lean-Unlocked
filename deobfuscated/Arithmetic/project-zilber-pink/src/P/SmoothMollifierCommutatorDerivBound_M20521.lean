import P.PairedRepresentationBounds_M39760

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.ClosedProjectiveEmbedding.AnalyticLinearMaps
open Matrix Complex BinaryPolynomial_1 finite_scale_index.L
open SiegelGeometry (upper_half_plane_relation WittCoordinateLift power_series_order_ideal complex_of_rooted_direction_system finite_type_of_open_fiber_point exi_130)
open Lie (exists_integral_commutator_expansion)

section
variable {K A : Type} [Field K] [CharZero K] [Ring A] [Algebra K A] {J X Y E : A}
theorem complex_cancellation (j : J * J = -1) (h : J * X - X * J = (2 : K) • Y) : J * (X + (J * Y - Y * J)) = X * J := by
  refine smul_right_injective A (two_ne_zero (α := K)) ?_
  simp only [two_smul] at h ⊢
  linear_combination (norm := noncomm_ring) -(J * J * h) + J * h * J + j * (J * X) - 2 * (j * (X * J)) + (J * X) * j
theorem negative_seventh_ratio_identity (j : J * J = -1) {s : K} (s0 : s ≠ 0) (h : J * E - E * J = s • E) : E ^ 2 = 0 := by
  have a : J * E + E * J = 0 := by
    refine (smul_eq_zero_iff_right s0).1 ?_
    rw [smul_add, ← mul_smul_comm, ← smul_mul_assoc, ← h]
    linear_combination (norm := noncomm_ring) j * E - E * j
  refine (smul_eq_zero_iff_right (mul_ne_zero two_ne_zero s0)).1 ?_
  have b : s • E ^ 2 = E * (J * E - E * J) := by rw [h, pow_two, mul_smul_comm]
  have c : s • E ^ 2 = (J * E - E * J) * E := by rw [h, pow_two, smul_mul_assoc]
  rw [mul_smul, two_smul]
  linear_combination (norm := noncomm_ring) b + c + a * E - E * a
end

variable {D : IsHypersurfacePresentation} {g g' : ℕ} {y : complex_coordinate_condition D.n ℝ} {U : RootCorootAxioms D.n} {ρ : complex_coordinate_condition D.n ℚ →ₗ[ℚ] upper_half_plane_relation g ℚ} {τ : WittCoordinateLift g} {i : upper_half_plane_relation g ℚ}
section
variable {K : Type} [Field K] [CharZero K]
theorem cast_mem_coordinate_span {x : complex_coordinate_condition D.n ℚ} (h : x ∈ U) : (fun j => (x j : K)) ∈ coordinate_subspace_1 U K := Submodule.subset_span ⟨x, h, rfl⟩
theorem matrix_image_mem_of_span {W : Submodule K (upper_half_plane_relation g K)} (h : ∀ x ∈ U, skew_adjoint_of_hermitian_contraction K (ρ x) ∈ W) : ∀ x ∈ coordinate_subspace_1 U K, matrix_lattice_of_coprime_level ρ K x ∈ W :=
  (Submodule.span_le (p := W.comap (matrix_lattice_of_coprime_level ρ K))).2 (by
    rintro _ ⟨x, a, rfl⟩
    show matrix_lattice_of_coprime_level ρ K _ ∈ W
    rw [matrix_extension_rat_cast]; exact h x a)
theorem matrix_lattice_mem_adjoin : ∀ x ∈ coordinate_subspace_1 U K, matrix_lattice_of_coprime_level ρ K x ∈ Algebra.adjoin K (skew_adjoint_of_hermitian_contraction K '' insert i (ρ '' U)) :=
  matrix_image_mem_of_span (W := (Algebra.adjoin K (skew_adjoint_of_hermitian_contraction K '' insert i (ρ '' U))).toSubmodule) fun x m =>
    Algebra.subset_adjoin ⟨_, .inr ⟨x, m, rfl⟩, rfl⟩
theorem gen_mono_of_span_le : Algebra.adjoin K (skew_adjoint_of_hermitian_contraction K '' insert i (ρ '' U)) ≤ extend_rational_matrix_algebra K (local_transform_compatibility U ρ i) :=
  Algebra.adjoin_mono (Set.image_mono Algebra.subset_adjoin)
theorem complex_span_eq_coordinate_subspace : exists_uniform_bound_of_small_sq_integral U = coordinate_subspace_1 U ℂ := by simp only [exists_uniform_bound_of_small_sq_integral, complex_coordinates_of_rat]
theorem cast_ad_mul_vec (x x' : complex_coordinate_condition D.n ℚ) :
    ad D.L K (fun j => (x j : K)) *ᵥ (fun j => (x' j : K)) = fun j => ((ad D.L ℚ x *ᵥ x') j : K) := by
  ext; simp [ad, mulVec, dotProduct, Matrix.sum_apply]
theorem lattice_map_mem_symplectic_group (h : Real D U ρ y τ) : ∀ x ∈ coordinate_subspace_1 U K, coefficient_bound_of_algebraic_independence (matrix_lattice_of_coprime_level ρ K x) = -matrix_lattice_of_coprime_level ρ K x := fun x a => by
  induction a using Submodule.span_induction with
  | mem x a =>
    obtain ⟨x, a, rfl⟩ := a
    rw [matrix_extension_rat_cast]
    exact (algebraic_independence_bound K _).symm.trans ((congrArg _ (place_specialization_iff_neg.1 (h.2.2.2.1 x a).1)).trans (map_neg _ _))
  | zero => simp [coefficient_bound_of_algebraic_independence]
  | add _ _ _ _ p q => rw [map_add, neg_add, ← p, ← q]; simp only [coefficient_bound_of_algebraic_independence, transpose_add, mul_add, add_mul]
  | smul c _ _ p => rw [map_smul, ← smul_neg, ← p]; simp only [coefficient_bound_of_algebraic_independence, transpose_smul, mul_smul_comm, smul_mul_assoc]
theorem matrix_rep_bracket (h : Real D U ρ y τ) : ∀ x ∈ coordinate_subspace_1 U K, ∀ z ∈ coordinate_subspace_1 U K,
    matrix_lattice_of_coprime_level ρ K (ad D.L K x *ᵥ z) = matrix_lattice_of_coprime_level ρ K x * matrix_lattice_of_coprime_level ρ K z - matrix_lattice_of_coprime_level ρ K z * matrix_lattice_of_coprime_level ρ K x := fun x a z b => by
  induction a using Submodule.span_induction with
  | mem x a =>
    obtain ⟨x, a, rfl⟩ := a
    induction b using Submodule.span_induction with
    | mem z b =>
      obtain ⟨z, b, rfl⟩ := b
      rw [cast_ad_mul_vec, matrix_extension_rat_cast, matrix_extension_rat_cast, matrix_extension_rat_cast, (h.2.2.2.1 x a).2 z b]
      exact (map_sub (skew_adjoint_of_hermitian_contraction K) _ _).trans (by rw [map_mul, map_mul]; rfl)
    | zero => simp
    | add _ _ _ _ p q => rw [mulVec_add, map_add, map_add, p, q]; noncomm_ring
    | smul c _ _ p => rw [mulVec_smul, map_smul, map_smul, p, smul_sub, mul_smul_comm, smul_mul_assoc]
  | zero => simp [ad_zero_2]
  | add _ _ _ _ p q => rw [ad_add_3, add_mulVec, map_add, map_add, p, q]; noncomm_ring
  | smul c _ _ p => rw [ad_smul_of_comm_ring, smul_mulVec, map_smul, map_smul, p, smul_sub, mul_smul_comm, smul_mul_assoc]
end

theorem smooth_mollifier_commutator_deriv_bound (h : Real D U ρ y τ) :
    ∀ x ∈ derivation_residue_set U, complex_of_rooted_direction_system τ * matrix_lattice_of_coprime_level ρ ℝ x - matrix_lattice_of_coprime_level ρ ℝ x * complex_of_rooted_direction_system τ = (2 : ℝ) • matrix_lattice_of_coprime_level ρ ℝ (ad D.L ℝ y *ᵥ x) := by
  obtain ⟨r, a, b⟩ := h.2.2.2.2
  have : r = matrix_lattice_of_coprime_level ρ ℝ := LinearMap.ext fun x =>
    (mul_vec_mem_of_generators (U := ⊤) (W := LinearMap.eqLocus r (matrix_lattice_of_coprime_level ρ ℝ))).2 (fun x _ => (a x).trans (rational_lattice_map_cast ρ x).symm) mem_derivation_residue_set_top
  exact this ▸ b

theorem exists_hermitian_lie_representation (l1 : SiegelGeometry.coefficientNorm_1) : matrix_commutator_eq_twice_ad_action := fun D g U ρ y τ h x a => ⟨by
  rw [affine_action_eq_add_double_ad, map_add, map_smul, ← smooth_mollifier_commutator_deriv_bound h _ (ad_mem_of_mem_derivation_residue h.1.1.2.2 x a), finite_type_of_open_fiber_point, neg_mul, neg_neg, mul_assoc,
    complex_cancellation ((l1 g).1 _ h.2.1).1 (smooth_mollifier_commutator_deriv_bound h x a), mul_neg, ← mul_assoc, transpose_mul_symplectic_form, lattice_map_mem_symplectic_group h x a]
  noncomm_ring, smooth_mollifier_commutator_deriv_bound h x a⟩

theorem complex_structure_commutator (h : Real D U ρ y τ) :
    ∀ x ∈ exists_uniform_bound_of_small_sq_integral U, complexify_matrix_1 (complex_of_rooted_direction_system τ) * matrix_lattice_of_coprime_level ρ ℂ x - matrix_lattice_of_coprime_level ρ ℂ x * complexify_matrix_1 (complex_of_rooted_direction_system τ) = (2 : ℂ) • matrix_lattice_of_coprime_level ρ ℂ (D.complex_structure_intertwine y *ᵥ x) := fun x a => by
  induction a using Submodule.span_induction with
  | mem x a =>
    obtain ⟨x, a, rfl⟩ := a
    have e := congrArg complexify_matrix_1 (smooth_mollifier_commutator_deriv_bound h _ (rational_cast_mem_real_span a))
    rw [map_sub, map_mul, map_mul, two_smul, map_add] at e
    rw [show D.complex_structure_intertwine y *ᵥ block_mem_lie_algebra_iff (cartier_operator_of_perfect_field x) = _ from (complexify_ad_mul_vec_1 _ _).symm, complex_matrix_lattice_eq_map_real, complex_matrix_lattice_eq_map_real, two_smul]
    exact e
  | zero => simp
  | add _ _ _ _ p q => rw [mulVec_add, map_add, map_add, smul_add, ← p, ← q]; noncomm_ring
  | smul c _ _ p => rw [mulVec_smul, map_smul, map_smul, smul_comm, ← p, smul_sub, mul_smul_comm, smul_mul_assoc]
theorem isolate_weight_component (h : y ∈ D.X) {x : complex_coordinate_condition D.n ℂ} (e : D.exi_101 y *ᵥ x = x ∨ D.pm y *ᵥ x = x) : ∃ s : ℂ, s ≠ 0 ∧ D.complex_structure_intertwine y *ᵥ x = s • x := by
  have h3 : D.complex_structure_intertwine y * D.complex_structure_intertwine y ^ 2 = -D.complex_structure_intertwine y := by
    have := congrArg complexify_matrix_1 (pt_mem_of_mem_chart h).1
    rw [map_pow, map_neg] at this
    rw [← pow_succ', IsHypersurfacePresentation.complex_structure_intertwine, ad_complexification]; exact this
  rcases e with e | e
  · refine ⟨I, I_ne_zero, ?_⟩
    have : D.complex_structure_intertwine y * D.exi_101 y = I • D.exi_101 y := by
      simp only [IsHypersurfacePresentation.exi_101, mul_neg, mul_smul_comm, mul_add, h3, ← pow_two]
      match_scalars
      · ring
      · linear_combination (2 : ℂ)⁻¹ * I_mul_I
    rw [← e, mulVec_mulVec, this, smul_mulVec]
  · refine ⟨-I, neg_ne_zero.2 I_ne_zero, ?_⟩
    have : D.complex_structure_intertwine y * D.pm y = -I • D.pm y := by
      simp only [IsHypersurfacePresentation.pm, mul_smul_comm, mul_sub, h3, ← pow_two]
      match_scalars
      · ring
      · linear_combination (2 : ℂ)⁻¹ * I_mul_I
    rw [← e, mulVec_mulVec, this, smul_mulVec]
theorem matrix_lattice_map (t : ℂ ≃+* ℂ) (x : complex_coordinate_condition D.n ℂ) : matrix_lattice_of_coprime_level ρ ℂ (t ∘ x) = t.mapMatrix (matrix_lattice_of_coprime_level ρ ℂ x) := by
  ext a b; simp [matrix_lattice_of_coprime_level, Fintype.linearCombination_apply, Matrix.sum_apply]
theorem exists_nonzero_specialization_factor (l1 : SiegelGeometry.coefficientNorm_1) (h : Real D U ρ y τ) {m : ℕ} (Φ : upper_half_plane_relation g ℂ →ₐ[ℂ] transform_compatible m ℂ) : is_subalgebra_orbit_image y U (Φ.toLinearMap ∘ₗ matrix_lattice_of_coprime_level ρ ℂ) :=
  fun x a => ⟨fun z b => by
    have := congrArg Φ (matrix_rep_bracket h x (complex_span_eq_coordinate_subspace.le a) z (complex_span_eq_coordinate_subspace.le b))
    rwa [map_sub, map_mul, map_mul] at this, fun e t => by
    obtain ⟨s, s0, e⟩ := isolate_weight_component h.1.1.1 e
    have c := complex_structure_commutator h x a
    rw [e, map_smul, smul_smul] at c
    have j : complexify_matrix_1 (complex_of_rooted_direction_system τ) * complexify_matrix_1 (complex_of_rooted_direction_system τ) = -1 := by rw [← map_mul, ((l1 g).1 _ h.2.1).1, map_neg, map_one]
    show Φ (matrix_lattice_of_coprime_level ρ ℂ _) ^ 2 = 0
    rw [matrix_lattice_map, ← map_pow, ← map_pow, negative_seventh_ratio_identity j (mul_ne_zero two_ne_zero s0) c, map_zero, map_zero]⟩

theorem generators_skew_adjoint (h : PeriodIsogenyData y U ρ τ i) : ∀ m ∈ insert i (ρ '' U), coefficient_bound_of_algebraic_independence m = -m := by
  rintro _ (rfl | ⟨x, a, rfl⟩)
  exacts [place_specialization_iff_neg.1 h.im.2.1, place_specialization_iff_neg.1 (h.re.2.2.2.1 x a).1]
theorem mem_radius_of_period_isogeny (h : PeriodIsogenyData y U ρ τ i) : i ∈ matrix_radius_condition U ρ i := by
  rintro _ (rfl | ⟨x, a, rfl⟩)
  exacts [rfl, (h.im.2.2 x a).symm]
end finite_scale_index.ClosedProjectiveEmbedding.AnalyticLinearMaps
