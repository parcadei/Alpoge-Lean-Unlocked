import P.BracketQuadraticFormLe_M43661

set_option autoImplicit false
noncomputable section
namespace ArithmeticMatrix
open Matrix Complex finite_scale_index finite_scale_index.L ArithmeticMatrix.S ArithmeticMatrix.L ArithmeticMatrix.ProjectionMatrix PeriodDomainRepresentation
open is_admissible_matrix (bounded_aeval_of_common_denominator algebraic_descent_of_valuation_tests toC rational_block_condition low)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def matrix_submodule_condition_4 : Prop := affine_embedding_principle fun _ D μ₀ g _ _ 𝔲 e => ∀ U : RootCorootAxioms _, ∀ μ₁ ∈ prime_quotient_substitution_relations D μ₀, (∀ x ∈ U, ∀ y ∈ U, ad D.L ℚ x *ᵥ y ∈ U) → D.u ≤ U →
  (∀ x ∈ U, ad D.L ℂ μ₁ *ᵥ derivation_valuation_bound_mono ℂ x ∈ is_admissible_matrix.rational_span ℂ (U : Set (complex_coordinate_condition _ ℚ))) → ∃ l, lie_subspace_compatible l (e.σ μ₁) ∧ is_admissible_matrix.bounded_doubled_coordinates g 𝔲 ≤ l.1 ∧
    analytic_sequence_of_auxiliary_hypotheses l (e.σ μ₁) = e.σ '' {μ ∈ prime_quotient_substitution_relations D μ₀ | μ - μ₁ ∈ is_admissible_matrix.rational_span ℂ (U : Set (complex_coordinate_condition _ ℚ))}

namespace BoundedLatticePairs
variable {n g r : ℕ} {D : ApproximateRootTranslations n} {μ₀ μ ν : complex_coordinate_condition n ℂ} {B : PeriodDomainRepresentation g} {𝔲 : is_admissible_matrix.Sub r} (e : TaggedMatrixPreservation D μ₀ r B 𝔲)
  {P : Matrix (Fin B.LieDirectSumDecomposition.n) (Fin n) ℚ} {U : RootCorootAxioms n}

def Z : RootCorootAxioms n where
  carrier := {x | ∀ j, e.ρ x *ᵥ low ℚ g j = 0}
  add_mem' p q j := by rw [map_add, add_mulVec, p j, q j, add_zero]
  zero_mem' j := by rw [map_zero, zero_mulVec]
  smul_mem' c x p j := by rw [map_smul, smul_mulVec, p j, smul_zero]

theorem bracket_mem_center (x y : complex_coordinate_condition n ℚ) : ad D.L ℚ x *ᵥ y ∈ Z e := fun j => by
  obtain ⟨-, c, p⟩ := (e.exists_integral_commutator_expansion x).1
  obtain ⟨-, c', q⟩ := (e.exists_integral_commutator_expansion y).1
  rw [(e.exists_integral_commutator_expansion x).2.2, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, p, q, mulVec_smul, mulVec_smul, p, q, smul_comm, sub_self]

theorem subspace_le_extension : D.u ≤ Z e := fun s h => by
  have := bracket_mem_center e D.w s
  rw [show ad D.L ℚ D.w *ᵥ s = ((2 : ℕ) : ℚ) • s from D.low h] at this
  exact ((Z e).smul_mem_iff (by norm_num)).1 this

theorem comparison_map_lie (φ : ℂ →ₗ[ℚ] ℚ) (μ : complex_coordinate_condition n ℂ) (x : complex_coordinate_condition n ℚ) : φ ∘ (ad D.L ℂ μ *ᵥ derivation_valuation_bound_mono ℂ x) = ad D.L ℚ (φ ∘ μ) *ᵥ x := by
  rw [← S.linear_map_ad_mul_vec]
  exact funext fun i => map_dot_product_rational φ _ x

variable (a : EmbeddingWeightHypotheses)
include a
theorem difference_mem_extension (m : μ ∈ prime_quotient_substitution_relations D μ₀) (m' : ν ∈ prime_quotient_substitution_relations D μ₀) : μ - ν ∈ exists_uniform_bound_of_small_sq_integral (Z e) := mem_cell_iff_scaled_bounds.2 fun φ j => by
  have k : ∀ μ ∈ prime_quotient_substitution_relations D μ₀, (2 * I) • complex_of_rooted_direction_system e.ρ μ *ᵥ low ℂ g j = -I • low ℂ g j := fun μ m => by
    obtain ⟨k, -, mul_106⟩ := (e.pt μ _).1 ⟨m, rfl⟩
    rw [← smul_mulVec, show (2 * I) • complex_of_rooted_direction_system e.ρ μ = _ from mul_106.symm]
    exact (((a.l.analytic_matrix_condition_20 g r _ k.1).2.1 _).2 rfl).2.2 j
  have h : complex_of_rooted_direction_system e.ρ (μ - ν) *ᵥ low ℂ g j = 0 := by
    rw [map_sub, sub_mulVec, smul_right_injective _ (show 2 * I ≠ 0 by simp) ((k μ m).trans (k ν m').symm), sub_self]
  rw [← linear_functional_matrix_extension]
  funext i
  have := congrArg φ (congrFun h i)
  simpa [low] using this

theorem split (m : μ ∈ prime_quotient_substitution_relations D μ₀) (s : ∀ x ∈ U, ad D.L ℂ μ *ᵥ derivation_valuation_bound_mono ℂ x ∈ exists_uniform_bound_of_small_sq_integral U) {d} (h : d ∈ U) (z : d ∈ Z e)
    (k : algebraic_descent_of_valuation_tests (e.ρ d) = 0) : ∃ d' ∈ U, e.ρ d' = 0 ∧ e.α *ᵥ d' = e.α *ᵥ d := by
  let N : RootCorootAxioms n :=
    { carrier := {w | ∀ x ∈ U, ad D.L ℚ w *ᵥ x ∈ U}
      add_mem' := fun p q x u => by rw [ad_add_3, add_mulVec]; exact add_mem (p x u) (q x u)
      zero_mem' := fun x u => by rw [ad_zero_2, zero_mulVec]; exact zero_mem _
      smul_mem' := fun c w p x u => by rw [ad_smul_of_comm_ring, smul_mulVec]; exact U.smul_mem c (p x u) }
  obtain ⟨w, tez_100, twm_100, v₀, S₀, analytic_tensor_entry⟩ := exp_coordinate_formula e a (U := N) ⟨m, (mem_cell_iff_scaled_bounds (U := N)).2 fun φ x u => comparison_map_lie φ μ x ▸ mem_cell_iff_scaled_bounds.1 (s x u) φ⟩
  obtain ⟨b, v, S, -, -, q⟩ := ((a.l.scalar_field_condition g r).2.1 ℚ (e.ρ d) 0).1 ⟨(e.exists_integral_commutator_expansion d).1.1, fun j => by rw [z j, neg_zero, zero_smul]⟩
  obtain rfl : b = 0 := (recover_common_denominator_parameter a 0 b v S).symm.trans (q ▸ k)
  have M := (a.l.scalar_field_condition g r).1 ℚ
  have st : ∀ (t : ℚ), ∀ x ∈ U, ∀ v S, e.ρ x = bounded_aeval_of_common_denominator 0 0 v S → ∃ y ∈ U, e.α *ᵥ y = e.α *ᵥ x ∧
      e.ρ y = bounded_aeval_of_common_denominator 0 0 (v + t • v) (S + t • (is_admissible_matrix.bilinear_operation_bound v₀ v + (2 : ℚ) • S)) := fun t x u v S q =>
    ⟨x + t • ad D.L ℚ w *ᵥ x, add_mem u (U.smul_mem t (tez_100 x u)), by simp only [mulVec_add, mulVec_smul, map_adjoint_mul_vec, twm_100, ad_zero_2]; simp, by
      rw [map_add, map_smul, (e.exists_integral_commutator_expansion w).2.2, q, analytic_tensor_entry, (M _ _ 0 _ _ _ _ _ _).2.2.2.2 (by simp [SiegelGeometry.PlaceSpecialization]) (by simp [SiegelGeometry.PlaceSpecialization]),
        (M _ _ _ _ _ _ _ _ _).1]; simp⟩
  obtain ⟨x, x1, deformed_anticommutator, cubic_parameter_bound⟩ := st (-1) _ h v S q
  obtain ⟨y, mixed_anticommutator_eq_scaled_delta, y2, h_le_4472⟩ := st (-2⁻¹) x x1 _ _ cubic_parameter_bound
  refine ⟨y, mixed_anticommutator_eq_scaled_delta, h_le_4472.trans (.trans ?_ ((M 0 0 (-1) 0 0 0 0 0 0).1.symm.trans (by simp))), y2.trans deformed_anticommutator⟩
  simp only [neg_smul, one_smul, add_neg_cancel, smul_zero, neg_zero, add_zero, mul_zero, show is_admissible_matrix.bilinear_operation_bound v₀ 0 = 0 by simp [is_admissible_matrix.bilinear_operation_bound], zero_add,
    inv_smul_smul₀ (two_ne_zero' ℚ)]

omit a in
theorem block_map_sub {m : ℕ} (x y : complex_coordinate_condition m ℝ) : block_mem_lie_algebra_iff (x - y) = block_mem_lie_algebra_iff x - block_mem_lie_algebra_iff y := funext fun i => ofReal_sub _ _

theorem lie_subspace_compatible_of_equivariance (p : ∀ x, B.ρ (P *ᵥ x) = algebraic_descent_of_valuation_tests (e.ρ x)) (s : ∀ x ∈ U, ∀ y ∈ U, ad D.L ℚ x *ᵥ y ∈ U) (m : μ ∈ prime_quotient_substitution_relations D μ₀)
    (t : ∀ x ∈ U, ad D.L ℂ μ *ᵥ derivation_valuation_bound_mono ℂ x ∈ exists_uniform_bound_of_small_sq_integral U) (z : U ≤ Z e) :
    lie_subspace_compatible (e.root_system_element U) (e.σ μ) ∧ analytic_sequence_of_auxiliary_hypotheses (e.root_system_element U) (e.σ μ) = e.σ '' {ν ∈ prime_quotient_substitution_relations D μ₀ | ν - μ ∈ exists_uniform_bound_of_small_sq_integral U} := by
  obtain ⟨k, shifted_commutator_sandwich_eq_zero, mul_106⟩ := factorization_mul_vec_eq e a p m
  have h1 : ∀ ν ∈ exists_uniform_bound_of_small_sq_integral U, complex_of_rooted_direction_system e.ρ ν ∈ is_admissible_matrix.exists_uniform_bound_of_small_sq_integral (e.root_system_element U).1 := fun ν u =>
    (is_admissible_matrix.exponential_coordinate_list.exists_finite_eval_expansion (U := (e.root_system_element U).1.toSubmodule)).2 fun φ => by
      rw [linear_functional_matrix_extension]; exact (mem_root_system_image_iff e s).2 ⟨_, mem_cell_iff_scaled_bounds.1 u φ, rfl⟩
  have h2 : ∀ ν ∈ exists_uniform_bound_of_small_sq_integral U, minpoly_eq_of_monic_irreducible ℂ (H e P) *ᵥ ν ∈ exists_uniform_bound_of_small_sq_integral (e.root_system_element U).2 := fun ν u => mem_cell_iff_scaled_bounds.2 fun φ => by
    rw [map_sum_mul_of_mem_subfield]; exact (root_system_element_snd e p).ge ⟨_, mem_cell_iff_scaled_bounds.1 u φ, rfl⟩
  have h3 : ∀ {x : B.P r}, x ∈ B.X r → B.image_kernel_factorizations x ∈ B.E.X := fun k => (B.prod_map_permuted_ratio.2.1 _ _).2 ⟨B.real_bound_of_theta_relations.2.2.2.2.1.mapsTo k.1.2, k.2⟩
  refine ⟨⟨⟨k.1, fun A h => let ⟨x, _, k⟩ := (mem_root_system_image_iff e s).1 h; k ▸ (e.exists_integral_commutator_expansion x).1, fun A h => ?_⟩, h3 k, ?_, fun x h => ?_⟩,
    Set.ext fun x => ⟨fun h => ?_, ?_⟩⟩
  · obtain ⟨x, u, rfl⟩ := (mem_root_system_image_iff e s).1 h
    rw [shifted_commutator_sandwich_eq_zero, smul_mul_assoc, mul_smul_comm, ← smul_sub, show toC (e.ρ x) = _ from (complexification_apply _ x).symm, ← representation_ad_eq_commutator_1]
    exact Submodule.smul_mem _ _ (h1 _ (t x u))
  · rw [root_system_element_snd e p]
    rintro _ ⟨x, u, rfl⟩ _ ⟨y, v, rfl⟩
    exact ⟨_, s x u y v, by simp only [mulVecLin_apply, mulVec_mulVec, projection_intertwines_ad_1 e a p]⟩
  · obtain ⟨x, u, rfl⟩ := (root_system_element_snd e p).le h
    rw [← LT.A.root_coordinate_mem, complexify_mul_vec_1, ← ad_complexification, mul_106, ad_smul_of_comm_ring, smul_mulVec, show block_mem_lie_algebra_iff (cartier_operator_of_perfect_field ((H e P).mulVecLin x)) = minpoly_eq_of_monic_irreducible ℂ (H e P) *ᵥ derivation_valuation_bound_mono ℂ x from
      (funext fun i => ofReal_ratCast _).trans (rational_cast_mul_vec _ x).symm, ← pairing_transform_mul_vec e a p]
    exact Submodule.smul_mem _ _ (h2 _ (t x u))
  · obtain ⟨u, u1, mem_subfield_of_algebraic_sequence⟩ := (Submodule.span_le (p := (exists_uniform_bound_of_small_sq_integral U).map (complex_of_rooted_direction_system e.ρ))).2 (by
      rintro _ ⟨A, k, rfl⟩
      obtain ⟨x, u, rfl⟩ := (mem_root_system_image_iff e s).1 k
      exact ⟨_, derivation_variable_mem_supported u, complexification_apply _ x⟩) ((is_admissible_matrix.exists_uniform_bound_of_small_sq_integral _).smul_mem (2 * I)⁻¹ h.1.2)
    obtain ⟨y, mixed_anticommutator_eq_scaled_delta, y2⟩ := mul_vec_mem_of_span _ (root_system_element_snd e p ▸ (exists_uniform_bound_of_small_sq_integral _).smul_mem I⁻¹ (LT.A.root_coordinate_mem.2 h.2.2))
    rw [eq_inv_smul_iff₀ (by simp), eq_comm] at mem_subfield_of_algebraic_sequence y2
    rw [sub_eq_iff_eq_add, shifted_commutator_sandwich_eq_zero, ← smul_add, ← map_add] at mem_subfield_of_algebraic_sequence
    rw [block_map_sub, sub_eq_iff_eq_add, mul_106, ← smul_add, mulVecLin_apply, ← mulVec_add] at y2
    replace y2 := (period_vector_identity e).1 y2
    obtain ⟨c, ⟨c1, c2⟩, curve_point_vanishing_of_fiber_hypotheses⟩ := linear_map_mem_of_span (U := U ⊓ LinearMap.ker P.mulVecLin)
      (V := ((exists_uniform_bound_of_small_sq_integral U ⊓ LinearMap.ker (complex_of_rooted_direction_system e.ρ)).map (minpoly_eq_of_monic_irreducible ℂ e.α).mulVecLin).comap (minpoly_eq_of_monic_irreducible ℂ e.α).mulVecLin)
      (fun d u => let ⟨d', b, c, q⟩ := split e a m t u.1 (z u.1) (by rw [← p, show P *ᵥ d = 0 from u.2, map_zero])
        ⟨_, ⟨derivation_variable_mem_supported b, (complexification_apply _ d').trans (c ▸ Matrix.map_zero _ Rat.cast_zero)⟩, (rational_cast_mul_vec _ d').trans (q ▸ (rational_cast_mul_vec _ d).symm)⟩)
      (mem_cell_iff_scaled_bounds.2 fun φ => ⟨mem_cell_iff_scaled_bounds.1 (sub_mem u1 mixed_anticommutator_eq_scaled_delta) φ, (map_sum_mul_of_mem_subfield φ P _).symm.trans (by
        rw [← add_sub_add_right_eq_sub u y μ, mulVec_sub,
          smul_right_injective _ I_ne_zero ((coordinate_product_eq_inf e a p h.1.1 mem_subfield_of_algebraic_sequence).symm.trans y2.1), sub_self]
        exact funext fun _ => φ.map_zero)⟩)
    have := (e.pt (u + μ - c) x).2 ⟨⟨h.1.1, ((B.prod_map_permuted_ratio.2.1 _ _).1 h.2.1).2⟩, y2.2.trans (congrArg _ (show _ = minpoly_eq_of_monic_irreducible ℂ e.α *ᵥ _ by
      rw [mulVec_sub, show minpoly_eq_of_monic_irreducible ℂ e.α *ᵥ c = minpoly_eq_of_monic_irreducible ℂ e.α *ᵥ _ from curve_point_vanishing_of_fiber_hypotheses, ← mulVec_sub]; congr 1; abel)),
      mem_subfield_of_algebraic_sequence.trans (congrArg _ (show _ = complex_of_rooted_direction_system e.ρ _ by rw [map_sub, show complex_of_rooted_direction_system e.ρ c = 0 from c2, sub_zero]))⟩
    exact ⟨_, ⟨this.1, by rw [show u + μ - c - μ = u - c by abel]; exact sub_mem u1 c1⟩, this.2.symm⟩
  · rintro ⟨ν, ⟨m', u⟩, rfl⟩
    obtain ⟨j, derivation_coordinate_eq_sum, deriv_eq_sub_base_value⟩ := factorization_mul_vec_eq e a p m'
    refine ⟨⟨j.1, ?_⟩, h3 j, ?_⟩
    · rw [derivation_coordinate_eq_sum, shifted_commutator_sandwich_eq_zero, ← smul_sub, ← map_sub]
      exact Submodule.smul_mem _ _ (h1 _ u)
    · rw [← LT.A.root_coordinate_mem, block_map_sub, deriv_eq_sub_base_value, mul_106, ← smul_sub, ← mulVec_sub]
      exact Submodule.smul_mem _ _ (h2 _ u)

theorem matrix_submodule_criterion_5 : matrix_submodule_condition_4 := fun n D μ₀ _ g r B 𝔲 e U μ m s u t => by
  obtain ⟨P, p⟩ := exists_rational_representation_matrix e a
  have s' : ∀ x ∈ U ⊓ Z e, ∀ y ∈ U ⊓ Z e, ad D.L ℚ x *ᵥ y ∈ U ⊓ Z e := fun x b y c => ⟨s x b.1 y c.1, bracket_mem_center e x y⟩
  obtain ⟨h1, h2⟩ := lie_subspace_compatible_of_equivariance e a p s' m (fun x b => mem_cell_iff_scaled_bounds.2 fun φ =>
    ⟨(mem_cell_iff_scaled_bounds (U := U)).1 (t x b.1) φ, by rw [comparison_map_lie]; exact bracket_mem_center e _ x⟩) inf_le_right
  refine ⟨_, h1, fun A h => ?_, h2.trans (congrArg _ (Set.ext fun ν => and_congr_right fun m' =>
    ⟨fun h => (mem_cell_iff_scaled_bounds (U := U)).2 fun φ => (mem_cell_iff_scaled_bounds.1 h φ).1,
      fun h => mem_cell_iff_scaled_bounds.2 fun φ => ⟨(mem_cell_iff_scaled_bounds (U := U)).1 h φ, mem_cell_iff_scaled_bounds.1 (difference_mem_extension e a m' m) φ⟩⟩))⟩
  obtain ⟨x, b, rfl⟩ := (e.auxiliary_polynomial_substitution_1.2 A).1 h
  exact (mem_root_system_image_iff e s').2 ⟨x, ⟨u b, subspace_le_extension e b⟩, rfl⟩
end BoundedLatticePairs
end ArithmeticMatrix
