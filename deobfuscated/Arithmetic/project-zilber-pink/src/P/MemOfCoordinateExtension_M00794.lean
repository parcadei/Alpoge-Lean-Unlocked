import P.ExistsIntegralCommutatorExpansion_M92669

set_option autoImplicit false
noncomputable section
namespace Sym_100.SymplecticSubspaces
open Matrix Complex differential_continuity_condition Finset Sym_100.B
open SiegelGeometry (WittCoordinateLift upper_half_plane_relation GermExpressionBound Lie power_series_order_ideal arithmeticAction_1 den is_compatible_complex_structure_1 exists_uniform_specialization_bounds exi_130 complex_of_rooted_direction_system toR exists_derivation_over_algebraic_extension SmallRangeSequence dyadic_quadratic_valuation_bound derivation_residue_set dist_le_of_approximates_linear PlaceSpecialization coefficientNorm_1 nondegenerate_matrix_conditions period_coordinate_list exponential_coordinate_list polynomial_continuity_condition_17 small_range_lie_subspace_laws root_pairing_trichotomy_2 finite_type_of_open_fiber_point lie_subspace_compatible analytic_sequence_of_auxiliary_hypotheses)
open finite_scale_index (IntegralLieBracket ad scaled_mul_mem_filtration homogeneous_system_of_integral_extension prime_quotient_substitution_relations mollify_support_and_fderiv DifferentialGeneratingSystem IntegralDifferentialBasis real_matrix_condition is_arithmetic_subgroup)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g n m : ℕ} {L : IntegralLieBracket n} {J₀ : Fin n → ℝ}

theorem trace_transpose_mul_pos_1 {κ : Type} [Fintype κ] [DecidableEq κ] {G A A' : Matrix κ κ ℝ} (p : G.PosDef) (e : Aᵀ * G = G * A')
    (n : A ≠ 0) : 0 < (A * A').trace := by
  have := (p.inv.transpose.kronecker p).dotProduct_mulVec_pos (x := A.vec) (by rwa [Ne, vec_eq_zero_iff])
  rwa [kronecker_mulVec_vec, star_trivial, vec_dotProduct_vec, transpose_transpose, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, e, trace_mul_comm, ← mul_assoc, ← mul_assoc, nonsing_inv_mul _ p.det_pos.ne'.isUnit, one_mul,
    trace_mul_comm] at this

theorem trace_conjugation_identity (l1 : coefficientNorm_1) {τ : WittCoordinateLift g} (h : τ ∈ exi_130 g) {A : upper_half_plane_relation g ℝ} (a : PlaceSpecialization A) (n : A ≠ 0) :
    0 < (A * (complex_of_rooted_direction_system τ * A * complex_of_rooted_direction_system τ)).trace := by
  obtain ⟨s, -, p, -⟩ := (l1 g).1 τ h
  refine trace_transpose_mul_pos_1 p ?_ n
  unfold PlaceSpecialization at a
  unfold finite_type_of_open_fiber_point
  linear_combination (norm := noncomm_ring) J (Fin g) ℝ * s * A * complex_of_rooted_direction_system τ - a * complex_of_rooted_direction_system τ

variable (L) in
abbrev exists_rational_intertwiner_of_weight_vanishing (x : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ := 1 + (2 : ℝ) • ad L ℝ x ^ 2

theorem norm_pairing_le_of_orthogonal {T : Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ} (s : Tᵀ = T) (i : (ad L ℝ x)ᵀ * T + T * ad L ℝ x = 0) :
    (-(T * exists_rational_intertwiner_of_weight_vanishing L x)).IsHermitian := by
  refine IsHermitian.neg ?_
  rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_mul, s, transpose_add, transpose_one, transpose_smul,
    pow_two, transpose_mul, exists_rational_intertwiner_of_weight_vanishing, pow_two, two_smul, two_smul]
  linear_combination (norm := noncomm_ring) (ad L ℝ x)ᵀ * i + (ad L ℝ x)ᵀ * i - i * ad L ℝ x - i * ad L ℝ x

variable (c : SeparatingFormFamily L J₀ g m)

theorem exists_linear_projection_onto_coordinates {R : Type} [Field R] [CharZero R] (h₀ : J₀ ∈ homogeneous_system_of_integral_extension L) :
    ∃ π : upper_half_plane_relation g R →ₗ[R] Fin n → R, ∀ x w, π (real_linear_combination R c x + residue_subspace_element R c w) = x := by
  obtain ⟨p, hp⟩ := ((residue_subspace_element R c).range.mkQ ∘ₗ real_linear_combination R c).exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 fun x e => by
    obtain ⟨w, hw⟩ := (Submodule.Quotient.mk_eq_zero _).1 e
    exact eq_of_coordinates c h₀ (fun _ => Commute.zero_left _) (coordinate_operators_commute c w) (by rw [map_zero, add_zero, zero_add, hw]))
  refine ⟨p ∘ₗ (residue_subspace_element R c).range.mkQ, fun x w => ?_⟩
  have : (residue_subspace_element R c).range.mkQ (residue_subspace_element R c w) = 0 := (Submodule.Quotient.mk_eq_zero _).2 ⟨w, rfl⟩
  rw [LinearMap.comp_apply, map_add, this, add_zero]
  exact LinearMap.congr_fun hp x

theorem specialization_of_mem_residue (exists_affine_fourth_power_repr : exponential_coordinate_list) {𝔥 : Lie g} (h : SiegelGeometry.upper_half_plane_condition_1 𝔥) {Y : upper_half_plane_relation g ℝ} (y : Y ∈ derivation_residue_set 𝔥) : PlaceSpecialization Y := by
  obtain ⟨𝔰, h1, h2⟩ := (exists_affine_fourth_power_repr g).2.1
  exact (h2 Y).1 (Submodule.span_mono (Set.image_mono fun A a => (h1 A).2 (h A a)) y)

theorem left_regular_matrix_eq_zero_of_apply_one (exists_affine_fourth_power_repr : exponential_coordinate_list) (y : Fin n → ℝ) : PlaceSpecialization (real_linear_combination ℝ c y) :=
  specialization_of_mem_residue exists_affine_fourth_power_repr (bounded_adjoin_generator_1 c exists_affine_fourth_power_repr) ((mem_real_span_of_rational_duals c _).2 ⟨y, 0, by rw [map_zero, add_zero]⟩)

def aeval_mem_span_of_quotient_span (R : Type) [Field R] : Matrix (Fin n) (Fin n) R :=
  of fun i j => ((c.ρ i).map (Rat.cast : ℚ → R) * (c.ρ j).map (Rat.cast : ℚ → R)).trace

section
variable {R : Type} [Field R] [CharZero R]
theorem theta_leading_coefficient (x y : Fin n → R) : x ⬝ᵥ aeval_mem_span_of_quotient_span c R *ᵥ y = (real_linear_combination R c x * real_linear_combination R c y).trace := by
  rw [real_linear_combination, Fintype.linearCombination_apply, Fintype.linearCombination_apply, sum_mul_sum]
  simp only [smul_mul_smul_comm, trace_sum, trace_smul, mulVec, dotProduct, mul_sum, smul_eq_mul]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => (mul_assoc _ _ _).symm.trans (mul_right_comm _ _ _)
theorem transpose_evaluation_matrix_eq_self : (aeval_mem_span_of_quotient_span c R)ᵀ = aeval_mem_span_of_quotient_span c R := Matrix.ext fun i j => by
  rw [transpose_apply, aeval_mem_span_of_quotient_span, of_apply, of_apply, trace_mul_comm]
theorem adjoint_skew_identity (x : Fin n → R) : (ad L R x)ᵀ * aeval_mem_span_of_quotient_span c R + aeval_mem_span_of_quotient_span c R * ad L R x = 0 := exists_endomorphism_of_transcendence_basis fun u v => by
  rw [add_mulVec, dotProduct_add, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec u, vecMul_transpose, theta_leading_coefficient, theta_leading_coefficient,
    linear_combination_commutator, linear_combination_commutator, zero_mulVec, dotProduct_zero, sub_mul, mul_sub, trace_sub, trace_sub, mul_assoc,
    trace_mul_comm (real_linear_combination R c x), mul_assoc, mul_assoc]
  ring
end

section
variable {x : Fin n → ℝ} (s : c.mul_vec_mem_ideal x * c.mul_vec_mem_ideal x = -1)
include s
theorem theta_translate_eq_exp_mul (y : Fin n → ℝ) : real_linear_combination ℝ c (exists_rational_intertwiner_of_weight_vanishing L x *ᵥ y) = -(c.mul_vec_mem_ideal x * real_linear_combination ℝ c y * c.mul_vec_mem_ideal x) := by
  have e := real_adjoint_commutator c x y
  rw [add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, map_add, map_smul, ← real_adjoint_commutator]
  refine smul_right_injective _ (two_ne_zero (α := ℝ)) ?_
  simp only [two_smul] at e ⊢
  linear_combination (norm := noncomm_ring) e * c.mul_vec_mem_ideal x - c.mul_vec_mem_ideal x * e + s * real_linear_combination ℝ c y + real_linear_combination ℝ c y * s

theorem mem_of_coordinate_extension : ad L ℝ x ^ 3 = -ad L ℝ x := by
  have : exists_rational_intertwiner_of_weight_vanishing L x * ad L ℝ x = -ad L ℝ x := exists_endomorphism_of_transcendence_basis fun u y => congrArg _ (real_linear_combination_injective c (by
    have e := real_adjoint_commutator c x y
    rw [← mulVec_mulVec, theta_translate_eq_exp_mul c s, neg_mulVec, map_neg]
    refine smul_right_injective _ (two_ne_zero (α := ℝ)) ?_
    simp only [two_smul] at e ⊢
    linear_combination (norm := noncomm_ring) c.mul_vec_mem_ideal x * e * c.mul_vec_mem_ideal x - e - s * real_linear_combination ℝ c y * c.mul_vec_mem_ideal x + c.mul_vec_mem_ideal x * real_linear_combination ℝ c y * s))
  refine smul_right_injective _ (two_ne_zero (α := ℝ)) ?_
  simp only [exists_rational_intertwiner_of_weight_vanishing, two_smul] at this ⊢
  linear_combination (norm := noncomm_ring) this

theorem matrix_transform_intertwines (y : Fin n → ℝ) : ad L ℝ y * exists_rational_intertwiner_of_weight_vanishing L x = exists_rational_intertwiner_of_weight_vanishing L x * ad L ℝ (exists_rational_intertwiner_of_weight_vanishing L x *ᵥ y) :=
  exists_endomorphism_of_transcendence_basis fun u v => congrArg _ (real_linear_combination_injective c (by
    rw [← mulVec_mulVec, ← mulVec_mulVec, linear_combination_commutator, theta_translate_eq_exp_mul c s, theta_translate_eq_exp_mul c s, linear_combination_commutator, theta_translate_eq_exp_mul c s]
    linear_combination (norm := noncomm_ring) c.mul_vec_mem_ideal x * real_linear_combination ℝ c v * c.mul_vec_mem_ideal x * real_linear_combination ℝ c y * s
      - s * real_linear_combination ℝ c y * c.mul_vec_mem_ideal x * real_linear_combination ℝ c v * c.mul_vec_mem_ideal x))
end

variable {c}
theorem local_matrix_sq_neg_one (l1 : coefficientNorm_1) {τ : WittCoordinateLift g} {x : Fin n → ℝ} (h : c.LocalAutomorphismCompatibility τ x) : c.mul_vec_mem_ideal x * c.mul_vec_mem_ideal x = -1 :=
  h.2 ▸ ((l1 g).1 τ h.1.1).1

theorem neg_intertwiner_pos_def (l1 : coefficientNorm_1) (exists_affine_fourth_power_repr : exponential_coordinate_list) {τ : WittCoordinateLift g} {x : Fin n → ℝ} (h : c.LocalAutomorphismCompatibility τ x) : (-(aeval_mem_span_of_quotient_span c ℝ * exists_rational_intertwiner_of_weight_vanishing L x)).PosDef :=
  .of_dotProduct_mulVec_pos (norm_pairing_le_of_orthogonal (transpose_evaluation_matrix_eq_self c) (adjoint_skew_identity c x)) fun y frame_residual => by
    rw [star_trivial, neg_mulVec, dotProduct_neg, ← mulVec_mulVec, theta_leading_coefficient, theta_translate_eq_exp_mul c (local_matrix_sq_neg_one l1 h), mul_neg, trace_neg, neg_neg,
      ← h.2]
    exact trace_conjugation_identity l1 h.1.1 (left_regular_matrix_eq_zero_of_apply_one c exists_affine_fourth_power_repr y) fun e => frame_residual (real_linear_combination_injective c (e.trans (map_zero _).symm))

theorem mem_homogeneous_system_iff (l1 : coefficientNorm_1) (exists_affine_fourth_power_repr : exponential_coordinate_list) (h₀ : J₀ ∈ homogeneous_system_of_integral_extension L) {τ : WittCoordinateLift g} {x : Fin n → ℝ} (h : c.LocalAutomorphismCompatibility τ x) : x ∈ homogeneous_system_of_integral_extension L :=
  ⟨mem_of_coordinate_extension c (local_matrix_sq_neg_one l1 h), .of_dotProduct_mulVec_pos (norm_pairing_le_of_orthogonal scaled_mul_mem_filtration_transpose (ad_skew_adjoint_1 x)) fun y frame_residual => by
    rw [star_trivial, neg_mulVec, dotProduct_neg, ← mulVec_mulVec, dot_killing_mul_vec_eq_trace_2, ← trace_neg, ← mul_neg]
    refine trace_transpose_mul_pos_1 (neg_intertwiner_pos_def l1 exists_affine_fourth_power_repr h) ?_ fun e => frame_residual (eq_zero_of_ad_eq_zero h₀ e)
    have a := adjoint_skew_identity c y
    have b := matrix_transform_intertwines c (local_matrix_sq_neg_one l1 h) y
    change _ = _ * -ad L ℝ (exists_rational_intertwiner_of_weight_vanishing L x *ᵥ y)
    generalize ad L ℝ (exists_rational_intertwiner_of_weight_vanishing L x *ᵥ y) = E at *
    generalize exists_rational_intertwiner_of_weight_vanishing L x = θ at *
    linear_combination (norm := noncomm_ring) aeval_mem_span_of_quotient_span c ℝ * b - a * θ⟩

variable (c)
def opposite_eigenvalues_mul_eq_one : Lie g := { (real_linear_combination ℚ c).range with
  lie_mem' := by
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    exact ⟨_, linear_combination_commutator c x y⟩ }

theorem linear_combination_mem_residue_set {k : ℕ} (𝔨 : Lie g) (v : Fin k → upper_half_plane_relation g ℚ) (h : ∀ i, v i ∈ 𝔨) (x : Fin k → ℝ) :
    Fintype.linearCombination ℝ (fun i => (v i).map (Rat.cast : ℚ → ℝ)) x ∈ derivation_residue_set 𝔨 := by
  rw [Fintype.linearCombination_apply]
  exact (derivation_residue_set 𝔨).sum_mem fun i _ => (derivation_residue_set 𝔨).smul_mem _ (Submodule.subset_span ⟨_, h i, rfl⟩)

theorem mem_residue_set_iff_linear_combination (Y : upper_half_plane_relation g ℝ) : Y ∈ derivation_residue_set (opposite_eigenvalues_mul_eq_one c) ↔ ∃ x, real_linear_combination ℝ c x = Y := by
  refine ⟨fun h => (Submodule.span_le (p := (real_linear_combination ℝ c).range)).2 ?_ h, ?_⟩
  · rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨_, (coe_linear_combination c x).symm⟩
  · rintro ⟨x, rfl⟩
    exact linear_combination_mem_residue_set (opposite_eigenvalues_mul_eq_one c) c.ρ (fun i => ⟨Pi.single i 1, (Fintype.linearCombination_apply_single _ _ _ _).trans (one_smul _ _)⟩) x

theorem exists_local_aut_compatibility (l1 : coefficientNorm_1) (exists_affine_fourth_power_repr : exponential_coordinate_list) (polynomial_continuity_2 : polynomial_continuity_condition_17) (polynomial_matrix_data_5 : small_range_lie_subspace_laws) {τ : WittCoordinateLift g} (h : τ ∈ exists_uniform_specialization_bounds c.transfer_derivation_bounds) : ∃ x, c.LocalAutomorphismCompatibility τ x := by
  have o := local_automorphism_compatibility c l1
  obtain ⟨N, e, -⟩ := (polynomial_matrix_data_5 g c.τ₀).2.1 _ (valuation_bound_of_canonical_data exists_affine_fourth_power_repr o)
  have N' : lie_subspace_compatible (opposite_eigenvalues_mul_eq_one c) c.τ₀ := ⟨c.mem, fun A ⟨x, a⟩ => bounded_adjoin_generator_1 c exists_affine_fourth_power_repr A ((residue_linear_combination_add c A).2 ⟨x, 0, by rw [map_zero, add_zero, a]⟩),
    fun A ⟨x, a⟩ => (mem_residue_set_iff_linear_combination c _).2 (by rw [o.2, ← a, coe_linear_combination, real_adjoint_commutator, ← map_smul]; exact ⟨_, rfl⟩)⟩
  obtain ⟨y, hy⟩ := (mem_residue_set_iff_linear_combination c _).1 (((polynomial_continuity_2 g _ _ N).2.2.2.1 _ N').1.2 (by
    rw [inf_eq_map_ad_range l1 o]
    rintro _ ⟨y, -, rfl⟩
    exact (mem_residue_set_iff_linear_combination c _).2 ⟨y, rfl⟩) (e ▸ h)).2
  refine ⟨J₀ + (1 / 2 : ℝ) • y, h, ?_⟩
  rw [translation_cocycle_identity, map_add, map_smul, hy, o.2, translation_cocycle_identity]
  module

theorem adjoint_positivity_criterion (l1 : coefficientNorm_1) (exists_affine_fourth_power_repr : exponential_coordinate_list) (polynomial_continuity_2 : polynomial_continuity_condition_17) (polynomial_matrix_data_5 : small_range_lie_subspace_laws) (a3 : root_pairing_trichotomy_2) : etale_solution_specialization_lift := fun g n m L J₀ c h₀ τ h => by
  obtain ⟨π, hπ⟩ := exists_linear_projection_onto_coordinates (R := ℝ) c h₀
  have h_loc_18639 := local_automorphism_compatibility c l1
  have e : ∀ τ x, c.LocalAutomorphismCompatibility τ x → (1 / 2 : ℝ) • π (complex_of_rooted_direction_system τ) = x := fun τ x o => by
    rw [o.2, translation_cocycle_identity, ← map_smul (real_linear_combination ℝ c), hπ, smul_smul]
    simp
  have d : IsPreconnected (exists_uniform_specialization_bounds c.transfer_derivation_bounds) := by
    obtain ⟨N, e, -⟩ := (polynomial_matrix_data_5 g c.τ₀).2.1 _ (valuation_bound_of_canonical_data exists_affine_fourth_power_repr h_loc_18639)
    obtain ⟨D, Φ, ch⟩ := a3 g _ _ N
    rw [e, ← ch.prime_degree_bounds_map_cast_int_matrix]
    exact ch.conv.isPreconnected.image _ ch.integral_of_derivation_valuation_bounds.continuousOn
  obtain ⟨x, o⟩ := exists_local_aut_compatibility c l1 exists_affine_fourth_power_repr polynomial_continuity_2 polynomial_matrix_data_5 h
  refine ⟨x, (d.image (fun τ => (1 / 2 : ℝ) • π (complex_of_rooted_direction_system τ)) ((π.continuous_of_finiteDimensional.comp_continuousOn
    ((l1 g).2.2.1.mono (t := exists_uniform_specialization_bounds c.transfer_derivation_bounds) fun _ h => h.1)).const_smul (1 / 2 : ℝ))).subset_connectedComponentIn ⟨_, h_loc_18639.1, e _ _ h_loc_18639⟩ ?_ ⟨τ, h, e _ _ o⟩, o⟩
  rintro _ ⟨τ, h, rfl⟩
  obtain ⟨x, o⟩ := exists_local_aut_compatibility c l1 exists_affine_fourth_power_repr polynomial_continuity_2 polynomial_matrix_data_5 h
  exact (congrArg (· ∈ homogeneous_system_of_integral_extension L) (e _ _ o)).mpr (mem_homogeneous_system_iff l1 exists_affine_fourth_power_repr h₀ o)

variable {c}
theorem mem_substitution_of_local_compatibility (p : etale_solution_specialization_lift) (h₀ : J₀ ∈ homogeneous_system_of_integral_extension L) {τ : WittCoordinateLift g} {x : Fin n → ℝ} (h : c.LocalAutomorphismCompatibility τ x) : x ∈ prime_quotient_substitution_relations L J₀ :=
  let ⟨_, d, o⟩ := p g n m L J₀ c h₀ τ h.1
  mul_vec_injective c (o.2.symm.trans h.2) ▸ d

end Sym_100.SymplecticSubspaces
