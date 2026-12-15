import P.SumPullbackEqOfBilinearFormEq_M11771
import P.ExistsUniformTraceBound_M20678
import P.PolynomialContinuity_M27385
import P.PadicLieComparison_M34245
import P.ContinuousPolynomialBoundHolds_M54198
import P.ToRealMul_M14486
import P.DyadicBoundMono_M64650

set_option autoImplicit false
noncomputable section
namespace Sym_100.AnalyticCoordinates_1
open Matrix Complex differential_continuity_condition Finset Sym_100.B Sym_100.MatrixDifferential
open SiegelGeometry (WittCoordinateLift upper_half_plane_relation GermExpressionBound Lie power_series_order_ideal arithmeticAction_1 den is_compatible_complex_structure_1 exists_uniform_specialization_bounds exi_130 complex_of_rooted_direction_system toR exists_derivation_over_algebraic_extension SmallRangeSequence dyadic_quadratic_valuation_bound derivation_residue_set dist_le_of_approximates_linear PlaceSpecialization coefficientNorm_1 nondegenerate_matrix_conditions period_coordinate_list exponential_coordinate_list finite_type_of_open_fiber_point lie_subspace_compatible analytic_sequence_of_auxiliary_hypotheses)
open finite_scale_index (IntegralLieBracket ad scaled_mul_mem_filtration homogeneous_system_of_integral_extension prime_quotient_substitution_relations mollify_support_and_fderiv DifferentialGeneratingSystem IntegralDifferentialBasis real_matrix_condition is_arithmetic_subgroup)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g n m : ℕ} {L : IntegralLieBracket n} {J₀ : Fin n → ℝ}

open SiegelGeometry (toC hermitian_pairing_eq_twice_norm_sq siegel_transition_matrix co translate_witt_lift disjoint_average_norm_dist_bounds slice stacked_period_matrix derivation_to_triples)

section
variable {κ : Type} [Fintype κ] [DecidableEq κ] {Y Y₀ A A' ξ coordinate_values y : Matrix κ κ ℂ}
def PadicComplexValuation (Y A : Matrix κ κ ℂ) : Prop := Y * A = I • A ∧ A * Y = -(I • A)

theorem eq_zero_of_imaginary_smul_neg {V : Type} [AddCommGroup V] [Module ℂ V] {v : V} (h : I • v = -(I • v)) : v = 0 :=
  (smul_eq_zero.1 ((add_smul I I v).trans (add_eq_zero_iff_eq_neg.2 h))).resolve_left
    (by rw [← two_mul]; exact mul_ne_zero two_ne_zero I_ne_zero)

theorem fixed_iff_imaginary_eigenvector (s : Y * Y = -1) : PadicComplexValuation Y A ↔ Y * A - A * Y = (2 : ℂ) • I • A := by
  refine ⟨fun h => by rw [h.1, h.2, sub_neg_eq_add, two_smul], fun h => ?_⟩
  have e : (2 * I) • (Y * A + A * Y) = 0 := by
    rw [smul_add, ← mul_smul_comm, ← smul_mul_assoc, mul_smul, ← h, mul_sub, sub_mul, ← mul_assoc, ← mul_assoc, s,
      mul_assoc A, s, neg_one_mul, mul_neg_one]
    abel
  have e' := eq_neg_of_add_eq_zero_right ((smul_eq_zero.1 e).resolve_left (mul_ne_zero two_ne_zero I_ne_zero))
  rw [e', sub_neg_eq_add, ← two_smul ℂ] at h
  have e'' := smul_right_injective _ two_ne_zero h
  exact ⟨e'', e'.trans (congrArg Neg.neg e'')⟩

omit [DecidableEq κ] in
theorem PadicComplexValuation.mul (h : PadicComplexValuation Y A) (h' : PadicComplexValuation Y A') : A * A' = 0 := eq_zero_of_imaginary_smul_neg ((show A * (Y * A') = _ by
  rw [h'.1, Matrix.mul_smul]).symm.trans (by rw [← Matrix.mul_assoc, h.2, Matrix.neg_mul, Matrix.smul_mul]))

theorem move (e : ξ + coordinate_values = y) (p : PadicComplexValuation Y₀ coordinate_values) (q : PadicComplexValuation (-Y₀) ξ) (h : Y * (1 + y) = (1 + y) * Y₀) (u : IsUnit (1 - y * y)) :
    PadicComplexValuation Y₀ A ↔ PadicComplexValuation Y ((1 + ξ) * A * (1 - ξ)) := by
  have bracket_quadratic_form_le : Y₀ * ξ = -(I • ξ) := by rw [← q.1, neg_mul, neg_neg]
  have definable_formula_exists_arrays : ξ * Y₀ = I • ξ := neg_injective (by rw [← q.2, mul_neg])
  have ana_103 : y * Y₀ = -(Y₀ * y) := by rw [← e, add_mul, mul_add, bracket_quadratic_form_le, definable_formula_exists_arrays, p.1, p.2, neg_add, neg_neg]
  rw [show 1 - y * y = (1 + y) * (1 - y) by noncomm_ring] at u
  have u1 := isUnit_of_mul_isUnit_left u
  have mem_subfield_of_algebraic_sequence := isUnit_of_mul_isUnit_right u
  have h' : (1 - y) * Y = Y₀ * (1 - y) := u1.mul_right_cancel (by
    have : y * (y * Y₀) = Y₀ * y * y := by rw [ana_103, mul_neg, ← mul_assoc, ana_103, neg_mul, neg_neg]
    rw [mul_assoc, h]
    linear_combination (norm := noncomm_ring) -this)
  have a : ∀ A, PadicComplexValuation Y₀ A ↔ PadicComplexValuation Y ((1 + y) * A * (1 - y)) := fun A => and_congr
    (by rw [← mul_assoc, ← mul_assoc, h, ← smul_mul_assoc, mem_subfield_of_algebraic_sequence.mul_left_inj, ← mul_smul_comm, mul_assoc, u1.mul_right_inj])
    (by rw [mul_assoc _ _ Y, h', ← mul_assoc, ← smul_mul_assoc, ← neg_mul, mem_subfield_of_algebraic_sequence.mul_left_inj, ← mul_smul_comm, ← mul_neg,
      mul_assoc, u1.mul_right_inj])
  have b : ∀ A, PadicComplexValuation Y₀ A → (1 + y) * A * (1 - y) = (1 + ξ) * A * (1 - ξ) := fun A v => by
    rw [← e, ← add_assoc, add_mul _ coordinate_values, p.mul v, add_zero, mul_assoc, mul_assoc, ← sub_sub, mul_sub _ _ coordinate_values, v.mul p, sub_zero]
  refine ⟨fun v => b A v ▸ (a A).1 v, fun v => ?_⟩
  obtain ⟨w, hw⟩ := u1.exists_right_inv
  obtain ⟨w', hw'⟩ := mem_subfield_of_algebraic_sequence.exists_left_inv
  obtain ⟨A₁, e1⟩ : ∃ A₁, (1 + y) * A₁ * (1 - y) = (1 + ξ) * A * (1 - ξ) :=
    ⟨w * ((1 + ξ) * A * (1 - ξ) * w'), by rw [← mul_assoc _ w, hw, one_mul, mul_assoc _ w', hw', mul_one]⟩
  have v1 := (a A₁).2 (e1 ▸ v)
  have ist_101 : (1 + ξ) * (1 - ξ) = 1 := by linear_combination (norm := noncomm_ring) -q.mul q
  rw [b A₁ v1, (IsUnit.of_mul_eq_one_right _ ist_101).mul_left_inj, (IsUnit.of_mul_eq_one _ ist_101).mul_right_inj] at e1
  exact e1 ▸ v1
end

theorem to_complex_mul (A B : upper_half_plane_relation g ℝ) : toC (A * B) = toC A * toC B := Matrix.map_mul (f := ofRealHom)
abbrev block_sum_equiv (L : IntegralLieBracket n) (x : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℂ := ad L ℂ fun i => x i
variable (c : SeparatingFormFamily L J₀ g m)
theorem complexify_real_linear_combination (x : Fin n → ℝ) : toC (real_linear_combination ℝ c x) = real_linear_combination ℂ c fun i => x i := by
  ext p q; simp [toC, coordinate_map_eq_sum, Matrix.sum_apply]
theorem complex_adjoint_commutator (x : Fin n → ℝ) (v : Fin n → ℂ) :
    toC (c.mul_vec_mem_ideal x) * real_linear_combination ℂ c v - real_linear_combination ℂ c v * toC (c.mul_vec_mem_ideal x) = (2 : ℂ) • real_linear_combination ℂ c (block_sum_equiv L x *ᵥ v) := by
  have e : toC (c.mul_vec_mem_ideal x) = real_linear_combination ℂ c ((2 : ℂ) • fun i => (x i : ℂ)) + residue_subspace_element ℂ c fun i => c.t i := by
    ext p q; simp [toC, translation_cocycle_identity, coordinate_map_eq_sum, residue_element_eq_sum, Matrix.sum_apply, mul_sum, mul_assoc]
  have := mul_add_residue_expansion c ((2 : ℂ) • fun i => (x i : ℂ)) v (fun i => c.t i) 0
  rw [map_zero, add_zero, ad_eq_structure_matrix, map_smul (matrix_to_derivation_polynomial L ℂ), smul_mulVec, map_smul _ _ (_ *ᵥ _)] at this
  rw [e]
  exact this
variable {c}
theorem corrected_complex_structure_sq {τ : WittCoordinateLift g} (h : τ ∈ exi_130 g) : toC (complex_of_rooted_direction_system τ) * toC (complex_of_rooted_direction_system τ) = -1 := by
  rw [← to_complex_mul, ((SiegelGeometry.coefficient_norm_estimate g).1 τ h).1]
  exact (map_neg ofRealHom.mapMatrix 1).trans (by rw [map_one])
theorem period_relation_iff_eigenvector {τ : WittCoordinateLift g} {x : Fin n → ℝ} (o : c.LocalAutomorphismCompatibility τ x) (v : Fin n → ℂ) :
    PadicComplexValuation (toC (complex_of_rooted_direction_system τ)) (real_linear_combination ℂ c v) ↔ block_sum_equiv L x *ᵥ v = I • v := by
  rw [fixed_iff_imaginary_eigenvector (corrected_complex_structure_sq o.1.1), o.2, complex_adjoint_commutator, (smul_right_injective _ two_ne_zero).eq_iff, ← map_smul, (real_linear_combination_injective c).eq_iff]

def lie_adjoint_matrix (L : IntegralLieBracket n) (ζ : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ := 1 + ad L ℂ ζ + (2 : ℂ)⁻¹ • (ad L ℂ ζ * ad L ℂ ζ)
theorem conjugate_of_square_zero {ζ : Fin n → ℂ} (h : real_linear_combination ℂ c ζ * real_linear_combination ℂ c ζ = 0) (v : Fin n → ℂ) :
    real_linear_combination ℂ c (lie_adjoint_matrix L ζ *ᵥ v) = (1 + real_linear_combination ℂ c ζ) * real_linear_combination ℂ c v * (1 - real_linear_combination ℂ c ζ) := by
  rw [lie_adjoint_matrix, add_mulVec, add_mulVec, one_mulVec, smul_mulVec, ← mulVec_mulVec, map_add, map_add, map_smul, linear_combination_commutator c ζ (_ *ᵥ _),
    linear_combination_commutator]
  generalize real_linear_combination ℂ c ζ = ξ at h
  generalize real_linear_combination ℂ c v = A
  rw [show ξ * (ξ * A - A * ξ) - (ξ * A - A * ξ) * ξ = (2 : ℂ) • -(ξ * A * ξ) by
    rw [two_smul]; linear_combination (norm := noncomm_ring) h * A + A * h, inv_smul_smul₀ two_ne_zero]
  noncomm_ring

variable (c) in
theorem split {s : WittCoordinateLift g} (hs : s ∈ slice c.transfer_derivation_bounds c.τ₀) : s.IsSymm ∧ ∃ ζ coordinate_values, real_linear_combination ℂ c ζ = hermitian_pairing_eq_twice_norm_sq c.τ₀ s ∧
    hermitian_pairing_eq_twice_norm_sq c.τ₀ s + coordinate_values = toC (siegel_transition_matrix c.τ₀ s) ∧ PadicComplexValuation (toC (complex_of_rooted_direction_system c.τ₀)) coordinate_values ∧ PadicComplexValuation (-toC (complex_of_rooted_direction_system c.τ₀)) (hermitian_pairing_eq_twice_norm_sq c.τ₀ s) ∧
      block_sum_equiv L J₀ *ᵥ ζ = -(I • ζ) := by
  have o := local_automorphism_compatibility c SiegelGeometry.coefficient_norm_estimate
  obtain ⟨a1, -, -, a2⟩ := SiegelGeometry.padic_lie_comparison g _ c.mem
  obtain ⟨s1, s2⟩ := ((a2 _ ((SiegelGeometry.polynomial_continuity_holds g _).2.1 _ (valuation_bound_of_canonical_data SiegelGeometry.exponential_coordinate_list_holds o)).1).1 s).1 hs
  obtain ⟨η, -, e⟩ := (inf_eq_map_ad_range SiegelGeometry.coefficient_norm_estimate o).le ⟨s2, (a1 s s1).2⟩
  have ana_103 : toC (complex_of_rooted_direction_system c.τ₀) * toC (siegel_transition_matrix c.τ₀ s) + toC (siegel_transition_matrix c.τ₀ s) * toC (complex_of_rooted_direction_system c.τ₀) = 0 := by
    rw [← to_complex_mul, ← to_complex_mul]
    exact ((map_add ofRealHom.mapMatrix _ _).symm.trans (congrArg _ (a1 s s1).2)).trans (map_zero _)
  have bracket_quadratic_form_le : toC (complex_of_rooted_direction_system c.τ₀) * hermitian_pairing_eq_twice_norm_sq c.τ₀ s = -(I • hermitian_pairing_eq_twice_norm_sq c.τ₀ s) := by
    rw [hermitian_pairing_eq_twice_norm_sq, ← Matrix.mul_assoc, ← Matrix.mul_assoc, (ClosedProjectiveEmbedding.symplectic_period_identities c.mem).2.1, Matrix.smul_mul, Matrix.smul_mul, neg_smul]
  have p1 : toC (complex_of_rooted_direction_system c.τ₀) * (hermitian_pairing_eq_twice_norm_sq c.τ₀ s).map (starRingEnd ℂ) = I • (hermitian_pairing_eq_twice_norm_sq c.τ₀ s).map (starRingEnd ℂ) := by
    have := congrArg (fun M : upper_half_plane_relation g ℂ => M.map (starRingEnd ℂ)) bracket_quadratic_form_le
    simp only [Matrix.map_mul] at this
    exact (congrArg (· * _) (Matrix.ext fun _ _ => (conj_ofReal _).symm)).trans (this.trans (Matrix.ext fun _ _ => by simp))
  have e1 : hermitian_pairing_eq_twice_norm_sq c.τ₀ s + (hermitian_pairing_eq_twice_norm_sq c.τ₀ s).map (starRingEnd ℂ) = toC (siegel_transition_matrix c.τ₀ s) := Matrix.ext fun _ _ => add_conj _
  have b := complex_adjoint_commutator c J₀ fun i => η i
  rw [← complexify_real_linear_combination, e, ← o.2, ← e1] at b
  have e2 := (complexify_real_linear_combination c η).symm.trans ((congrArg toC e).trans e1.symm)
  have io := complex_adjoint_commutator c J₀
  rw [← e1] at ana_103 ⊢
  rw [← o.2] at io
  generalize (hermitian_pairing_eq_twice_norm_sq c.τ₀ s).map (starRingEnd ℂ) = coordinate_values at *
  generalize hermitian_pairing_eq_twice_norm_sq c.τ₀ s = ξ at *
  generalize toC (complex_of_rooted_direction_system c.τ₀) = Y at *
  have z : ξ * Y - I • ξ = -(coordinate_values * Y + I • coordinate_values) := by
    rw [mul_add, add_mul, bracket_quadratic_form_le, p1] at ana_103
    exact eq_neg_of_add_eq_zero_left ((by abel : _ = _).trans ana_103)
  have z0 : ξ * Y - I • ξ = 0 := eq_zero_of_imaginary_smul_neg ((show Y * (ξ * Y - I • ξ) = _ by
    rw [z, mul_neg, smul_neg, mul_add, ← mul_assoc, mul_smul_comm, p1, smul_mul_assoc, smul_add]).symm.trans (by
      rw [mul_sub, ← mul_assoc, mul_smul_comm, bracket_quadratic_form_le, neg_mul, smul_mul_assoc, smul_neg, smul_sub, neg_sub']))
  have definable_formula_exists_arrays := sub_eq_zero.1 z0
  have p2 := eq_neg_of_add_eq_zero_left (neg_eq_zero.1 (z.symm.trans z0))
  have r : real_linear_combination ℂ c ((2 : ℂ)⁻¹ • (fun i => (η i : ℂ)) + (I / 4) • (2 : ℂ) • block_sum_equiv L J₀ *ᵥ fun i => (η i : ℂ)) = ξ := by
    rw [map_add, map_smul, map_smul, map_smul, ← b, e2, mul_add, add_mul, bracket_quadratic_form_le, definable_formula_exists_arrays, p1, p2]
    ext p q
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
    linear_combination (2⁻¹ * (coordinate_values p q - ξ p q)) * I_mul_I
  refine ⟨s1, _, coordinate_values, r, rfl, ⟨p1, p2⟩, ⟨by rw [neg_mul, bracket_quadratic_form_le, neg_neg], by rw [mul_neg, definable_formula_exists_arrays]⟩, real_linear_combination_injective c
    (smul_right_injective _ (two_ne_zero (α := ℂ)) ?_)⟩
  beta_reduce
  rw [← io, map_neg, map_smul, r, bracket_quadratic_form_le, definable_formula_exists_arrays, two_smul, sub_eq_add_neg]

theorem exists_chart_for_parameter_fiber {τ : WittCoordinateLift g} {x : Fin n → ℝ} (o : c.LocalAutomorphismCompatibility τ x) : co c.τ₀ τ ∈ slice c.transfer_derivation_bounds c.τ₀ ∧ ∀ ζ, real_linear_combination ℂ c ζ = hermitian_pairing_eq_twice_norm_sq c.τ₀ (co c.τ₀ τ) →
    lie_adjoint_matrix L ζ * lie_adjoint_matrix L (-ζ) = 1 ∧ ∀ v, block_sum_equiv L J₀ *ᵥ v = I • v ↔ block_sum_equiv L x *ᵥ lie_adjoint_matrix L ζ *ᵥ v = I • lie_adjoint_matrix L ζ *ᵥ v := by
  have zero_dependent_over_transport := local_automorphism_compatibility c SiegelGeometry.coefficient_norm_estimate
  obtain ⟨galois_valuation_estimate, e, -⟩ := (SiegelGeometry.polynomial_continuity_holds g _).2.1 _ (valuation_bound_of_canonical_data SiegelGeometry.exponential_coordinate_list_holds zero_dependent_over_transport)
  have hs := (SiegelGeometry.continuous_polynomial_bound_holds g _ _ galois_valuation_estimate τ o.1.1).1 (e ▸ o.1)
  obtain ⟨-, -, coordinate_values, -, e1, p, q, -⟩ := split c hs
  obtain ⟨d1, d2⟩ := (SiegelGeometry.polynomial_continuity g _ c.mem).1 τ o.1.1
  obtain ⟨a1, a2⟩ := (SiegelGeometry.padic_lie_comparison g _ c.mem).2.2.1 _ d1
  rw [d2] at a1
  replace a1 := congrArg ofRealHom.mapMatrix a1
  replace a2 := (isUnit_of_mul_isUnit_right a2.isUnit).map ofRealHom.mapMatrix
  rw [map_mul, map_mul, map_add, map_one] at a1
  rw [map_sub, map_one, map_mul] at a2
  refine ⟨hs, fun ζ r => ?_⟩
  have z := q.mul q
  rw [← r] at z
  refine ⟨exists_endomorphism_of_transcendence_basis fun u v => congrArg _ (real_linear_combination_injective c ?_), fun v => ?_⟩
  · rw [← mulVec_mulVec, conjugate_of_square_zero z, conjugate_of_square_zero (by rw [map_neg, neg_mul_neg, z]), map_neg, one_mulVec]
    generalize real_linear_combination ℂ c ζ = ξ at z
    have ist_101 : (1 + ξ) * (1 - ξ) = 1 := by linear_combination (norm := noncomm_ring) -z
    rw [← sub_eq_add_neg, sub_neg_eq_add, ← mul_assoc, ← mul_assoc, ist_101, one_mul, mul_assoc, ist_101, mul_one]
  · rw [← period_relation_iff_eigenvector zero_dependent_over_transport, ← period_relation_iff_eigenvector o, conjugate_of_square_zero z, r]
    exact move e1 p q a1 a2

end Sym_100.AnalyticCoordinates_1
