import Mathlib
import P.PeriodUniformization_M31849

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.finitary_prime_condition
open Matrix
open scoped ComplexOrder MatrixOrder

section
variable {n : ℕ}

theorem mul_projection_conj_transpose {q : transform_compatible n ℂ} (hq : qᴴ = q) (hlo_172 : q * q = q) (A : transform_compatible n ℂ) :
    (A * q) * (A * q)ᴴ = A * q * Aᴴ := by
  rw [conjTranspose_mul, hq]
  linear_combination (norm := noncomm_ring) A * hlo_172 * Aᴴ

theorem trace_projection_mul_adjoint {p : transform_compatible n ℂ} (hp : pᴴ = p) (hpp : p * p = p) (A : transform_compatible n ℂ) :
    trace ((p * A) * (p * A)ᴴ) = trace (p * (A * Aᴴ)) := by
  rw [conjTranspose_mul, hp, show p * A * (Aᴴ * p) = p * (A * Aᴴ) * p by noncomm_ring, trace_mul_cycle, hpp]

theorem trace_projected_mul_adjoint {p q : transform_compatible n ℂ} (hp : pᴴ = p) (hpp : p * p = p) (hq : qᴴ = q) (hlo_172 : q * q = q) (N : transform_compatible n ℂ) :
    trace ((p * N * q) * (p * N * q)ᴴ) = trace (p * N * q * Nᴴ) := by
  have e : (p * N * q) * (p * N * q)ᴴ = p * (N * q * Nᴴ) * p := by
    rw [conjTranspose_mul, conjTranspose_mul, hp, hq]
    linear_combination (norm := noncomm_ring) p * N * hlo_172 * Nᴴ * p
  rw [e, trace_mul_cycle, hpp]
  simp only [mul_assoc]

theorem trace_eq_sum_block_traces {p q : transform_compatible n ℂ} (hp : pᴴ = p) (hpp : p * p = p) (hq : qᴴ = q) (hlo_172 : q * q = q) (N : transform_compatible n ℂ) :
    trace (N * Nᴴ) = trace ((p * N * q) * (p * N * q)ᴴ) + trace ((p * N * (1 - q)) * (p * N * (1 - q))ᴴ) +
      trace (((1 - p) * N) * ((1 - p) * N)ᴴ) := by
  have hq' : (1 - q)ᴴ = 1 - q := by rw [conjTranspose_sub, conjTranspose_one, hq]
  have h_loc_18293 : (1 - q) * (1 - q) = 1 - q := by linear_combination (norm := noncomm_ring) hlo_172
  have hp' : (1 - p)ᴴ = 1 - p := by rw [conjTranspose_sub, conjTranspose_one, hp]
  have hpp' : (1 - p) * (1 - p) = 1 - p := by linear_combination (norm := noncomm_ring) hpp
  rw [trace_projected_mul_adjoint hp hpp hq hlo_172, trace_projected_mul_adjoint hp hpp hq' h_loc_18293, trace_projection_mul_adjoint hp' hpp', ← trace_add, ← trace_add]
  congr 1
  noncomm_ring

theorem trace_mul_adjoint_nonneg (A : transform_compatible n ℂ) : 0 ≤ trace (A * Aᴴ) := (posSemidef_self_mul_conjTranspose A).trace_nonneg

theorem norm_eq_re_of_nonneg {z : ℂ} (h : 0 ≤ z) : ‖z‖ = z.re := by
  obtain ⟨h1, h2⟩ := Complex.nonneg_iff.1 h
  have e : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [← h2])
  conv_lhs => rw [e]
  rw [Complex.norm_real, Real.norm_of_nonneg h1]

theorem involution_eigenprojection_identity {t p q N rational_matrix_algebra_condition_1 : transform_compatible n ℂ} (h_loc_16547 : t * t = 1) (hN : Nᴴ = t * rational_matrix_algebra_condition_1 * t)
    (hp : pᴴ = p) (hpp : p * p = p) (hq : qᴴ = q) (hlo_172 : q * q = q)
    (sum_vanishes_iff_on_uniqueness_sets : t * p = p ∨ t * p = -p) (definable_chart_fiber_condition : q * t = q ∨ q * t = -q) :
    ‖trace (p * N * q * rational_matrix_algebra_condition_1)‖ ≤ (trace (t * rational_matrix_algebra_condition_1 * t * N)).re ∧ (trace (p * N * q * rational_matrix_algebra_condition_1) = 0 → p * N * q = 0) := by
  have h_loc_11437 : rational_matrix_algebra_condition_1 = t * Nᴴ * t := by
    rw [hN]
    linear_combination (norm := noncomm_ring) -(h_loc_16547 * rational_matrix_algebra_condition_1 * t * t) - rational_matrix_algebra_condition_1 * h_loc_16547
  have c : trace (p * N * q * rational_matrix_algebra_condition_1) = trace ((t * p) * N * (q * t) * Nᴴ) := by
    rw [h_loc_11437, show p * N * q * (t * Nᴴ * t) = (p * N * q * t * Nᴴ) * t by noncomm_ring, trace_mul_comm]
    congr 1
    noncomm_ring
  have key : trace (p * N * q * rational_matrix_algebra_condition_1) = trace (p * N * q * Nᴴ) ∨
      trace (p * N * q * rational_matrix_algebra_condition_1) = -trace (p * N * q * Nᴴ) := by
    rw [c]
    rcases sum_vanishes_iff_on_uniqueness_sets with h1 | h1 <;> rcases definable_chart_fiber_condition with h2 | h2 <;> rw [h1, h2]
    · left; rfl
    · right; rw [← trace_neg]; congr 1; noncomm_ring
    · right; rw [← trace_neg]; congr 1; noncomm_ring
    · left; congr 1; noncomm_ring
  have T1 := trace_projected_mul_adjoint hp hpp hq hlo_172 N
  have h0 := trace_mul_adjoint_nonneg (p * N * q)
  have hs : trace (t * rational_matrix_algebra_condition_1 * t * N) = trace ((p * N * q) * (p * N * q)ᴴ) +
      trace ((p * N * (1 - q)) * (p * N * (1 - q))ᴴ) + trace (((1 - p) * N) * ((1 - p) * N)ᴴ) := by
    rw [← trace_eq_sum_block_traces hp hpp hq hlo_172 N, ← hN, trace_mul_comm]
  have local_test_mul_left : ‖trace (p * N * q * rational_matrix_algebra_condition_1)‖ = (trace ((p * N * q) * (p * N * q)ᴴ)).re := by
    rw [← norm_eq_re_of_nonneg h0, T1]
    rcases key with k | k
    · rw [k]
    · rw [k, norm_neg]
  refine ⟨?_, fun z => ?_⟩
  · rw [local_test_mul_left, hs, Complex.add_re, Complex.add_re]
    have a := Complex.nonneg_iff.1 (trace_mul_adjoint_nonneg (p * N * (1 - q)))
    have b := Complex.nonneg_iff.1 (trace_mul_adjoint_nonneg ((1 - p) * N))
    linarith [a.1, b.1]
  · apply trace_mul_conjTranspose_self_eq_zero_iff.1
    rw [T1]
    rcases key with k | k
    · rw [← k, z]
    · rw [← neg_eq_zero, ← k, z]

theorem conjugate_transpose_transport {B IsRationalIsomorphismWithDenominators P A A' : transform_compatible n ℂ} (h_loc_20404 : B * IsRationalIsomorphismWithDenominators = 1) (hP : Bᴴ * B = P) (h : Aᴴ * P = P * A') :
    (B * A * IsRationalIsomorphismWithDenominators)ᴴ = B * A' * IsRationalIsomorphismWithDenominators := by
  have h_loc_5885 : IsRationalIsomorphismWithDenominatorsᴴ * Bᴴ = 1 := by rw [← conjTranspose_mul, h_loc_20404, conjTranspose_one]
  rw [conjTranspose_mul, conjTranspose_mul]
  linear_combination (norm := noncomm_ring) -(IsRationalIsomorphismWithDenominatorsᴴ * Aᴴ * Bᴴ) * h_loc_20404 + IsRationalIsomorphismWithDenominatorsᴴ * Aᴴ * hP * IsRationalIsomorphismWithDenominators + IsRationalIsomorphismWithDenominatorsᴴ * h * IsRationalIsomorphismWithDenominators -
    IsRationalIsomorphismWithDenominatorsᴴ * hP * A' * IsRationalIsomorphismWithDenominators + h_loc_5885 * B * A' * IsRationalIsomorphismWithDenominators

theorem hermitian_conjugation_idempotent {B IsRationalIsomorphismWithDenominators K θ a : transform_compatible n ℂ} (h_loc_20404 : B * IsRationalIsomorphismWithDenominators = 1) (hBB' : IsRationalIsomorphismWithDenominators * B = 1) (hP : Bᴴ * B = -(K * θ))
    (h_loc_3681 : θᴴ * K = K * θ) (h_le_1525 : (B * θ * IsRationalIsomorphismWithDenominators)ᴴ = B * θ * IsRationalIsomorphismWithDenominators) (harnack_imaginary_part : a * a = a) (polynomial_differentiation : aᴴ * K = K * a)
    (analytic_germ_condition_holds : θ * a = a ∨ θ * a = -a) :
    (B * a * IsRationalIsomorphismWithDenominators)ᴴ = B * a * IsRationalIsomorphismWithDenominators ∧ (B * a * IsRationalIsomorphismWithDenominators) * (B * a * IsRationalIsomorphismWithDenominators) = B * a * IsRationalIsomorphismWithDenominators ∧
    ((B * θ * IsRationalIsomorphismWithDenominators) * (B * a * IsRationalIsomorphismWithDenominators) = B * a * IsRationalIsomorphismWithDenominators ∧ (B * a * IsRationalIsomorphismWithDenominators) * (B * θ * IsRationalIsomorphismWithDenominators) = B * a * IsRationalIsomorphismWithDenominators ∨
     (B * θ * IsRationalIsomorphismWithDenominators) * (B * a * IsRationalIsomorphismWithDenominators) = -(B * a * IsRationalIsomorphismWithDenominators) ∧ (B * a * IsRationalIsomorphismWithDenominators) * (B * θ * IsRationalIsomorphismWithDenominators) = -(B * a * IsRationalIsomorphismWithDenominators)) := by
  have hH : (B * a * IsRationalIsomorphismWithDenominators)ᴴ = B * a * IsRationalIsomorphismWithDenominators := by
    refine conjugate_transpose_transport h_loc_20404 hP ?_
    rcases analytic_germ_condition_holds with h | h
    · have c : aᴴ * θᴴ = aᴴ := by rw [← conjTranspose_mul, h]
      linear_combination (norm := noncomm_ring) aᴴ * h_loc_3681 - c * K - polynomial_differentiation + K * h
    · have c : aᴴ * θᴴ = -aᴴ := by rw [← conjTranspose_mul, h, conjTranspose_neg]
      linear_combination (norm := noncomm_ring) aᴴ * h_loc_3681 - c * K + polynomial_differentiation + K * h
  refine ⟨hH, by linear_combination (norm := noncomm_ring) B * a * hBB' * a * IsRationalIsomorphismWithDenominators + B * harnack_imaginary_part * IsRationalIsomorphismWithDenominators, ?_⟩
  rcases analytic_germ_condition_holds with h | h
  · have e : (B * θ * IsRationalIsomorphismWithDenominators) * (B * a * IsRationalIsomorphismWithDenominators) = B * a * IsRationalIsomorphismWithDenominators := by
      linear_combination (norm := noncomm_ring) B * θ * hBB' * a * IsRationalIsomorphismWithDenominators + B * h * IsRationalIsomorphismWithDenominators
    refine Or.inl ⟨e, ?_⟩
    have := congrArg conjTranspose e
    rwa [conjTranspose_mul, hH, h_le_1525] at this
  · have e : (B * θ * IsRationalIsomorphismWithDenominators) * (B * a * IsRationalIsomorphismWithDenominators) = -(B * a * IsRationalIsomorphismWithDenominators) := by
      linear_combination (norm := noncomm_ring) B * θ * hBB' * a * IsRationalIsomorphismWithDenominators + B * h * IsRationalIsomorphismWithDenominators
    refine Or.inr ⟨e, ?_⟩
    have := congrArg conjTranspose e
    rwa [conjTranspose_mul, conjTranspose_neg, hH, h_le_1525] at this

theorem trace_conjugate_eq {B IsRationalIsomorphismWithDenominators : transform_compatible n ℂ} (hBB' : IsRationalIsomorphismWithDenominators * B = 1) (X : transform_compatible n ℂ) : trace (B * X * IsRationalIsomorphismWithDenominators) = trace X := by
  rw [trace_mul_cycle, hBB', one_mul]

theorem adjoint_projection_change_basis {K θ G rational_matrix_algebra_extension_condition π π₀ B IsRationalIsomorphismWithDenominators : transform_compatible n ℂ} (h_loc_20404 : B * IsRationalIsomorphismWithDenominators = 1) (hBB' : IsRationalIsomorphismWithDenominators * B = 1) (hB : Bᴴ * B = -(K * θ))
    (h_le_2020 : θ * θ = 1) (h_loc_3681 : θᴴ * K = K * θ) (hGK : Gᴴ * K = K * rational_matrix_algebra_extension_condition)
    (hp1 : π * π = π) (hp2 : πᴴ * K = K * π) (hp3 : θ * π = π ∨ θ * π = -π)
    (tangent_size_one_of_height_axioms : π₀ * π₀ = π₀) (rat_norm_inv_two_le_one : π₀ᴴ * K = K * π₀) (hq3 : θ * π₀ = π₀ ∨ θ * π₀ = -π₀) :
    ‖trace (π * G * π₀ * rational_matrix_algebra_extension_condition)‖ ≤ (trace (θ * rational_matrix_algebra_extension_condition * θ * G)).re ∧ (trace (π * G * π₀ * rational_matrix_algebra_extension_condition) = 0 → π * G * π₀ = 0) := by
  have h_le_1525 : (B * θ * IsRationalIsomorphismWithDenominators)ᴴ = B * θ * IsRationalIsomorphismWithDenominators := conjugate_transpose_transport h_loc_20404 hB (by linear_combination (norm := noncomm_ring) -(h_loc_3681 * θ))
  have h_loc_1383 : (B * G * IsRationalIsomorphismWithDenominators)ᴴ = B * (θ * rational_matrix_algebra_extension_condition * θ) * IsRationalIsomorphismWithDenominators :=
    conjugate_transpose_transport h_loc_20404 hB (by linear_combination (norm := noncomm_ring) -(hGK * θ) + K * h_le_2020 * rational_matrix_algebra_extension_condition * θ)
  obtain ⟨h_loc_20596, differential_lie_comparison_reindex, matrix_tuple_value⟩ := hermitian_conjugation_idempotent h_loc_20404 hBB' hB h_loc_3681 h_le_1525 hp1 hp2 hp3
  obtain ⟨h_le_5971, h_arg_10477, augmented_variable⟩ := hermitian_conjugation_idempotent h_loc_20404 hBB' hB h_loc_3681 h_le_1525 tangent_size_one_of_height_axioms rat_norm_inv_two_le_one hq3
  have h_loc_16547 : (B * θ * IsRationalIsomorphismWithDenominators) * (B * θ * IsRationalIsomorphismWithDenominators) = 1 := by
    linear_combination (norm := noncomm_ring) B * θ * hBB' * θ * IsRationalIsomorphismWithDenominators + B * h_le_2020 * IsRationalIsomorphismWithDenominators + h_loc_20404
  have hN : (B * G * IsRationalIsomorphismWithDenominators)ᴴ = (B * θ * IsRationalIsomorphismWithDenominators) * (B * rational_matrix_algebra_extension_condition * IsRationalIsomorphismWithDenominators) * (B * θ * IsRationalIsomorphismWithDenominators) := by
    rw [h_loc_1383]
    linear_combination (norm := noncomm_ring) -(B * θ * hBB' * rational_matrix_algebra_extension_condition * IsRationalIsomorphismWithDenominators * B * θ * IsRationalIsomorphismWithDenominators) - B * θ * rational_matrix_algebra_extension_condition * hBB' * θ * IsRationalIsomorphismWithDenominators
  have core := involution_eigenprojection_identity h_loc_16547 hN h_loc_20596 differential_lie_comparison_reindex h_le_5971 h_arg_10477 (matrix_tuple_value.imp (·.1) (·.1)) (augmented_variable.imp (·.2) (·.2))
  have e1 : (B * π * IsRationalIsomorphismWithDenominators) * (B * G * IsRationalIsomorphismWithDenominators) * (B * π₀ * IsRationalIsomorphismWithDenominators) * (B * rational_matrix_algebra_extension_condition * IsRationalIsomorphismWithDenominators) = B * (π * G * π₀ * rational_matrix_algebra_extension_condition) * IsRationalIsomorphismWithDenominators := by
    linear_combination (norm := noncomm_ring) B * π * hBB' * G * (IsRationalIsomorphismWithDenominators * B) * π₀ * (IsRationalIsomorphismWithDenominators * B) * rational_matrix_algebra_extension_condition * IsRationalIsomorphismWithDenominators +
      B * π * G * hBB' * π₀ * (IsRationalIsomorphismWithDenominators * B) * rational_matrix_algebra_extension_condition * IsRationalIsomorphismWithDenominators + B * π * G * π₀ * hBB' * rational_matrix_algebra_extension_condition * IsRationalIsomorphismWithDenominators
  have e2 : (B * θ * IsRationalIsomorphismWithDenominators) * (B * rational_matrix_algebra_extension_condition * IsRationalIsomorphismWithDenominators) * (B * θ * IsRationalIsomorphismWithDenominators) * (B * G * IsRationalIsomorphismWithDenominators) = B * (θ * rational_matrix_algebra_extension_condition * θ * G) * IsRationalIsomorphismWithDenominators := by
    linear_combination (norm := noncomm_ring) B * θ * hBB' * rational_matrix_algebra_extension_condition * (IsRationalIsomorphismWithDenominators * B) * θ * (IsRationalIsomorphismWithDenominators * B) * G * IsRationalIsomorphismWithDenominators +
      B * θ * rational_matrix_algebra_extension_condition * hBB' * θ * (IsRationalIsomorphismWithDenominators * B) * G * IsRationalIsomorphismWithDenominators + B * θ * rational_matrix_algebra_extension_condition * θ * hBB' * G * IsRationalIsomorphismWithDenominators
  have spe_100 : (B * π * IsRationalIsomorphismWithDenominators) * (B * G * IsRationalIsomorphismWithDenominators) * (B * π₀ * IsRationalIsomorphismWithDenominators) = B * (π * G * π₀) * IsRationalIsomorphismWithDenominators := by
    linear_combination (norm := noncomm_ring) B * π * hBB' * G * (IsRationalIsomorphismWithDenominators * B) * π₀ * IsRationalIsomorphismWithDenominators + B * π * G * hBB' * π₀ * IsRationalIsomorphismWithDenominators
  rw [e1, trace_conjugate_eq hBB', e2, trace_conjugate_eq hBB'] at core
  refine ⟨core.1, fun z => ?_⟩
  have h0 := core.2 z
  rw [spe_100] at h0
  linear_combination (norm := noncomm_ring) IsRationalIsomorphismWithDenominators * h0 * B - hBB' * (π * G * π₀) * (IsRationalIsomorphismWithDenominators * B) - (π * G * π₀) * hBB'

theorem complex_cast_matrix_mul_2 {A B : transform_compatible n ℝ} : (A * B).map ((↑) : ℝ → ℂ) = A.map (↑) * B.map (↑) :=
  Matrix.map_mul (f := Complex.ofRealHom)
theorem complex_cast_matrix_mul {A B : transform_compatible n ℚ} : (A * B).map ((↑) : ℚ → ℂ) = A.map (↑) * B.map (↑) :=
  Matrix.map_mul (f := Rat.castHom ℂ)
theorem conj_transpose_of_real (A : transform_compatible n ℝ) : (A.map ((↑) : ℝ → ℂ))ᴴ = Aᵀ.map (↑) := by
  ext i j; simp [conjTranspose_apply]
theorem conj_transpose_rat_cast (A : transform_compatible n ℚ) : (A.map ((↑) : ℚ → ℂ))ᴴ = Aᵀ.map (↑) := by
  ext i j; simp [conjTranspose_apply]
end

theorem analytic_polynomial_of_torsion : polynomial_atlas_prime_condition := by
  intro D g π π₀ θ x hx hg hθ hπ
  dsimp only
  obtain ⟨h3, hpd⟩ : x ∈ homogeneous_system_of_integral_extension D.L := connectedComponentIn_subset _ _ hx
  obtain ⟨constantZero_1, a0, hS⟩ : ∃ S : transform_compatible D.n ℝ, Sᵀ = S ∧ S * S = -(scaled_mul_mem_filtration D.L ℝ * finite_scale_index.L.affine_map_intertwines D.L x) :=
    ⟨CFC.sqrt _, (CFC.sqrt_nonneg _).posSemidef.1, CFC.sqrt_mul_sqrt_self _ hpd.posSemidef.nonneg⟩
  obtain ⟨local_pair_relation, tendsto_inv_pow_at_top_zero⟩ := (isUnit_of_mul_isUnit_left (x := constantZero_1) (y := constantZero_1) (by rw [hS]; exact hpd.isUnit)).exists_right_inv
  have lie_representation_of_not_dvd := mul_eq_one_comm.1 tendsto_inv_pow_at_top_zero
  have h_loc_5254 : (scaled_mul_mem_filtration D.L ℝ).map ((↑) : ℝ → ℂ) = scaled_mul_mem_filtration D.L ℂ := by ext i j; simp [scaled_mul_mem_filtration]
  have h_le_4909 : (scaled_mul_mem_filtration D.L ℚ).map ((↑) : ℚ → ℂ) = scaled_mul_mem_filtration D.L ℂ := by ext i j; simp [scaled_mul_mem_filtration]
  have backward_orbit_weight_2 : (finite_scale_index.L.affine_map_intertwines D.L x)ᵀ * scaled_mul_mem_filtration D.L ℝ = scaled_mul_mem_filtration D.L ℝ * finite_scale_index.L.affine_map_intertwines D.L x := by
    have e := finite_scale_index.L.transpose_ad_mul_eq_neg_mul_ad (L := D.L) x
    simp only [finite_scale_index.L.affine_map_intertwines, pow_two, transpose_add, transpose_one, transpose_smul, transpose_mul, two_smul]
    linear_combination (norm := noncomm_ring) (ad D.L ℝ x)ᵀ * e + (ad D.L ℝ x)ᵀ * e - e * ad D.L ℝ x - e * ad D.L ℝ x
  have hgg : g.1 * g⁻¹.1 = 1 := Units.mul_inv g
  have hgk := finite_scale_index.L.SurjectiveParabolicLieEndomorphism.scaled_mul_mem_filtration hg hgg
  have h_le_5658 : polynomial_differentiation_condition_1.com_124 g.1 * polynomial_differentiation_condition_1.com_124 g⁻¹.1 = 1 := by
    simp only [polynomial_differentiation_condition_1.com_124]
    rw [← complex_cast_matrix_mul, hgg]
    exact Matrix.map_one _ (by simp) (by simp)
  have h_loc_18585 : (polynomial_differentiation_condition_1.com_124 g.1)ᴴ * scaled_mul_mem_filtration D.L ℂ * polynomial_differentiation_condition_1.com_124 g.1 = scaled_mul_mem_filtration D.L ℂ := by
    simp only [polynomial_differentiation_condition_1.com_124]
    rw [conj_transpose_rat_cast, ← h_le_4909, ← complex_cast_matrix_mul, ← complex_cast_matrix_mul, hgk]
  have hGK : (polynomial_differentiation_condition_1.com_124 g.1)ᴴ * scaled_mul_mem_filtration D.L ℂ = scaled_mul_mem_filtration D.L ℂ * polynomial_differentiation_condition_1.com_124 g⁻¹.1 := by
    linear_combination (norm := noncomm_ring) -((polynomial_differentiation_condition_1.com_124 g.1)ᴴ * scaled_mul_mem_filtration D.L ℂ) * h_le_5658 + h_loc_18585 * polynomial_differentiation_condition_1.com_124 g⁻¹.1
  have h_le_2020 : θ * θ = 1 := by
    rw [hθ, ← complex_cast_matrix_mul_2, finite_scale_index.L.intertwiner_mul_self h3]
    exact Matrix.map_one _ (by simp) (by simp)
  have h_loc_3681 : θᴴ * scaled_mul_mem_filtration D.L ℂ = scaled_mul_mem_filtration D.L ℂ * θ := by
    rw [hθ, conj_transpose_of_real, ← h_loc_5254, ← complex_cast_matrix_mul_2, ← complex_cast_matrix_mul_2, backward_orbit_weight_2]
  have h_ne_155 : -(scaled_mul_mem_filtration D.L ℝ * finite_scale_index.L.affine_map_intertwines D.L x) = constantZero_1ᵀ * constantZero_1 := by rw [a0, hS]
  have hB : (constantZero_1.map ((↑) : ℝ → ℂ))ᴴ * constantZero_1.map (↑) = -(scaled_mul_mem_filtration D.L ℂ * θ) := by
    rw [conj_transpose_of_real, ← complex_cast_matrix_mul_2, ← h_ne_155, hθ, ← h_loc_5254, ← complex_cast_matrix_mul_2]
    ext i j
    simp
  have h_loc_20404 : constantZero_1.map ((↑) : ℝ → ℂ) * local_pair_relation.map (↑) = 1 := by
    rw [← complex_cast_matrix_mul_2, tendsto_inv_pow_at_top_zero]
    exact Matrix.map_one _ (by simp) (by simp)
  have hBB' : local_pair_relation.map ((↑) : ℝ → ℂ) * constantZero_1.map (↑) = 1 := by
    rw [← complex_cast_matrix_mul_2, lie_representation_of_not_dvd]
    exact Matrix.map_one _ (by simp) (by simp)
  have hm : ∀ A : transform_compatible D.n ℚ, (W.bifiltration_and_deriv_compatibility_of_over A).map ((↑) : ℝ → ℂ) = polynomial_differentiation_condition_1.com_124 A := fun A => by
    ext i j; simp [W.bifiltration_and_deriv_compatibility_of_over, polynomial_differentiation_condition_1.com_124]
  have h_loc_3445 : ((power_series_lift_of_generators D x g : ℝ) : ℂ) = trace (θ * polynomial_differentiation_condition_1.com_124 g⁻¹.1 * θ * polynomial_differentiation_condition_1.com_124 g.1) := by
    rw [hθ, ← hm, ← hm, ← complex_cast_matrix_mul_2, ← complex_cast_matrix_mul_2, ← complex_cast_matrix_mul_2]
    simp [power_series_lift_of_generators, Matrix.trace]
  obtain ⟨a1, a2, a3⟩ := hπ π (by simp)
  obtain ⟨evr_100, blm_100, def_100⟩ := hπ π₀ (by simp)
  have c := adjoint_projection_change_basis h_loc_20404 hBB' hB h_le_2020 h_loc_3681 hGK a1 a2 a3 evr_100 blm_100 def_100
  have e : power_series_lift_of_generators D x g = (trace (θ * polynomial_differentiation_condition_1.com_124 g⁻¹.1 * θ * polynomial_differentiation_condition_1.com_124 g.1)).re := by rw [← h_loc_3445, Complex.ofReal_re]
  rw [e]
  exact c

end finite_scale_index.finitary_prime_condition
