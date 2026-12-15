import Mathlib
import P.EventuallyAndOfFieldExtensions_M17692
import P.SignedLevelActionGrowthBounds_M80857
set_option autoImplicit false

noncomputable section
namespace SiegelGeometry
open Matrix Complex
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

private lemma period_matrix_product_eq_sub (t u : WittCoordinateLift g) : derivation_to_triples t * stacked_period_matrix u = u - t := by
  simp [derivation_to_triples, stacked_period_matrix, fromCols_mul_fromRows, sub_eq_add_neg]

private lemma period_matrix_difference_identity (u D : WittCoordinateLift g) (h₁ : D * D⁻¹ = 1) (h₂ : D⁻¹ * D = 1) :
    stacked_period_matrix (u + D) * D⁻¹ * derivation_to_triples u - stacked_period_matrix u * D⁻¹ * derivation_to_triples (u + D) = 1 := by
  have hl : ∀ X : WittCoordinateLift g, D * (D⁻¹ * X) = X := fun X => by rw [← Matrix.mul_assoc, h₁, Matrix.one_mul]
  simp only [stacked_period_matrix, derivation_to_triples]
  rw [Matrix.mul_assoc, Matrix.mul_assoc, mul_fromCols D⁻¹, mul_fromCols D⁻¹, fromRows_mul_fromCols,
    fromRows_mul_fromCols, sub_eq_add_neg, fromBlocks_neg, fromBlocks_add, ← fromBlocks_one, fromBlocks_inj]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · simp only [Matrix.mul_neg, Matrix.mul_add, Matrix.add_mul, Matrix.one_mul, Matrix.mul_one, h₁, h₂, hl]
    abel

private lemma period_matrix_forward_transform (u D W s : WittCoordinateLift g) (hD : D⁻¹ * D = 1) (hW : W * (D⁻¹ + s) = 1) :
    (1 + stacked_period_matrix u * s * derivation_to_triples u) * stacked_period_matrix (u + D) = stacked_period_matrix (u + W) * (1 + s * D) := by
  have h_loc_7224 : W + W * s * D = D := by
    calc W + W * s * D = W * (D⁻¹ + s) * D := by
          rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc W D⁻¹ D, hD, Matrix.mul_one]
      _ = D := by rw [hW, Matrix.one_mul]
  have hlo_102 : (u + W) * (1 + s * D) = u + D + u * s * D := by
    have h : (u + W) * (1 + s * D) = u + u * s * D + (W + W * s * D) := by
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.mul_assoc]; abel
    rw [h, h_loc_7224]; abel
  rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc (stacked_period_matrix u * s), period_matrix_product_eq_sub, add_sub_cancel_left]
  simp only [stacked_period_matrix, fromRows_mul, hlo_102, Matrix.one_mul]
  ext (i | i) j <;> simp [add_assoc]

private lemma dual_period_matrix_transform (u D W s : WittCoordinateLift g) (hD : D * D⁻¹ = 1) (hW : (D⁻¹ + s) * W = 1) :
    derivation_to_triples (u + D) * (1 - stacked_period_matrix u * s * derivation_to_triples u) = (1 + D * s) * derivation_to_triples (u + W) := by
  have h_loc_2549 : W + D * s * W = D := by
    calc W + D * s * W = D * (D⁻¹ + s) * W := by
          rw [Matrix.mul_add, Matrix.add_mul, hD, Matrix.one_mul]
      _ = D := by rw [Matrix.mul_assoc, hW, Matrix.mul_one]
  have hlo_102 : (1 + D * s) * (-(u + W)) = -(u + D) + D * s * (-u) := by
    have h : (1 + D * s) * (-(u + W)) = -(u + D * s * u) - (W + D * s * W) := by
      simp only [Matrix.mul_neg, Matrix.mul_add, Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc]; abel
    rw [h, h_loc_2549, Matrix.mul_neg]; abel
  have h1 : derivation_to_triples (u + D) * (stacked_period_matrix u * s * derivation_to_triples u) = -(D * s * derivation_to_triples u) := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, period_matrix_product_eq_sub, sub_add_cancel_left, Matrix.neg_mul,
      Matrix.neg_mul]
  rw [Matrix.mul_sub, Matrix.mul_one, h1, sub_neg_eq_add]
  simp only [derivation_to_triples, mul_fromCols, hlo_102, Matrix.mul_one]
  ext i (j | j) <;> simp

private lemma period_matrix_inverse_transform (u D W s : WittCoordinateLift g) (hD : D * D⁻¹ = 1) (hW : (D⁻¹ + s) * W = 1) :
    (1 - stacked_period_matrix u * s * derivation_to_triples u) * stacked_period_matrix (u + W) = stacked_period_matrix (u + D) * (1 - s * W) := by
  have h_loc_2549 : W + D * s * W = D := by
    calc W + D * s * W = D * (D⁻¹ + s) * W := by
          rw [Matrix.mul_add, Matrix.add_mul, hD, Matrix.one_mul]
      _ = D := by rw [Matrix.mul_assoc, hW, Matrix.mul_one]
  have hlo_102 : (u + D) * (1 - s * W) = u + W - u * s * W := by
    have h : (u + D) * (1 - s * W) = u - u * s * W + (D - D * s * W) := by
      simp only [Matrix.mul_sub, Matrix.add_mul, Matrix.mul_one, Matrix.mul_assoc]; abel
    rw [h, sub_eq_of_eq_add h_loc_2549.symm]; abel
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc (stacked_period_matrix u * s), period_matrix_product_eq_sub, add_sub_cancel_left]
  simp only [stacked_period_matrix, fromRows_mul, hlo_102, Matrix.one_mul]
  ext (i | i) j <;> simp [sub_eq_add_neg]

private lemma period_operator_square_zero (τ₀ s : WittCoordinateLift g) : hermitian_pairing_eq_twice_norm_sq τ₀ s * hermitian_pairing_eq_twice_norm_sq τ₀ s = 0 := by
  simp only [hermitian_pairing_eq_twice_norm_sq, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (derivation_to_triples (disjoint_average_norm_dist_bounds τ₀)) (stacked_period_matrix (disjoint_average_norm_dist_bounds τ₀)), period_matrix_product_eq_sub, sub_self]
  simp

private lemma stacked_period_matrix_identity (τ : WittCoordinateLift g) (hτ : (τ.map im).PosDef) (c : ℂ) (hc : c * c = -1) (z : WittCoordinateLift g)
    (hz : z = (τ.map re).map ofReal + c • (τ.map im).map ofReal) :
    toC (complex_of_rooted_direction_system τ) * stacked_period_matrix z = c • stacked_period_matrix z ∧ derivation_to_triples z * toC (complex_of_rooted_direction_system τ) = -c • derivation_to_triples z := by
  set F : Matrix (Fin g) (Fin g) ℝ →+* WittCoordinateLift g := (ofRealHom : ℝ →+* ℂ).mapMatrix
  have hF : ∀ A : Matrix (Fin g) (Fin g) ℝ, A.map ofReal = F A := fun _ => rfl
  have dif_105 : IsUnit (τ.map im).det := (Matrix.isUnit_iff_isUnit_det _).1 hτ.isUnit
  have h₁ : F (τ.map im) * F (τ.map im)⁻¹ = 1 := by
    rw [← map_mul, Matrix.mul_nonsing_inv _ dif_105, map_one]
  have h₂ : F (τ.map im)⁻¹ * F (τ.map im) = 1 := by
    rw [← map_mul, Matrix.nonsing_inv_mul _ dif_105, map_one]
  have h₁' : ∀ M : WittCoordinateLift g, F (τ.map im) * (F (τ.map im)⁻¹ * M) = M := fun M => by
    rw [← Matrix.mul_assoc, h₁, Matrix.one_mul]
  have h₂' : ∀ M : WittCoordinateLift g, F (τ.map im)⁻¹ * (F (τ.map im) * M) = M := fun M => by
    rw [← Matrix.mul_assoc, h₂, Matrix.one_mul]
  have hcx : toC (complex_of_rooted_direction_system τ) = fromBlocks (F (τ.map re) * F (τ.map im)⁻¹)
      (-(F (τ.map im) + F (τ.map re) * F (τ.map im)⁻¹ * F (τ.map re))) (F (τ.map im)⁻¹)
      (-(F (τ.map im)⁻¹ * F (τ.map re))) := by
    rw [toC, complex_of_rooted_direction_system, fromBlocks_map]
    simp only [hF, map_mul, map_add, map_neg]
  rw [hF, hF] at hz
  subst hz
  have hr : ∀ (A B : WittCoordinateLift g), c • fromRows A B = fromRows (c • A) (c • B) := fun A B => by
    ext (i | i) j <;> simp
  have hl : ∀ (A B : WittCoordinateLift g), -c • fromCols A B = fromCols (-c • A) (-c • B) := fun A B => by
    ext i (j | j) <;> simp
  refine ⟨?_, ?_⟩
  · rw [hcx, stacked_period_matrix, fromBlocks_mul_fromRows, hr]
    congr 1
    · simp only [mul_add, Matrix.mul_smul, Matrix.mul_assoc, h₂, Matrix.mul_one, smul_add, smul_smul,
        hc, neg_one_smul, neg_add]
      abel
    · simp only [mul_add, Matrix.mul_smul, h₂, Matrix.mul_one]
      abel
  · rw [hcx, derivation_to_triples, fromCols_mul_fromBlocks, hl]
    congr 1
    · simp only [Matrix.one_mul, Matrix.neg_mul, add_mul, Matrix.smul_mul, h₁, neg_add, neg_smul]
      abel
    · simp only [Matrix.one_mul, Matrix.mul_neg, add_mul, Matrix.smul_mul, Matrix.mul_assoc,
        h₁', neg_neg, smul_add, smul_neg, smul_smul, hc, neg_smul, one_smul, neg_add, neg_mul]
      abel

private lemma matrix_eq_real_add_imag_1 (τ : WittCoordinateLift g) : τ = (τ.map re).map ofReal + I • (τ.map im).map ofReal := by
  ext i j
  apply Complex.ext <;> simp

private lemma complex_differential_decomposition (τ : WittCoordinateLift g) : disjoint_average_norm_dist_bounds τ = (τ.map re).map ofReal + (-I) • (τ.map im).map ofReal := by
  ext i j
  apply Complex.ext <;> simp [disjoint_average_norm_dist_bounds]

private lemma period_matrix_fixed {τ : WittCoordinateLift g} (hτ : τ ∈ exi_130 g) : exists_bounded_conjugate_cocharacter τ * stacked_period_matrix τ = stacked_period_matrix τ := by
  rw [exists_bounded_conjugate_cocharacter, Matrix.smul_mul, (stacked_period_matrix_identity τ hτ.2 I I_mul_I τ (matrix_eq_real_add_imag_1 τ)).1, smul_smul]
  simp

private lemma stacked_period_matrix_neg {τ : WittCoordinateLift g} (hτ : τ ∈ exi_130 g) : exists_bounded_conjugate_cocharacter τ * stacked_period_matrix (disjoint_average_norm_dist_bounds τ) = -stacked_period_matrix (disjoint_average_norm_dist_bounds τ) := by
  rw [exists_bounded_conjugate_cocharacter, Matrix.smul_mul, (stacked_period_matrix_identity τ hτ.2 (-I) (by simp) (disjoint_average_norm_dist_bounds τ) (complex_differential_decomposition τ)).1, smul_smul]
  simp

private lemma conjugate_cocharacter_eq {τ : WittCoordinateLift g} (hτ : τ ∈ exi_130 g) : derivation_to_triples (disjoint_average_norm_dist_bounds τ) * exists_bounded_conjugate_cocharacter τ = derivation_to_triples (disjoint_average_norm_dist_bounds τ) := by
  rw [exists_bounded_conjugate_cocharacter, Matrix.mul_smul, (stacked_period_matrix_identity τ hτ.2 (-I) (by simp) (disjoint_average_norm_dist_bounds τ) (complex_differential_decomposition τ)).2, smul_smul]
  simp

private lemma cocharacter_mul_pairing_eq_neg {τ₀ : WittCoordinateLift g} (h_loc_6163 : τ₀ ∈ exi_130 g) (s : WittCoordinateLift g) :
    hermitian_pairing_eq_twice_norm_sq τ₀ s * exists_bounded_conjugate_cocharacter τ₀ = hermitian_pairing_eq_twice_norm_sq τ₀ s ∧ exists_bounded_conjugate_cocharacter τ₀ * hermitian_pairing_eq_twice_norm_sq τ₀ s = -hermitian_pairing_eq_twice_norm_sq τ₀ s := by
  refine ⟨?_, ?_⟩
  · rw [hermitian_pairing_eq_twice_norm_sq, Matrix.mul_assoc, conjugate_cocharacter_eq h_loc_6163]
  · simp only [hermitian_pairing_eq_twice_norm_sq, ← Matrix.mul_assoc, stacked_period_matrix_neg h_loc_6163, Matrix.neg_mul]

private lemma dual_period_translate {τ₀ : WittCoordinateLift g} (h_loc_6163 : τ₀ ∈ exi_130 g) (hD : IsUnit (τ₀ - disjoint_average_norm_dist_bounds τ₀).det)
    (s : WittCoordinateLift g) (hs : IsUnit ((τ₀ - disjoint_average_norm_dist_bounds τ₀)⁻¹ + s).det) (w : HomogeneousDerivationPolynomial g ℂ) (hw : weighted_witt_matrix_condition w (translate_witt_lift τ₀ s)) :
    derivation_to_triples τ₀ * (1 - hermitian_pairing_eq_twice_norm_sq τ₀ s) * cont_diff_at_complex_linear_apply w (exists_bounded_conjugate_cocharacter τ₀ + (2 : ℂ) • hermitian_pairing_eq_twice_norm_sq τ₀ s) * (1 + hermitian_pairing_eq_twice_norm_sq τ₀ s) * stacked_period_matrix τ₀ = 0 := by
  have hD1 : (τ₀ - disjoint_average_norm_dist_bounds τ₀) * (τ₀ - disjoint_average_norm_dist_bounds τ₀)⁻¹ = 1 := mul_nonsing_inv _ hD
  have analytic_norm_bound_eq : (τ₀ - disjoint_average_norm_dist_bounds τ₀)⁻¹ * (τ₀ - disjoint_average_norm_dist_bounds τ₀) = 1 := nonsing_inv_mul _ hD
  have polynomial_condition_6 : ((τ₀ - disjoint_average_norm_dist_bounds τ₀)⁻¹ + s) * ((τ₀ - disjoint_average_norm_dist_bounds τ₀)⁻¹ + s)⁻¹ = 1 := mul_nonsing_inv _ hs
  have polynomial_compatibility_6 : ((τ₀ - disjoint_average_norm_dist_bounds τ₀)⁻¹ + s)⁻¹ * ((τ₀ - disjoint_average_norm_dist_bounds τ₀)⁻¹ + s) = 1 := nonsing_inv_mul _ hs
  have h_loc_24040 : disjoint_average_norm_dist_bounds τ₀ + (τ₀ - disjoint_average_norm_dist_bounds τ₀) = τ₀ := add_sub_cancel _ _
  have hξ : hermitian_pairing_eq_twice_norm_sq τ₀ s = stacked_period_matrix (disjoint_average_norm_dist_bounds τ₀) * s * derivation_to_triples (disjoint_average_norm_dist_bounds τ₀) := rfl
  have hτ : translate_witt_lift τ₀ s = disjoint_average_norm_dist_bounds τ₀ + ((τ₀ - disjoint_average_norm_dist_bounds τ₀)⁻¹ + s)⁻¹ := rfl
  have hR := period_matrix_forward_transform (disjoint_average_norm_dist_bounds τ₀) (τ₀ - disjoint_average_norm_dist_bounds τ₀) _ s analytic_norm_bound_eq polynomial_compatibility_6
  have hL := dual_period_matrix_transform (disjoint_average_norm_dist_bounds τ₀) (τ₀ - disjoint_average_norm_dist_bounds τ₀) _ s hD1 polynomial_condition_6
  have hR' := period_matrix_inverse_transform (disjoint_average_norm_dist_bounds τ₀) (τ₀ - disjoint_average_norm_dist_bounds τ₀) _ s hD1 polynomial_condition_6
  rw [h_loc_24040, ← hξ, ← hτ] at hR hL hR'
  have int_109 : exists_bounded_conjugate_cocharacter τ₀ + (2 : ℂ) • hermitian_pairing_eq_twice_norm_sq τ₀ s = (1 + hermitian_pairing_eq_twice_norm_sq τ₀ s) * exists_bounded_conjugate_cocharacter τ₀ * (1 - hermitian_pairing_eq_twice_norm_sq τ₀ s) := by
    obtain ⟨h₁, h₂⟩ := cocharacter_mul_pairing_eq_neg h_loc_6163 s
    rw [add_mul, Matrix.one_mul, h₁, mul_sub, Matrix.mul_one, add_mul, h₂, period_operator_square_zero, add_zero, two_smul]
    abel
  have hk : derivation_to_triples (translate_witt_lift τ₀ s) * (exists_bounded_conjugate_cocharacter τ₀ + (2 : ℂ) • hermitian_pairing_eq_twice_norm_sq τ₀ s) * stacked_period_matrix (translate_witt_lift τ₀ s) = 0 := by
    rw [int_109]
    simp only [Matrix.mul_assoc]
    rw [hR', ← Matrix.mul_assoc (exists_bounded_conjugate_cocharacter τ₀), period_matrix_fixed h_loc_6163, ← Matrix.mul_assoc (1 + hermitian_pairing_eq_twice_norm_sq τ₀ s), hR]
    simp only [← Matrix.mul_assoc, period_matrix_product_eq_sub, sub_self, Matrix.zero_mul]
  have hk' := (hw _).1 hk
  rw [Matrix.mul_assoc _ (1 + hermitian_pairing_eq_twice_norm_sq τ₀ s), hR, hL]
  calc _ = (1 + (τ₀ - disjoint_average_norm_dist_bounds τ₀) * s) * (derivation_to_triples (translate_witt_lift τ₀ s) * cont_diff_at_complex_linear_apply w (exists_bounded_conjugate_cocharacter τ₀ + (2 : ℂ) • hermitian_pairing_eq_twice_norm_sq τ₀ s) *
        stacked_period_matrix (translate_witt_lift τ₀ s)) * (1 + s * (τ₀ - disjoint_average_norm_dist_bounds τ₀)) := by simp only [Matrix.mul_assoc]
    _ = 0 := by rw [hk', Matrix.mul_zero, Matrix.zero_mul]

private lemma iterated_transform_add (v : HomogeneousDerivationPolynomial g ℂ) (Y Z : upper_half_plane_relation g ℂ) : cont_diff_at_complex_linear_apply v (Y + Z) = cont_diff_at_complex_linear_apply v Y + cont_diff_at_complex_linear_apply v Z := by
  ext i j
  simp [cont_diff_at_complex_linear_apply, mul_add, Finset.sum_add_distrib]

private lemma eval_homogeneous_smul (v : HomogeneousDerivationPolynomial g ℂ) (c : ℂ) (Y : upper_half_plane_relation g ℂ) : cont_diff_at_complex_linear_apply v (c • Y) = c • cont_diff_at_complex_linear_apply v Y := by
  ext i j
  simp [cont_diff_at_complex_linear_apply, Finset.mul_sum, mul_left_comm]

private lemma linear_apply_sub (v : HomogeneousDerivationPolynomial g ℂ) (Y Z : upper_half_plane_relation g ℂ) : cont_diff_at_complex_linear_apply v (Y - Z) = cont_diff_at_complex_linear_apply v Y - cont_diff_at_complex_linear_apply v Z := by
  ext i j
  simp [cont_diff_at_complex_linear_apply, mul_sub, Finset.sum_sub_distrib]

private lemma complexify_matrix_action_1 (v : HomogeneousDerivationPolynomial g ℤ) (Y : upper_half_plane_relation g ℝ) :
    cont_diff_at_complex_linear_apply (v.map (Int.cast : ℤ → ℂ)) (toC Y) = toC (cont_diff_at_complex_linear_apply (v.map (Int.cast : ℤ → ℝ)) Y) := by
  ext i j
  simp [cont_diff_at_complex_linear_apply, toC]

private lemma to_complex_mul (A B : upper_half_plane_relation g ℝ) : toC (A * B) = toC A * toC B :=
  Matrix.map_mul (f := Complex.ofRealHom)

private lemma complexify_sub (A B : upper_half_plane_relation g ℝ) : toC (A - B) = toC A - toC B := by
  ext i j
  simp [toC]

private lemma to_complex_smul (r : ℝ) (A : upper_half_plane_relation g ℝ) : toC (r • A) = (r : ℂ) • toC A := by
  ext i j
  simp [toC]

private lemma matrix_eq_real_add_imaginary (Y : upper_half_plane_relation g ℂ) : Y = toC (Y.map re) + I • toC (Y.map im) := by
  ext i j
  simp [toC, Complex.ext_iff]

private lemma weight_commutator_identity {μ Q : upper_half_plane_relation g ℂ} {a b : Matrix (power_series_order_ideal g) (Fin g) ℂ} {a' b' : Matrix (Fin g) (power_series_order_ideal g) ℂ}
    {E : WittCoordinateLift g} (hμ : μ * μ = 1) (hQ : μ * Q - Q * μ = -((2 : ℂ) • Q)) (hb : μ * b = -b) (hb' : b' * μ = b')
    (h1 : a * E * b' - b * E * a' = 1) (ha : a' * Q * a = 0) : Q = 0 := by
  have h_loc_775 : μ * Q = Q * μ - (2 : ℂ) • Q := by rw [← sub_eq_zero, ← sub_add, hQ]; simp
  have h_loc_5460 : Q * μ = μ * Q + (2 : ℂ) • Q := by rw [h_loc_775]; abel
  have e1 : μ * (Q * b) = (-3 : ℂ) • (Q * b) := by
    rw [← Matrix.mul_assoc, h_loc_775, Matrix.sub_mul, Matrix.mul_assoc, hb, Matrix.smul_mul, Matrix.mul_neg]
    module
  have hQb : Q * b = 0 := by
    have h_loc_102 : Q * b = (9 : ℂ) • (Q * b) := by
      calc Q * b = (μ * μ) * (Q * b) := by rw [hμ, Matrix.one_mul]
        _ = (9 : ℂ) • (Q * b) := by
          rw [Matrix.mul_assoc, e1, Matrix.mul_smul, e1, smul_smul]; norm_num
    have h_loc_9582 : (8 : ℂ) • (Q * b) = 0 := by
      rw [show (8 : ℂ) = 9 - 1 by norm_num, sub_smul, ← h_loc_102, one_smul, sub_self]
    exact (smul_eq_zero.1 h_loc_9582).resolve_left (by norm_num)
  have e2 : b' * Q * μ = (3 : ℂ) • (b' * Q) := by
    rw [Matrix.mul_assoc, h_loc_5460, Matrix.mul_add, ← Matrix.mul_assoc, hb', Matrix.mul_smul]
    module
  have h_loc_24222 : b' * Q = 0 := by
    have h_loc_102 : b' * Q = (9 : ℂ) • (b' * Q) := by
      calc b' * Q = b' * Q * (μ * μ) := by rw [hμ, Matrix.mul_one]
        _ = (9 : ℂ) • (b' * Q) := by
          rw [← Matrix.mul_assoc, e2, Matrix.smul_mul, e2, smul_smul]; norm_num
    have h_loc_9582 : (8 : ℂ) • (b' * Q) = 0 := by
      rw [show (8 : ℂ) = 9 - 1 by norm_num, sub_smul, ← h_loc_102, one_smul, sub_self]
    exact (smul_eq_zero.1 h_loc_9582).resolve_left (by norm_num)
  have shifted_commutator_sandwich_eq_zero : ∀ X : upper_half_plane_relation g ℂ, b' * (Q * X) = 0 := fun X => by rw [← Matrix.mul_assoc, h_loc_24222, Matrix.zero_mul]
  have mul_106 : ∀ X : Matrix (Fin g) (power_series_order_ideal g) ℂ, Q * (b * X) = 0 := fun X => by
    rw [← Matrix.mul_assoc, hQb, Matrix.zero_mul]
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : ∀ X : Matrix (Fin g) (power_series_order_ideal g) ℂ, a' * (Q * (a * X)) = 0 := fun X => by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ha, Matrix.zero_mul]
  calc Q = (a * E * b' - b * E * a') * Q * (a * E * b' - b * E * a') := by
        rw [h1, Matrix.one_mul, Matrix.mul_one]
    _ = 0 := by simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc, shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, Matrix.mul_zero,
        sub_self]

private lemma lie_subspace_of_small_range (h1 : coefficientNorm_1) (h3 : period_coordinate_list) (h5 : lie_trace_nondegeneracy) (h7 : PadicLieComparison) {τ₀ : WittCoordinateLift g}
    (h_loc_6163 : τ₀ ∈ exi_130 g) (hD : IsUnit (τ₀ - disjoint_average_norm_dist_bounds τ₀).det) {𝔥 : Lie g} {N : ℕ} {v : HomogeneousDerivationPolynomial g ℤ}
    (hN : lie_subspace_compatible 𝔥 τ₀) (hA : SmallRangeSequence 𝔥 τ₀) (hP : HomogeneousMetricData 𝔥 N v) :
    cont_diff_at_complex_linear_apply (v.map (Int.cast : ℤ → ℂ)) (exists_bounded_conjugate_cocharacter τ₀) = (N : ℂ) • exists_bounded_conjugate_cocharacter τ₀ ∧ ∀ s : WittCoordinateLift g, s.IsSymm →
      derivation_to_triples τ₀ * (cont_diff_at_complex_linear_apply (v.map (Int.cast : ℤ → ℂ)) (hermitian_pairing_eq_twice_norm_sq τ₀ s) - (N : ℂ) • hermitian_pairing_eq_twice_norm_sq τ₀ s) * stacked_period_matrix τ₀ = 0 →
        s ∈ slice 𝔥 τ₀ := by
  obtain ⟨-, -, -, -, -, h_loc_10773⟩ := h5 g 𝔥 τ₀ hN
  obtain ⟨heR, heN, -, h_arg_5838⟩ := h_loc_10773 N v hP
  have hK : ∀ A : upper_half_plane_relation g ℝ, cont_diff_at_complex_linear_apply (v.map (Int.cast : ℤ → ℂ)) (toC (complex_of_rooted_direction_system τ₀) * toC A - toC A * toC (complex_of_rooted_direction_system τ₀)) =
      toC (complex_of_rooted_direction_system τ₀) * cont_diff_at_complex_linear_apply (v.map (Int.cast : ℤ → ℂ)) (toC A) -
        cont_diff_at_complex_linear_apply (v.map (Int.cast : ℤ → ℂ)) (toC A) * toC (complex_of_rooted_direction_system τ₀) := by
    intro A
    rw [← to_complex_mul, ← to_complex_mul, ← complexify_sub, complexify_matrix_action_1, h_arg_5838, complexify_matrix_action_1, complexify_sub, to_complex_mul, to_complex_mul]
  have h_loc_22746 : ∀ Y : upper_half_plane_relation g ℂ, cont_diff_at_complex_linear_apply (v.map (Int.cast : ℤ → ℂ)) (exists_bounded_conjugate_cocharacter τ₀ * Y - Y * exists_bounded_conjugate_cocharacter τ₀) =
      exists_bounded_conjugate_cocharacter τ₀ * cont_diff_at_complex_linear_apply (v.map (Int.cast : ℤ → ℂ)) Y - cont_diff_at_complex_linear_apply (v.map (Int.cast : ℤ → ℂ)) Y * exists_bounded_conjugate_cocharacter τ₀ := by
    intro Y
    have hY := matrix_eq_real_add_imaginary Y
    have key : toC (complex_of_rooted_direction_system τ₀) * Y - Y * toC (complex_of_rooted_direction_system τ₀) =
        (toC (complex_of_rooted_direction_system τ₀) * toC (Y.map re) - toC (Y.map re) * toC (complex_of_rooted_direction_system τ₀)) +
          I • (toC (complex_of_rooted_direction_system τ₀) * toC (Y.map im) - toC (Y.map im) * toC (complex_of_rooted_direction_system τ₀)) := by
      conv_lhs => rw [hY]
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, smul_sub]
      abel
    have h_loc_7328 : cont_diff_at_complex_linear_apply (v.map (Int.cast : ℤ → ℂ)) (toC (complex_of_rooted_direction_system τ₀) * Y - Y * toC (complex_of_rooted_direction_system τ₀)) =
        toC (complex_of_rooted_direction_system τ₀) * cont_diff_at_complex_linear_apply (v.map (Int.cast : ℤ → ℂ)) Y - cont_diff_at_complex_linear_apply (v.map (Int.cast : ℤ → ℂ)) Y * toC (complex_of_rooted_direction_system τ₀) := by
      rw [key, iterated_transform_add, eval_homogeneous_smul, hK, hK]
      conv_rhs => rw [hY, iterated_transform_add, eval_homogeneous_smul]
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, smul_sub]
      abel
    simp only [exists_bounded_conjugate_cocharacter, Matrix.smul_mul, Matrix.mul_smul]
    rw [← smul_sub, eval_homogeneous_smul, h_loc_7328, smul_sub]
  have h_loc_24055 : cont_diff_at_complex_linear_apply (v.map (Int.cast : ℤ → ℂ)) (exists_bounded_conjugate_cocharacter τ₀) = (N : ℂ) • exists_bounded_conjugate_cocharacter τ₀ := by
    rw [exists_bounded_conjugate_cocharacter, eval_homogeneous_smul, complexify_matrix_action_1, heN _ hA.2.2, to_complex_smul, smul_comm, Complex.ofReal_natCast]
  refine ⟨h_loc_24055, fun s hs h => ?_⟩
  have h_le_2225 : exists_bounded_conjugate_cocharacter τ₀ * exists_bounded_conjugate_cocharacter τ₀ = 1 := by
    have hm1 : toC (-1 : upper_half_plane_relation g ℝ) = -1 := by ext i j; simp [toC, Matrix.one_apply, apply_ite]
    rw [exists_bounded_conjugate_cocharacter, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← to_complex_mul, ((h1 g).1 τ₀ h_loc_6163).1, hm1]
    simp
  obtain ⟨hξμ, h_arg_6716⟩ := cocharacter_mul_pairing_eq_neg h_loc_6163 s
  have eventually_det_norm_controls_sum : exists_bounded_conjugate_cocharacter τ₀ * hermitian_pairing_eq_twice_norm_sq τ₀ s - hermitian_pairing_eq_twice_norm_sq τ₀ s * exists_bounded_conjugate_cocharacter τ₀ = (-2 : ℂ) • hermitian_pairing_eq_twice_norm_sq τ₀ s := by
    rw [h_arg_6716, hξμ]; module
  have h_loc_1855 : exists_bounded_conjugate_cocharacter τ₀ * cont_diff_at_complex_linear_apply (v.map (Int.cast : ℤ → ℂ)) (hermitian_pairing_eq_twice_norm_sq τ₀ s) - cont_diff_at_complex_linear_apply (v.map (Int.cast : ℤ → ℂ)) (hermitian_pairing_eq_twice_norm_sq τ₀ s) * exists_bounded_conjugate_cocharacter τ₀ =
      (-2 : ℂ) • cont_diff_at_complex_linear_apply (v.map (Int.cast : ℤ → ℂ)) (hermitian_pairing_eq_twice_norm_sq τ₀ s) := by
    rw [← h_loc_22746, eventually_det_norm_controls_sum, eval_homogeneous_smul]
  have hQ : exists_bounded_conjugate_cocharacter τ₀ * (cont_diff_at_complex_linear_apply (v.map (Int.cast : ℤ → ℂ)) (hermitian_pairing_eq_twice_norm_sq τ₀ s) - (N : ℂ) • hermitian_pairing_eq_twice_norm_sq τ₀ s) -
      (cont_diff_at_complex_linear_apply (v.map (Int.cast : ℤ → ℂ)) (hermitian_pairing_eq_twice_norm_sq τ₀ s) - (N : ℂ) • hermitian_pairing_eq_twice_norm_sq τ₀ s) * exists_bounded_conjugate_cocharacter τ₀ =
        -((2 : ℂ) • (cont_diff_at_complex_linear_apply (v.map (Int.cast : ℤ → ℂ)) (hermitian_pairing_eq_twice_norm_sq τ₀ s) - (N : ℂ) • hermitian_pairing_eq_twice_norm_sq τ₀ s)) := by
    have e : exists_bounded_conjugate_cocharacter τ₀ * (cont_diff_at_complex_linear_apply (v.map (Int.cast : ℤ → ℂ)) (hermitian_pairing_eq_twice_norm_sq τ₀ s) - (N : ℂ) • hermitian_pairing_eq_twice_norm_sq τ₀ s) -
        (cont_diff_at_complex_linear_apply (v.map (Int.cast : ℤ → ℂ)) (hermitian_pairing_eq_twice_norm_sq τ₀ s) - (N : ℂ) • hermitian_pairing_eq_twice_norm_sq τ₀ s) * exists_bounded_conjugate_cocharacter τ₀ =
        (exists_bounded_conjugate_cocharacter τ₀ * cont_diff_at_complex_linear_apply (v.map (Int.cast : ℤ → ℂ)) (hermitian_pairing_eq_twice_norm_sq τ₀ s) - cont_diff_at_complex_linear_apply (v.map (Int.cast : ℤ → ℂ)) (hermitian_pairing_eq_twice_norm_sq τ₀ s) * exists_bounded_conjugate_cocharacter τ₀) -
          (N : ℂ) • (exists_bounded_conjugate_cocharacter τ₀ * hermitian_pairing_eq_twice_norm_sq τ₀ s - hermitian_pairing_eq_twice_norm_sq τ₀ s * exists_bounded_conjugate_cocharacter τ₀) := by
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, smul_sub]
      abel
    rw [e, h_loc_1855, eventually_det_norm_controls_sum]
    module
  have hsplit : stacked_period_matrix τ₀ * (τ₀ - disjoint_average_norm_dist_bounds τ₀)⁻¹ * derivation_to_triples (disjoint_average_norm_dist_bounds τ₀) - stacked_period_matrix (disjoint_average_norm_dist_bounds τ₀) * (τ₀ - disjoint_average_norm_dist_bounds τ₀)⁻¹ * derivation_to_triples τ₀ = 1 := by
    have := period_matrix_difference_identity (disjoint_average_norm_dist_bounds τ₀) (τ₀ - disjoint_average_norm_dist_bounds τ₀) (Matrix.mul_nonsing_inv _ hD) (Matrix.nonsing_inv_mul _ hD)
    have hb : disjoint_average_norm_dist_bounds τ₀ + (τ₀ - disjoint_average_norm_dist_bounds τ₀) = τ₀ := by abel
    rwa [hb] at this
  have h_loc_14649 : cont_diff_at_complex_linear_apply (v.map (Int.cast : ℤ → ℂ)) (hermitian_pairing_eq_twice_norm_sq τ₀ s) = (N : ℂ) • hermitian_pairing_eq_twice_norm_sq τ₀ s :=
    sub_eq_zero.1 (weight_commutator_identity h_le_2225 hQ (stacked_period_matrix_neg h_loc_6163) (conjugate_cocharacter_eq h_loc_6163) hsplit h)
  have happ : cont_diff_at_complex_linear_apply (v.map (Int.cast : ℤ → ℂ)) (hermitian_pairing_eq_twice_norm_sq τ₀ s) =
      toC (cont_diff_at_complex_linear_apply (v.map (Int.cast : ℤ → ℝ)) ((hermitian_pairing_eq_twice_norm_sq τ₀ s).map re)) +
        I • toC (cont_diff_at_complex_linear_apply (v.map (Int.cast : ℤ → ℝ)) ((hermitian_pairing_eq_twice_norm_sq τ₀ s).map im)) := by
    conv_lhs => rw [matrix_eq_real_add_imaginary (hermitian_pairing_eq_twice_norm_sq τ₀ s)]
    rw [iterated_transform_add, eval_homogeneous_smul, complexify_matrix_action_1, complexify_matrix_action_1]
  have h_loc_576 : ∀ i j, cont_diff_at_complex_linear_apply (v.map (Int.cast : ℤ → ℝ)) ((hermitian_pairing_eq_twice_norm_sq τ₀ s).map re) i j = N * (hermitian_pairing_eq_twice_norm_sq τ₀ s).map re i j ∧
      cont_diff_at_complex_linear_apply (v.map (Int.cast : ℤ → ℝ)) ((hermitian_pairing_eq_twice_norm_sq τ₀ s).map im) i j = N * (hermitian_pairing_eq_twice_norm_sq τ₀ s).map im i j := by
    intro i j
    have := congrFun (congrFun (happ.symm.trans h_loc_14649) i) j
    simp only [toC, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
      Complex.ext_iff] at this
    simpa using this
  have hpos : (N : ℝ) ≠ 0 := by exact_mod_cast hP.1.ne'
  have hmem : ∀ X : upper_half_plane_relation g ℝ, (∀ i j, cont_diff_at_complex_linear_apply (v.map (Int.cast : ℤ → ℝ)) X i j = N * X i j) → X ∈ derivation_residue_set 𝔥 := by
    intro X hX
    have hX' : X = (N : ℝ)⁻¹ • cont_diff_at_complex_linear_apply (v.map (Int.cast : ℤ → ℝ)) X := by
      ext i j
      rw [Matrix.smul_apply, hX, smul_eq_mul, inv_mul_cancel_left₀ hpos]
    rw [hX']
    exact Submodule.smul_mem _ _ (heR X)
  have hcs : hermitian_pairing_eq_twice_norm_sq τ₀ s ∈ exists_uniform_bound_of_small_sq_integral 𝔥 := by
    rw [matrix_eq_real_add_imaginary (hermitian_pairing_eq_twice_norm_sq τ₀ s)]
    exact (((h3 g).2.2 𝔥).1 _ _).2 ⟨hmem _ fun i j => (h_loc_576 i j).1, hmem _ fun i j => (h_loc_576 i j).2⟩
  exact (((h7 g τ₀ h_loc_6163).2.2.2 𝔥 hN).2.1 s).2 ⟨hs, hcs⟩


theorem DifferentialMatrices.integer_estimate_of_padic_comparison : coefficientNorm_1 → period_coordinate_list → lie_trace_nondegeneracy → mv_polynomial_continuity_condition → PadicLieComparison → small_range_lie_subspace_laws → adjoint_matrix_mul_vec_1 := by
  intro h1 h3 h5 abv_100 h7 h_loc_5274 g τ₀ h_loc_6163
  obtain ⟨co_mul_vec_eq_map_of_real_mul_vec, h_arg_539, h_arg_6675, -⟩ := abv_100 g τ₀ h_loc_6163
  have hD : IsUnit (τ₀ - disjoint_average_norm_dist_bounds τ₀).det := by
    have h0 : (0 : WittCoordinateLift g) ∈ scaled_ball_mean_le_integral τ₀ := by rw [← h_arg_6675]; exact (co_mul_vec_eq_map_of_real_mul_vec τ₀ h_loc_6163).1
    have h := (h_arg_539 0 h0).2.2
    rw [add_zero] at h
    exact isUnit_nonsing_inv_det_iff.1 (isUnit_iff_ne_zero.2 h)
  refine ⟨cocharacter_mul_pairing_eq_neg h_loc_6163, fun s hs w hw =>
    dual_period_translate h_loc_6163 hD s (isUnit_iff_ne_zero.2 (h_arg_539 s hs).2.2) w hw, ?_⟩
  intro 𝔥 N v hA hP
  exact lie_subspace_of_small_range h1 h3 h5 h7 h_loc_6163 hD ((h_loc_5274 g τ₀).2.1 𝔥 hA).1 hA hP

end SiegelGeometry
