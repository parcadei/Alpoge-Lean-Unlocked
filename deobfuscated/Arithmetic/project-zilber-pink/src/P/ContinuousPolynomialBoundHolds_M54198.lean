import Mathlib
import P.DisjointAverageNormDistBounds_M52385
import P.CoefficientNormEstimate_M19542
import P.PeriodCoordinateListHolds_M61749
import P.ToRealMul_M50828
import P.PolynomialContinuity_M27385
import P.PadicLieComparison_M34245
import P.AevalAlgHom_M11400
set_option autoImplicit false

namespace SiegelGeometry
open Matrix Polynomial

section Algebra
variable {n : Type} [Fintype n] [DecidableEq n]

private lemma matrix_inv_eq_polynomial_eval (M : Matrix n n ℝ) (h : IsUnit M.det) :
    ∃ p : ℝ[X], M⁻¹ = aeval M p := by
  have hc : M.charpoly.coeff 0 ≠ 0 := by
    intro h0
    have dif_105 := Matrix.det_eq_sign_charpoly_coeff M
    rw [h0, mul_zero] at dif_105
    exact h.ne_zero dif_105
  have h2 : aeval M (X * M.charpoly.divX + C (M.charpoly.coeff 0)) = 0 := by
    rw [X_mul_divX_add]; exact Matrix.aeval_self_charpoly M
  simp only [map_add, map_mul, aeval_X, aeval_C] at h2
  refine ⟨-C (M.charpoly.coeff 0)⁻¹ * M.charpoly.divX, Matrix.inv_eq_right_inv ?_⟩
  rw [map_mul, map_neg, aeval_C, Algebra.algebraMap_eq_smul_one, neg_mul, smul_mul_assoc, one_mul,
    mul_neg, mul_smul_comm, eq_neg_of_add_eq_zero_left h2, Algebra.algebraMap_eq_smul_one, smul_neg,
    neg_neg, smul_smul, inv_mul_cancel₀ hc, one_smul]

private lemma polynomial_mul_complex_structure_mem (V : Submodule ℝ (Matrix n n ℝ)) {J₀ Y : Matrix n n ℝ}
    (h_loc_19016 : ∀ a ∈ V, ∀ b ∈ V, a * b - b * a ∈ V) (blo_104 : ∀ a ∈ V, J₀ * a - a * J₀ ∈ V)
    (hY : Y ∈ V) (hanti : J₀ * Y + Y * J₀ = 0) (p : ℝ[X]) : Y * aeval Y p * J₀ ∈ V := by
  have hJY : J₀ * Y = -(Y * J₀) := eq_neg_of_add_eq_zero_left hanti
  have ten_101 : ∀ k : ℕ, Y ^ (k + 1) * J₀ ∈ V := by
    intro k
    induction k with
    | zero =>
      have h := blo_104 Y hY
      rw [hJY, ← neg_add', ← two_smul ℝ, ← smul_neg] at h
      simpa using (V.smul_mem_iff two_ne_zero).mp h
    | succ k ih =>
      have h := h_loc_19016 Y hY _ ih
      have hc : Y ^ (k + 1) * J₀ * Y = -(Y ^ (k + 2) * J₀) := by
        rw [mul_assoc, hJY, mul_neg, ← mul_assoc, ← pow_succ]
      rw [hc, sub_neg_eq_add, ← mul_assoc, ← pow_succ', ← two_smul ℝ] at h
      exact (V.smul_mem_iff two_ne_zero).mp h
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, mul_add, add_mul]; exact V.add_mem hp hq
  | monomial k a =>
    rw [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, mul_smul_comm,
      smul_mul_assoc, ← pow_succ']
    exact V.smul_mem a (ten_101 k)


private lemma commute_inverse_one_sub_square {J₀ Y : Matrix n n ℝ} (hanti : J₀ * Y + Y * J₀ = 0)
    (hu : IsUnit (1 - Y * Y).det) : J₀ * (1 - Y * Y)⁻¹ = (1 - Y * Y)⁻¹ * J₀ := by
  set W := (1 - Y * Y)⁻¹
  have hWl : (1 - Y * Y) * W = 1 := mul_nonsing_inv _ hu
  have hWr : W * (1 - Y * Y) = 1 := nonsing_inv_mul _ hu
  have hJY : J₀ * Y = -(Y * J₀) := eq_neg_of_add_eq_zero_left hanti
  have h_loc_2339 : J₀ * (1 - Y * Y) = (1 - Y * Y) * J₀ := by
    rw [mul_sub, sub_mul, mul_one, one_mul, ← mul_assoc, hJY, neg_mul, mul_assoc, hJY, mul_neg,
      neg_neg, mul_assoc]
  calc J₀ * W = W * (1 - Y * Y) * J₀ * W := by rw [hWr, one_mul]
    _ = W * (J₀ * (1 - Y * Y)) * W := by rw [h_loc_2339]; simp only [mul_assoc]
    _ = W * J₀ * ((1 - Y * Y) * W) := by simp only [mul_assoc]
    _ = W * J₀ := by rw [hWl, mul_one]

private lemma complex_structure_difference_formula {J J₀ Y : Matrix n n ℝ} (hanti : J₀ * Y + Y * J₀ = 0)
    (blo_104 : J * (1 + Y) = (1 + Y) * J₀) (hu : IsUnit (1 - Y * Y).det) :
    J - J₀ = (2 : ℝ) • (Y + Y * Y) * (1 - Y * Y)⁻¹ * J₀ := by
  have h_loc_23437 := commute_inverse_one_sub_square hanti hu
  set W := (1 - Y * Y)⁻¹
  have hWl : (1 - Y * Y) * W = 1 := mul_nonsing_inv _ hu
  have hJY : J₀ * Y = -(Y * J₀) := eq_neg_of_add_eq_zero_left hanti
  have e1 : J = (1 + Y) * (J₀ * (1 - Y)) * W := by
    calc J = J * ((1 + Y) * (1 - Y) * W) := by
          rw [show (1 + Y) * (1 - Y) = 1 - Y * Y by noncomm_ring, hWl, mul_one]
      _ = J * (1 + Y) * (1 - Y) * W := by simp only [mul_assoc]
      _ = (1 + Y) * (J₀ * (1 - Y)) * W := by rw [blo_104]; simp only [mul_assoc]
  have e2 : J₀ * (1 - Y) = (1 + Y) * J₀ := by
    rw [mul_sub, mul_one, hJY, add_mul, one_mul, sub_neg_eq_add]
  have spe_100 : (1 + Y) * ((1 + Y) * J₀) * W - J₀ =
      (1 + Y) * ((1 + Y) * J₀) * W - (1 - Y * Y) * W * J₀ := by rw [hWl, one_mul]
  rw [e1, e2, spe_100, mul_assoc (1 + Y) _ W, mul_assoc (1 + Y) J₀ W, h_loc_23437, two_smul]
  noncomm_ring

private lemma complex_structure_double_product_identity {J₀ Y : Matrix n n ℝ} (hanti : J₀ * Y + Y * J₀ = 0)
    (hJ₀ : J₀ * J₀ = -1) (hu : IsUnit (1 - Y * Y).det) :
    (2 : ℝ) • (Y + Y * Y) * (1 - Y * Y)⁻¹ * J₀ +
        J₀ * ((2 : ℝ) • (Y + Y * Y) * (1 - Y * Y)⁻¹ * J₀) * J₀ =
      (2 : ℝ) • ((2 : ℝ) • Y * (1 - Y * Y)⁻¹ * J₀) := by
  have h_loc_23437 := commute_inverse_one_sub_square hanti hu
  set W := (1 - Y * Y)⁻¹
  have hJY : J₀ * Y = -(Y * J₀) := eq_neg_of_add_eq_zero_left hanti
  have hY' : ∀ X, J₀ * (Y * X) = -(Y * (J₀ * X)) := fun X => by
    rw [← mul_assoc, hJY, neg_mul, mul_assoc]
  have hW' : ∀ X, J₀ * (W * X) = W * (J₀ * X) := fun X => by
    rw [← mul_assoc, h_loc_23437, mul_assoc]
  simp only [mul_assoc, mul_add, add_mul, smul_mul_assoc, mul_smul_comm, hY', hW', hJ₀,
    mul_neg, neg_mul, neg_neg, mul_one, smul_add, smul_neg]
  module

private lemma odd_cayley_part_anticommutes {J₀ Y : Matrix n n ℝ} (hanti : J₀ * Y + Y * J₀ = 0)
    (hu : IsUnit (1 - Y * Y).det) :
    J₀ * ((2 : ℝ) • Y * (1 - Y * Y)⁻¹) + (2 : ℝ) • Y * (1 - Y * Y)⁻¹ * J₀ = 0 := by
  have h_loc_23437 := commute_inverse_one_sub_square hanti hu
  have hJY : J₀ * Y = -(Y * J₀) := eq_neg_of_add_eq_zero_left hanti
  rw [smul_mul_assoc, smul_mul_assoc, mul_smul_comm, ← mul_assoc, hJY, neg_mul, mul_assoc,
    h_loc_23437, mul_assoc, ← smul_add, neg_add_cancel, smul_zero]

private lemma commutator_eq_twice {J₀ Y : Matrix n n ℝ} (hanti : J₀ * Y + Y * J₀ = 0)
    (hJ₀ : J₀ * J₀ = -1) : J₀ * (Y * J₀) - Y * J₀ * J₀ = (2 : ℝ) • Y := by
  have hJY : J₀ * Y = -(Y * J₀) := eq_neg_of_add_eq_zero_left hanti
  rw [← mul_assoc, hJY, neg_mul, mul_assoc, hJ₀, two_smul]; noncomm_ring

end Algebra

variable {g : ℕ}


private lemma commutator_mem_residue_set_1 {𝔩 : Lie g} {τ : WittCoordinateLift g} (h : lie_subspace_compatible 𝔩 τ) :
    ∀ Y ∈ derivation_residue_set 𝔩, complex_of_rooted_direction_system τ * Y - Y * complex_of_rooted_direction_system τ ∈ derivation_residue_set 𝔩 := by
  intro Y hY
  induction hY using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨A, hA, rfl⟩ := hx
    exact h.2.2 A hA
  | zero => simp
  | add x y _ _ hx hy =>
    have := add_mem hx hy
    rwa [show complex_of_rooted_direction_system τ * x - x * complex_of_rooted_direction_system τ + (complex_of_rooted_direction_system τ * y - y * complex_of_rooted_direction_system τ) = complex_of_rooted_direction_system τ * (x + y) - (x + y) * complex_of_rooted_direction_system τ by
      noncomm_ring] at this
  | smul a x _ hx =>
    have := Submodule.smul_mem _ a hx
    rwa [smul_sub, ← mul_smul_comm, ← smul_mul_assoc] at this

private lemma structure_mul_tangent_is_symmetric {τ : WittCoordinateLift g} (hτ : τ ∈ exi_130 g) {Y : upper_half_plane_relation g ℝ} (hY : PlaceSpecialization Y)
    (hanti : complex_of_rooted_direction_system τ * Y + Y * complex_of_rooted_direction_system τ = 0) : (finite_type_of_open_fiber_point τ * Y).IsSymm := by
  obtain ⟨-, hC, -⟩ := (coefficient_norm_estimate g).1 τ hτ
  unfold PlaceSpecialization at hY hC
  have h_loc_17860 : Yᵀ * J (Fin g) ℝ = -(J (Fin g) ℝ * Y) := eq_neg_of_add_eq_zero_left hY
  have h_le_350 : (complex_of_rooted_direction_system τ)ᵀ * J (Fin g) ℝ = -(J (Fin g) ℝ * complex_of_rooted_direction_system τ) := eq_neg_of_add_eq_zero_left hC
  have h_le_2627 : Y * complex_of_rooted_direction_system τ = -(complex_of_rooted_direction_system τ * Y) := eq_neg_of_add_eq_zero_right hanti
  unfold IsSymm finite_type_of_open_fiber_point
  rw [transpose_mul, transpose_neg, transpose_mul, J_transpose]
  calc Yᵀ * -((complex_of_rooted_direction_system τ)ᵀ * -J (Fin g) ℝ) = Yᵀ * ((complex_of_rooted_direction_system τ)ᵀ * J (Fin g) ℝ) := by simp
    _ = -(Yᵀ * J (Fin g) ℝ * complex_of_rooted_direction_system τ) := by rw [h_le_350]; noncomm_ring
    _ = J (Fin g) ℝ * (Y * complex_of_rooted_direction_system τ) := by rw [h_loc_17860]; noncomm_ring
    _ = -(J (Fin g) ℝ * complex_of_rooted_direction_system τ) * Y := by rw [h_le_2627]; noncomm_ring

theorem continuous_polynomial_bound_holds : continuous_polynomial_bound := by
  intro g 𝔩 τ₀ hN τ hτ
  have h_loc_6163 : τ₀ ∈ exi_130 g := hN.1
  obtain ⟨h_arg_5547, h_arg_1255, hQ, -⟩ := (coefficient_norm_estimate g).1 τ₀ h_loc_6163
  obtain ⟨hs, h_loc_23147⟩ := (polynomial_continuity g τ₀ h_loc_6163).1 τ hτ
  have h7 := padic_lie_comparison g τ₀ h_loc_6163
  set s := co τ₀ τ with h_arg_4937
  set Y := siegel_transition_matrix τ₀ s with h_arg_7064
  have hsymm : s.IsSymm := hs.1
  obtain ⟨h_arg_833, h_arg_7446⟩ := h7.1 s hsymm
  have hanti : complex_of_rooted_direction_system τ₀ * Y + Y * complex_of_rooted_direction_system τ₀ = 0 := by simpa [dist_le_of_approximates_linear] using h_arg_7446
  obtain ⟨hint, hpos⟩ := h7.2.2.1 s hs
  rw [h_loc_23147] at hint
  have h_diff_7 : s ∈ slice 𝔩 τ₀ ↔ Y ∈ derivation_residue_set 𝔩 := by
    rw [((h7.2.2.2 𝔩 hN).1 s)]; simp [hsymm, h_arg_7064]
  have hu : IsUnit (1 - Y * Y).det := by
    have := hpos.det_pos.ne'
    rw [det_mul] at this
    exact isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul this)
  have h_loc_19016 := ((period_coordinate_list_holds g).2.2 𝔩).2.2.1
  have blo_104 := commutator_mem_residue_set_1 hN
  have hD := complex_structure_difference_formula hanti hint hu
  rw [h_diff_7]
  simp only [analytic_sequence_of_auxiliary_hypotheses, Set.mem_ofPred_eq, hτ, true_and, hD]
  constructor
  · intro hmem
    have hconj := (lie_trace_nondegenerate g 𝔩 τ₀ hN).1 _ hmem
    have h1 := complex_structure_double_product_identity hanti h_arg_5547 hu
    have h_loc_17494 : (2 : ℝ) • Y * (1 - Y * Y)⁻¹ * complex_of_rooted_direction_system τ₀ ∈ derivation_residue_set 𝔩 := by
      have := Submodule.smul_mem _ (1 / 2 : ℝ) (Submodule.add_mem _ hmem hconj)
      rw [h1, smul_smul] at this
      simpa using this
    have ha₁ := odd_cayley_part_anticommutes hanti hu
    have h_loc_480 : (2 : ℝ) • Y * (1 - Y * Y)⁻¹ ∈ derivation_residue_set 𝔩 := by
      have := blo_104 _ h_loc_17494
      rw [commutator_eq_twice ha₁ h_arg_5547] at this
      simpa using (Submodule.smul_mem_iff _ (two_ne_zero)).mp this
    obtain ⟨q, hq⟩ := polynomial_matrix_criterion (power_series_order_ideal g) (finite_type_of_open_fiber_point τ₀) Y hQ (structure_mul_tangent_is_symmetric h_loc_6163 h_arg_833 hanti) hpos
    have h_loc_828 : Y * complex_of_rooted_direction_system τ₀ ∈ derivation_residue_set 𝔩 := by
      have := polynomial_mul_complex_structure_mem _ h_loc_19016 blo_104 h_loc_480 ha₁ q
      rwa [← hq] at this
    have := blo_104 _ h_loc_828
    rw [commutator_eq_twice hanti h_arg_5547] at this
    exact (Submodule.smul_mem_iff _ (two_ne_zero)).mp this
  · intro hmem
    obtain ⟨p, hp⟩ := matrix_inv_eq_polynomial_eval _ hu
    have := polynomial_mul_complex_structure_mem _ h_loc_19016 blo_104 hmem hanti (C 2 * (1 + X) * p.comp (1 - X * X))
    convert this using 1
    simp only [map_mul, map_add, map_one, aeval_X, aeval_C, aeval_comp, map_sub, hp]
    simp only [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, mul_smul_comm, mul_add, add_mul, mul_one, mul_assoc, smul_add]

end SiegelGeometry
