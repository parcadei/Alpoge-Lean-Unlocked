import Mathlib
import P.DisjointAverageNormDistBounds_M52385
import P.CoefficientNormEstimate_M19542
import P.PolynomialContinuity_M27385
import P.PadicLieComparison_M34245
set_option autoImplicit false

noncomputable section
namespace SiegelGeometry.InnerProductRingAction
open Matrix Complex
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

lemma trace_eq_zero_of_anticommute {g : ℕ} (J W : upper_half_plane_relation g ℝ) (blo_104 : J * J = -1)
    (hW : J * W = -(W * J)) : W.trace = 0 := by
  have h1 : (W * J * J).trace = -W.trace := by
    rw [Matrix.mul_assoc, blo_104, Matrix.mul_neg, Matrix.mul_one, Matrix.trace_neg]
  have h2 : (W * J * J).trace = W.trace := by
    rw [Matrix.trace_mul_comm (W * J) J, ← Matrix.mul_assoc, hW, Matrix.neg_mul,
      Matrix.mul_assoc, blo_104, Matrix.mul_neg, Matrix.mul_one, neg_neg]
  linarith

lemma trace_congruence_pos {n : Type} [Fintype n] [DecidableEq n]
    (Z P : Matrix n n ℝ) (hP : P.PosDef) (int_109 : Z ≠ 0) : 0 < (Z * P * Zᵀ).trace := by
  have key : ∀ i, (Z * P * Zᵀ).diag i = Z i ⬝ᵥ (P *ᵥ Z i) := fun i => by
    simp [Matrix.diag, Matrix.mul_mul_apply]
  obtain ⟨i, hi⟩ : ∃ i, Z i ≠ 0 := by
    by_contra h
    push Not at h
    exact int_109 (funext h)
  unfold Matrix.trace
  refine Finset.sum_pos' (fun j _ => ?_) ⟨i, Finset.mem_univ _, ?_⟩
  · rw [key]
    by_cases hj : Z j = 0
    · simp [hj]
    · simpa using (hP.dotProduct_mulVec_pos hj).le
  · rw [key]
    simpa using hP.dotProduct_mulVec_pos hi

open scoped MatrixOrder in
lemma trace_sq_mul_pos {g : ℕ} (Q Y P : upper_half_plane_relation g ℝ) (hQ : Q.PosDef) (hP : P.PosDef)
    (h_loc_23769 : Q * Y = Yᵀ * Q) (hY : Y ≠ 0) : 0 < (Y * Y * (P * Q)).trace := by
  obtain ⟨C, hC⟩ : ∃ C : upper_half_plane_relation g ℝ, Q = Cᵀ * C := by
    refine ⟨CFC.sqrt Q, ?_⟩
    have h0 : 0 ≤ Q := hQ.posSemidef.nonneg
    have hs : (CFC.sqrt Q)ᵀ = CFC.sqrt Q := by
      have := (CFC.sqrt_nonneg Q).posSemidef.isHermitian
      simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using this
    rw [hs, CFC.sqrt_mul_sqrt_self Q h0]
  have h_loc_13304 : C * Y ≠ 0 := by
    intro h
    apply hY
    have h_loc_4440 : Q * Y = 0 := by rw [hC, Matrix.mul_assoc, h, Matrix.mul_zero]
    have hu := (Matrix.isUnit_iff_isUnit_det Q).1 hQ.isUnit
    calc Y = Q⁻¹ * Q * Y := by rw [Matrix.nonsing_inv_mul _ hu, Matrix.one_mul]
      _ = 0 := by rw [Matrix.mul_assoc, h_loc_4440, Matrix.mul_zero]
  have e : (Y * Y * (P * Q)).trace = (C * Y * P * (C * Y)ᵀ).trace := by
    rw [show Y * Y * (P * Q) = (Y * Y * P) * Q by noncomm_ring,
      Matrix.trace_mul_comm (Y * Y * P) Q,
      show Q * (Y * Y * P) = (Q * Y) * Y * P by noncomm_ring, h_loc_23769, hC, Matrix.transpose_mul,
      show Yᵀ * (Cᵀ * C) * Y * P = (Yᵀ * Cᵀ) * (C * Y * P) by noncomm_ring,
      Matrix.trace_mul_comm (Yᵀ * Cᵀ) (C * Y * P)]
  rw [e]
  exact trace_congruence_pos (C * Y) P hP h_loc_13304

lemma neg_trace_complex_structure_product_eq {g : ℕ} (J₀ J Y N : upper_half_plane_relation g ℝ) (hJ₀ : J₀ * J₀ = -1)
    (hanti : J₀ * Y + Y * J₀ = 0) (hrel : J * (1 + Y) = (1 + Y) * J₀)
    (hMN : (1 - Y * Y) * N = 1) (hNM : N * (1 - Y * Y) = 1) :
    -(J₀ * J).trace = (2 * g : ℝ) + 2 * (Y * Y * N).trace := by
  have hJY : J₀ * Y = -(Y * J₀) := eq_neg_of_add_eq_zero_left hanti
  have h_loc_2339 : J₀ * (Y * Y) = Y * Y * J₀ := by
    calc J₀ * (Y * Y) = J₀ * Y * Y := by rw [Matrix.mul_assoc]
      _ = -(Y * J₀) * Y := by rw [hJY]
      _ = -(Y * (J₀ * Y)) := by noncomm_ring
      _ = -(Y * -(Y * J₀)) := by rw [hJY]
      _ = Y * Y * J₀ := by noncomm_ring
  have h_loc_2800 : J₀ * (1 - Y * Y) = (1 - Y * Y) * J₀ := by
    calc J₀ * (1 - Y * Y) = J₀ - J₀ * (Y * Y) := by noncomm_ring
      _ = J₀ - Y * Y * J₀ := by rw [h_loc_2339]
      _ = (1 - Y * Y) * J₀ := by noncomm_ring
  have h_le_3282 : J₀ * N = N * J₀ := by
    calc J₀ * N = (N * (1 - Y * Y)) * J₀ * N := by rw [hNM, Matrix.one_mul]
      _ = N * ((1 - Y * Y) * J₀) * N := by noncomm_ring
      _ = N * (J₀ * (1 - Y * Y)) * N := by rw [h_loc_2800]
      _ = N * J₀ * ((1 - Y * Y) * N) := by noncomm_ring
      _ = N * J₀ := by rw [hMN, Matrix.mul_one]
  have blo_104 : J = (1 + Y) * J₀ * (1 - Y) * N := by
    calc J = J * ((1 - Y * Y) * N) := by rw [hMN, Matrix.mul_one]
      _ = J * (1 + Y) * (1 - Y) * N := by noncomm_ring
      _ = (1 + Y) * J₀ * (1 - Y) * N := by rw [hrel]
  have h_loc_22654 : J₀ * (1 + Y) = (1 - Y) * J₀ := by
    calc J₀ * (1 + Y) = J₀ + (J₀ * Y + Y * J₀) - Y * J₀ := by noncomm_ring
      _ = (1 - Y) * J₀ := by rw [hanti]; noncomm_ring
  have key : J₀ * J = -((1 - Y * Y) * N + Y * Y * N + Y * Y * N - Y * N - Y * N) := by
    rw [blo_104]
    calc J₀ * ((1 + Y) * J₀ * (1 - Y) * N) = (J₀ * (1 + Y)) * J₀ * (1 - Y) * N := by noncomm_ring
      _ = (1 - Y) * (J₀ * J₀) * (1 - Y) * N := by rw [h_loc_22654]; noncomm_ring
      _ = _ := by rw [hJ₀]; noncomm_ring
  have h_loc_5409 : (Y * N).trace = 0 := by
    refine trace_eq_zero_of_anticommute J₀ (Y * N) hJ₀ ?_
    calc J₀ * (Y * N) = (J₀ * Y) * N := by rw [Matrix.mul_assoc]
      _ = -(Y * J₀) * N := by rw [hJY]
      _ = -(Y * (J₀ * N)) := by noncomm_ring
      _ = -(Y * (N * J₀)) := by rw [h_le_3282]
      _ = -(Y * N * J₀) := by noncomm_ring
  rw [key, Matrix.trace_neg, neg_neg, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_add,
    Matrix.trace_add, hMN, Matrix.trace_one, h_loc_5409]
  simp only [Fintype.card_sum, Fintype.card_fin]
  push_cast
  ring

lemma complex_structure_trace_bound {g : ℕ} (τ₀ τ : WittCoordinateLift g) (h₀ : τ₀ ∈ exi_130 g) (h : τ ∈ exi_130 g)
    (eva_108 : τ ≠ τ₀) : (2 * g : ℝ) < -(complex_of_rooted_direction_system τ₀ * complex_of_rooted_direction_system τ).trace := by
  obtain ⟨h_le_3014, h_le_5256, h_arg_4728, -⟩ := polynomial_continuity g τ₀ h₀
  obtain ⟨h_le_6940, h_arg_6710, h_arg_8325, -⟩ := padic_lie_comparison g τ₀ h₀
  obtain ⟨h_arg_14129, h_arg_1439, h_monic_37, -⟩ := (coefficient_norm_estimate g).1 τ₀ h₀
  have module_condition_of_valuation_and_aut : co τ₀ τ ∈ scaled_ball_mean_le_integral τ₀ := (h_le_3014 τ h).1
  have hus : translate_witt_lift τ₀ (co τ₀ τ) = τ := (h_le_3014 τ h).2
  obtain ⟨h_arg_833, h_arg_6547⟩ := h_le_6940 (co τ₀ τ) module_condition_of_valuation_and_aut.1
  obtain ⟨hrel, hR⟩ := h_arg_8325 (co τ₀ τ) module_condition_of_valuation_and_aut
  rw [hus] at hrel
  unfold finite_type_of_open_fiber_point at hR h_monic_37
  have hanti : complex_of_rooted_direction_system τ₀ * siegel_transition_matrix τ₀ (co τ₀ τ) + siegel_transition_matrix τ₀ (co τ₀ τ) * complex_of_rooted_direction_system τ₀ = 0 := by
    simpa [dist_le_of_approximates_linear, LinearMap.mem_ker] using h_arg_6547
  have h_mem_1528 : siegel_transition_matrix τ₀ (co τ₀ τ) ≠ 0 := by
    intro hY
    have hz : siegel_transition_matrix τ₀ 0 = 0 := by ext i j; simp [siegel_transition_matrix, hermitian_pairing_eq_twice_norm_sq]
    obtain ⟨s', -, huniq⟩ := h_arg_6710 0 (Submodule.zero_mem _) (by simp [PlaceSpecialization])
    have hs0 : co τ₀ τ = 0 :=
      (huniq _ ⟨module_condition_of_valuation_and_aut.1, hY⟩).trans (huniq 0 ⟨Matrix.isSymm_zero, hz⟩).symm
    apply eva_108
    calc τ = translate_witt_lift τ₀ (co τ₀ τ) := hus.symm
      _ = translate_witt_lift τ₀ (co τ₀ τ₀) := by rw [hs0, h_arg_4728]
      _ = τ₀ := (h_le_3014 τ₀ h₀).2
  generalize siegel_transition_matrix τ₀ (co τ₀ τ) = Y at h_arg_833 hanti hrel hR h_mem_1528
  generalize complex_of_rooted_direction_system τ₀ = J₀ at h_arg_14129 h_arg_1439 hanti hrel hR h_monic_37 ⊢
  generalize complex_of_rooted_direction_system τ = J at hrel ⊢
  generalize h_loc_22225 : -(Matrix.J (Fin g) ℝ * J₀) = Q₀ at hR h_monic_37
  have h_loc_23769 : Q₀ * Y = Yᵀ * Q₀ := by
    have hJY : J₀ * Y = -(Y * J₀) := eq_neg_of_add_eq_zero_left hanti
    have h_loc_9497 : Matrix.J (Fin g) ℝ * Y = -(Yᵀ * Matrix.J (Fin g) ℝ) :=
      eq_neg_of_add_eq_zero_right h_arg_833
    rw [← h_loc_22225]
    calc -(Matrix.J (Fin g) ℝ * J₀) * Y = -(Matrix.J (Fin g) ℝ * (J₀ * Y)) := by noncomm_ring
      _ = -(Matrix.J (Fin g) ℝ * -(Y * J₀)) := by rw [hJY]
      _ = (Matrix.J (Fin g) ℝ * Y) * J₀ := by noncomm_ring
      _ = -(Yᵀ * Matrix.J (Fin g) ℝ) * J₀ := by rw [h_loc_9497]
      _ = Yᵀ * -(Matrix.J (Fin g) ℝ * J₀) := by noncomm_ring
  have h_loc_12816 : IsUnit (Q₀ * (1 - Y * Y)).det :=
    (Matrix.isUnit_iff_isUnit_det _).1 hR.isUnit
  have hNM : ((Q₀ * (1 - Y * Y))⁻¹ * Q₀) * (1 - Y * Y) = 1 := by
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ h_loc_12816]
  have hMN : (1 - Y * Y) * ((Q₀ * (1 - Y * Y))⁻¹ * Q₀) = 1 := mul_eq_one_comm.1 hNM
  have e := neg_trace_complex_structure_product_eq J₀ J Y _ h_arg_14129 hanti hrel hMN hNM
  have hpos := trace_sq_mul_pos Q₀ Y _ h_monic_37 hR.inv h_loc_23769 h_mem_1528
  linarith

end SiegelGeometry.InnerProductRingAction
