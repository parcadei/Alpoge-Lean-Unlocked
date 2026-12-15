import Mathlib
import P.DisjointAverageNormDistBounds_M52385
import P.CoefficientNormEstimate_M19542
import P.PeriodCoordinateListHolds_M61749
import P.PolynomialContinuity_M27385
import P.ContinuousPolynomialBoundHolds_M54198
import P.PolynomialContinuityConditionHolds_M11101
set_option autoImplicit false

namespace SiegelGeometry

open Matrix Complex Polynomial

attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {g : ℕ}

private lemma commutator_mem_residue {𝔩 : Lie g} {τ : WittCoordinateLift g} (h : lie_subspace_compatible 𝔩 τ) {Y : upper_half_plane_relation g ℝ}
    (hY : Y ∈ derivation_residue_set 𝔩) : complex_of_rooted_direction_system τ * Y - Y * complex_of_rooted_direction_system τ ∈ derivation_residue_set 𝔩 := by
  unfold derivation_residue_set real_span_of_rational_matrices at hY
  induction hY using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨A, hA, rfl⟩ := hx
    exact h.2.2 A hA
  | zero => simp
  | add x y _ _ hx hy =>
    convert add_mem hx hy using 1
    noncomm_ring
  | smul c x _ hx =>
    convert Submodule.smul_mem _ c hx using 1
    rw [smul_sub, mul_smul_comm, smul_mul_assoc]

private lemma specialization_of_residue_mem {𝔩 : Lie g} (h : upper_half_plane_condition_1 𝔩) {Y : upper_half_plane_relation g ℝ} (hY : Y ∈ derivation_residue_set 𝔩) : PlaceSpecialization Y := by
  unfold derivation_residue_set real_span_of_rational_matrices at hY
  induction hY using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨A, hA, rfl⟩ := hx
    have hA' := congrArg (Rat.castHom ℝ).mapMatrix (h A hA)
    rw [map_add, map_mul, map_mul, map_zero] at hA'
    have blo_104 : (J (Fin g) ℚ).map (Rat.cast : ℚ → ℝ) = J (Fin g) ℝ := by
      ext i j; rcases i with i | i <;> rcases j with j | j <;> simp [Matrix.J, one_apply, apply_ite]
    unfold PlaceSpecialization
    simpa [RingHom.mapMatrix_apply, Matrix.transpose_map, blo_104] using hA'
  | zero => simp [PlaceSpecialization]
  | add x y _ _ hx hy =>
    unfold PlaceSpecialization at *
    rw [transpose_add, add_mul, mul_add]
    calc _ = (xᵀ * J (Fin g) ℝ + J (Fin g) ℝ * x) + (yᵀ * J (Fin g) ℝ + J (Fin g) ℝ * y) := by abel
      _ = 0 := by rw [hx, hy, add_zero]
  | smul c x _ hx =>
    unfold PlaceSpecialization at *
    rw [transpose_smul, smul_mul_assoc, mul_smul_comm, ← smul_add, hx, smul_zero]

private lemma is_symm_of_specialization {S : Matrix (Fin g) (Fin g) ℝ} (h : PlaceSpecialization (aeval_zero_of_universal_vanishing S)) : S.IsSymm := by
  unfold PlaceSpecialization aeval_zero_of_universal_vanishing at h
  simp only [Matrix.J, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_add] at h
  have h' := congrArg Matrix.toBlocks₂₂ h
  have h0 : toBlocks₂₂ (0 : upper_half_plane_relation g ℝ) = 0 := by ext; simp [toBlocks₂₂]
  simp [h0] at h'
  exact (sub_eq_zero.mp (by simpa [sub_eq_add_neg, add_comm] using h')).symm

private lemma upper_block_square_zero (S : Matrix (Fin g) (Fin g) ℝ) : aeval_zero_of_universal_vanishing S * aeval_zero_of_universal_vanishing S = 0 := by
  simp [aeval_zero_of_universal_vanishing, fromBlocks_multiply]

private lemma upper_block_sandwich (τ : WittCoordinateLift g) (S : Matrix (Fin g) (Fin g) ℝ) (a : ℝ) :
    complex_of_rooted_direction_system (τ + (a : ℂ) • S.map ofReal) =
      complex_of_rooted_direction_system τ + a • (aeval_zero_of_universal_vanishing S * complex_of_rooted_direction_system τ - complex_of_rooted_direction_system τ * aeval_zero_of_universal_vanishing S) - a ^ 2 • (aeval_zero_of_universal_vanishing S * complex_of_rooted_direction_system τ * aeval_zero_of_universal_vanishing S) := by
  have twisted_real_part_cosine_bound : (τ + (a : ℂ) • S.map ofReal).map re = τ.map re + a • S := by ext i j; simp
  have has_fderiv_at_im_of_has_deriv_at : (τ + (a : ℂ) • S.map ofReal).map im = τ.map im := by ext i j; simp
  simp only [complex_of_rooted_direction_system, aeval_zero_of_universal_vanishing, twisted_real_part_cosine_bound, has_fderiv_at_im_of_has_deriv_at, fromBlocks_multiply, fromBlocks_smul, sub_eq_add_neg, fromBlocks_neg, fromBlocks_add]
  generalize τ.map re = x
  generalize (τ.map im)⁻¹ = w
  generalize τ.map im = y
  rw [fromBlocks_inj]
  simp only [zero_mul, mul_zero, zero_add, add_zero, neg_zero, smul_zero, neg_add_rev,
    add_mul, mul_add, smul_mul_assoc, mul_smul_comm, mul_neg, smul_add, smul_neg, smul_smul, mul_assoc]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> first | trivial | module

private lemma adjugate_mem_of_int_mem {W : Submodule ℂ (WittCoordinateLift g)} (w S c : WittCoordinateLift g)
    (h : ∀ a : ℝ, (w + (a : ℂ) • S).adjugate - (w + (a : ℂ) • S).det • c ∈ W) (z : ℂ) :
    (w + z • S).adjugate - (w + z • S).det • c ∈ W := by
  let M : Matrix (Fin g) (Fin g) ℂ[X] := w.map C + (X : ℂ[X]) • S.map C
  let F : Matrix (Fin g) (Fin g) ℂ[X] := M.adjugate - M.det • c.map C
  have hF : ∀ t : ℂ, F.map (eval t) = (w + t • S).adjugate - (w + t • S).det • c := by
    intro t
    have hM : (evalRingHom t).mapMatrix M = w + t • S := by ext i j; simp [M]; ring
    have h1 := (evalRingHom t).map_adjugate M
    have h2 := (evalRingHom t).map_det M
    rw [hM] at h1 h2
    ext i j
    have h3 := congrFun (congrFun h1 i) j
    simp only [RingHom.mapMatrix_apply, map_apply, coe_evalRingHom] at h3 h2
    simp [F, h3, h2]
  rw [← hF, ← Submodule.Quotient.mk_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℂ]
  intro φ
  let ψ : WittCoordinateLift g →ₗ[ℂ] ℂ := φ ∘ₗ W.mkQ
  have hψ : ∀ N : WittCoordinateLift g, ψ N = ∑ i, ∑ j, N i j * ψ (single i j 1) := by
    intro N
    conv_lhs => rw [matrix_eq_sum_single N]
    simp only [map_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [← smul_eq_mul, ← map_smul, smul_single, smul_eq_mul, mul_one]
  let p : ℂ[X] := ∑ i, ∑ j, F i j * C (ψ (single i j 1))
  have hp : ∀ t, eval t p = ψ (F.map (eval t)) := by
    intro t
    rw [hψ]
    simp only [p, eval_finsetSum, eval_mul, eval_C, map_apply]
  have hp0 : p = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine Set.Infinite.mono ?_ (Set.infinite_range_of_injective ofReal_injective)
    rintro _ ⟨a, rfl⟩
    change eval (a : ℂ) p = 0
    rw [hp, hF]
    simp only [ψ, LinearMap.comp_apply, Submodule.mkQ_apply,
      (Submodule.Quotient.mk_eq_zero W).mpr (h a), map_zero]
  have hz := hp z
  rw [hp0, eval_zero] at hz
  exact hz.symm

theorem siegel_locus_estimate : siegel_locus_condition := by
  intro g 𝔩 τ S hN hn z hz
  have hτ : τ ∈ exi_130 g := hN.1
  have hS : S.IsSymm := is_symm_of_specialization (specialization_of_residue_mem hN.2.1 hn)
  have h1 : aeval_zero_of_universal_vanishing S * complex_of_rooted_direction_system τ - complex_of_rooted_direction_system τ * aeval_zero_of_universal_vanishing S ∈ derivation_residue_set 𝔩 := by
    have h := neg_mem (commutator_mem_residue hN hn)
    rwa [neg_sub] at h
  have h2 : aeval_zero_of_universal_vanishing S * complex_of_rooted_direction_system τ * aeval_zero_of_universal_vanishing S ∈ derivation_residue_set 𝔩 := by
    have h3 := ((period_coordinate_list_holds g).2.2 𝔩).2.2.1 _ hn _ h1
    have hnn := upper_block_square_zero S
    have e : complex_of_rooted_direction_system τ * aeval_zero_of_universal_vanishing S * aeval_zero_of_universal_vanishing S = 0 := by rw [mul_assoc, hnn, mul_zero]
    have h4 : aeval_zero_of_universal_vanishing S * complex_of_rooted_direction_system τ * aeval_zero_of_universal_vanishing S = (-(1 / 2 : ℝ)) • (aeval_zero_of_universal_vanishing S * (aeval_zero_of_universal_vanishing S * complex_of_rooted_direction_system τ - complex_of_rooted_direction_system τ * aeval_zero_of_universal_vanishing S) -
        (aeval_zero_of_universal_vanishing S * complex_of_rooted_direction_system τ - complex_of_rooted_direction_system τ * aeval_zero_of_universal_vanishing S) * aeval_zero_of_universal_vanishing S) := by
      simp only [mul_sub, sub_mul, ← mul_assoc, hnn, zero_mul, e]
      module
    rw [h4]
    exact Submodule.smul_mem _ _ h3
  have h_loc_17422 : ∀ a : ℝ, τ + (a : ℂ) • S.map ofReal ∈ analytic_sequence_of_auxiliary_hypotheses 𝔩 τ := by
    intro a
    have has_fderiv_at_im_of_has_deriv_at : (τ + (a : ℂ) • S.map ofReal).map im = τ.map im := by ext i j; simp
    refine ⟨⟨hτ.1.add ((hS.map _).smul _), has_fderiv_at_im_of_has_deriv_at ▸ hτ.2⟩, ?_⟩
    rw [upper_block_sandwich]
    have e : complex_of_rooted_direction_system τ + a • (aeval_zero_of_universal_vanishing S * complex_of_rooted_direction_system τ - complex_of_rooted_direction_system τ * aeval_zero_of_universal_vanishing S) - a ^ 2 • (aeval_zero_of_universal_vanishing S * complex_of_rooted_direction_system τ * aeval_zero_of_universal_vanishing S) - complex_of_rooted_direction_system τ =
        a • (aeval_zero_of_universal_vanishing S * complex_of_rooted_direction_system τ - complex_of_rooted_direction_system τ * aeval_zero_of_universal_vanishing S) - a ^ 2 • (aeval_zero_of_universal_vanishing S * complex_of_rooted_direction_system τ * aeval_zero_of_universal_vanishing S) := by abel
    rw [e]
    exact sub_mem (Submodule.smul_mem _ _ h1) (Submodule.smul_mem _ _ h2)
  set w := τ - disjoint_average_norm_dist_bounds τ with hw
  have co_mul_vec_eq_map_of_real_mul_vec : ∀ u : ℂ, co τ (τ + u • S.map ofReal) = (w + u • S.map ofReal)⁻¹ - w⁻¹ := by
    intro u
    rw [co, hw]
    congr 2
    abel
  have dif_105 : ∀ u : ℂ, τ + u • S.map ofReal ∈ exi_130 g → (w + u • S.map ofReal).det ≠ 0 := by
    intro u hu h0
    have h := ((polynomial_continuity g τ hτ).2.1 _ ((polynomial_continuity g τ hτ).1 _ hu).1).2.2
    rw [co_mul_vec_eq_map_of_real_mul_vec, ← hw, show w⁻¹ + ((w + u • S.map ofReal)⁻¹ - w⁻¹) = (w + u • S.map ofReal)⁻¹ by abel,
      det_nonsing_inv, h0, Ring.inverse_zero] at h
    exact h rfl
  have hlo_102 : ∀ a : ℝ, (w + (a : ℂ) • S.map ofReal).adjugate -
      (w + (a : ℂ) • S.map ofReal).det • w⁻¹ ∈ slice 𝔩 τ := by
    intro a
    have hs := (continuous_polynomial_bound_holds g 𝔩 τ hN _ (h_loc_17422 a).1).1 (h_loc_17422 a)
    have hd := dif_105 a (h_loc_17422 a).1
    rw [co_mul_vec_eq_map_of_real_mul_vec] at hs
    convert Submodule.smul_mem _ (w + (a : ℂ) • S.map ofReal).det hs using 1
    rw [Matrix.inv_def (w + (a : ℂ) • S.map ofReal), smul_sub, smul_smul, Ring.inverse_eq_inv', mul_inv_cancel₀ hd,
      one_smul]
  have hd := dif_105 z hz
  rw [continuous_polynomial_bound_holds g 𝔩 τ hN _ hz, co_mul_vec_eq_map_of_real_mul_vec]
  convert Submodule.smul_mem (slice 𝔩 τ) ((w + z • S.map ofReal).det)⁻¹
    (adjugate_mem_of_int_mem w (S.map ofReal) w⁻¹ hlo_102 z) using 1
  rw [smul_sub, smul_smul, inv_mul_cancel₀ hd, one_smul, Matrix.inv_def (w + z • S.map ofReal),
    Ring.inverse_eq_inv']

end SiegelGeometry
