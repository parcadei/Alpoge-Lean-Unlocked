import Mathlib
import P.ProjCompSmulAdd_M24072
set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace SiegelGeometry.holds_for_admissible_forms

private theorem trace_mul_nonneg_and_eq_zero {n : Type} [Fintype n] [DecidableEq n]
    {X Y : Matrix n n ℝ} (hX : X.PosDef) (hY : Y.PosSemidef) :
    0 ≤ (X * Y).trace ∧ ((X * Y).trace = 0 → Y = 0) := by
  obtain ⟨m, v, wed_100⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hX.posSemidef
  have h_loc_5629 : ∀ i, (vecMulVec (v i) (star (v i)) * Y).trace = star (v i) ⬝ᵥ Y *ᵥ v i := by
    intro i
    rw [vecMulVec_mul, trace_vecMulVec, dotProduct_comm, dotProduct_mulVec]
  have trace_bound_of_entry_bounds : (X * Y).trace = ∑ i, star (v i) ⬝ᵥ Y *ᵥ v i := by
    rw [wed_100, Finset.sum_mul, trace_sum]
    exact Finset.sum_congr rfl fun i _ => h_loc_5629 i
  have hnn : ∀ i, 0 ≤ star (v i) ⬝ᵥ Y *ᵥ v i := fun i => hY.dotProduct_mulVec_nonneg _
  refine ⟨trace_bound_of_entry_bounds ▸ Finset.sum_nonneg fun i _ => hnn i, fun h0 => ?_⟩
  rw [trace_bound_of_entry_bounds, Finset.sum_eq_zero_iff_of_nonneg fun i _ => hnn i] at h0
  have h_loc_2056 : ∀ i, Y *ᵥ v i = 0 := fun i =>
    hY.dotProduct_mulVec_zero_iff.mp (h0 i (Finset.mem_univ _))
  have hYX : Y * X = 0 := by
    rw [wed_100, Finset.mul_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    ext a b
    have := congrFun (h_loc_2056 i) a
    simp only [mulVec, dotProduct, Pi.zero_apply] at this
    simp only [mul_apply, vecMulVec_apply, Matrix.zero_apply, ← mul_assoc, ← Finset.sum_mul,
      this, zero_mul]
  have h_loc_20584 : IsUnit X.det := (isUnit_iff_isUnit_det X).mp hX.isUnit
  calc Y = Y * X * X⁻¹ := by rw [Matrix.mul_assoc, mul_nonsing_inv X h_loc_20584, Matrix.mul_one]
    _ = 0 := by rw [hYX, Matrix.zero_mul]

private theorem eq_zero_of_transpose_mul_pos_def_mul_eq_zero {p r : Type} [Fintype p] [Fintype r]
    {H : Matrix p p ℝ} (hH : H.PosDef) {D : Matrix p r ℝ} (hD : Dᵀ * H * D = 0) : D = 0 := by
  have wed_100 : ∀ x : r → ℝ, D *ᵥ x = 0 := by
    intro x
    by_contra hx
    have hpos := hH.dotProduct_mulVec_pos hx
    have house_zero_2 : star (D *ᵥ x) ⬝ᵥ H *ᵥ (D *ᵥ x) = x ⬝ᵥ (Dᵀ * H * D) *ᵥ x := by
      rw [star_trivial, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec x Dᵀ, vecMul_transpose]
    rw [house_zero_2, hD, zero_mulVec, dotProduct_zero] at hpos
    exact lt_irrefl 0 hpos
  ext i j
  classical
  have := congrFun (wed_100 (Pi.single j 1)) i
  simpa [mulVec_single_one] using this

theorem analytic_differential_criterion_holds : invariant_image_of_projection_trace_zero := by
  intro p r _ _ _ _ H A B hH h_loc_7096 hB
  have h_loc_19150 : Hᵀ = H := by
    have h := hH.isHermitian
    rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at h
  have h_loc_14065 : Aᵀ * H = H * A := by
    have h : (H * A)ᵀ = H * A := h_loc_7096
    rwa [transpose_mul, h_loc_19150] at h
  obtain ⟨G, h_loc_7129⟩ : ∃ G, G = Bᵀ * H * B := ⟨_, rfl⟩
  have hG : G.PosDef := by
    have h := hH.conjTranspose_mul_mul_same hB
    rwa [conjTranspose_eq_transpose_of_trivial, ← h_loc_7129] at h
  have h_loc_17460 : IsUnit G.det := (isUnit_iff_isUnit_det G).mp hG.isUnit
  have h_loc_2815 : Gᵀ = G := by rw [h_loc_7129, transpose_mul, transpose_mul, h_loc_19150, transpose_transpose, Matrix.mul_assoc]
  have h_loc_14319 : (G⁻¹)ᵀ = G⁻¹ := by rw [transpose_nonsing_inv, h_loc_2815]
  obtain ⟨P, h_loc_20177⟩ : ∃ P, P = proj_comp_smul_add H B := ⟨_, rfl⟩
  have hP : P = B * G⁻¹ * Bᵀ * H := by rw [h_loc_20177, h_loc_7129]; rfl
  rw [← h_loc_20177]
  have h_loc_18133 : P * P = P := by
    calc P * P = B * (G⁻¹ * (Bᵀ * H * B)) * G⁻¹ * Bᵀ * H := by
          rw [hP]; simp only [Matrix.mul_assoc]
      _ = P := by rw [← h_loc_7129, nonsing_inv_mul G h_loc_17460, Matrix.mul_one, hP]
  have h_loc_22984 : Pᵀ * H = H * P := by
    rw [hP]
    simp only [transpose_mul, transpose_transpose, h_loc_19150, h_loc_14319, Matrix.mul_assoc]
  obtain ⟨Q, h_loc_22225⟩ : ∃ Q, Q = 1 - P := ⟨_, rfl⟩
  rw [← h_loc_22225]
  have h_loc_2566 : Qᵀ * H = H * Q := by
    rw [h_loc_22225, transpose_sub, transpose_one, Matrix.sub_mul, Matrix.mul_sub, h_loc_22984,
      Matrix.one_mul, Matrix.mul_one]
  have h_loc_969 : Q * Q = Q := by
    calc Q * Q = 1 - P - P + P * P := by rw [h_loc_22225]; noncomm_ring
      _ = Q := by rw [h_loc_18133, h_loc_22225]; abel
  obtain ⟨D, h_arg_1973⟩ : ∃ D, D = Q * A * B := ⟨_, rfl⟩
  have hY : Dᵀ * H * D = Bᵀ * H * A * Q * A * B := by
    calc Dᵀ * H * D = Bᵀ * Aᵀ * (Qᵀ * H) * Q * A * B := by
          rw [h_arg_1973]; simp only [transpose_mul, Matrix.mul_assoc]
      _ = Bᵀ * (Aᵀ * H) * (Q * Q) * A * B := by rw [h_loc_2566]; simp only [Matrix.mul_assoc]
      _ = Bᵀ * H * A * Q * A * B := by rw [h_loc_14065, h_loc_969]; simp only [Matrix.mul_assoc]
  have trace_bound_of_entry_bounds : (P * A * Q * A).trace = (G⁻¹ * (Dᵀ * H * D)).trace := by
    rw [hY, hP, show B * G⁻¹ * Bᵀ * H * A * Q * A = B * (G⁻¹ * Bᵀ * H * A * Q * A) by
      simp only [Matrix.mul_assoc], trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have h_loc_24729 : (Dᵀ * H * D).PosSemidef := by
    have h := hH.posSemidef.conjTranspose_mul_mul_same D
    rwa [conjTranspose_eq_transpose_of_trivial] at h
  obtain ⟨hnn, house_zero_2⟩ := trace_mul_nonneg_and_eq_zero hG.inv h_loc_24729
  refine ⟨trace_bound_of_entry_bounds ▸ hnn, fun h0 => ⟨G⁻¹ * Bᵀ * H * A * B, ?_⟩⟩
  have hD0 : D = 0 := eq_zero_of_transpose_mul_pos_def_mul_eq_zero hH (house_zero_2 (trace_bound_of_entry_bounds ▸ h0))
  have hAB : A * B = P * A * B := by
    have h : (1 - P) * A * B = 0 := by rw [← h_loc_22225, ← h_arg_1973, hD0]
    rw [Matrix.sub_mul, Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at h
    exact h
  rw [hAB, hP]
  simp only [Matrix.mul_assoc]

end SiegelGeometry.holds_for_admissible_forms
