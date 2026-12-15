module

public import P.ResidueRingMatrixCondition_M21139
public import P.AdjointRelationOfTraceSqEq_M13756

@[expose] public section

open scoped NNReal
noncomputable section
namespace ExtendedRiemannHypothesis_1.PrimeReduction_3.ExactFibreBounds.Fra_100
open Ari_102 ExtendedRiemannHypothesis_1.PrimeReduction_3

namespace residue_matrix_condition_2

variable {p : ℕ} [Fact p.Prime]

theorem prime_dvd_of_zero_witt_coeff {x : witt_vector_ring p} (hx : x.coeff 0 = 0) : (p : witt_vector_ring p) ∣ x := by
  have exists_det_difference_representation : x ∈ RingHom.ker (WittVector.constantCoeff : witt_vector_ring p →+* PrimeLocalAnalysis.padic_matrix_set_transform p) := by
    rw [RingHom.mem_ker, WittVector.constantCoeff_apply, hx]
  rwa [WittVector.ker_constantCoeff, Ideal.mem_span_singleton] at exists_det_difference_representation

def padic_unit_lift {u : witt_vector_ring p} (hu : IsUnit u) : (PrimeLocalAnalysis.padic_matrix_set_transform p)ˣ :=
  (hu.map (WittVector.constantCoeff : witt_vector_ring p →+* PrimeLocalAnalysis.padic_matrix_set_transform p)).unit

theorem residue_unit_eq_constant_coeff {u : witt_vector_ring p} (hu : IsUnit u) : (padic_unit_lift hu : PrimeLocalAnalysis.padic_matrix_set_transform p) = u.coeff 0 := by
  simp [padic_unit_lift, WittVector.constantCoeff_apply]

def witt_unit_inverse {u : witt_vector_ring p} (hu : IsUnit u) : witt_vector_ring p :=
  WittVector.teichmuller p (((padic_unit_lift hu)⁻¹ : (PrimeLocalAnalysis.padic_matrix_set_transform p)ˣ) : PrimeLocalAnalysis.padic_matrix_set_transform p) * u

theorem residue_lift_mul_principal_unit {u : witt_vector_ring p} (hu : IsUnit u) :
    WittVector.teichmuller p (padic_unit_lift hu : PrimeLocalAnalysis.padic_matrix_set_transform p) * witt_unit_inverse hu = u := by
  rw [witt_unit_inverse, ← mul_assoc, ← map_mul, Units.mul_inv, map_one, one_mul]

theorem normalized_unit_coeff_zero {u : witt_vector_ring p} (hu : IsUnit u) : (witt_unit_inverse hu).coeff 0 = 1 := by
  rw [← WittVector.constantCoeff_apply, witt_unit_inverse, map_mul, WittVector.constantCoeff_apply,
    WittVector.teichmuller_coeff_zero, WittVector.constantCoeff_apply, ← residue_unit_eq_constant_coeff hu, Units.inv_mul]

theorem prime_dvd_principal_unit_sub_one {u : witt_vector_ring p} (hu : IsUnit u) : (p : witt_vector_ring p) ∣ witt_unit_inverse hu - 1 := by
  apply prime_dvd_of_zero_witt_coeff
  rw [← WittVector.constantCoeff_apply, map_sub, map_one, WittVector.constantCoeff_apply, normalized_unit_coeff_zero, sub_self]

theorem is_unit_principal_unit {u : witt_vector_ring p} (hu : IsUnit u) : IsUnit (witt_unit_inverse hu) :=
  ((padic_unit_lift hu)⁻¹.isUnit.map (WittVector.teichmuller p)).mul hu

theorem lifted_field_basis_diagonal_mul {A σ : Type} [DecidableEq σ] [Fintype σ] {v : σ → witt_vector_ring p}
    (wed_100 : ∀ α, (v α).coeff 0 = 1) {w : Matrix σ A (witt_vector_ring p)} (hw : IntegralDifferentialBasis w) : IntegralDifferentialBasis (Matrix.diagonal v * w) := by
  have hrows : (fun α l => ((Matrix.diagonal v * w) α l).coeff 0) = fun α l => (w α l).coeff 0 := by
    funext α l
    rw [Matrix.diagonal_mul, ← WittVector.constantCoeff_apply, map_mul, WittVector.constantCoeff_apply, wed_100, one_mul,
      WittVector.constantCoeff_apply]
  unfold IntegralDifferentialBasis
  rw [hrows]
  exact hw

end residue_matrix_condition_2

open residue_matrix_condition_2 in
theorem residue_matrix_condition_holds_2 : residue_matrix_condition_2 := by
  intro h_loc_4797 h_le_3359 h_arg_3135 h_ne_79 p _ _ W n ζ ξ κ hn hp2 hex h_loc_20120 hT A σ _ _ _ Z w a u int_109 hw hu
  classical
  set t : σ → (PrimeLocalAnalysis.padic_matrix_set_transform p)ˣ := fun α => padic_unit_lift (hu α)
  set v : σ → witt_vector_ring p := fun α => witt_unit_inverse (hu α)
  have h_loc_21243 : (Matrix.of fun α l => u α * w α l) =
      Matrix.diagonal (fun α => WittVector.teichmuller p (t α : PrimeLocalAnalysis.padic_matrix_set_transform p)) * (Matrix.diagonal v * w) := by
    ext α l
    rw [Matrix.of_apply, Matrix.diagonal_mul, Matrix.diagonal_mul, ← mul_assoc, residue_lift_mul_principal_unit]
  have h_loc_22966 : IsUnit (Matrix.diagonal fun α => WittVector.teichmuller p (t α : PrimeLocalAnalysis.padic_matrix_set_transform p)).det := by
    rw [Matrix.det_diagonal]
    exact IsUnit.prod_univ_iff.mpr fun α => (t α).isUnit.map (WittVector.teichmuller p)
  have h_loc_17553 : IsUnit (Matrix.diagonal v).det := by
    rw [Matrix.det_diagonal]
    exact IsUnit.prod_univ_iff.mpr fun α => is_unit_principal_unit (hu α)
  rw [h_loc_21243, h_le_3359 h_loc_4797 p W n ζ ξ κ hn hp2 hex h_loc_20120 hT _ a h_loc_22966
      (fun E hE => h_arg_3135 h_loc_4797 p W n ζ ξ κ hn hp2 hex h_loc_20120 hT E a t hE) Z _ int_109
      (lifted_field_basis_diagonal_mul (fun α => normalized_unit_coeff_zero (hu α)) hw),
    h_le_3359 h_loc_4797 p W n ζ ξ κ hn hp2 hex h_loc_20120 hT _ a h_loc_17553
      (fun E hE => h_ne_79 h_loc_4797 p W n ζ ξ κ hn hp2 hex h_loc_20120 hT E a v hE fun α => prime_dvd_principal_unit_sub_one (hu α)) Z w int_109 hw]

end ExtendedRiemannHypothesis_1.PrimeReduction_3.ExactFibreBounds.Fra_100
