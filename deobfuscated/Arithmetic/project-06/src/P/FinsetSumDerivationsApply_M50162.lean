module
public import P.ExistsSectionDerivativeMatrix_M69096

@[expose] public section

noncomputable section
namespace w_arith.MonotoneChainCompleteness.is_integral_at_place
open w_arith.MonotoneChainCompleteness

variable {K : Type} [Field K] [CharZero K] {n : ℕ}

private theorem finset_sum_derivations_apply (c : Fin n → K) (e : Fin n → Derivation ℚ K K) (x : K) :
    (∑ j, c j • e j) x = ∑ j, c j * e j x := by
  change ((∑ j, c j • e j : Derivation ℚ K K) : K →ₗ[ℚ] K) x = _
  rw [Derivation.coe_sum_linearMap, LinearMap.sum_apply]
  rfl

theorem derivation_eq_sum_log_derivatives {τ : Fin n → K} {aev_100 : Module.Basis (Fin n) K (Derivation ℚ K K)}
    (has_deriv_at_radial_eval : ∀ a b, aev_100 b (τ a) = if a = b then 1 else 0) (D : Derivation ℚ K K) :
    D = ∑ j, D (τ j) • aev_100 j := by
  have key : ∀ a, aev_100.repr D a = D (τ a) := by
    intro a
    conv_rhs => rw [← aev_100.sum_repr D]
    rw [finset_sum_derivations_apply]
    simp [has_deriv_at_radial_eval]
  conv_lhs => rw [← aev_100.sum_repr D]
  simp_rw [key]

theorem section_derivative_matrix_congr_1 {τ : Fin n → K} {aev_100 : Module.Basis (Fin n) K (Derivation ℚ K K)}
    (has_deriv_at_radial_eval : ∀ a b, aev_100 b (τ a) = if a = b then 1 else 0) (d : Fin n → Derivation ℚ K K)
    (u : Fin n → K) :
    exists_section_derivative_matrix d u = exists_section_derivative_matrix (fun j => aev_100 j) u * (Matrix.of fun j l => d l (τ j)).det := by
  unfold exists_section_derivative_matrix
  rw [← Matrix.det_mul]
  congr 1
  ext i l
  rw [Matrix.mul_apply, Matrix.of_apply, derivation_eq_sum_log_derivatives has_deriv_at_radial_eval (d l), finset_sum_derivations_apply]
  simp only [Matrix.of_apply, mul_comm]

theorem dual_derivation_matrix_identity {τ : Fin n → K} {aev_100 : Module.Basis (Fin n) K (Derivation ℚ K K)}
    (has_deriv_at_radial_eval : ∀ a b, aev_100 b (τ a) = if a = b then 1 else 0) (d : Fin n → Derivation ℚ K K)
    {y : Fin n → K}
    (hd : ∀ i l, d l (y i) = if i = l then 1 else 0) :
    exists_section_derivative_matrix (fun j => aev_100 j) y * (Matrix.of fun j l => d l (τ j)).det = 1 := by
  rw [← section_derivative_matrix_congr_1 has_deriv_at_radial_eval d y]
  unfold exists_section_derivative_matrix
  have h1 : (Matrix.of fun i l => d l (y i)) = (1 : Matrix (Fin n) (Fin n) K) := by
    ext i l
    rw [Matrix.of_apply, hd, Matrix.one_apply]
  rw [h1, Matrix.det_one]

theorem det_log_derivative_matrix (δ : Fin n → Derivation ℚ K K) (u : Fin n → K) :
    (Matrix.of fun i j => δ j (u i) / u i).det = exists_section_derivative_matrix δ u / ∏ i, u i := by
  have h1 : (Matrix.of fun i j => δ j (u i) / u i) =
      Matrix.diagonal (fun i => (u i)⁻¹) * Matrix.of fun i j => δ j (u i) := by
    ext i j
    rw [Matrix.diagonal_mul, Matrix.of_apply, Matrix.of_apply, div_eq_inv_mul]
  rw [h1, Matrix.det_mul, Matrix.det_diagonal, Finset.prod_inv_distrib, div_eq_inv_mul]
  rfl

end w_arith.MonotoneChainCompleteness.is_integral_at_place
