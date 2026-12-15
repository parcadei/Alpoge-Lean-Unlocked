import P.ModelLiftingPrinciples_M96061

namespace w_arith.dyadic_derivation_condition.RationalCoordinates

open w_arith.V.SchemeSetting_1

theorem log_jacobian_eq {k K : Type} [Field k] [Field K] [Algebra k K] {p : ℕ}
    (D : Fin p → Derivation k K K) (w : Fin p → K) :
    complement_jacobian D w = (∏ i, w i)⁻¹ * (Matrix.of fun a i => D a (w i)).det := by
  have hM : (Matrix.of fun a i => D a (w i) / w i) =
      Matrix.of fun a i => (fun j => (w j)⁻¹) i * (Matrix.of fun a i => D a (w i)) a i := by
    ext a i
    simp [div_eq_mul_inv, mul_comm]
  rw [complement_jacobian, hM, Matrix.det_mul_row, Finset.prod_inv_distrib]

theorem exists_tensor_wedge_evaluation {k K : Type} [Field k] [Field K] [Algebra k K] {p m t : ℕ} (D : Fin p → Derivation k K K)
    (ev : PluriForm_1 k K p m →ₗ[K] K)
    (exi_115 : ∀ z : Fin m → Fin p → K, ev (PiTensorProduct.tprod K fun e => wedgeD_1 k p (z e)) =
      ∏ e, (Matrix.of fun a i => D a (z e i)).det)
    (τ : Fin p → K) (hτ : ∀ a i, D a (τ i) = if a = i then 1 else 0) (f : K) (c : Fin t → K)
    (z : Fin t → Fin m → Fin p → K)
    (h : exists_joint_modular_model k m τ f =
      ∑ a, (c a / ∏ e, ∏ i, z a e i) • (PiTensorProduct.tprod K fun e => wedgeD_1 k p (z a e) : PluriForm_1 k K p m)) :
    f = ∑ a, c a * ∏ e, complement_jacobian D (z a e) := by
  have h1 := congrArg ev h
  have hτ1 : (Matrix.of fun a i => D a (τ i)) = 1 := by
    ext a i
    simp [hτ, Matrix.one_apply]
  simp only [exists_joint_modular_model, map_smul, map_sum, exi_115, hτ1, Matrix.det_one, Finset.prod_const_one, smul_eq_mul,
    mul_one] at h1
  rw [h1]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [log_jacobian_eq, Finset.prod_mul_distrib, Finset.prod_inv_distrib, div_eq_mul_inv,
    mul_assoc]

end w_arith.dyadic_derivation_condition.RationalCoordinates
