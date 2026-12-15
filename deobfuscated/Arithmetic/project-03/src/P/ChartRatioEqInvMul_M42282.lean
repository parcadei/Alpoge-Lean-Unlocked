module
public import P.FiniteFieldConditionOfPolynomialData_M50270
public import P.AevalScaledAlgebraMapOfHomogeneous_M67321

@[expose] public section

namespace w_arith.AbelianHeights_1.PolynomialAlgebra_1

open MvPolynomial w_arith.number_field_valuation_condition_1 TensorProduct

variable {B K ι T : Type} [CommRing B] [Field K] [Algebra B K] [CommRing T] [Algebra B T]

private theorem chart_ratio_eq_inv_mul {y : ι → K} (hy : ∀ a, y a ≠ 0) (o c a : ι) :
    Algebra.TensorProduct.map (AlgHom.id T T) (chart_base_change B y c)
        ((1 : T) ⊗ₜ[B] (⟨_, div_coordinate_mem_chart_1 y a c⟩ : exists_chart_for_parameter_fiber B y c)) =
      ((tensor_coordinate_unit_1 B T hy o c)⁻¹ * tensor_coordinate_unit_1 B T hy o a : (T ⊗[B] witt_transform_of_linear_independent B y)ˣ) := by
  rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, tensor_coordinate_unit_1, tensor_coordinate_unit_1, ← map_inv,
    ← map_mul, Units.coe_map]
  change _ = (1 : T) ⊗ₜ[B] _
  congr 1
  ext
  simp [chart_base_change, coordinate_ratio_unit, mul_comm (y o / y c), div_mul_div_cancel₀ (hy o)]

private theorem chart_coordinate_mul_ratio {y : ι → K} (hy : ∀ a, y a ≠ 0) (o a : ι) :
    Algebra.TensorProduct.map (AlgHom.id T T) (chart_base_change B y o)
        ((1 : T) ⊗ₜ[B] (⟨_, div_coordinate_mem_chart_1 y a o⟩ : exists_chart_for_parameter_fiber B y o)) = tensor_coordinate_unit_1 B T hy o a := by
  rfl

theorem polynomial_ideal_condition_14 : arithmetic_lifting_condition_1 := by
  intro hk hh hm B K ι T _ _ _ _ _ y hy o hg hc
  refine ⟨fun G hG => ?_, fun d G hG h0 c => ?_⟩
  · have h := congrArg (Algebra.TensorProduct.map (AlgHom.id T T) (chart_base_change B y o))
      (RingHom.mem_ker.1 ((hk B K ι T y o hy hg).ge (Ideal.mem_sup_left hG)))
    rw [comp_aeval_apply, map_zero] at h
    simpa only [chart_coordinate_mul_ratio hy] using h
  · have h : aeval (fun a => (1 : T) ⊗ₜ[B] (⟨_, div_coordinate_mem_chart_1 y a c⟩ : exists_chart_for_parameter_fiber B y c)) G = 0 := by
      refine hc c ?_
      rw [comp_aeval_apply, map_zero]
      simp only [chart_ratio_eq_inv_mul hy o c, Units.val_mul]
      rw [aeval_scaled_algebra_map_of_homogeneous hG, h0, mul_zero]
    have hG' := (hk B K ι T y c hy hg).le (RingHom.mem_ker.2 h)
    refine hh T ι _ c d G (hm B T ι (algebraMap B T) (witt_constraint_polynomials B y) fun H hH m => ?_) hG hG'
    exact RingHom.mem_ker.2 (hg H (RingHom.mem_ker.1 hH) m)

end w_arith.AbelianHeights_1.PolynomialAlgebra_1
