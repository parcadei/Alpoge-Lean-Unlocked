module
public import P.ScalarSubobjectTransform_M21319

@[expose] public section

noncomputable section
open scoped BigOperators
namespace com_125.Field
open Ari_102

attribute [local instance 2000] Pi.Function.module int_102.mod

def WeightedAutomorphyFactor {O D : Type} [CommRing O] (_ω : Module.Basis D ℤ O) (W : Type) : Type := D → W

instance weighted_factor_add_comm_group {O D : Type} [CommRing O] (ω : Module.Basis D ℤ O) (W : Type) [AddCommGroup W] :
    AddCommGroup (WeightedAutomorphyFactor ω W) :=
  inferInstanceAs (AddCommGroup (D → W))

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D] (ω : Module.Basis D ℤ O)
  (W : Type) [AddCommGroup W] [Module ℤ W] {κ κ' : Type} [Fintype κ] [Fintype κ']

instance weighted_factor_module : Module O (WeightedAutomorphyFactor ω W) where
  smul a w := arithmeticAction_1 W (Algebra.leftMulMatrix ω a) w
  one_smul w := by
    change arithmeticAction_1 W (Algebra.leftMulMatrix ω 1) w = w
    rw [map_one]
    exact one_matrix_action w
  mul_smul a b w := by
    change arithmeticAction_1 W (Algebra.leftMulMatrix ω (a * b)) w =
      arithmeticAction_1 W (Algebra.leftMulMatrix ω a) (arithmeticAction_1 W (Algebra.leftMulMatrix ω b) w)
    rw [map_mul]
    exact matrix_mul_action_eq_comp_apply _ _ w
  smul_zero a := map_zero (arithmeticAction_1 W (Algebra.leftMulMatrix ω a))
  smul_add a w w' := map_add (arithmeticAction_1 W (Algebra.leftMulMatrix ω a)) w w'
  add_smul a b w := by
    change arithmeticAction_1 W (Algebra.leftMulMatrix ω (a + b)) w =
      arithmeticAction_1 W (Algebra.leftMulMatrix ω a) w + arithmeticAction_1 W (Algebra.leftMulMatrix ω b) w
    rw [map_add]
    exact witt_action_add _ _ w
  zero_smul w := by
    change arithmeticAction_1 W (Algebra.leftMulMatrix ω 0) w = 0
    rw [map_zero]
    exact zero_matrix_action w

def tensor_coordinate_equiv (κ : Type) : (κ → WeightedAutomorphyFactor ω W) ≃ₗ[ℤ] (κ × D → W) where
  toFun x p := x p.1 p.2
  invFun y k := fun d => y (k, d)
  map_add' _ _ := rfl
  map_smul' n x := by
    funext p
    exact (int_smul_eq_zsmul inferInstance n (x p.1 p.2)).symm
  left_inv _ := rfl
  right_inv _ := rfl

theorem tensor_coordinate_equiv_apply (x : κ → WeightedAutomorphyFactor ω W) (k : κ) (d : D) : tensor_coordinate_equiv ω W κ x (k, d) = x k d :=
  rfl

theorem tensor_coordinate_equiv_action (t : Matrix κ' κ O) (x : κ → WeightedAutomorphyFactor ω W) :
    tensor_coordinate_equiv ω W κ' (arithmeticAction_1 (WeightedAutomorphyFactor ω W) t x) = arithmeticAction_1 W (derivation_frame_base_change ω t) (tensor_coordinate_equiv ω W κ x) := by
  funext p
  obtain ⟨k, d⟩ := p
  rw [binary_map_apply_eq_sum, Fintype.sum_prod_type, tensor_coordinate_equiv_apply, binary_map_apply_eq_sum]
  change (∑ i, (arithmeticAction_1 W (Algebra.leftMulMatrix ω (t k i)) (x i) : D → W)) d = _
  rw [Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine (binary_map_apply_eq_sum (Algebra.leftMulMatrix ω (t k i)) (x i : D → W) d).trans ?_
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Algebra.leftMulMatrix_eq_repr_mul]
  rfl

theorem arithmetic_action_coe_matrix (t : Matrix κ' κ ℤ) (x : κ → WeightedAutomorphyFactor ω W) :
    arithmeticAction_1 (WeightedAutomorphyFactor ω W) (toPol_101 t : Matrix κ' κ O) x = arithmeticAction_1 (WeightedAutomorphyFactor ω W) t x := by
  funext k
  rw [binary_map_apply_eq_sum, binary_map_apply_eq_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change ((t k i : ℤ) : O) • x i = t k i • x i
  exact Int.cast_smul_eq_zsmul O (t k i) (x i)

theorem tensor_coordinates_smul [DecidableEq κ] (a : O) (x : κ → WeightedAutomorphyFactor ω W) :
    tensor_coordinate_equiv ω W κ (a • x) = arithmeticAction_1 W (derivation_frame_base_change ω (a • (1 : Matrix κ κ O))) (tensor_coordinate_equiv ω W κ x) := by
  rw [← tensor_coordinate_equiv_action, matrix_action_smul, one_matrix_action]

theorem action_commutes_smul (a : O) (t : Matrix κ' κ ℤ) (x : κ → WeightedAutomorphyFactor ω W) :
    a • arithmeticAction_1 (WeightedAutomorphyFactor ω W) t x = arithmeticAction_1 (WeightedAutomorphyFactor ω W) t (a • x) := by
  rw [← arithmetic_action_coe_matrix, ← arithmetic_action_coe_matrix]
  exact ((arithmeticAction_1 (WeightedAutomorphyFactor ω W) (toPol_101 t : Matrix κ' κ O)).map_smul a x).symm

end com_125.Field
