module

public import P.NumberFieldCoordinateConditions_M86514

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace Ari_102.FiniteConfigurations
variable {B Z W V Z₀ W₀ : Type} {X X₀ : V → Type} [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W]
  [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [Fintype Z₀] [Fintype W₀] [∀ v, Fintype (X₀ v)]

structure FiniteIndexData_1 (D : FiniteFamilyData B) (Z W : Type) : Type 1 where
  ArithmeticCompatibility : Type
  auxiliary_matrix_minor : Type
  Dc : D.J → Type
  [h_arg_11458 : Fintype ArithmeticCompatibility]
  [h_arg_1572 : DecidableEq ArithmeticCompatibility]
  [h_arg_6784 : Nonempty ArithmeticCompatibility]
  [h_arg_10876 : Fintype auxiliary_matrix_minor]
  [h_arg_1955 : DecidableEq auxiliary_matrix_minor]
  [h_arg_14677 : Nonempty auxiliary_matrix_minor]
  [h_arg_8818 : ∀ j, Fintype (Dc j)]
  [h_arg_6102 : ∀ j, Nonempty (Dc j)]
  u : B → ArithmeticCompatibility → Z → W
  θ : B → ArithmeticCompatibility → Z → ℚ
  η : ∀ j, ArithmeticCompatibility → Dc j → auxiliary_matrix_minor → ℚ

attribute [instance] FiniteIndexData_1.h_arg_11458 FiniteIndexData_1.h_arg_1572 FiniteIndexData_1.h_arg_6784 FiniteIndexData_1.h_arg_10876 FiniteIndexData_1.h_arg_1955 FiniteIndexData_1.h_arg_14677 FiniteIndexData_1.h_arg_8818
  FiniteIndexData_1.h_arg_6102

namespace FiniteIndexData_1
variable {D : FiniteFamilyData B} (t : FiniteIndexData_1 D Z W)

def prime_measure_scale_estimate (b : B) : ℝ := Real.log (Fintype.card t.ArithmeticCompatibility) * witt_lift_binary_variable_weight (D.exists_finite_valuation_test b) +
  Real.log (Fintype.card t.auxiliary_matrix_minor) * ∑ j with D.indexed_value j = b, D.sum_nat_abs_coeff_le j

@[reducible] def summand_index_type : D.A ⊕ D.J ⊕ D.J → Type := transformed_pair_mem (fun _ => t.ArithmeticCompatibility) (transformed_pair_mem t.Dc fun _ => t.auxiliary_matrix_minor)

def partial_assignment_value (T : Inv_100 B Z W V X) (x : ∀ p, transformed_pair_mem X t.summand_index_type p) : ℚ :=
  ∑ l : B → t.ArithmeticCompatibility, if ∀ a, D.partial_map a = none → x (.inr (.inl a)) = l (D.node a) then
    (∏ j, t.η j (l (D.indexed_value j)) (x (.inr (.inr (.inl j)))) (x (.inr (.inr (.inr j))))) *
      T.differential_family_estimate (fun b => t.u b (l b)) (fun b => t.θ b (l b)) fun v => x (.inl v) else 0

def etale_solution_of_coarsening (i : D.C) : ℝ := Real.log (Fintype.card t.ArithmeticCompatibility) * D.component_weight i +
  ∑ j with D.index_map_1 j = i, D.sum_nat_abs_coeff_le j * (Real.log (Fintype.card t.auxiliary_matrix_minor) - Real.log (Fintype.card (t.Dc j)))

end FiniteIndexData_1

def FiniteFamilyData.extend_block_coordinates (D : FiniteFamilyData B) (y : V → double_block_equiv) : V ⊕ D.A ⊕ D.J ⊕ D.J → double_block_equiv :=
  Sum.elim y (Sum.elim D.pos (Sum.elim (fun j => D.pos (D.kronecker_mul_vec_apply_1 j)) D.tripotent_period_estimate))

end Ari_102.FiniteConfigurations
