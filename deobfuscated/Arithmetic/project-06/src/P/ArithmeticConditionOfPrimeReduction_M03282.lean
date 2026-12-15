import P.ModularConditionOfLogBounds_M83401
import P.ConstantH_M44363

noncomputable section
namespace w_arith.E
open Ari_102

def submodule_expr_le_auxiliary_constant : Prop := ∀ n m : ℕ, n ≤ m → SubmoduleExpr 2000 n ≤ auxiliaryConstant_1 m

def exists_witness_with_prescribed_parameters : Prop := ∀ {A : DenseRationalPlaceSystem} (d : SubspaceDegree A), d.UniformBoxBounds 2000 →
  ∀ (n m : ℕ) (J : ℝ), n ≤ m → (auxiliaryConstant_1 m : ℝ) ≤ J →
    ∃ W : FlatUltrafilterModel d n, W.J = J ∧ W.c₀ = 2000 ∧ W.b = auxiliary_coefficient_bound 2000 n ∧ W.C = prime_level_bound 2000 n ∧ W ∈ {W : FlatUltrafilterModel d n | adjoint_relation_of_local_coordinates ≤ W.t}

theorem arithmetic_condition_of_prime_reduction (hW : exists_flat_ultrafilter_model) (hF : submodule_expr_le_auxiliary_constant) : exists_witness_with_prescribed_parameters := by
  intro A d hd n m J hnm blo_104
  refine hW d 2000 2000 hd (by norm_num) n J ?_
  exact le_trans (by exact_mod_cast hF n m hnm) blo_104

end w_arith.E
