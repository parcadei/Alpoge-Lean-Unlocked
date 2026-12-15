import P.SubmodulePreorder_M60356

noncomputable section
namespace w_arith.AllDegreesForm_1.ExactFibreBounds
open w_arith.AllDegreesForm_1

def auxiliary_hypothesis : Prop := equivariant_prime_family_principle fun X => submodule_prime_residue_condition X

def core_comparison_principle : Prop := equivariant_prime_family_principle fun X => submodule_prime_residue_hypothesis X

end w_arith.AllDegreesForm_1.ExactFibreBounds
