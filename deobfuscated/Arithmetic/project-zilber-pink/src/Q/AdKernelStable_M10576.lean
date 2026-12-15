module
public import Q.PairedRepresentationBounds_M04138
public import Q.PermutedRelationCompatibility_M01956
public import Mathlib.GroupTheory.Perm.ViaEmbedding

@[expose] public section

namespace FiniteCombinatorics_1
open Finset FiniteModularCombinatorics
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open Classical
noncomputable section

def ad_kernel_stable {X X' H : Type} (ε : X' × H ≃ X) (pm : H → Equiv.Perm X') (fl : Equiv.Perm H) :
    Equiv.Perm X :=
  (ε.symm.trans ((Equiv.prodCongrLeft pm).trans ((Equiv.refl _).prodCongr fl))).trans ε
@[simp] lemma ad_kernel_stable_apply {X X' H : Type} (ε : X' × H ≃ X) (pm fl o u) :
    ad_kernel_stable ε pm fl (ε (o, u)) = ε (pm u o, fl u) := by
  simp [ad_kernel_stable]

def port_endpoint {D H : Type} (port : D × Bool ↪ H) (p : (D × Bool) × H) (b : Bool) : H :=
  cond b (port p.1) p.2

end
end FiniteCombinatorics_1
