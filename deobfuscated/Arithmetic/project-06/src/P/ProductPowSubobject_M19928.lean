module

public import P.TenVariableDegreeInduction_M84607

@[expose] public section

noncomputable section
namespace Ari_102.FiniteTypeLimits
universe u
open int_102
variable {R : Type} [CommRing R] {I : Type} {M : I → int_102.{u} R} {ι : Type} [Fintype ι]

theorem product_pow_subobject (S : ∀ i, (M i).Sub Unit) : product_subobject_1 (fun i => (S i).pow ι) = (product_subobject_1 S).pow ι :=
  Sub.ext fun _ => mem_pi_submodule_iff.trans <| (forall_congr' fun _ => Sub.aeval_mem_submodule_pow).trans <| forall_comm.trans <|
    (Sub.aeval_mem_submodule_pow.trans (forall_congr' fun _ => mem_pi_submodule_iff)).symm

end Ari_102.FiniteTypeLimits
