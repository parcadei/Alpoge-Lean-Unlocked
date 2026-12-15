module

public import P.TenVariableDegreeInduction_M84607

@[expose] public section

noncomputable section
namespace Ari_102.FiniteTypeLimits
universe u
open int_102
variable {R : Type} [CommRing R] {I : Type} {M : I → int_102.{u} R} {ι : Type} [Fintype ι]

theorem product_pow_subobject (S : ∀ i, (M i).Sub Unit) : product_subobject_1 (fun i => (S i).pow ι) = (product_subobject_1 S).pow ι := by
  apply Subtype.ext
  ext x
  rw [mem_pi_submodule_iff]
  simp only [Sub.pow, Submodule.mem_iInf, Submodule.mem_comap]
  constructor
  · intro h j
    exact mem_pi_submodule_iff.2 fun i => h i j
  · intro h i j
    exact mem_pi_submodule_iff.1 (h j) i

end Ari_102.FiniteTypeLimits
