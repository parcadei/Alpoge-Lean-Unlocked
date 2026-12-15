import P.ExistsBoundedRadicalCertificate_M02337
set_option autoImplicit false

namespace SmoothHypersurfaces_1.centralizes_rational_vector
open MvPolynomial

theorem convex_projection_family : ConvexProjectionFamily := by
  intro σ R _ _ z h
  let _ : CommRing (Algebra.adjoin ℂ (Set.range z)) := { (inferInstance : Ring (Algebra.adjoin ℂ (Set.range z))) with
    mul_comm := fun a b => Subtype.ext (Algebra.commute_of_mem_adjoin_of_forall_mem_commute b.2 (by
      rintro _ ⟨j, rfl⟩
      exact (Algebra.commute_of_mem_adjoin_of_forall_mem_commute a.2 (by rintro _ ⟨i, rfl⟩; exact h j i)).symm)).eq }
  exact ⟨(Algebra.adjoin ℂ (Set.range z)).val.comp (aeval fun i => ⟨z i, Algebra.subset_adjoin ⟨i, rfl⟩⟩), fun i => congrArg Subtype.val (aeval_X _ i)⟩

end SmoothHypersurfaces_1.centralizes_rational_vector
