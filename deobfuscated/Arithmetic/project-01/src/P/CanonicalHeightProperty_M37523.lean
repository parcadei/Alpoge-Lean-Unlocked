import P.ExistsUniformBoundOfSmallSqIntegral_M83250
import P.PrimeDegreeBoundsMapCastIntMatrix_M26916
set_option autoImplicit false

open CanonicalHeights_1.P.GroupStructure in
theorem CanonicalHeights_1.P.canonical_height_property : CanonicalHeights_1.dedekind_field_estimate_4 := by
  rintro K A S S' N n0 h ⟨n, n1, d⟩
  refine ⟨N * n, mul_ne_zero n0 n1, fun O o => (d O o).imp fun Q q => ⟨?_, q.2⟩⟩
  rw [mul_nsmul']
  refine mul ?_ q.1
  rintro _ ⟨P, m, f, hf, rfl⟩
  obtain ⟨φ, e⟩ : ∃ φ : CanonicalHeights_1.cartier_image_condition A →+ CanonicalHeights_1.cartier_image_condition A, ∀ P, φ P = Additive.ofMul (CategoryTheory.CategoryStruct.comp (Additive.toMul P) f) := hom f hf
  have k : ∀ P' ∈ S', φ P' ∈ CanonicalHeights_1.module S' := fun P' m' => AddSubgroup.subset_closure ⟨P', m', f, hf, e P'⟩
  exact (congrArg (N • · ∈ CanonicalHeights_1.module S') (e P)).mp (prime_degree_bounds_map_cast_int_matrix φ k (h P m))
