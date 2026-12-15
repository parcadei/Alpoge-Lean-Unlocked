import P.GaloisEquivariantPlaneData_M89221
import P.AlgebraicRelationOfCofiniteSpecializat_M09219

set_option autoImplicit false
open Polynomial
namespace SmoothHypersurfaces_1

theorem valuation_condition_of_group_field : intermediate_valuation_hypothesis_1 → exists_automorphisms_detecting_rationality := by
  intro local_congruence_of_intertwining k Ω _ _ _ _ _ _ _ T hT
  have hS : (⋃ t ∈ T, t.denom.rootSet ℂ).Finite := hT.biUnion fun t _ => rootSet_finite _ _
  obtain ⟨s, hs⟩ := local_congruence_of_intertwining _ hS
  refine ⟨s, fun M _ _ hM => ?_⟩
  letI : Algebra k[X] M := ((algebraMap (RatFunc k) M).comp (algebraMap k[X] (RatFunc k))).toAlgebra
  haveI : IsScalarTower k[X] (RatFunc k) M := IsScalarTower.of_algebraMap_eq' rfl
  haveI : IsScalarTower k k[X] M := IsScalarTower.of_algebraMap_eq fun c =>
    (IsScalarTower.algebraMap_apply k (RatFunc k) M c).trans
      (congrArg (algebraMap (RatFunc k) M) (IsScalarTower.algebraMap_apply k k[X] (RatFunc k) c))
  obtain ⟨B, _, _, ρ, x, h1, h2, h3, h4⟩ := DedekindValuations_2.exists_ring_model_of_galois_rat_func k M
  obtain ⟨g, hg⟩ := hs k B _ ρ x ⟨h1, h2, fun φ g hφ h => (h3 φ g h).elim id fun ⟨O, def_101, ist_100⟩ =>
    hM O (fun t ht => def_101 t fun e => hφ (Set.mem_iUnion₂.2 ⟨t, ht, (mem_rootSet_of_ne t.denom_ne_zero).2 e⟩)) g ist_100⟩
  refine ⟨g, fun y hy => ?_⟩
  obtain ⟨b, q, μ, q0, m1, dot_product_singleton_words, ad_cube_apply_eq_ad_apply, number_field_polynomial_data_2⟩ := h4 y
  obtain ⟨p, hp⟩ := hg b fun i => ad_cube_apply_eq_ad_apply _ (hy i)
  have := DedekindValuations_2.algebraic_relation_of_cofinite_specializations k Ω _ hS μ m1 p (fun t ht => by
    obtain ⟨φ, e1, e2⟩ := hp t ht
    have h := number_field_polynomial_data_2 φ
    rwa [e1, e2] at h) ((q • y : M) : Ω) ((IntermediateField.minpoly_eq (q • y : M)).symm.trans dot_product_singleton_words)
  have e : (y : Ω) = q⁻¹ • ((q • y : M) : Ω) := (inv_smul_smul₀ q0 (y : Ω)).symm
  rw [e]
  exact (rational_function_intermediate_field k Ω).smul_mem this

end SmoothHypersurfaces_1
