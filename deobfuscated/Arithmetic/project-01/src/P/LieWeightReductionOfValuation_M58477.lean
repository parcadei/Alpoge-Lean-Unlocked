import P.GaloisEquivariantPlaneData_M89221
import P.ExistsNonzeroMinorAndLargerVanish_M05915
set_option autoImplicit false

namespace SmoothHypersurfaces_1
theorem has_prescribed_valuation_weights_1.conj {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {T : Set K} {y : Ω} (h : mem_and_fixed_by_compatible_automorphisms T y) (ρ : Ω ≃ₐ[K] Ω) : mem_and_fixed_by_compatible_automorphisms T (ρ y) := fun O m σ i => by
  have := congrArg ρ (h _ (fun t q => ValuationSubring.mem_comap.2 (Set.mem_of_eq_of_mem (ρ.commutes t) (m t q))) _ (has_prescribed_valuation_weights_1.exists_alg_equiv_of_fixed_values O i ρ))
  simpa using this

theorem lie_weight_reduction_of_valuation : height_condition_2 → LieWeightReduction := by
  intro rel_index_eq_map_mul_ker K Ω _ _ _ _ _ T s h
  have u : ∀ y ∈ IntermediateField.adjoin K (⋃ y ∈ s, (minpoly K y).rootSet Ω), mem_and_fixed_by_compatible_automorphisms T y := fun y m O t σ i => has_prescribed_valuation_weights_1.projection_sum_smul_eq_self (fun z q => by
    obtain ⟨y, m, ρ, rfl⟩ := has_prescribed_valuation_weights_1.definable_coordinate_bounds s q
    exact has_prescribed_valuation_weights_1.conj (h y m) ρ O t σ i) m
  refine ⟨_, rfl, has_prescribed_valuation_weights_1.fderiv_block_component s, has_prescribed_valuation_weights_1.exists_independent_descent s, has_prescribed_valuation_weights_1.exi_111 s, u, ?_⟩
  generalize IntermediateField.adjoin K (⋃ y ∈ s, (minpoly K y).rootSet Ω) = M at u
  intro O t σ i
  have := has_prescribed_valuation_weights_1.is_algebraic_of_mem_adjoin_1 M
  have : CharZero M := charZero_of_injective_algebraMap (algebraMap K M).injective
  obtain ⟨O', σ', rfl, i', e⟩ := rel_index_eq_map_mul_ker K M Ω O σ i
  exact AlgEquiv.ext fun x => Subtype.ext ((e x).symm.trans (u x x.2 O' t σ' i'))
end SmoothHypersurfaces_1
