import P.ExistsLinearDerivationMatrix_M87519
import P.MapPowAndAevalOfMapMulRight_M80723
import P.ExistsLocalModularSolution_M57566
import P.BoundedGeneratedFamilyTransfer_M11410
import P.ThetaProductTranslate_M67744
import P.AdicLiftingOfOrthogonality_M47928
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option pp.maxSteps 9

namespace AlgebraicCoordinates_1.MarkedFrame
open MvPolynomial hiding funext
open IntermediateField Matrix ValuedFieldExtensions_6
noncomputable section

variable {k ι : Type} [Field k] [IsAlgClosed k] [CharZero k] [Fintype ι] [DecidableEq ι] {d : ℕ} {F : ι → MvPolynomial ι k}
  {k₀ : Subfield k}
theorem continuous_differential_condition_holds_1 : continuous_differential_condition := fun k ι _ _ _ _ _ k₀ d e l F G hc hF analytic_at_of_local_condition hG ⟨g, G', symmetric_shear_conjugation, h1, h2, h3⟩ => by
  refine hF.bounded_generated_family_transfer hc symmetric_shear_conjugation fun c ⟨a, b, lt, p⟩ i => hc.pow_mul_mem_of_span_mul_le fun D hD => ?_
  have z : ∀ j, smooth_transition_chain_rule D (G' j) = 0 := fun j => MvPolynomial.ext _ _ fun α => (coeff_derivation_map D _ α).trans (hD _ (h2 j α))
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' lt.le
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero analytic_at_of_local_condition.ne'
  have q : Function.IsPeriodicPt (exists_ball_eventually_regular F) n ((exists_ball_eventually_regular F)^[b] (g *ᵥ c)) := (Function.iterate_add_apply _ _ _ _).symm.trans p
  exact h1.derivation_eq_zero_of_vacuum_relations D z c ((FermionicVacuumRelations.conj symmetric_shear_conjugation h3 c).1 ⟨n + b, b, lt, by
    rw [hG, ← Function.iterate_mul, ← Function.iterate_mul, mul_add, Function.iterate_add_apply, add_one_mul l b,
      Function.iterate_add_apply]
    exact (q.apply_iterate _).const_mul _⟩) i

section
variable {τ Ω : Type} [Field Ω] [IsAlgClosed Ω] [Algebra k Ω] {x : ι → Ω} {φ : Ω →ₐ[k] Ω} {v : τ → Ω}
theorem Lift.bounded_generated_family_transfer [Nontrivial ι] (l : Lift F x φ) (h : DifferentialLieComparison d F) (hc : filtered_span_condition k₀)
    (wed_100 : ∀ r ∈ exists_intermediate_field_with_indep_generators x, IsAlgebraic (adjoin k (Set.range v)) r) (H : ∀ D, LocalAutomorphismCompatibility k₀ D → ∃ E : DualDerivationBasis Ω,
      (∀ c, E (algebraMap k Ω c) = algebraMap k Ω (D c)) ∧ ((∀ c, (exists_alg_equiv_of_fixed_values (RingEquiv.ofBijective φ (l.bijective_smul_differential_pow h)) E - E)
        (algebraMap k Ω c) = 0) → ∀ i, (exists_alg_equiv_of_fixed_values (RingEquiv.ofBijective φ (l.bijective_smul_differential_pow h)) E - E) (v i) = 0)) : polynomial_system_over_subfield k₀ d F := by
  haveI := charZero_of_injective_algebraMap (algebraMap k Ω).injective
  refine h.desc' hc fun D hD => ?_
  obtain ⟨E, e1, e2⟩ := H D hD
  have spe_100 : ∀ c, (exists_alg_equiv_of_fixed_values (RingEquiv.ofBijective φ (l.bijective_smul_differential_pow h)) E - E) (algebraMap k Ω c) = 0 := fun c => (conjugate_difference_eq_iff _ _ _ _).2 (by
    rw [zero_add]
    show E (φ (algebraMap k Ω c)) = φ (E (algebraMap k Ω c))
    rw [φ.commutes, e1, φ.commutes])
  obtain ⟨u, u1, mem_subfield_of_algebraic_sequence⟩ := l.exists_local_modular_solution h D E e1 fun r hr => by
    have := (conjugate_difference_eq_iff _ _ _ _).1 (map_coefficients_of_algebra_compatibility _ spe_100 (Set.forall_mem_range.2 (e2 spe_100)) (wed_100 r hr))
    rw [zero_add] at this
    exact this
  obtain ⟨η, h1, h2⟩ := h.map_pow_and_aeval_of_map_mul_right _ (fun i => chain_rule_preserves_homogeneity D (h.hom i)) u u1 mem_subfield_of_algebraic_sequence
  exact h.exists_linear_derivation_matrix D η h1 h2
end

theorem polynomial_field_condition_holds : polynomial_descent_of_iterate := fun k ι τ Ω _ _ _ _ _ _ _ _ _ k₀ d F x φ v hc h l wed_100 hp => by
  haveI := charZero_of_injective_algebraMap (algebraMap k Ω).injective
  refine l.bounded_generated_family_transfer h hc wed_100 fun D hD => (hp.ext hD).imp fun E e => ⟨e.1, fun _ i => (conjugate_difference_eq_iff _ _ _ _).2 ?_⟩
  rw [show E (v i) = 0 from e.2 (.inl i), add_zero, map_zero]
  exact e.2 (.inr i)

theorem polynomial_relation_condition_holds_9 : polynomial_relation_condition_18 := fun k ι τ Ω _ _ _ _ _ _ _ _ _ k₀ d F x φ v hc h l wed_100 hp hk ht ⟨s, s0, hs⟩ => by
  haveI := charZero_of_injective_algebraMap (algebraMap k Ω).injective
  by_cases c : ∀ ξ : DualDerivationBasis Ω, (∀ c, ξ (algebraMap k Ω c) = 0) → (∀ i, ∃ c : k, ξ (v i) = c • v i) → ∀ i, ξ (v i) = 0
  · refine .inl (l.bounded_generated_family_transfer h hc wed_100 fun D hD => (hp.ext hD).imp fun E e => ⟨e.1, fun z => c _ z fun i => ?_⟩)
    obtain ⟨j, a, ha⟩ := hk i
    refine ⟨D a / a, (conjugate_difference_eq_iff _ _ _ _).2 ?_⟩
    have a0 : D a / a * a = D a := div_mul_cancel_of_imp fun z => by rw [z, map_zero]
    rw [e.2 i, add_zero]
    show E (φ (v i)) = φ ((D a / a) • v i)
    have m : φ ((D a / a) • v i) = (D a / a) • φ (v i) := φ.toLinearMap.map_smul _ _
    rw [m, ha, smul_smul, a0, Algebra.smul_def, Algebra.smul_def, E.leibniz, e.2, e.1, smul_zero, zero_add,
      smul_eq_mul, mul_comm]
  push Not at c
  obtain ⟨ξ, x1, deformed_anticommutator, i₀, cubic_parameter_bound⟩ := c
  obtain ⟨u, u1, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero⟩ := derivation_basis_independence_criterion ht s s0 hs ξ x1 deformed_anticommutator i₀ cubic_parameter_bound
  exact .inr ⟨u, u1, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero (RingEquiv.ofBijective φ (l.bijective_smul_differential_pow h)) (.refl k) φ.commutes hk, triple_sub_one_mul_eq_zero⟩

end
end AlgebraicCoordinates_1.MarkedFrame
