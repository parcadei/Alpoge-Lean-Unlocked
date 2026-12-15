import P.NumberFieldCoordinateConditions_M25323
import P.IsIntegralOfPrimeLocalTests_M30439
import P.WeierstrassInvariantsAndTorsionMem_M27887
set_option autoImplicit false

noncomputable section
namespace ValuedFieldExtensions_3.valuation_tuple_relation
open IsLocalRing Filter ValuedFieldExtensions_6 E291425 ValuedFieldExtensions_3.valuation_tuple_relation.M
open ValuedFieldExtensions_3.DifferentialGeneratingSystem (derivation_residue_set)
open ValuedFieldExtensions_3.DifferentialGeneratingSystem.M (bounded_comparison_of_total_degree derivation_residue_eq_residue pow_mul_mem_of_span_mul_le exists_bounded_specializations residue_extension_compatibility)
theorem M.not_adjoint_spectral_of_saturation {V : ℕ → ValuationSubring base_field} (hV : ∀ p : ℕ, p.Prime → (V p).valuation p < 1) : intermediate_field_place_condition_5 V := fun σ _ P i => by
  have := Fintype.ofFinite σ
  obtain ⟨n, n0, h⟩ := irreducible_reduction_eventually i
  refine (eventually_gt_atTop n).mono fun p l q t e => ?_
  obtain ⟨t', e1, e2⟩ := exists_lift_with_reduction (V p) P fun m => by rw [← e, MvPolynomial.coeff_map]; exact (t.coeff m).2
  rw [MvPolynomial.map_injective _ Subtype.val_injective (e.trans e1.symm), e2]
  exact h p q (Nat.not_dvd_of_pos_of_lt n0 l) _ (hV p q)
theorem M.weierstrass_invariants_and_torsion_mem (k K : Type) [Field k] [Field K] [Algebra k K] [r : BoundedProductRing k K] : FinitelyGeneratedRelAlgClosedBase k K := ⟨r.fg, r.reg⟩
theorem is_integral_quotient_of_prime_tests {k : Type} [Field k] [CharZero k] [Algebra.IsAlgebraic ℚ k] : uniform_valuative_condition k := by
  obtain ⟨_, V, _, _, hV⟩ := exists_normal_closure_valuations k
  refine ⟨fun K _ _ => FourierJacobiConditions k V K, bounded_comparison_of_total_degree (.of_forall fun p q => (bounded_analytic_chart_of_prime regular_function_field_self q (hV p q)).1.lt),
    fun K _ _ _ a => bounded_comparison_of_total_degree ((pow_mul_mem_of_span_mul_le (finite_transcendence_basis (weierstrass_invariants_and_torsion_mem k K)).2 a).mono fun p h q => h _ (bounded_analytic_chart_of_prime (weierstrass_invariants_and_torsion_mem k K) q (hV p q)).1),
    fun K K' _ _ _ _ _ _ α => bounded_comparison_of_total_degree ((fourier_jacobi_comap (weierstrass_invariants_and_torsion_mem k K) (not_adjoint_spectral_of_saturation hV) (weierstrass_invariants_and_torsion_mem k K') α).mono fun p h q => h q (hV p q)),
    fun K K' ι _ _ _ _ _ _ _ _ _ g hg => bounded_comparison_of_total_degree ?_, fun K ι _ _ _ _ z hz => bounded_comparison_of_total_degree ?_⟩
  · obtain ⟨f, b⟩ := finite_transcendence_basis (weierstrass_invariants_and_torsion_mem k K')
    have := Fintype.ofFinite ι
    filter_upwards [eventual_valuation_bound_of_independence (weierstrass_invariants_and_torsion_mem k K') (not_adjoint_spectral_of_saturation hV) b (weierstrass_invariants_and_torsion_mem k K) hg, eventually_all.2 fun i => pow_mul_mem_of_span_mul_le b (g i)] with p h m q o
    have G := bounded_analytic_chart_of_prime (weierstrass_invariants_and_torsion_mem k K') q (hV p q)
    lift g to ι → FourierJacobiConditions k V K' p using fun i => m i _ G.1
    exact Fintype.linearIndependent_iff.2 fun c e => residue_extension_compatibility o.bounded_rename_monomial_mul_var.1 (β := o.β) (fun a k => ((congrArg o.β (derivation_residue_eq_residue _ a)).symm.trans
      (o.bounded_rename_monomial_mul_var.2 a)).trans (derivation_residue_eq_residue _ ⟨_, k⟩)) (fun c _ l i => (h _ G c i).trans_lt l) c ((Finset.sum_congr rfl fun i _ =>
        congrArg (o.β (c i) * ·) (derivation_residue_eq_residue _ (g i)).symm).trans e)
  · obtain ⟨f, b⟩ := finite_transcendence_basis (weierstrass_invariants_and_torsion_mem k K)
    filter_upwards [exists_bounded_specializations b (AlgebraicIndependent.restrictScalars (R := ℤ) Int.cast_injective hz)] with p h q o
    replace h := h _ (bounded_analytic_chart_of_prime (weierstrass_invariants_and_torsion_mem k K) q (hV p q)).1
    lift z to ι → FourierJacobiConditions k V K p using h.mem
    rw [show (derivation_residue_set (FourierJacobiConditions k V K p) ∘ fun i => (z i : K)) = _ from funext fun i => derivation_residue_eq_residue _ (z i)]
    let _ : Algebra (ResidueField (FourierJacobiConditions k V k p)) (ResidueField (FourierJacobiConditions k V K p)) := o.β.toAlgebra
    exact algebraic_independent_residues h _
end ValuedFieldExtensions_3.valuation_tuple_relation
