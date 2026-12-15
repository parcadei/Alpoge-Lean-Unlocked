import P.DisjointAverageNormDistBounds_M97399
import P.AlgebraicIndependentOfAdjoinEqTop_M28617
import P.DistLeOfRareResidueError_M50659
set_option autoImplicit false

noncomputable section
namespace ValuedFieldExtensions_3.DifferentialGeneratingSystem
open MvPolynomial Filter IsLocalRing ValuedFieldExtensions_6 E291425 M
theorem M.not_adjoint_spectral_of_saturation : intermediate_field_place_condition_5 := exists_exceptional_integer_for_valuations fun σ _ P i => by
  have := Fintype.ofFinite σ
  refine (irreducible_reduction_eventually i).imp fun n h => ⟨h.1, fun p q l V v => (congrArg Irreducible ?_).mp (h.2 p q l V v)⟩
  rw [reduce_polynomial, support_map_of_injective _ (Int.castRingHom base_field).injective_int]
  conv_rhs => rw [P.as_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_monomial, coeff_map]
  exact congrArg _ ((dif_pos (intCast_mem V _)).trans (map_intCast (residue V) _))
theorem M.weierstrass_invariants_and_torsion_mem (K : Type) [Field K] [r : BoundedProductRing K] : RegularRationalExtension K := bounded_product_ring_of_embedding r.fg r.reg
theorem M.derivation_residue_eq_residue {K : Type} [Field K] (O : ValuationSubring K) (a : O) : derivation_residue_set O a = residue O a := dif_pos a.2
theorem M.bounded_comparison_of_total_degree {P : ℕ → Prop} (h : ∀ᶠ p in atTop, p.Prime → P p) : ∀ᶠ p in InseparableResidueComparison, P p := eventually_inf_principal.2 h
theorem is_integral_quotient_of_prime_tests : uniform_valuative_condition := by
  refine ⟨@W, bounded_comparison_of_total_degree (.of_forall fun p q => (integral_and_residue_independent bounded_product_ring_rat q).lt), fun K _ _ a => bounded_comparison_of_total_degree ((pow_mul_mem_of_span_mul_le (finite_transcendence_basis_over_integers (weierstrass_invariants_and_torsion_mem K)).2 a).mono fun p h q => h _ (integral_and_residue_independent (weierstrass_invariants_and_torsion_mem K) q)),
    fun K K' _ _ _ _ α => bounded_comparison_of_total_degree (eventually_comap_eq (weierstrass_invariants_and_torsion_mem K) not_adjoint_spectral_of_saturation (weierstrass_invariants_and_torsion_mem K') α), fun K K' ι _ _ _ _ _ _ g hg => bounded_comparison_of_total_degree ?_, fun K ι _ _ _ z hz => bounded_comparison_of_total_degree ?_⟩
  · obtain ⟨f, b⟩ := finite_transcendence_basis_over_integers (weierstrass_invariants_and_torsion_mem K')
    have := Fintype.ofFinite ι
    filter_upwards [algebraic_independent_of_adjoin_eq_top (weierstrass_invariants_and_torsion_mem K') not_adjoint_spectral_of_saturation b (weierstrass_invariants_and_torsion_mem K) hg, eventually_all.2 fun i => pow_mul_mem_of_span_mul_le b (g i)] with p h m q o
    lift g to ι → W K' p using fun i => m i _ (integral_and_residue_independent (weierstrass_invariants_and_torsion_mem K') q)
    exact Fintype.linearIndependent_iff.2 fun c e => residue_extension_compatibility o.bounded_rename_monomial_mul_var.1 (β := o.β) (fun a k => ((congrArg o.β (derivation_residue_eq_residue _ a)).symm.trans
      (o.bounded_rename_monomial_mul_var.2 a)).trans (derivation_residue_eq_residue _ ⟨_, k⟩)) (h _ (integral_and_residue_independent (weierstrass_invariants_and_torsion_mem K') q)) c ((Finset.sum_congr rfl fun i _ =>
        congrArg (o.β (c i) * ·) (derivation_residue_eq_residue _ (g i)).symm).trans e)
  · obtain ⟨f, b⟩ := finite_transcendence_basis_over_integers (weierstrass_invariants_and_torsion_mem K)
    filter_upwards [exists_bounded_specializations b (AlgebraicIndependent.restrictScalars (R := ℤ) Int.cast_injective hz)] with p h q o
    replace h := h _ (integral_and_residue_independent (weierstrass_invariants_and_torsion_mem K) q)
    lift z to ι → W K p using h.mem
    rw [show (derivation_residue_set (W K p) ∘ fun i => (z i : K)) = _ from funext fun i => derivation_residue_eq_residue _ (z i)]
    exact @IndependentResidueFamily.exists_residue_specialization _ _ _ _ _ _ h _ (integral_and_residue_independent bounded_product_ring_rat q).exists_galois_equivariant_injection o.β.toAlgebra
end ValuedFieldExtensions_3.DifferentialGeneratingSystem
