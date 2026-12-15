import P.LiftWittPolynomials_M08444
import P.MemBinaryPadicWeightFiltrationOfLe_M85533
import P.SinglePrimePowerWeight_M68426

noncomputable section
namespace w_arith.AllDegreesForm_1.finsupp_integer_weight_compatibility
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial
open w_arith.E.finsupp_integer_weight_compatibility (augmented_variable_index base_or_paired_fiber_index augmented_variable aeval_sum_eq_zero_iff trace_projected_ad_mul_ad augmented_witt_lift augmented_polynomial_family constant_atlas_hypotheses polynomial_criterion_holds_2 single_prime_power_weight)

private theorem constant_power_mem_submodule {σ ι : Type} (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m k' : ℕ)
    (hk : 1 ≤ k') (r : WittCoordinateLift p σ (Pol_101 K fun _ : ι => m + 1)) (i : σ) :
    ((r i).coeff 0) ^ p ^ m ∈ associated_submodule_2 p K (m + 1) k' r := by
  let v : RelationTerm (fun _ : σ => m + 1) := ⟨(i, 0), Nat.succ_pos m⟩
  have hsupp : (X v ^ p ^ m : Pol_101 K (fun _ : σ => m + 1)).support = {Finsupp.single v (p ^ m)} := by
    classical
    rw [X_pow_eq_monomial]
    simp [support_monomial]
  have exists_weighted_homogeneous_monic_relation := single_prime_power_weight (σ := σ) p m v rfl
  refine Submodule.mem_map.2 ⟨X v ^ p ^ m, Submodule.mem_inf.2 ⟨?_, ?_⟩, ?_⟩
  · refine (mem_filtration_iff_support (p := p)).2 fun a ha => ?_
    rw [hsupp, Finset.mem_singleton] at ha
    subst ha
    exact exists_weighted_homogeneous_monic_relation.ge
  · refine (mem_iff_support_weight_le (p := p)).2 fun a ha => ?_
    rw [hsupp, Finset.mem_singleton] at ha
    subst ha
    rw [exists_weighted_homogeneous_monic_relation]
    exact_mod_cast hk
  · simp only [AlgHom.toLinearMap_apply, map_pow, ev_variable]
    rfl

private theorem lift_weighted_polynomial_apply {ι κ : Type} (n s k : ℕ) (τ : ι → ℝ) (u : ℕ → ι) (p : ℕ) [Fact p.Prime]
    (ρ : κ → MvPolynomial ι (witt_vector_ring p)) (E : κ → ℕ) (j : Fin s) :
    lift_witt_polynomials p n (relativeLogHeight_1 n k τ E ρ u) (Sum.inr ((j, ()), 1)) =
      augmented_witt_lift (κ := Empty) (φ := Unit) (s := s) p n k τ Empty.elim (indexed_variable_family u) (Sum.inr ((j, ()), 1)) := by
  simp [lift_witt_polynomials, relativeLogHeight_1, augmented_witt_lift, augmented_polynomial_family]

theorem polynomial_depth_condition_holds : polynomial_depth_condition := by
  intro ι κ _ _ n s k hn hk τ u p _ ρ E j
  refine ⟨?_, fun a G => ?_⟩
  · have h_loc_3057 : 1 ≤ trace_projected_ad_mul_ad k := by
      have h_loc_9582 := Nat.one_le_pow 8 k hk
      unfold trace_projected_ad_mul_ad
      omega
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simpa only [Nat.add_sub_cancel] using
      constant_power_mem_submodule p (PrimeLocalAnalysis.padic_matrix_set_transform p) m (trace_projected_ad_mul_ad k) h_loc_3057 (lift_witt_polynomials p (m + 1) (relativeLogHeight_1 (m + 1) k τ E ρ u))
        (Sum.inr ((j, ()), 1))
  · rw [lift_weighted_polynomial_apply]
    exact polynomial_criterion_holds_2 ι Empty Unit n s k hn τ Empty.elim (indexed_variable_family u) p j () a G

end w_arith.AllDegreesForm_1.finsupp_integer_weight_compatibility
