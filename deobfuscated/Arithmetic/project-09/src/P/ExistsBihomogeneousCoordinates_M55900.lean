module

public import P.WeightedFiberEstimate_M01845
import P.ExistsGroupFactorization_M00243

@[expose] public section

open Filter Topology
open scoped BigOperators
noncomputable section
namespace Ari_102.MatrixMeasure
open configuration_space

variable {ρ κ ρ' κ' : Type}

def lift_theta_relations (k : ℕ) (s : DerivationEmbeddingInvariance prime_measure_index ρ κ) : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ κ := ⟨s.v, fun i => (s.x i).pull k, s.β⟩

theorem normalized_gap_basis_iterate [DecidableEq ρ] {s : DerivationEmbeddingInvariance prime_measure_index ρ κ} (h : s.theta_value_entry_nonvanishing configuration_space.ProjectiveKobayashiChain) (k : ℕ) :
    (lift_theta_relations k s).theta_value_entry_nonvanishing configuration_space.ProjectiveKobayashiChain :=
  ⟨fun i => projective_chain_map_pull (h.1 i) k, h.2⟩

theorem theta_lift_balanced_indices (k : ℕ) (s : DerivationEmbeddingInvariance prime_measure_index ρ κ) (u : Matrix ρ κ' ℤ) (s' : DerivationEmbeddingInvariance prime_measure_index ρ' κ') :
    lift_theta_relations k (s.bal_100 u s') = (lift_theta_relations k s).bal_100 u (lift_theta_relations k s') := by
  simp only [DerivationEmbeddingInvariance.bal_100, lift_theta_relations, DerivationEmbeddingInvariance.mk.injEq, true_and, and_true]
  funext i
  cases i <;> rfl

variable [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ'] {m : NormalizedMeasureModel indexed_three_by_three_matrix}
  {f : prime_measure_space_type indexed_three_by_three_matrix} {f' : prime_measure_space_type prime_measure_index}

theorem dist_le_of_chain_coordinates (hf : DominatedFunctional configuration_space.ProjectiveKobayashiChain (configuration_measure m.F) f) {v : Matrix ρ κ ℤ} (wed_100 : integer_matrix_condition_4 v)
    {x x' : κ → configuration_space indexed_three_by_three_matrix} (hx : ∀ i, (x i).ProjectiveKobayashiChain) (hx' : ∀ i, (x' i).ProjectiveKobayashiChain) (β : κ → ℝ) :
    dist (f ⟨v, x, β⟩) (f ⟨v, x', β⟩) ≤ ∑ i, dist (m.F (x i)) (m.F (x' i)) := by
  have mat_110 : ∀ {x x' : κ → configuration_space indexed_three_by_three_matrix}, (∀ i, (x i).ProjectiveKobayashiChain) → (∀ i, (x' i).ProjectiveKobayashiChain) →
      f ⟨v, x, β⟩ - f ⟨v, x', β⟩ ≤ ∑ i, dist (m.F (x i)) (m.F (x' i)) := fun hx hx' =>
    (hf.functional_sub_le_of_replacement configuration_chain_closed m.is_model_iff_integral_projective_family ⟨v, _, β⟩ _ ⟨hx, wed_100⟩ hx').trans (Finset.sum_le_sum fun i _ =>
      m.rep.bound_of_finite_agreement configuration_chain_closed m.is_model_iff_integral_projective_family (hx i) (hx' i))
  exact abs_sub_le_iff.2 ⟨mat_110 hx hx', by simpa only [dist_comm] using mat_110 hx' hx⟩

structure PolynomialMatrixConvergence (f : prime_measure_space_type indexed_three_by_three_matrix) (f' : prime_measure_space_type prime_measure_index) : Prop where
  tendsto : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : DerivationEmbeddingInvariance prime_measure_index ρ κ), s.theta_value_entry_nonvanishing configuration_space.ProjectiveKobayashiChain →
    Tendsto (fun k => f (lift_theta_relations k s)) atTop (𝓝 (f' s))

def pushforward_prime_measure (f : prime_measure_space_type indexed_three_by_three_matrix) : prime_measure_space_type prime_measure_index := fun s => limUnder atTop fun k => f (lift_theta_relations k s)

theorem polynomial_matrix_convergence (hf : DominatedFunctional configuration_space.ProjectiveKobayashiChain (configuration_measure m.F) f) : PolynomialMatrixConvergence f (pushforward_prime_measure f) where
  tendsto s hs := by
    refine CauchySeq.tendsto_limUnder (cauchySeq_iff_tendsto_dist_atTop_0.2 (squeeze_zero (fun _ => dist_nonneg)
      (fun p => dist_le_of_chain_coordinates hf hs.2 (normalized_gap_basis_iterate hs p.1).1 (normalized_gap_basis_iterate hs p.2).1 s.β) ?_))
    simpa [lift_theta_relations] using tendsto_finsetSum Finset.univ fun i _ =>
      cauchySeq_iff_tendsto_dist_atTop_0.1 (m.pullback_values_cauchy (hs.1 i))

theorem configuration_measure_convergence (m : NormalizedMeasureModel indexed_three_by_three_matrix) : PolynomialMatrixConvergence (configuration_measure m.F) (configuration_measure (configuration_element m)) where
  tendsto s hs := by
    simp only [theta_functional_eq]
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
      (fun k => jacobian_difference_le_sum_dist m.mass hs.2 _ _ s.β) ?_)
    simpa [lift_theta_relations] using tendsto_finsetSum Finset.univ fun i _ =>
      tendsto_iff_dist_tendsto_zero.1 (tendsto_pull m (hs.1 i))

namespace PolynomialMatrixConvergence
variable (lim : PolynomialMatrixConvergence f f')
include lim

theorem eq {s : DerivationEmbeddingInvariance prime_measure_index ρ κ} {s' : DerivationEmbeddingInvariance prime_measure_index ρ' κ'} (hs : s.theta_value_entry_nonvanishing configuration_space.ProjectiveKobayashiChain) (hs' : s'.theta_value_entry_nonvanishing configuration_space.ProjectiveKobayashiChain)
    (h : ∀ k, f (lift_theta_relations k s) = f (lift_theta_relations k s')) : f' s = f' s' :=
  tendsto_nhds_unique ((lim.tendsto s hs).congr h) (lim.tendsto s' hs')

theorem le {s : DerivationEmbeddingInvariance prime_measure_index ρ κ} {s' : DerivationEmbeddingInvariance prime_measure_index ρ' κ'} (hs : s.theta_value_entry_nonvanishing configuration_space.ProjectiveKobayashiChain) (hs' : s'.theta_value_entry_nonvanishing configuration_space.ProjectiveKobayashiChain)
    (h : ∀ k, f (lift_theta_relations k s) ≤ f (lift_theta_relations k s')) : f' s ≤ f' s' :=
  le_of_tendsto_of_tendsto' (lim.tendsto s hs) (lim.tendsto s' hs') h

theorem move (hf : DominatedFunctional configuration_space.ProjectiveKobayashiChain (configuration_measure m.F) f) (s : DerivationEmbeddingInvariance prime_measure_index ρ κ) (g : Equiv.Perm (local_residue_space prime_measure_index))
    (hs : s.theta_value_entry_nonvanishing configuration_space.ProjectiveKobayashiChain) (hg : admissible_permutation g) : f' (s.transform_theta_relations (configuration_space.move g)) = f' s := by
  obtain ⟨h, exists_polynomial_lift_with_support, approx⟩ := exists_admissible_fiber_permutations m hs.1 hg
  have valid : (s.transform_theta_relations (configuration_space.move g)).theta_value_entry_nonvanishing configuration_space.ProjectiveKobayashiChain := ⟨fun i => (approx i).chain, hs.2⟩
  refine tendsto_nhds_unique (((lim.tendsto _ valid).congr_dist (squeeze_zero (fun _ => dist_nonneg)
    (fun k => dist_le_of_chain_coordinates hf hs.2 (normalized_gap_basis_iterate valid k).1
      (fun i => configuration_chain_closed.move (projective_chain_map_pull (hs.1 i) k) (exists_polynomial_lift_with_support k)) s.β) ?_)).congr
    fun k => hf.exists_bihomogeneous_coordinates.move _ (h k) (normalized_gap_basis_iterate hs k) (exists_polynomial_lift_with_support k)) (lim.tendsto s hs)
  simpa [lift_theta_relations, DerivationEmbeddingInvariance.transform_theta_relations] using tendsto_finsetSum Finset.univ fun i _ =>
    (tendsto_pull m (approx i).chain).dist (approx i).tendsto

theorem exists_bihomogeneous_coordinates (hf : DominatedFunctional configuration_space.ProjectiveKobayashiChain (configuration_measure m.F) f) : EquivariantRadialContraction configuration_space.ProjectiveKobayashiChain f' where
  add s s' hs hs' := by
    refine tendsto_nhds_unique ((lim.tendsto _ (hs.pol_100 hs')).congr fun k => ?_)
      ((lim.tendsto s hs).add (lim.tendsto s' hs'))
    rw [DerivationEmbeddingInvariance.pol_100, theta_lift_balanced_indices]
    exact hf.exists_bihomogeneous_coordinates.add _ _ (normalized_gap_basis_iterate hs k) (normalized_gap_basis_iterate hs' k)
  diag x β hx := tendsto_nhds_unique ((lim.tendsto _ (DerivationEmbeddingInvariance.normalized_gap_basis_of_forall hx β)).congr fun k =>
    hf.exists_bihomogeneous_coordinates.diag _ β fun j => projective_chain_map_pull (hx j) k) tendsto_const_nhds
  mono s s' p p' q hs hs' e e' wed_100 hq := lim.le hs' hs fun k =>
    hf.exists_bihomogeneous_coordinates.mono _ _ p p' q (normalized_gap_basis_iterate hs k) (normalized_gap_basis_iterate hs' k) e e' wed_100 fun i i' hi =>
      ⟨congrArg (pull k) (hq i i' hi).1, (hq i i' hi).2⟩
  exi_200 s u s' hs hs' hb := lim.le (hs.pol_100 hs') hb fun k => by
    have valid := normalized_gap_basis_iterate hb k
    rw [theta_lift_balanced_indices] at valid
    rw [DerivationEmbeddingInvariance.pol_100, theta_lift_balanced_indices, theta_lift_balanced_indices]
    exact hf.exists_bihomogeneous_coordinates.exi_200 _ u _ (normalized_gap_basis_iterate hs k) (normalized_gap_basis_iterate hs' k) valid
  move s g hs hg := lim.move hf s g hs hg
  context s I I' x' hs on hx' finset_condition_4 hd :=
    lim.eq ⟨fun i => configuration_chain_closed.add (hs.1 i) hx' (on i) finset_condition_4 hd, hs.2⟩ hs fun k => by
      simpa only [lift_theta_relations, DerivationEmbeddingInvariance.transform_theta_relations, pull_add_smul] using hf.exists_bihomogeneous_coordinates.context _ _ _ _ (normalized_gap_basis_iterate hs k)
        (fun i => (pull_chain_and_filtration k (hs.1 i) (on i)).2) (projective_chain_map_pull hx' k) (pull_chain_and_filtration k hx' finset_condition_4).2 (coordinate_functionals_comparison k hd k)
  raise s c hs := tendsto_nhds_unique
    ((lim.tendsto (s.reweight_theta_relations fun i => s.β i + c) hs).congr fun k => hf.exists_bihomogeneous_coordinates.raise _ c (normalized_gap_basis_iterate hs k))
    ((lim.tendsto s hs).add_const _)
end PolynomialMatrixConvergence

theorem configuration_measure_prime_formula (m : NormalizedMeasureModel indexed_three_by_three_matrix) : PrimeFamilyCompatibility configuration_space.ProjectiveKobayashiChain (configuration_measure (configuration_element m)) fun ℓ => pushforward_prime_measure (m.Δ ℓ) :=
  have lim := configuration_measure_convergence m
  have h_loc_2482 : ∀ ℓ : ℕ, ℓ.Prime → PolynomialMatrixConvergence (m.Δ ℓ) (pushforward_prime_measure (m.Δ ℓ)) :=
    fun _ hℓ => polynomial_matrix_convergence (m.is_model_iff_integral_projective_family.dominated_functional_of_prime hℓ)
  { exists_bihomogeneous_coordinates := fun ℓ hℓ => (h_loc_2482 ℓ hℓ).exists_bihomogeneous_coordinates (m.is_model_iff_integral_projective_family.dominated_functional_of_prime hℓ)
    prime := fun ℓ hℓ _ _ _ _ _ _ _ i hs hs' => (h_loc_2482 ℓ hℓ).eq hs' hs fun k =>
      m.prime_family_compatible_of_local.prime ℓ hℓ _ i (normalized_gap_basis_iterate hs k) (normalized_gap_basis_iterate hs' k)
    le := fun ℓ hℓ _ _ _ _ _ s hs => le_of_tendsto_of_tendsto' ((h_loc_2482 ℓ hℓ).tendsto s hs) (lim.tendsto s hs)
      fun k => m.prime_family_compatible_of_local.le ℓ hℓ _ (normalized_gap_basis_iterate hs k)
    star := fun s hs P hP ε hε => by
      obtain ⟨sh, w, share, exists_bounded_multiplicities, submodule_dimension_bound_of_span⟩ := limit_of_functional_bounds atTop s.v s.β
        (fun k β => configuration_measure m.F (lift_theta_relations k (s.reweight_theta_relations β))) (fun β => configuration_measure (configuration_element m) (s.reweight_theta_relations β))
        (fun k => ∑ ℓ ∈ P, Real.log ℓ * (configuration_measure m.F (lift_theta_relations k s) - m.Δ ℓ (lift_theta_relations k s)))
        (∑ ℓ ∈ P, Real.log ℓ * (configuration_measure (configuration_element m) s - pushforward_prime_measure (m.Δ ℓ) s)) (fun β => lim.tendsto (s.reweight_theta_relations β) hs)
        (tendsto_finsetSum _ fun ℓ hℓ => ((lim.tendsto s hs).sub ((h_loc_2482 ℓ (hP ℓ hℓ)).tendsto s hs)).const_mul _)
        (.of_forall fun k => m.prime_family_compatible_of_local.star _ (normalized_gap_basis_iterate hs k) P hP)
      exact ⟨sh, w, share, exists_bounded_multiplicities, submodule_dimension_bound_of_span.trans (le_add_of_nonneg_right hε.le)⟩ }

end Ari_102.MatrixMeasure
