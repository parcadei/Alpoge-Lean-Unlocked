module

public import P.ConfigurationMeasureData_M64361
import P.DifferentialMembershipIff_M93578
import P.ExistsExprEvalReindex_M98070

@[expose] public section

open Filter Topology
open scoped NNReal
noncomputable section
namespace Ari_102
open MetricCone Fin_101

namespace NormalizedMeasureModel
variable {m : NormalizedMeasureModel prime_measure_index} {J : prime_measure_space_type prime_measure_index} {Δ : ℕ → prime_measure_space_type prime_measure_index} (blo_104 : m.normalized_measure_condition J) (h : IntegralProjectiveFamily configuration_space.EventualResidueModel J Δ)
  {M : Fin_101.{0} ℚ} {F : configuration_space prime_measure_index → M.F} (r : SubmoduleLimitModel configuration_space.EventualResidueModel J M F)
include blo_104 h r

theorem normalized_measure_condition.disjoint_generated_independence {I I' : Finset prime_measure_index} (hd : Disjoint I I') (hI : I.Nonempty) (hI' : I'.Nonempty)
    {ι κ : Type} [Fintype ι] [Fintype κ] {S : M.Sub ι} {T : M.Sub κ} (hS : int_102.GeneratedSublattice (configuration_subspaces configuration_space.EventualResidueModel F I) ι S)
    (hT : int_102.GeneratedSublattice (configuration_subspaces configuration_space.EventualResidueModel F I') κ T) : eta_100 (M := M) (S.sum_bilinear_columns_mul_transpose T) = eta_100 S * eta_100 T := by
  have B : ∀ n : ℕ, NormalizedRankComparison (m.differential_membership_iff I) (m.differential_membership_iff I') (m.top I) (m.top I') n (1 / (n + 1)) := fun n =>
    (independent_measure_comparison m.mass (m.prod.alg_100 hd) (int_102.generated_sublattice_closed _) (int_102.generated_sublattice_closed _) (m.top_satisfies_submodule_family I)
      (m.top_satisfies_submodule_family I') (m.projection_action_eq_zero I) (m.projection_action_eq_zero I') (m.top_measure_singleton_eq_zero hI) (m.top_measure_singleton_eq_zero hI') n (by positivity)).some
  let Q : configuration_space prime_measure_index → Prop := fun x => x.FiniteLeftContinuousFiltration I ∨ x.FiniteLeftContinuousFiltration I'
  have chain : ∀ {x : configuration_space prime_measure_index} {I₀}, x.FiniteLeftContinuousFiltration I₀ → ∀ᶠ n : ℕ in atTop, (x.lift (n : ℝ≥0) I₀).ProjectiveKobayashiChain :=
    fun hx => tendsto_natCast_atTop_atTop.eventually hx.eventually_lift_projective_chain
  refine tendsto_finite_rank_measure (l := atTop) (U := fun n => configuration_slice Q (approx (B n))) (V := configuration_slice Q F)
    (r.finite_rank_measure_comparison eventual_residue_model_closure h atTop Q (fun x hx => hx.elim (⟨I, ·⟩) (⟨I', ·⟩)) (.inl configuration_space.empty_configuration_filtration)
      (fun n => (B n).N) (fun n => (B n).mass) (fun n => approx (B n)) (fun n => weighted_fiber_estimate_zero_1 (B n))
      (blo_104.finite_approximation_bound hd B))
    (fun n => (B n).closed) (fun n => (B n).closed') (fun n => (B n).indep)
    (p := fun a => a.1.1.FiniteLeftContinuousFiltration I) (p' := fun a => a.1.1.FiniteLeftContinuousFiltration I')
    (fun a ha => (chain ha).mono fun n hn => approximation_satisfies_projective (B n) ha hn a.2)
    (fun a ha => (chain ha).mono fun n hn => approximation_satisfies_submodule (B n) hd ha hn a.2) (hS.mono ?_) (hT.mono ?_)
  · rintro _ ⟨x, a, -, hx, rfl⟩
    exact .gen ⟨⟨(⟨x, .inl hx⟩, a), hx⟩, rfl⟩
  · rintro _ ⟨x, a, -, hx, rfl⟩
    exact .gen ⟨⟨(⟨x, .inr hx⟩, a), hx⟩, rfl⟩

theorem normalized_measure_condition.configuration_measure_of_move_compatibility : configuration_measure_condition_1 configuration_space.EventualResidueModel F := by
  intro I I' hd ι κ _ _ S T hS hT
  have : Infinite prime_measure_index := inferInstanceAs (Infinite (ℕ × ℕ))
  obtain ⟨n, hn⟩ := Infinite.exists_notMem_finset (I ∪ I')
  obtain ⟨n', hn'⟩ := Infinite.exists_notMem_finset (insert n (I ∪ I'))
  have scaled_span_pow_mul_mem : ∀ (I : Finset prime_measure_index) (n : prime_measure_index), ∀ U ∈ configuration_subspaces configuration_space.EventualResidueModel F I,
      int_102.GeneratedSublattice (configuration_subspaces configuration_space.EventualResidueModel F (insert n I)) Unit U := by
    rintro I n _ ⟨x, a, hx, hI, rfl⟩
    exact .gen ⟨x, a, hx, hI.finite_left_continuous_filtration_mono (Finset.subset_insert n I), rfl⟩
  refine blo_104.disjoint_generated_independence h r ?_ (Finset.insert_nonempty n I) (Finset.insert_nonempty n' I')
    (hS.mono (scaled_span_pow_mul_mem I n)) (hT.mono (scaled_span_pow_mul_mem I' n'))
  simp only [Finset.mem_insert, Finset.mem_union, not_or] at hn hn'
  simp [hd, hn.2, hn'.1, hn'.2.1]

end NormalizedMeasureModel
end Ari_102
