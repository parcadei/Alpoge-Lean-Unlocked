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
    Classical.choice <| independent_measure_comparison m.mass (m.prod.alg_100 hd) (int_102.generated_sublattice_closed _) (int_102.generated_sublattice_closed _)
      (m.top_satisfies_submodule_family I) (m.top_satisfies_submodule_family I') (m.projection_action_eq_zero I) (m.projection_action_eq_zero I') (m.top_measure_singleton_eq_zero hI) (m.top_measure_singleton_eq_zero hI') n
      (by positivity)
  refine tendsto_finite_rank_measure (l := atTop) (p := fun a => a.1.1.FiniteLeftContinuousFiltration I) (p' := fun a => a.1.1.FiniteLeftContinuousFiltration I')
    (fun w => r.finite_rank_measure_comparison eventual_residue_model_closure h atTop (fun x => x.FiniteLeftContinuousFiltration I ∨ x.FiniteLeftContinuousFiltration I')
      (fun x hx => hx.elim (fun hx => ⟨I, hx⟩) (fun hx => ⟨I', hx⟩)) (.inl configuration_space.empty_configuration_filtration)
      (fun n => (B n).N) (fun n => (B n).mass) (fun n => approx (B n)) (fun n => weighted_fiber_estimate_zero_1 (B n))
      (fun s hs => blo_104.finite_approximation_bound hd B s hs) w)
    (fun n => (B n).closed) (fun n => (B n).closed') (fun n => (B n).indep) ?_ ?_ ?_ ?_
  · rintro ⟨⟨x, -⟩, b⟩ (hx : x.FiniteLeftContinuousFiltration I)
    filter_upwards [tendsto_natCast_atTop_atTop.eventually hx.eventually_lift_projective_chain] with n hn
    exact approximation_satisfies_projective (B n) hx (by simpa using hn) b
  · rintro ⟨⟨x, -⟩, b⟩ (hx : x.FiniteLeftContinuousFiltration I')
    filter_upwards [tendsto_natCast_atTop_atTop.eventually hx.eventually_lift_projective_chain] with n hn
    exact approximation_satisfies_submodule (B n) hd hx (by simpa using hn) b
  · refine int_102.GeneratedSublattice.mono ?_ hS
    rintro _ ⟨x, b, -, hx, rfl⟩
    exact .gen ⟨⟨(⟨x, .inl hx⟩, b), hx⟩, rfl⟩
  · refine int_102.GeneratedSublattice.mono ?_ hT
    rintro _ ⟨x, b, -, hx, rfl⟩
    exact .gen ⟨⟨(⟨x, .inr hx⟩, b), hx⟩, rfl⟩

theorem normalized_measure_condition.configuration_measure_of_move_compatibility : configuration_measure_condition_1 configuration_space.EventualResidueModel F := by
  intro I I' hd ι κ _ _ S T hS hT
  obtain ⟨a, ha⟩ : ∃ a : prime_measure_index, a ∉ I ∪ I' := Infinite.exists_notMem_finset (α := ℕ × ℕ) _
  obtain ⟨b, hb⟩ : ∃ b : prime_measure_index, b ∉ insert a (I ∪ I') := Infinite.exists_notMem_finset (α := ℕ × ℕ) _
  have up : ∀ {K : Finset prime_measure_index} (c : prime_measure_index) {μ : Type} [Fintype μ] {X : M.Sub μ},
      int_102.GeneratedSublattice (configuration_subspaces configuration_space.EventualResidueModel F K) μ X → int_102.GeneratedSublattice (configuration_subspaces configuration_space.EventualResidueModel F (insert c K)) μ X :=
    fun c => int_102.GeneratedSublattice.mono <| by
      rintro _ ⟨x, t, hx, hK, rfl⟩
      exact .gen ⟨x, t, hx, hK.finite_left_continuous_filtration_mono (Finset.subset_insert c _), rfl⟩
  refine normalized_measure_condition.disjoint_generated_independence blo_104 h r ?_ (Finset.insert_nonempty a I) (Finset.insert_nonempty b I')
    (up a hS) (up b hT)
  simp only [Finset.mem_insert, Finset.mem_union, not_or] at ha hb
  rw [Finset.disjoint_insert_left, Finset.disjoint_insert_right, Finset.mem_insert, not_or]
  exact ⟨⟨Ne.symm hb.1, ha.2⟩, hb.2.1, hd⟩

end NormalizedMeasureModel
end Ari_102
