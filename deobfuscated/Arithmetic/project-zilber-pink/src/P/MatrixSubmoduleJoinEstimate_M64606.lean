module

public import P.ExistsBoundedKernelProjector_M96788

@[expose] public section

open scoped NNReal ENNReal
noncomputable section
namespace Ari_102.FiniteConfigurations.MatrixIntegration_1
open int_102 int_102.Sub

variable {r : FinitelyGeneratedRelAlgClosedBase (configuration_space indexed_three_by_three_matrix) (configuration_space indexed_three_by_three_matrix)} {I : Finset indexed_three_by_three_matrix} {A : ConfigurationFieldModel r I}
  {ι σ : Type} [Fintype ι] [Fintype σ]

theorem matrix_submodule_join_estimate (ρ : MonotoneSubspacePair r) (ρ' : MonotoneSubspacePair A.r) (v : Matrix σ ι ℚ) {x : ι → configuration_space indexed_three_by_three_matrix}
    (hx : ∀ i, configuration_constraint I (x i))
    (b : ι → ℝ) : ρ'.M.rel ((exists_independent_test_columns v fun i => rational_function_derivation_identity ρ' (x i) 0 (b i)) ⊔ pow σ (matrix_submodule ρ'))
      (pow σ (matrix_submodule ρ')) =
      ρ.M.rel ((exists_independent_test_columns v fun i => configuration_subspace ρ (x i) 0 (b i)) ⊔ pow σ (ρ.K ⟨configuration_space.exists_bounded_local_ideal_expansion, 0⟩))
        (pow σ (ρ.K ⟨configuration_space.exists_bounded_local_ideal_expansion, 0⟩)) := by
  let hom {C C' : Type} (f : C → C') : Tag C →o Tag C' :=
    ⟨Tag.map f, fun _ _ h => ⟨congrArg f h.1, h.2⟩⟩
  let val := hom (Subtype.val (p := configuration_constraint I))
  let trace_mul_nilpotent_eq_zero := hom fun y : Subtype (configuration_constraint I) => A.pc y
  let fr := hom fun y : Subtype (configuration_constraint I) => A.pr y
  let k₀ : Tag (Subtype (configuration_constraint I)) := ⟨⟨_, configuration_constraint_local_ideal_expansion I⟩, 0⟩
  have sta_101 := MonotoneSubspacePair.SubspaceCorrespondence.subspace_comparison_of_norm_scaling (c := 1) (fun b a m => (A.agree (val ∘ b) (val ∘ a) m
    (fun k => (b k).c.2) fun i => (a i).c.2).trans (one_mul _).symm)
    (subspace_correspondence_test_columns v fun i => (ρ.pull val val).local_scale_comparison (ρ'.pull trace_mul_nilpotent_eq_zero fr) k₀
      (fun y => ⟨configuration_condition_transform (x i) y, (hx i).configuration_condition_transform y⟩) 0 (b i)) (subspace_correspondence_power k₀)
  rwa [ENNReal.coe_one, one_mul] at sta_101

theorem quotient_step_rank_formula {ρ : MonotoneSubspacePair r} (m : ConfigurationQuotientModel ρ) (ρ' : MonotoneSubspacePair A.r) (v : Matrix σ ι ℤ)
    {x : ι → configuration_space indexed_three_by_three_matrix}
    (hx : ∀ i, configuration_constraint I (x i)) (β₀ : ι → ℝ) (β : ℝ) :
    Fin_101.eta_100 (matrix_subspace v fun i => (m.F (x i)).step (β - β₀ i)) =
      integral_scale ρ' (v.map (↑)) x β₀ β := by
  simp only [m.step _ (hx _).1]
  rw [test_column_relative_measure_eq m.W le_sup_right v (fun i => equivariant_factor_comparison ρ _ _ _ _) fun i => by
    simpa only [configuration_initial_value] using local_mean_square_le_sup ρ ⟨configuration_space.exists_bounded_local_ideal_expansion, 0⟩ (configuration_condition_transform (x i)) 0 (β - β₀ i),
    integral_scale, linear_functional_bound_of_thresholds, matrix_submodule_join_estimate ρ ρ' _ hx]

end Ari_102.FiniteConfigurations.MatrixIntegration_1
