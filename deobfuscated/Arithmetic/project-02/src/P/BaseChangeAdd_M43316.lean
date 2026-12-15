import P.AdmissiblePairOfWeightNonpos_M74285

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.E.PrimePowerResidues
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.PrimeLocalAnalysis.ModularMeasures MetricCone

namespace dense_residue_comparison

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : prime_measure_space_2 p} [W.IsDense] {j : ℕ}

omit [W.IsDense] in
theorem base_change_add {y : ReductionCompatible W (j + 1)} {y' : ReductionCompatible W j} (hy : Eqv y) (hy' : Eqv y')
    {E E₂ : characteristic_locus → ZMod (p ^ (j + 1))} (hE : siegel_uniformization_1 (exi_114 E E₂)) (v : Fin 3) :
    bou_100 (exi_114 E E₂) (y (homogeneous_gluing_base_change E E₂ ((polynomial_bound_by_sixth_power v : ℤ) - 6)) ⊞₂ y'.up (j + 1) E₂) :=
  exists_uniform_witt_bound_1 ((hy.exists_base_coordinates_of_galois_stable_line (uniform_pair_iff.1 (uniformization_shear_3 hE _)).1).mono (observable_relation_glue (FiniteMeasureModels.observable_relation_prime_power_zero_one _ _) (FiniteMeasureModels.coordinate_pair_relation _ _) _))
    (((hy'.comp (residue_map_of_le (Nat.le_succ j))).exists_base_coordinates_of_galois_stable_line (uniform_pair_iff.1 hE).2.1).mono
      (FiniteMeasureModels.coordinate_pair_relation _ _))

theorem smul_reduction_comparison (hp : 7 ≤ p) (θ : ℝ≥0) {y : ReductionCompatible W (j + 1)} {y' : ReductionCompatible W j} (hy : Eqv y) (hy' : Eqv y')
    {E E₂ : characteristic_locus → ZMod (p ^ (j + 1))} (hE : siegel_uniformization_1 (exi_114 E E₂)) (g : residue_coordinate_space) :
    g • reduction_comparison_term θ y y' E E₂ = reduction_comparison_term θ y y' (prime_power_lift_condition_reindex g E) (prime_power_lift_condition_reindex g E₂) := by
  unfold reduction_comparison_term
  rw [weighted_triple_invariant hp hE.1 (base_change_add hy hy' hE) θ g]
  congr 1
  funext v
  rw [smul_box_add, hy g _ (uniform_pair_iff.1 (uniformization_shear_3 hE _)).1, gluing_reindex_base_change,
    (hy'.comp (residue_map_of_le (Nat.le_succ j))) g _ (uniform_pair_iff.1 hE).2.1]

end dense_residue_comparison

open dense_residue_comparison in
theorem dense_residue_comparison_holds : dense_residue_comparison := by
  intro p _ _ W _ j θ y y' hp hy hy'
  obtain ⟨A, hA, -⟩ := exists_independent_subset_rank_bound (ZMod (p ^ (j + 1)) × ZMod (p ^ (j + 1)))
    (Z := fun _ : characteristic_locus => (0 : ZMod 1)) ⟨∅, fun _ _ _ => rfl⟩
  set A₁ : characteristic_locus → ZMod (p ^ (j + 1)) := fun ω => (A ω).1
  set A₂ : characteristic_locus → ZMod (p ^ (j + 1)) := fun ω => (A ω).2
  replace hA : siegel_uniformization_1 (exi_114 A₁ A₂) := hA
  have u₁ := (uniform_pair_iff.1 hA).1
  obtain ⟨eqv, -⟩ := equivariant_extension_spec u₁ (bounded_filtration_map_mem A₁ (reduction_comparison_term θ y y' A₁ A₂))
  refine ⟨_, eqv, fun E E₂ hE => ?_⟩
  obtain ⟨g, hg⟩ := conj' hA.1 hE.1 fun c => (hA.2 c).trans (hE.2 c).symm
  have g₁ : prime_power_lift_condition_reindex g A₁ = E := congrArg (fun Z ω => (Z ω).1) hg
  have g₂ : prime_power_lift_condition_reindex g A₂ = E₂ := congrArg (fun Z ω => (Z ω).2) hg
  rw [← g₁, residue_reindex_eq_smul (bounded_filtration_map_mem _ _), smul_bounded_filtration_map, smul_reduction_comparison hp θ hy hy' hA, g₂]

end w_arith.E.PrimePowerResidues
