module

public import P.IntegralZeroSetBounds_M47483
import P.ExtremalGrowthParameter_M95702
import P.ResidueWeightEqSucc_M71103

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
open MetricCone weighted_atlas_transform

variable {K : Type} [Field K] [Infinite K] {M : Fin_101.{0} K}

private theorem evaluation_meet_value_difference_bound (x y : IterateGrowthBounds (ThresholdIndexedPath.tendsto_of_flat_valuation_transfer K) M) (T : Finset K) :
    IterateGrowthBounds.coefficient_bound_of_algebraic_independence (x ⊔ y) + IterateGrowthBounds.coefficient_bound_of_algebraic_independence (x ⊓ y) + ∑ s ∈ T, ENNReal.ofReal
      (val (IterateGrowthBounds.ev (s : OnePoint K) x ⊓ IterateGrowthBounds.ev (s : OnePoint K) y) - val (x ⊓ y)) ≤
      IterateGrowthBounds.coefficient_bound_of_algebraic_independence x + IterateGrowthBounds.coefficient_bound_of_algebraic_independence y := by
  have h := IterateGrowthBounds.drop x y (T.map ⟨((↑) : K → OnePoint K), OnePoint.coe_injective⟩)
  rw [Finset.sum_map] at h
  exact h

private def push (φ : M.toint_102.Hom M.toint_102)
    (hφ : ∀ A : M.Sub Unit, Fin_101.eta_100 (M := M) (φ.app Unit A) = Fin_101.eta_100 A) :
    BoundedLatticeHom (IterateGrowthBounds (ThresholdIndexedPath.tendsto_of_flat_valuation_transfer K) M) (IterateGrowthBounds (ThresholdIndexedPath.tendsto_of_flat_valuation_transfer K) M) where
  toFun := IterateGrowthBounds.hom φ hφ
  map_sup' := IterateGrowthBounds.hom_ext_sup φ hφ
  map_inf' := IterateGrowthBounds.map_inf_3 φ hφ
  map_top' := IterateGrowthBounds.theta_hom_of_hom_top φ hφ
  map_bot' := CompleteValuedLattice.eq_bot_of_val_nonpos_1 (by rw [IterateGrowthBounds.map_mem_valuation_subring_of_integral, CompleteValuedLattice.val_bot])

private theorem evaluation_filtration_step (c : FixedPairDecomposition M) (s : K) (a : ℝ) :
    IterateGrowthBounds.ev (s : OnePoint K) ((c.backward_orbit_parameter (ThresholdIndexedPath.tendsto_of_flat_valuation_transfer K) 0).step a) = (c.exi_113 (s, 1)).step a := rfl

private theorem evaluation_step_le_coefficient_bound (c : FixedPairDecomposition M) :
    ∫⁻ a, IterateGrowthBounds.coefficient_bound_of_algebraic_independence ((c.backward_orbit_parameter (ThresholdIndexedPath.tendsto_of_flat_valuation_transfer K) 0).step a) ≤ ENNReal.ofReal c.coefficient_bound_of_algebraic_independence := by
  obtain ⟨fin, le⟩ := c.orbit_coefficient_bound_le_div (Λ := ThresholdIndexedPath.tendsto_of_flat_valuation_transfer K) 0
  simp only [ThresholdIndexedPath.Q, pow_zero, Nat.cast_one, NNReal.coe_one, div_one] at le
  exact (ENNReal.ofReal_toReal fin).ge.trans (ENNReal.ofReal_le_ofReal le)

private theorem residual_value_eq_inf (s : OnePoint K) (U : M.Sub Unit) (x : IterateGrowthBounds (ThresholdIndexedPath.tendsto_of_flat_valuation_transfer K) M) :
    IterateGrowthBounds.estimate_of_single_depth_weight s (Mri_100.algebraic_independent_of_adjoin_eq_top U) x = val (U ⊓ IterateGrowthBounds.ev s x) := by
  rw [IterateGrowthBounds.bilinear_form_eval_step s (a := 0) (Mri_100.step_eq_top_of_nonpos U le_rfl)
    (fun b hb => Mri_100.step_eq_bot_of_one_lt U (by linarith)), Mri_100.bilinear_residual_eq_val_inf]
  exact congrArg val (inf_comm _ _)

private theorem finite_coefficient_of_coordinate_data {k : ℕ} (D : Data_1 M k) (U : Fin k → M.Sub Unit) (c : Fin k → K)
    (hz : ∀ v, D.z v = Mri_100.algebraic_independent_of_adjoin_eq_top (U v)) (hg : ∀ v, D.g v = projective_point_matrix (c v : OnePoint K))
    {x : IterateGrowthBounds (ThresholdIndexedPath.tendsto_of_flat_valuation_transfer K) M} (hx : IterateGrowthBounds.coefficient_bound_of_algebraic_independence x ≠ ∞) :
    ∑ v, val (U v ⊓ IterateGrowthBounds.ev (c v : OnePoint K) x) - (IterateGrowthBounds.coefficient_bound_of_algebraic_independence x).toReal ≤
      matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top x) (D.exi_107.backward_orbit_parameter (ThresholdIndexedPath.tendsto_of_flat_valuation_transfer K) 0) := by
  classical
  set nd : Fin k → OnePoint K := fun v => c v
  have inj : nd.Injective := OnePoint.coe_injective.comp fun v w e => by
    by_contra eva_108
    exact D.exists_uniform_weight_relation eva_108 (by rw [hg, hg, e, mul_comm])
  have key : ∀ v, Function.extend nd D.z 0 (nd v) = Mri_100.algebraic_independent_of_adjoin_eq_top (U v) :=
    fun v => (inj.extend_apply _ _ v).trans (hz v)
  have h := (D.constant_coordinate_relation (ThresholdIndexedPath.tendsto_of_flat_valuation_transfer K) (Finset.univ.image nd) _ nd (by simp)
    (fun v => by rw [Data_1.polynomial_expression_bound_map_of_monomials, hg]; exact (projective_row_vanishes_iff _ _).2 rfl)
    fun v => (hz v).trans (key v).symm).extremal_bilinear_bound hx
  rw [Finset.sum_image fun v _ w _ e => inj e] at h
  simpa only [key, residual_value_eq_inf] using h

theorem nonempty_rank_preserving_evaluation {K : Type} [Field K] [Infinite K] (M : Fin_101.{0} K) (hM : M.paired_integrals_eq_diagonal = 1) :
    Nonempty (RankPreservingEvaluation M hM) :=
  ⟨{ S := IterateGrowthBounds (ThresholdIndexedPath.tendsto_of_flat_valuation_transfer K) M, iterate_growth_le := IterateGrowthBounds.weight_integral_eq_double_sum.trans hM
     ev := fun s => IterateGrowthBounds.ev (s : OnePoint K)
     eval_aeval_eq := fun s => IterateGrowthBounds.eval_aeval_eq (s : OnePoint K)
     eval_spec_map_1 := fun s => IterateGrowthBounds.top_filtration_apply (s : OnePoint K)
     algebraic_relation_of_cofinite_specializations := IterateGrowthBounds.iterate_growth_lattice_hom (ThresholdIndexedPath.tendsto_of_flat_valuation_transfer K) M
     map_apply_1 := fun _ _ => rfl
     dg := IterateGrowthBounds.coefficient_bound_of_algebraic_independence
     coefficient_bound_eq_zero := fun U => IterateGrowthBounds.coefficient_bound_eq_zero U
     bound_of_tendsto := IterateGrowthBounds.bound_of_tendsto
     drop := evaluation_meet_value_difference_bound
     push := fun φ hφ => ⟨push φ (hφ Unit), IterateGrowthBounds.map_mem_valuation_subring_of_integral φ (hφ Unit), fun _ _ => rfl,
       IterateGrowthBounds.coefficient_bound_hom_le φ (hφ Unit)⟩
     hn := fun D => ⟨D.exi_107.backward_orbit_parameter (ThresholdIndexedPath.tendsto_of_flat_valuation_transfer K) 0, fun s a => evaluation_filtration_step _ s a, evaluation_step_le_coefficient_bound _,
       fun U c hz hg _ hx => finite_coefficient_of_coordinate_data D U c hz hg hx⟩ }⟩

end Ari_102.PrimeLocalAnalysis
