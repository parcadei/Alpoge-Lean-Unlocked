module

public import P.SeparatedScaleBounds_M23067
import P.GeneratedSublatticeMono_M89674

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.FiniteMeasureSum_1.FiniteMeasureFamily_1

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {w : com_125.FlatUltrafilterModel}

theorem disjoint_configuration_filtration_bound {N : ℕ} {J : Fin N → Finset prime_measure_index} (blo_104 : Pairwise fun i j => Disjoint (J i) (J j))
    {u : Fin N → w.A.M.F} {R : ℝ} (hu : ∀ i, w.A.type_a_weight_parity_condition (u i)) (hR : ∀ i, filtration_level_condition (u i) R)
    (hw : ∀ i a, int_102.GeneratedSublattice (configuration_subspaces configuration_space.EventualResidueModel w.A.F (J i)) Unit ((u i).step a)) (s : ℝ) :
    ∫ t, Real.exp (s * t) ∂(prime_power_fiber_scaling_finset_sum Finset.univ u).exists_computable_theta_level = ∏ i, ∫ t, Real.exp (s * t) ∂(u i).exists_computable_theta_level := by
  have h := (MatrixMeasure_7.disjoint_generated_sublattice_bound blo_104 hu hw s Finset.univ.toList (Finset.nodup_toList _)).2.2
  rw [Finset.prod_map_toList] at h
  exact h

end ExtendedRiemannHypothesis_1.FiniteMeasureSum_1.FiniteMeasureFamily_1
