module
public import P.UniformizationRowSum_M79322
import P.SiegelUniformizationCompEquiv_M37323
import P.PrimePowerLiftConditionReindex_M74183

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.Full_1.PrimeGrowthEstimates
open com_125 Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Had_100 ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.Filter ExtendedRiemannHypothesis_1.Full_1

theorem uniformization_unit_prod {m N : ℕ} [NeZero N] {E : characteristic_locus → Unit × Fin (m + 1) → ZMod N} (hE : siegel_uniformization_1 E) :
    siegel_uniformization_1 fun o (i : Fin (m + 1)) => E o ((), i) := by
  have h := Ari_102.number_field_zeta_condition.ResidueDistributions.siegel_uniformization_comp_equiv hE
    ((Equiv.uniqueProd (Fin (m + 1)) Unit).arrowCongr (Equiv.refl (ZMod N)))
  convert h using 1
  funext o i
  simp [Equiv.arrowCongr_apply, Equiv.uniqueProd]

theorem observable_family_close_bound {w : com_125.FlatUltrafilterModel} (r m k n : ℕ) (g : FiniteSetWithZeroAndFinset) (i₀ kl linear_approximation_filter : ℕ) (P : Nat.Primes)
    (hP : 7 ≤ (P : ℕ)) (hmn : m ≤ n) {δ : ℝ}
    {x : (characteristic_locus → Unit × Fin (m + 1) → ZMod ((P : ℕ) ^ n)) → (w.core P).W'.M.F}
    (h : observable_family_close δ x fun E => prime_power_fiber_scaling_finset_sum Finset.univ (fun α : Unit × Fin (m + 1) =>
        ((5 * r - k : ℕ) : ℝ≥0) • witt_lift_matrix_condition (w.core P).W' fun o => E o α) ⊞₂
      com_125.Cone.homogeneous_mem_span_of_degree_gt (w.sys P hP) n
        (fun i => (5 * m : ℝ≥0) • SignedPairingIdentities.finite_ball_weight_3 g (κ := 1) i₀ kl linear_approximation_filter ((0 : Fin 1), i)) fun o i => E o ((), i)) :
    observable_family_close δ x (prime_power_coordinate_1 (w := w) r m k n g i₀ kl linear_approximation_filter P) := by
  intro E E' hE
  have hle_121 : siegel_uniformization_1 E' := FiniteMeasureModels.uniformization_right hE
  rw [uniformization_residue_vector r m k n g i₀ kl linear_approximation_filter P hP hmn E' (uniformization_unit_prod hle_121)]
  exact h E E' hE

end ExtendedRiemannHypothesis_1.Full_1.PrimeGrowthEstimates
