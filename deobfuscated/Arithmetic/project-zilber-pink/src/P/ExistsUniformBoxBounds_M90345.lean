module
public import P.CompactChartDensityGluing_M69642
public import P.ExistsThresholdForLogBound_M45441
public import P.GeneratedSublatticeOfWeightParity_M54562
public import P.GeneratedSublatticeComparison_M28359
public import P.TendstoMulLogAtTop_M03955
import P.ScaleRadiusOfBoundedFiltration_M41166
import P.EventuallyPrimeFinsetCondition_M01621
import P.OneLeHeight_M51952
import P.EventuallyPrimeBound_M62650
import P.LogarithmicRadiusEstimate_M02258

@[expose] public section

open Filter
namespace Ari_102.SubspaceDegree
variable {A : DenseRationalPlaceSystem} (d : SubspaceDegree A)

theorem exists_uniform_box_bounds_1 : ∃ C, d.UniformBoxBounds C := by
  have h : ∀ᶠ C in atTop, d.UniformBoxBounds C := by
    filter_upwards [eventually_ge_atTop 0, d.eventually_prime_measure_bound, d.exists_threshold_for_log_bound, d.eventually_prime_set_condition,
      d.eventually_log_growth_bound, d.eventually_log_comparison, d.eventually_prime_bound, d.eventually_prime_finset_condition_1, d.eventually_prime_bound_1,
      d.eventually_scale_condition] with C h0 hp hb polynomial_growth_of_matrix_bounds hfh htf hgr hn hc ha
    exact ⟨h0, hp, hb, polynomial_growth_of_matrix_bounds, hfh, htf, hgr, hn, hc, ha⟩
  exact h.exists

end Ari_102.SubspaceDegree
