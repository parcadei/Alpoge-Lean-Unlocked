module
public import P.BilinearOperationBound_M26065
public import P.ResidueMeasureOfGalois_M86618
public import P.LocalExponentSumSubCorrection_M52190
public import P.BallColumnOfIndexLt_M60697
public import P.PowerSeriesLiftZero_M41420
public import P.SignOrderOfMeasurableDepth_M69373
public import P.SquareCornerBounds_M08298

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.Full_1.PrimeResidueSize

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.Filter ExtendedRiemannHypothesis_1.Full_1

def unit_prod_fin_fun_equiv (m : ℕ) (R : Type) : (Fin (m + 1) → R) ≃ (Unit × Fin (m + 1) → R) where
  toFun v x := v x.2
  invFun u i := u ((), i)
  left_inv _ := rfl
  right_inv _ := funext fun _ => rfl

theorem observable_close_prime_power {w : com_125.FlatUltrafilterModel} {P : Nat.Primes} [Fact (P : ℕ).Prime] {n m : ℕ} {δ : ℝ}
    {X Y : (characteristic_locus → Fin (m + 1) → ZMod ((P : ℕ) ^ n)) → (w.core P).W'.M.F}
    (h : observable_family_close δ (fun E : characteristic_locus → Unit × Fin (m + 1) → ZMod ((P : ℕ) ^ n) => X fun o i => E o ((), i))
      (fun E => Y fun o i => E o ((), i))) : observable_family_close δ X Y := by
  intro E E' hU
  have hU' := FiniteIndexData.uniformization_comp_1
    (FiniteIndexData.uniform_fibers_of_equiv ((unit_prod_fin_fun_equiv m (ZMod ((P : ℕ) ^ n))).prodCongr (unit_prod_fin_fun_equiv m (ZMod ((P : ℕ) ^ n))))) _ hU
  have key := h (fun o => unit_prod_fin_fun_equiv m (ZMod ((P : ℕ) ^ n)) (E o)) (fun o => unit_prod_fin_fun_equiv m (ZMod ((P : ℕ) ^ n)) (E' o)) hU'
  exact key

end ExtendedRiemannHypothesis_1.Full_1.PrimeResidueSize

namespace ExtendedRiemannHypothesis_1.Full_1.PrimeMeasureIntegration
open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.Filter ExtendedRiemannHypothesis_1.Full_1

theorem prime_ball_bound_of_rank_lt {w : com_125.FlatUltrafilterModel} {n : ℕ} {ϖ : ℝ≥0} {g : FiniteSetWithZeroAndFinset} {f : ℕ → ℕ} {r m k i₀ kl linear_approximation_filter : ℕ}
    (uniform_intermediate_valuation_condition_1 : m + k = r) (hrn : r ≤ n) {P : Nat.Primes} [Fact (P : ℕ).Prime] (h7 : 7 ≤ (P : ℕ)) (h_loc_13194 : r < (P : ℕ)) (hn : 1 ≤ n)
    (hϖ : 0 < ϖ) (hB : IsSaturated_1.SupportedCountingFunction P n ϖ (ball_scale_bound_1 g f)) (h_loc_13721 : ∀ i, f i ≠ 0 → i₀ ≤ i ∧ i < i₀ + linear_approximation_filter)
    {δ : ℝ} (hδ : 0 ≤ δ) (h : observable_family_close δ (ultrafilter_prime_weight n ϖ m k g f P) (prime_power_coordinate_1 (w := w) r m k n g i₀ kl linear_approximation_filter P)) :
    observable_family_close (√(4 * δ * √(sign_order_distance P n (IsSaturated_1.CoordinateComplexityBounds r m k (ball_scale_bound_1 g f)) (IsSaturated_1.CoordinateComplexityBounds r m k (ball_scale_bound_1 g f)))))
      (residue_field_value (w := w) n (IsSaturated_1.finite_relation_data_of_height_bound r k (IsSaturated_1.CoordinateComplexityBounds r m k (ball_scale_bound_1 g f))) P)
      (fun E => ultrafilter_prime_weight n ϖ m k g f P (residue_vector_transform k m E)) := by
  have h' : observable_family_close δ (fun E : characteristic_locus → Unit × Fin (m + 1) → ZMod ((P : ℕ) ^ n) =>
      IsSaturated_1.exists_congruent_factor (w.sys P h7) n ϖ m k (ball_scale_bound_1 g f) fun o i => E o ((), i))
      (fun E => com_125.Cone.homogeneous_mem_span_of_degree_gt (w.sys P h7) n (bilinear_operation_bound r m k n g i₀ kl linear_approximation_filter) fun o i => E o ((), i)) := by
    intro E E' hU
    have key := h E E' hU
    simp only [ultrafilter_prime_weight, prime_power_coordinate_1, dif_pos h7] at key
    exact key
  have hD := PrimeCountingMeasure_4.prime_ball_weight_bound (w := w) uniform_intermediate_valuation_condition_1 hrn h7 hn hϖ hB h_loc_13721 hδ (PrimeResidueSize.observable_close_prime_power h')
  have hC := PrimeMatrixReduction.sign_order_observable_bound (w := w) uniform_intermediate_valuation_condition_1 h7 h_loc_13194 (IsSaturated_1.sign_order_of_measurable_depth hB) hD
  simp only [ultrafilter_prime_weight, dif_pos h7]
  exact hC

end ExtendedRiemannHypothesis_1.Full_1.PrimeMeasureIntegration
