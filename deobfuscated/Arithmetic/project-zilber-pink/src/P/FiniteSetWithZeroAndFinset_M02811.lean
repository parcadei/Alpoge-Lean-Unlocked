module
public import P.ExistsLimitPolynomialSystem_M65294

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.PolynomialMeasure
open MetricCone Had_100 weighted_atlas_transform
variable {K : Type} [Field K] {M : Fin_101.{0} K} {k : ℕ}

section AdmissibleSequenceBounds
variable (Λ : ThresholdIndexedPath K)

theorem q_ne_zero_1 (f : ℕ) : Λ.Q f ≠ 0 := (Λ.re_quadratic_form_pos f).ne'
theorem multiindex_condition_add (f e : ℕ) : Λ.Q (f + e) = Λ.Q e * Λ.Q f := by
  simp only [ThresholdIndexedPath.Q, pow_add, Nat.cast_mul, mul_comm]
theorem scale_smul_inv_smul (f : ℕ) (x : BoundedLieFiltration M) : Λ.Q f • (Λ.Q f)⁻¹ • x = x := smul_inv_smul₀ (q_ne_zero_1 Λ f) x
theorem frobenius_scaling_action (f : ℕ) (x : BoundedLieFiltration M) : (Λ.Q f)⁻¹ • Λ.Q f • x = x := inv_smul_smul₀ (q_ne_zero_1 Λ f) x

theorem specialization_comp (f e : ℕ) (s : OnePoint K) : Λ.coordinate_derivative_of_simple_root (f + e) s = Λ.coordinate_derivative_of_simple_root f (Λ.coordinate_derivative_of_simple_root e s) := by
  simp [ThresholdIndexedPath.coordinate_derivative_of_simple_root, Function.iterate_add, OnePoint.map_comp]

theorem specialization_add_period (f e : ℕ) (s : OnePoint K) : Λ.up e (Λ.coordinate_derivative_of_simple_root (f + e) s) = Λ.coordinate_derivative_of_simple_root f s := by
  rw [add_comm, specialization_comp, ThresholdIndexedPath.up_specialization]

def one_point_embedding (f : ℕ) : OnePoint K ↪ OnePoint K := ⟨Λ.coordinate_derivative_of_simple_root f, Function.LeftInverse.injective (Λ.up_specialization
    f)⟩

def scaled_pair_sum (f : ℕ) (x : BoundedLieFiltration M) : BoundedLieFiltration M := (Λ.Q f)⁻¹ • filtration_eq_self_of_bounded (f * Λ.q ^ f) (Λ.Q f • x)

def FiniteSetWithZeroAndFinset (f : ℕ) (w : Fin k → BoundedLieFiltration M) (R : ℕ) : Prop := ∀ v, is_bounded_integral_filtration (Λ.Q f • w v) R

theorem finite_ball_scaled_pair_sum (f : ℕ) (y : Fin k → BoundedLieFiltration M) : FiniteSetWithZeroAndFinset Λ f (fun v => scaled_pair_sum Λ f (y v)) (f * Λ.q ^ f) := by
  intro v
  simpa only [scaled_pair_sum, scale_smul_inv_smul] using bounded_integral_filtration_of_element (f * Λ.q ^ f) (Λ.Q f • y v)

variable {Λ} in
theorem FiniteSetWithZeroAndFinset.lift {f R : ℕ} {w : Fin k → BoundedLieFiltration M} (h : FiniteSetWithZeroAndFinset Λ f w R) (e : ℕ) : FiniteSetWithZeroAndFinset Λ (f + e) w (Λ.q ^
    e * R) := by
  intro v
  rw [multiindex_condition_add, mul_smul]
  exact (h v).smul (Λ.q ^ e)

theorem dist_approximation_le (f : ℕ) (x : BoundedLieFiltration M) : dist x (scaled_pair_sum Λ f x) ≤ √M.paired_integrals_eq_diagonal / Λ.Q f + dist x (x.prime_weight_bound_of_uniform_estimate f) := by
  have hQ := q_ne_zero_1 Λ f
  have hc : ((f * Λ.q ^ f : ℕ) : ℝ≥0) = Λ.Q f * f := by rw [ThresholdIndexedPath.Q]; push_cast; ring
  rw [add_comm]
  refine (dist_triangle x (x.prime_weight_bound_of_uniform_estimate f) _).trans (add_le_add le_rfl ?_)
  rw [scaled_pair_sum, filtration_eq_self_of_bounded, hc, Mri_100.prime_weight_mul_1 hQ]
  nth_rw 1 [← inv_smul_smul₀ hQ (x.prime_weight_bound_of_uniform_estimate f)]
  rw [MetricCone.dist_smul_smul_1, NNReal.coe_inv, div_eq_inv_mul]
  gcongr
  exact (Mri_100.dist_discretization_le one_pos _).trans_eq (one_mul _)

variable [Infinite K]

def exists_extension_matrix_data (f : ℕ) (nd : Fin k ↪ OnePoint K) (w : Fin k → BoundedLieFiltration M) (R : ℕ) (s : OnePoint K) : BoundedLieFiltration M :=
  (Λ.Q f)⁻¹ • interpolate_filtration (nd.trans (one_point_embedding Λ f)) (fun v => Λ.Q f • w v) R (Λ.coordinate_derivative_of_simple_root f s)

def interpolate_at_node (nd : Fin k ↪ OnePoint K) (y : Fin k → BoundedLieFiltration M) (s : OnePoint K) (f : ℕ) : BoundedLieFiltration M :=
  exists_extension_matrix_data Λ f nd y (f * Λ.q ^ f) s

theorem scaled_pair_extension_matrix (nd : Fin k ↪ OnePoint K) (y : Fin k → BoundedLieFiltration M) (s : OnePoint K) (f : ℕ) :
    interpolate_at_node Λ nd y s f = exists_extension_matrix_data Λ f nd (fun v => scaled_pair_sum Λ f (y v)) (f * Λ.q ^ f) s := by
  simp only [interpolate_at_node, exists_extension_matrix_data]
  rw [← fiber_eq_interpolate_filtration _ _ _ _ (exists_limit_polynomial_system _ (fun v => Λ.Q f • scaled_pair_sum Λ f (y v)) _) (fraction_generator_vanishes _ _ _)]
  · rfl
  intro v
  simpa only [exists_limit_polynomial_system, scaled_pair_sum, scale_smul_inv_smul] using (bounded_integral_filtration_of_element _ (Λ.Q f • y v)).filtration_eq_self_of_bounded

variable {Λ} in
theorem dist_extension_data_le {f R R' : ℕ} {w w' : Fin k → BoundedLieFiltration M} (h : FiniteSetWithZeroAndFinset Λ f w R) (h' : FiniteSetWithZeroAndFinset Λ f w' R')
    (nd : Fin k ↪ OnePoint K) (s : OnePoint K) :
    dist (exists_extension_matrix_data Λ f nd w R s) (exists_extension_matrix_data Λ f nd w' R' s) ≤ ∑ v, dist (w v) (w' v) := by
  simp only [exists_extension_matrix_data]
  rw [MetricCone.dist_smul_smul_1, NNReal.coe_inv]
  grw [dist_interpolate_le_1]
  apply le_of_eq
  simp only [Finset.mul_sum, (h _).filtration_eq_self_of_bounded, (h' _).filtration_eq_self_of_bounded, MetricCone.dist_smul_smul_1, ← mul_assoc,
    inv_mul_cancel₀ (NNReal.coe_ne_zero.2 (q_ne_zero_1 Λ f)), one_mul]
end AdmissibleSequenceBounds

variable [Infinite K] (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]

local notation "Λ" => ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p

omit [Infinite K] in
theorem residue_size_eq_prime_pow (f : ℕ) : (Λ).Q f = (p : ℝ≥0) ^ f := by
  simp [ThresholdIndexedPath.Q, ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring]

omit [Infinite K] in
theorem tendsto_scale_at_top_1 : Tendsto (fun f => ((Λ).Q f : ℝ)) atTop atTop := by
  simp only [residue_size_eq_prime_pow, NNReal.coe_pow, NNReal.coe_natCast]
  exact tendsto_pow_atTop_atTop_of_one_lt (by exact_mod_cast (Fact.out : p.Prime).one_lt)

omit [Infinite K] in
theorem scaled_pair_sum_tendsto (x : BoundedLieFiltration M) : Tendsto (fun f => scaled_pair_sum Λ f x) atTop (𝓝 x) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) (fun f => (dist_comm _ _).trans_le (dist_approximation_le _ f x)) ?_
  simpa using (tendsto_const_nhds (x := √M.paired_integrals_eq_diagonal)).div_atTop (tendsto_scale_at_top_1 (K := K) p)
    |>.add (Mri_100.tendsto_dist_approx_zero x)

variable (nd : Fin k ↪ OnePoint K) (y y' : Fin k → BoundedLieFiltration M) (s : OnePoint K)
variable {p}

theorem extension_matrix_shift {f R : ℕ} {w : Fin k → BoundedLieFiltration M} (h : FiniteSetWithZeroAndFinset Λ f w R) (e : ℕ) :
    exists_extension_matrix_data Λ (f + e) nd w (p ^ e * R) s = exists_extension_matrix_data Λ f nd w R s := by
  have hQ : (Λ).Q e = (p : ℝ≥0) ^ e := residue_size_eq_prime_pow p e
  simp only [exists_extension_matrix_data]
  rw [interpolate_prime_smul (p := p) (e := e) (nd := nd.trans (one_point_embedding Λ f)) (y := fun v => (Λ).Q f • w v) (R := R)
      (eq_zero_of_pairing_vanishes_1 := nd.trans (one_point_embedding Λ (f + e))) (h := fun v => (specialization_add_period _ f e (nd v)).symm),
    specialization_add_period, multiindex_condition_add, ← hQ, smul_smul, mul_inv_rev, mul_assoc, inv_mul_cancel₀ (q_ne_zero_1 _ e),
    mul_one]
  intro v
  rw [(h v).filtration_eq_self_of_bounded, multiindex_condition_add, mul_smul, hQ]
  exact_mod_cast ((h v).smul (p ^ e)).filtration_eq_self_of_bounded

theorem dist_extension_matrix_le {f f' R R' : ℕ} {w w' : Fin k → BoundedLieFiltration M} (h : FiniteSetWithZeroAndFinset Λ f w R) (h' : FiniteSetWithZeroAndFinset Λ f' w' R') :
    dist (exists_extension_matrix_data Λ f nd w R s) (exists_extension_matrix_data Λ f' nd w' R' s) ≤ ∑ v, dist (w v) (w' v) := by
  rw [← extension_matrix_shift nd s h f', ← extension_matrix_shift nd s h' f, add_comm f' f]
  exact dist_extension_data_le (h.lift f') (add_comm f' f ▸ h'.lift f) nd s

theorem dist_interpolate_le (f f' : ℕ) :
    dist (interpolate_at_node Λ nd y s f) (interpolate_at_node Λ nd y' s f') ≤ ∑ v, dist (scaled_pair_sum Λ f (y v)) (scaled_pair_sum Λ f' (y' v)) := by
  rw [scaled_pair_extension_matrix, scaled_pair_extension_matrix]
  exact dist_extension_matrix_le nd s (finite_ball_scaled_pair_sum _ f y) (finite_ball_scaled_pair_sum _ f' y')

theorem cauchy_interpolate_at_node : CauchySeq (interpolate_at_node Λ nd y s) := by
  have hu := tendsto_finsetSum Finset.univ fun v _ =>
    tendsto_iff_dist_tendsto_zero.1 (scaled_pair_sum_tendsto p (y v))
  refine Metric.cauchySeq_iff'.2 fun ε hε => ?_
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hu.eventually (gt_mem_nhds (a := ε / 2) (by simpa)))
  refine ⟨N, fun n hn => (dist_interpolate_le nd y y s n N).trans_lt ?_⟩
  refine (Finset.sum_le_sum fun v _ => dist_triangle_right _ _ (y v)).trans_lt ?_
  rw [Finset.sum_add_distrib]
  linarith [hN n hn, hN N le_rfl]

variable (p) in
def canonical_lie_filtration : BoundedLieFiltration M :=
  haveI : Nonempty (BoundedLieFiltration M) := ⟨0⟩
  limUnder atTop (interpolate_at_node Λ nd y s)

variable (p) in
theorem tendsto_finite_approximation : Tendsto (interpolate_at_node Λ nd y s) atTop (𝓝 (canonical_lie_filtration p nd y s)) :=
  (cauchy_interpolate_at_node nd y s).tendsto_limUnder

theorem dist_interpolate_extension_le {f R : ℕ} {w : Fin k → BoundedLieFiltration M} (h : FiniteSetWithZeroAndFinset Λ f w R) :
    dist (canonical_lie_filtration p nd y s) (exists_extension_matrix_data Λ f nd w R s) ≤ ∑ v, dist (y v) (w v) := by
  refine le_of_tendsto_of_tendsto' ((tendsto_finite_approximation p nd y s).dist tendsto_const_nhds)
    (tendsto_finsetSum _ fun v _ => (scaled_pair_sum_tendsto p (y v)).dist tendsto_const_nhds) fun g => ?_
  rw [scaled_pair_extension_matrix]
  exact dist_extension_matrix_le nd s (finite_ball_scaled_pair_sum _ g y) h

theorem canonical_filtration_eq_extension {f R : ℕ} {w : Fin k → BoundedLieFiltration M} (h : FiniteSetWithZeroAndFinset Λ f w
    R) : canonical_lie_filtration p nd w s = exists_extension_matrix_data Λ f nd w R s :=
  dist_le_zero.1 ((dist_interpolate_extension_le nd w s h).trans_eq (by simp))

variable (p)

theorem dist_lie_filtration_le : dist (canonical_lie_filtration p nd y s) (canonical_lie_filtration p nd y' s) ≤ ∑ v, dist (y v) (y' v) :=
  le_of_tendsto_of_tendsto' ((tendsto_finite_approximation p nd y s).dist (tendsto_finite_approximation p nd y' s))
    (tendsto_finsetSum _ fun v _ => (scaled_pair_sum_tendsto p (y v)).dist (scaled_pair_sum_tendsto p (y' v)))
    fun f => dist_interpolate_le nd y y' s f f

theorem tendsto_lie_filtration {α : Type*} {l : Filter α} {w : α → Fin k → BoundedLieFiltration M} {y : Fin k → BoundedLieFiltration M}
    (h : ∀ v, Tendsto (w · v) l (𝓝 (y v))) : Tendsto (fun n => canonical_lie_filtration p nd (w n) s) l (𝓝 (canonical_lie_filtration p nd y
        s)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => dist_lie_filtration_le p nd (w n) y s) ?_
  simpa using tendsto_finsetSum Finset.univ fun v _ => tendsto_iff_dist_tendsto_zero.1 (h v)

end Ari_102.PrimeLocalAnalysis.PolynomialMeasure
