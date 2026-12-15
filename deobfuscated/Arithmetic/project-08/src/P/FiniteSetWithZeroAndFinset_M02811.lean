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
theorem multiindex_condition_add (f e : ℕ) : Λ.Q (f + e) = Λ.Q e * Λ.Q f := by simp [ThresholdIndexedPath.Q, pow_add, mul_comm]
theorem scale_smul_inv_smul (f : ℕ) (x : BoundedLieFiltration M) : Λ.Q f • (Λ.Q f)⁻¹ • x = x := by
  rw [← mul_smul, mul_inv_cancel₀ (q_ne_zero_1 Λ f), one_smul]
theorem frobenius_scaling_action (f : ℕ) (x : BoundedLieFiltration M) : (Λ.Q f)⁻¹ • Λ.Q f • x = x := by
  rw [← mul_smul, inv_mul_cancel₀ (q_ne_zero_1 Λ f), one_smul]

theorem specialization_comp (f e : ℕ) (s : OnePoint K) : Λ.coordinate_derivative_of_simple_root (f + e) s = Λ.coordinate_derivative_of_simple_root f (Λ.coordinate_derivative_of_simple_root e s) := by
  cases s with
  | infty => rfl
  | coe a => exact congrArg _ (Function.iterate_add_apply _ f e a)

theorem specialization_add_period (f e : ℕ) (s : OnePoint K) : Λ.up e (Λ.coordinate_derivative_of_simple_root (f + e) s) = Λ.coordinate_derivative_of_simple_root f s := by
  rw [add_comm, specialization_comp, Λ.up_specialization]

def one_point_embedding (f : ℕ) : OnePoint K ↪ OnePoint K := ⟨Λ.coordinate_derivative_of_simple_root f, Function.LeftInverse.injective (Λ.up_specialization f)⟩

def scaled_pair_sum (f : ℕ) (x : BoundedLieFiltration M) : BoundedLieFiltration M := (Λ.Q f)⁻¹ • filtration_eq_self_of_bounded (f * Λ.q ^ f) (Λ.Q f • x)

def FiniteSetWithZeroAndFinset (f : ℕ) (w : Fin k → BoundedLieFiltration M) (R : ℕ) : Prop := ∀ v, is_bounded_integral_filtration (Λ.Q f • w v) R

theorem finite_ball_scaled_pair_sum (f : ℕ) (y : Fin k → BoundedLieFiltration M) : FiniteSetWithZeroAndFinset Λ f (fun v => scaled_pair_sum Λ f (y v)) (f * Λ.q ^ f) := fun v => by
  simp only [scaled_pair_sum, scale_smul_inv_smul]
  exact bounded_integral_filtration_of_element _ _

variable {Λ} in
theorem FiniteSetWithZeroAndFinset.lift {f R : ℕ} {w : Fin k → BoundedLieFiltration M} (h : FiniteSetWithZeroAndFinset Λ f w R) (e : ℕ) : FiniteSetWithZeroAndFinset Λ (f + e) w (Λ.q ^ e * R) :=
  fun v => by
    rw [multiindex_condition_add, mul_smul]
    exact (h v).smul _

theorem dist_approximation_le (f : ℕ) (x : BoundedLieFiltration M) : dist x (scaled_pair_sum Λ f x) ≤ √M.paired_integrals_eq_diagonal / Λ.Q f + dist x (x.prime_weight_bound_of_uniform_estimate f) := by
  have clip : (Λ.Q f • x).prime_weight_bound_of_uniform_estimate (f * Λ.q ^ f : ℕ) = Λ.Q f • x.prime_weight_bound_of_uniform_estimate f := by
    rw [← Mri_100.prime_weight_mul_1 (q_ne_zero_1 Λ f), Nat.cast_mul, mul_comm]
    rfl
  have round : dist (x.prime_weight_bound_of_uniform_estimate f) (scaled_pair_sum Λ f x) ≤ √M.paired_integrals_eq_diagonal / Λ.Q f := by
    rw [← frobenius_scaling_action Λ f (x.prime_weight_bound_of_uniform_estimate f), scaled_pair_sum, MetricCone.dist_smul_smul, filtration_eq_self_of_bounded, clip, NNReal.coe_inv, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left ((Mri_100.dist_discretization_le one_pos _).trans_eq (one_mul _)) (by positivity)
  linarith [dist_triangle x (x.prime_weight_bound_of_uniform_estimate f) (scaled_pair_sum Λ f x)]

variable [Infinite K]

def exists_extension_matrix_data (f : ℕ) (nd : Fin k ↪ OnePoint K) (w : Fin k → BoundedLieFiltration M) (R : ℕ) (s : OnePoint K) : BoundedLieFiltration M :=
  (Λ.Q f)⁻¹ • interpolate_filtration (nd.trans (one_point_embedding Λ f)) (fun v => Λ.Q f • w v) R (Λ.coordinate_derivative_of_simple_root f s)

def interpolate_at_node (nd : Fin k ↪ OnePoint K) (y : Fin k → BoundedLieFiltration M) (s : OnePoint K) (f : ℕ) : BoundedLieFiltration M :=
  exists_extension_matrix_data Λ f nd y (f * Λ.q ^ f) s

theorem scaled_pair_extension_matrix (nd : Fin k ↪ OnePoint K) (y : Fin k → BoundedLieFiltration M) (s : OnePoint K) (f : ℕ) :
    interpolate_at_node Λ nd y s f = exists_extension_matrix_data Λ f nd (fun v => scaled_pair_sum Λ f (y v)) (f * Λ.q ^ f) s := by
  rw [interpolate_at_node, exists_extension_matrix_data, exists_extension_matrix_data, interpolate_filtration, fiber_eq_interpolate_filtration _ _ _ _ _ (fraction_generator_vanishes _ _ _) fun v => ?_]
  rw [scaled_pair_sum, scale_smul_inv_smul, (bounded_integral_filtration_of_element _ _).filtration_eq_self_of_bounded]
  rfl

variable {Λ} in
theorem dist_extension_data_le {f R R' : ℕ} {w w' : Fin k → BoundedLieFiltration M} (h : FiniteSetWithZeroAndFinset Λ f w R) (h' : FiniteSetWithZeroAndFinset Λ f w' R')
    (nd : Fin k ↪ OnePoint K) (s : OnePoint K) :
    dist (exists_extension_matrix_data Λ f nd w R s) (exists_extension_matrix_data Λ f nd w' R' s) ≤ ∑ v, dist (w v) (w' v) := by
  rw [exists_extension_matrix_data, exists_extension_matrix_data, MetricCone.dist_smul_smul]
  refine (mul_le_mul_of_nonneg_left (dist_interpolate_le_1 ..) (by positivity)).trans_eq ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [(h v).filtration_eq_self_of_bounded, (h' v).filtration_eq_self_of_bounded, ← MetricCone.dist_smul_smul, frobenius_scaling_action, frobenius_scaling_action]
end AdmissibleSequenceBounds

variable [Infinite K] (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
local notation "Λ" => ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p

omit [Infinite K] in
theorem residue_size_eq_prime_pow (f : ℕ) : (Λ).Q f = (p : ℝ≥0) ^ f := Nat.cast_pow p f

omit [Infinite K] in
theorem tendsto_scale_at_top_1 : Tendsto (fun f => ((Λ).Q f : ℝ)) atTop atTop := by
  simpa only [residue_size_eq_prime_pow, NNReal.coe_pow, NNReal.coe_natCast] using
    tendsto_pow_atTop_atTop_of_one_lt (Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt)

omit [Infinite K] in
theorem scaled_pair_sum_tendsto (x : BoundedLieFiltration M) : Tendsto (fun f => scaled_pair_sum Λ f x) atTop (𝓝 x) := by
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
    (fun f => (dist_comm _ _).trans_le (dist_approximation_le Λ f x)) ?_)
  simpa using ((tendsto_scale_at_top_1 (K := K) p).const_div_atTop √M.paired_integrals_eq_diagonal).add (Mri_100.tendsto_dist_approx_zero x)

variable (nd : Fin k ↪ OnePoint K) (y y' : Fin k → BoundedLieFiltration M) (s : OnePoint K)
variable {p}

theorem extension_matrix_shift {f R : ℕ} {w : Fin k → BoundedLieFiltration M} (h : FiniteSetWithZeroAndFinset Λ f w R) (e : ℕ) :
    exists_extension_matrix_data Λ (f + e) nd w (p ^ e * R) s = exists_extension_matrix_data Λ f nd w R s := by
  rw [exists_extension_matrix_data, exists_extension_matrix_data, interpolate_prime_smul (nd.trans (one_point_embedding Λ f)) (fun v => (Λ).Q f • w v) _ R _ _ p e
    (eq_zero_of_pairing_vanishes_1 := nd.trans (one_point_embedding Λ (f + e))) (fun v => (specialization_add_period Λ f e _).symm) fun v => ?_, specialization_add_period,
    ← residue_size_eq_prime_pow (K := K), multiindex_condition_add, mul_inv_rev, mul_smul, frobenius_scaling_action]
  rw [(h v).filtration_eq_self_of_bounded, ← residue_size_eq_prime_pow (K := K), ← mul_smul, ← multiindex_condition_add]
  exact (h.lift e v).filtration_eq_self_of_bounded

theorem dist_extension_matrix_le {f f' R R' : ℕ} {w w' : Fin k → BoundedLieFiltration M} (h : FiniteSetWithZeroAndFinset Λ f w R) (h' : FiniteSetWithZeroAndFinset Λ f' w' R') :
    dist (exists_extension_matrix_data Λ f nd w R s) (exists_extension_matrix_data Λ f' nd w' R' s) ≤ ∑ v, dist (w v) (w' v) := by
  rw [← extension_matrix_shift nd s h f', ← extension_matrix_shift nd s h' f, add_comm f' f]
  exact dist_extension_data_le (h.lift f') (add_comm f' f ▸ h'.lift f) nd s

theorem dist_interpolate_le (f f' : ℕ) :
    dist (interpolate_at_node Λ nd y s f) (interpolate_at_node Λ nd y' s f') ≤ ∑ v, dist (scaled_pair_sum Λ f (y v)) (scaled_pair_sum Λ f' (y' v)) := by
  rw [scaled_pair_extension_matrix, scaled_pair_extension_matrix]
  exact dist_extension_matrix_le nd s (finite_ball_scaled_pair_sum Λ f y) (finite_ball_scaled_pair_sum Λ f' y')

theorem cauchy_interpolate_at_node : CauchySeq (interpolate_at_node Λ nd y s) := by
  refine cauchySeq_iff_tendsto_dist_atTop_0.2
    (squeeze_zero (fun _ => dist_nonneg) (fun n => dist_interpolate_le nd y y s n.1 n.2) ?_)
  rw [← prod_atTop_atTop_eq]
  simpa using tendsto_finsetSum Finset.univ fun v _ =>
    ((scaled_pair_sum_tendsto p (y v)).comp tendsto_fst).dist ((scaled_pair_sum_tendsto p (y v)).comp tendsto_snd)

variable (p) in
def canonical_lie_filtration : BoundedLieFiltration M :=
  haveI : Nonempty (BoundedLieFiltration M) := ⟨0⟩
  limUnder atTop (interpolate_at_node Λ nd y s)

variable (p) in
theorem tendsto_finite_approximation : Tendsto (interpolate_at_node Λ nd y s) atTop (𝓝 (canonical_lie_filtration p nd y s)) :=
  haveI := Mri_100.exists_field_model_of_saturation (L := PeriodPairCorrespondence M)
  (cauchy_interpolate_at_node nd y s).tendsto_limUnder

theorem dist_interpolate_extension_le {f R : ℕ} {w : Fin k → BoundedLieFiltration M} (h : FiniteSetWithZeroAndFinset Λ f w R) :
    dist (canonical_lie_filtration p nd y s) (exists_extension_matrix_data Λ f nd w R s) ≤ ∑ v, dist (y v) (w v) :=
  le_of_tendsto_of_tendsto' ((tendsto_finite_approximation p nd y s).dist tendsto_const_nhds)
    (tendsto_finsetSum _ fun v _ => (scaled_pair_sum_tendsto p (y v)).dist tendsto_const_nhds) fun n => by
      rw [scaled_pair_extension_matrix]
      exact dist_extension_matrix_le nd s (finite_ball_scaled_pair_sum Λ n y) h

theorem canonical_filtration_eq_extension {f R : ℕ} {w : Fin k → BoundedLieFiltration M} (h : FiniteSetWithZeroAndFinset Λ f w R) : canonical_lie_filtration p nd w s = exists_extension_matrix_data Λ f nd w R s :=
  dist_le_zero.1 (by simpa using dist_interpolate_extension_le nd w s h)

variable (p)

theorem dist_lie_filtration_le : dist (canonical_lie_filtration p nd y s) (canonical_lie_filtration p nd y' s) ≤ ∑ v, dist (y v) (y' v) :=
  le_of_tendsto_of_tendsto' ((tendsto_finite_approximation p nd y s).dist (tendsto_finite_approximation p nd y' s))
    (tendsto_finsetSum _ fun v _ => (scaled_pair_sum_tendsto p (y v)).dist (scaled_pair_sum_tendsto p (y' v))) fun n =>
      dist_interpolate_le nd y y' s n n

theorem tendsto_lie_filtration {α : Type*} {l : Filter α} {w : α → Fin k → BoundedLieFiltration M} {y : Fin k → BoundedLieFiltration M}
    (h : ∀ v, Tendsto (w · v) l (𝓝 (y v))) : Tendsto (fun n => canonical_lie_filtration p nd (w n) s) l (𝓝 (canonical_lie_filtration p nd y s)) := by
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => dist_lie_filtration_le p nd _ y s) ?_)
  simpa using tendsto_finsetSum Finset.univ fun v _ => tendsto_iff_dist_tendsto_zero.1 (h v)

end Ari_102.PrimeLocalAnalysis.PolynomialMeasure
