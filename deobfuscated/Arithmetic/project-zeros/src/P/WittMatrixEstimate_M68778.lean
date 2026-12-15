module
public import P.ExistsUniformTraceBound_M56699
public import P.ExistsSupportedApproximation_M34577

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.PrimeMeasureBounds_2
open MetricCone weighted_atlas_transform
variable {K : Type} [Field K] [Infinite K]
variable (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p] (N : Finset (OnePoint K)) (s : OnePoint K)

theorem finite_modification_frobenius [DecidableEq (OnePoint K)] {M : Fin_101.{0} K} (w : OnePoint K → BoundedLieFiltration M) (e : ℕ) :
    finite_point_modification p N (fun v => ((p : ℝ≥0) ^ e)⁻¹ • w v) s =
      ((p : ℝ≥0) ^ e)⁻¹ • finite_point_modification p (N.image (coordinate_derivative_of_simple_root p e)) (fun v => w ((ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p).up e v)) (coordinate_derivative_of_simple_root p e s) := by
  have hq : ((p : ℝ≥0) ^ e) ≠ 0 := pow_ne_zero _ (NeZero.ne _)
  have h := finite_modification_prime_power_smul p N (fun v => ((p : ℝ≥0) ^ e)⁻¹ • w v) s e
  simp only [smul_smul, mul_inv_cancel₀ hq, one_smul] at h
  rw [h, smul_smul, inv_mul_cancel₀ hq, one_smul]

omit [Infinite K] in
theorem dist_le_prime_weight_error {M : Fin_101.{0} K} (x : M.F) {A Q : ℝ≥0} (hQ : Q ≠ 0) {R : ℕ} (hR : Q * A ≤ R) :
    dist x (Q⁻¹ • filtration_eq_self_of_bounded R (Q • x.prime_weight_bound_of_uniform_estimate A)) ≤ dist x (x.prime_weight_bound_of_uniform_estimate A) + (Q⁻¹ : ℝ≥0) * √M.paired_integrals_eq_diagonal := by
  have hz : (Q • x.prime_weight_bound_of_uniform_estimate A).BoundedFiltration ((R : ℝ≥0) : ℝ) :=
    ((Mri_100.bounded_filtration_truncate x A).smul Q).mono (by exact_mod_cast hR)
  have hr : dist (Q • x.prime_weight_bound_of_uniform_estimate A) (filtration_eq_self_of_bounded R (Q • x.prime_weight_bound_of_uniform_estimate A)) ≤ √M.paired_integrals_eq_diagonal := by
    simpa [filtration_eq_self_of_bounded, hz.truncate_normalized_eq, Fin_101.weight_integral_eq_double_sum] using Mri_100.dist_discretization_le (θ := 0) one_pos (Q • x.prime_weight_bound_of_uniform_estimate A)
  have hd : dist (x.prime_weight_bound_of_uniform_estimate A) (Q⁻¹ • filtration_eq_self_of_bounded R (Q • x.prime_weight_bound_of_uniform_estimate A)) =
      ((Q⁻¹ : ℝ≥0) : ℝ) * dist (Q • x.prime_weight_bound_of_uniform_estimate A) (filtration_eq_self_of_bounded R (Q • x.prime_weight_bound_of_uniform_estimate A)) := by
    rw [← MetricCone.dist_smul_smul, smul_smul, inv_mul_cancel₀ hQ, one_smul]
  calc _ ≤ dist x (x.prime_weight_bound_of_uniform_estimate A) + dist (x.prime_weight_bound_of_uniform_estimate A) (Q⁻¹ • filtration_eq_self_of_bounded R (Q • x.prime_weight_bound_of_uniform_estimate A)) := dist_triangle _ _ _
    _ ≤ _ := by rw [hd]; gcongr

omit [Infinite K] in
theorem bounded_of_integral_filtration {M : Fin_101.{0} K} {x : M.F} {R : ℕ} (h : is_bounded_integral_filtration x R) : x.BoundedFiltration (R : ℝ≥0) := by
  obtain ⟨hc, hlo, hhi⟩ := h
  refine ⟨fun a ha => top_unique ?_, fun a ha => le_bot_iff.1 ?_⟩
  · rw [← hlo]
    exact x.anti (by simpa using ha)
  · have h1 : (R : ℤ) < ⌈a⌉ := Int.lt_ceil.2 (by simpa using ha)
    rw [hc a, ← hhi]
    exact x.anti (by exact_mod_cast (show (R : ℤ) + 1 ≤ ⌈a⌉ by omega))

variable {I : Type} {𝒰 : Ultrafilter I} {M : I → Fin_101.{0} K} {M' : Fin_101.{0} K} {U : Fin_101.UltraproductQuotient 𝒰 M M'}
  {w : OnePoint K → ∀ i, (M i).F} {y : OnePoint K → BoundedLieFiltration M'} {R : ℕ}

theorem limit_finite_point_modification (hw : ∀ v ∈ N, ∀ i, is_bounded_integral_filtration (w v i) R) (hy : ∀ v ∈ N, represents_ultralimit U (w v) (y v)) :
    represents_ultralimit U (fun i => finite_point_modification p N (fun v => w v i) s) (finite_point_modification p N y s) := by
  have hyR : ∀ v ∈ N, is_bounded_integral_filtration (y v) R := fun v wed_100 => (hy v wed_100).integral_filtration_double_weight (hw v wed_100)
  have e1 : ∀ i, finite_point_modification p N (fun v => w v i) s = filtered_interpolant N (fun v => w v i) R s :=
    fun i => modification_eq_interpolant p N _ s fun v wed_100 => hw v wed_100 i
  refine ultralimit_of_step_equalities fun a => ?_
  simp only [e1, modification_eq_interpolant p N y s hyR]
  refine ultralimit_fiber_step (D := fun i => projective_filtration_data N (fun v => w v i) R) (D' := projective_filtration_data N y R) (fun _ => rfl) (fun _ => rfl)
    (fun v b => ?_) (one_point_factor_ne_zero s) a
  have wed_100 := (N.equivFin.symm v).2
  have e2 : ∀ i, filtration_eq_self_of_bounded R (w (N.equivFin.symm v).1 i) = w _ i := fun i => (hw _ wed_100 i).filtration_eq_self_of_bounded
  show (U.exists_multiple_of_eigenvalue_mem fun i => (filtration_eq_self_of_bounded R (w (N.equivFin.symm v).1 i)).step b) = (filtration_eq_self_of_bounded R (y (N.equivFin.symm v).1)).step b
  simp only [e2, (hyR _ wed_100).filtration_eq_self_of_bounded]
  exact (hy _ wed_100).projection_step_eq (hw _ wed_100) b

theorem limit_scaled_finite_point_modification (hw : ∀ v ∈ N, ∀ i, is_bounded_integral_filtration (w v i) R) (hy : ∀ v ∈ N, represents_ultralimit U (w v) (y v)) (e : ℕ) :
    represents_ultralimit U (fun i => finite_point_modification p N (fun v => ((p : ℝ≥0) ^ e)⁻¹ • w v i) s)
      (finite_point_modification p N (fun v => ((p : ℝ≥0) ^ e)⁻¹ • y v) s) := by
  classical
  simp only [finite_modification_frobenius]
  refine represents_ultralimit.smul ?_ (inv_ne_zero (pow_ne_zero _ (NeZero.ne _)))
  refine limit_finite_point_modification p _ _ (w := fun v => w ((ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p).up e v)) (R := R)
    (Finset.forall_mem_image.2 fun u hu => by simpa [ThresholdIndexedPath.up_specialization] using hw u hu)
    (Finset.forall_mem_image.2 fun u hu => by simpa [ThresholdIndexedPath.up_specialization] using hy u hu)

omit [Infinite K] [CharP K p] [PerfectRing K p] in
theorem witt_matrix_estimate {C : ℝ} (hC : ∀ i, (M i).paired_integrals_eq_diagonal ≤ C) {x : OnePoint K → ∀ i, (M i).F} (hx : ∀ v ∈ N, ultrafilter_family_condition 𝒰 (x v))
    {ε : ℝ} (hε : 0 < ε) : ∃ (e R : ℕ) (w : OnePoint K → ∀ i, (M i).F), (∀ v i, is_bounded_integral_filtration (w v i) R) ∧
      ∀ᶠ i in (𝒰 : Filter I), ∀ v ∈ N, dist (x v i) (((p : ℝ≥0) ^ e)⁻¹ • w v i) ≤ ε := by
  obtain ⟨A, hA⟩ := eventually_dist_le_of_finite N hx (half_pos hε)
  obtain ⟨e, he⟩ := pow_unbounded_of_one_lt (√C / (ε / 2)) (by exact_mod_cast (Fact.out : p.Prime).one_lt : (1 : ℝ) < p)
  have hQ : ((p : ℝ≥0) ^ e) ≠ 0 := pow_ne_zero _ (NeZero.ne _)
  have key : (((((p : ℝ≥0) ^ e)⁻¹ : ℝ≥0)) : ℝ) * √C ≤ ε / 2 := by
    rw [div_lt_iff₀ (half_pos hε)] at he
    rw [NNReal.coe_inv, inv_mul_le_iff₀ (by positivity)]
    push_cast
    linarith
  refine ⟨e, ⌈(p : ℝ≥0) ^ e * A⌉₊, fun v i => filtration_eq_self_of_bounded _ (((p : ℝ≥0) ^ e) • (x v i).prime_weight_bound_of_uniform_estimate A),
    fun v i => bounded_integral_filtration_of_element _ _, ?_⟩
  filter_upwards [hA] with i hi v wed_100
  refine (dist_le_prime_weight_error _ hQ (Nat.le_ceil _)).trans ?_
  linarith [hi v wed_100, (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hC i)) (NNReal.coe_nonneg _)).trans key]

end Ari_102.PrimeLocalAnalysis.PrimeMeasureBounds_2
