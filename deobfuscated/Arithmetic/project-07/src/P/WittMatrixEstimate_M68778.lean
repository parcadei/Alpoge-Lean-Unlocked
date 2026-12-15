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
  have hQ : (p : ℝ≥0) ^ e ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  have := finite_modification_prime_power_smul p N (fun v => ((p : ℝ≥0) ^ e)⁻¹ • w v) s e
  simp only [smul_smul, mul_inv_cancel₀ hQ, one_smul] at this
  rw [this, smul_smul, inv_mul_cancel₀ hQ, one_smul]

omit [Infinite K] in
theorem dist_le_prime_weight_error {M : Fin_101.{0} K} (x : M.F) {A Q : ℝ≥0} (hQ : Q ≠ 0) {R : ℕ} (hR : Q * A ≤ R) :
    dist x (Q⁻¹ • filtration_eq_self_of_bounded R (Q • x.prime_weight_bound_of_uniform_estimate A)) ≤ dist x (x.prime_weight_bound_of_uniform_estimate A) + (Q⁻¹ : ℝ≥0) * √M.paired_integrals_eq_diagonal := by
  refine (dist_triangle _ (x.prime_weight_bound_of_uniform_estimate A) _).trans (add_le_add le_rfl ?_)
  have exists_computable_growth_exponent : (Q • x.prime_weight_bound_of_uniform_estimate A).BoundedFiltration (R : ℝ≥0) := ((Mri_100.bounded_filtration_truncate x A).smul Q).mono (by exact_mod_cast hR)
  have e : x.prime_weight_bound_of_uniform_estimate A = Q⁻¹ • Q • x.prime_weight_bound_of_uniform_estimate A := by rw [smul_smul, inv_mul_cancel₀ hQ, one_smul]
  rw [filtration_eq_self_of_bounded, exists_computable_growth_exponent.truncate_normalized_eq]
  nth_rw 1 [e]
  rw [MetricCone.dist_smul_smul]
  exact mul_le_mul_of_nonneg_left ((Mri_100.dist_discretization_le one_pos _).trans_eq (one_mul _)) (NNReal.coe_nonneg _)

omit [Infinite K] in
theorem bounded_of_integral_filtration {M : Fin_101.{0} K} {x : M.F} {R : ℕ} (h : is_bounded_integral_filtration x R) : x.BoundedFiltration (R : ℝ≥0) := by
  refine ⟨fun a ha => top_unique (h.2.1.ge.trans (x.anti ha)), fun a ha => bot_unique ?_⟩
  rw [h.1 a]
  refine (x.anti ?_).trans h.2.2.le
  exact_mod_cast Int.lt_ceil.2 (show ((R : ℤ) : ℝ) < a from by exact_mod_cast ha)

variable {I : Type} {𝒰 : Ultrafilter I} {M : I → Fin_101.{0} K} {M' : Fin_101.{0} K} {U : Fin_101.UltraproductQuotient 𝒰 M M'}
  {w : OnePoint K → ∀ i, (M i).F} {y : OnePoint K → BoundedLieFiltration M'} {R : ℕ}

theorem limit_finite_point_modification (hw : ∀ v ∈ N, ∀ i, is_bounded_integral_filtration (w v i) R) (hy : ∀ v ∈ N, represents_ultralimit U (w v) (y v)) :
    represents_ultralimit U (fun i => finite_point_modification p N (fun v => w v i) s) (finite_point_modification p N y s) := by
  have int : ∀ v ∈ N, is_bounded_integral_filtration (y v) R := fun v wed_100 => (hy v wed_100).integral_filtration_double_weight (hw v wed_100)
  rw [modification_eq_interpolant p N y s int, funext fun i => modification_eq_interpolant p N (fun v => w v i) s fun v wed_100 => hw v wed_100 i]
  refine ultralimit_of_step_equalities (ultralimit_fiber_step (D := fun i => projective_filtration_data N (fun v => w v i) R) (fun _ => rfl) (fun _ => rfl)
    (fun v a => ?_) (one_point_factor_ne_zero s))
  have wed_100 := (N.equivFin.symm v).2
  simp only [projective_filtration_data, fun i => (hw _ wed_100 i).filtration_eq_self_of_bounded, (int _ wed_100).filtration_eq_self_of_bounded]
  exact (hy _ wed_100).projection_step_eq (hw _ wed_100) a

theorem limit_scaled_finite_point_modification (hw : ∀ v ∈ N, ∀ i, is_bounded_integral_filtration (w v i) R) (hy : ∀ v ∈ N, represents_ultralimit U (w v) (y v)) (e : ℕ) :
    represents_ultralimit U (fun i => finite_point_modification p N (fun v => ((p : ℝ≥0) ^ e)⁻¹ • w v i) s)
      (finite_point_modification p N (fun v => ((p : ℝ≥0) ^ e)⁻¹ • y v) s) := by
  classical
  have hQ : (p : ℝ≥0) ^ e ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  have mem : ∀ v ∈ N.image (coordinate_derivative_of_simple_root p e), (ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p).up e v ∈ N := fun v wed_100 => by
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 wed_100
    rwa [ThresholdIndexedPath.up_specialization]
  simp only [finite_modification_frobenius]
  exact (limit_finite_point_modification p _ _ (fun v wed_100 => hw _ (mem v wed_100)) fun v wed_100 => hy _ (mem v wed_100)).smul (inv_ne_zero hQ)

omit [Infinite K] [CharP K p] [PerfectRing K p] in
theorem witt_matrix_estimate {C : ℝ} (hC : ∀ i, (M i).paired_integrals_eq_diagonal ≤ C) {x : OnePoint K → ∀ i, (M i).F} (hx : ∀ v ∈ N, ultrafilter_family_condition 𝒰 (x v))
    {ε : ℝ} (hε : 0 < ε) : ∃ (e R : ℕ) (w : OnePoint K → ∀ i, (M i).F), (∀ v i, is_bounded_integral_filtration (w v i) R) ∧
      ∀ᶠ i in (𝒰 : Filter I), ∀ v ∈ N, dist (x v i) (((p : ℝ≥0) ^ e)⁻¹ • w v i) ≤ ε := by
  obtain ⟨A, hA⟩ := eventually_dist_le_of_finite N hx (half_pos hε)
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨e, he⟩ := pow_unbounded_of_one_lt (√C / (ε / 2)) hp
  have hQ : (p : ℝ≥0) ^ e ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  refine ⟨e, ⌈(p : ℝ≥0) ^ e * A⌉₊, fun v i => filtration_eq_self_of_bounded _ ((p : ℝ≥0) ^ e • (x v i).prime_weight_bound_of_uniform_estimate A),
    fun v i => bounded_integral_filtration_of_element _ _, hA.mono fun i hi v wed_100 => (dist_le_prime_weight_error _ hQ (Nat.le_ceil _)).trans ?_⟩
  have small : ((((p : ℝ≥0) ^ e)⁻¹ : ℝ≥0) : ℝ) * √(M i).paired_integrals_eq_diagonal ≤ ε / 2 := by
    push_cast
    rw [inv_mul_le_iff₀ (by positivity)]
    exact (Real.sqrt_le_sqrt (hC i)).trans ((div_lt_iff₀ (half_pos hε)).1 he).le
  linarith [hi v wed_100]

end Ari_102.PrimeLocalAnalysis.PrimeMeasureBounds_2
