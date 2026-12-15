module

public import P.PeriodUniformization_M53389
public import P.FiniteWeightedFiberBound_M01786
public import P.HomogeneousSpanEqCoreRelation_M00286

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped NNReal
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone weighted_atlas_transform

theorem smul_finset_sum {X : Type} [MetricSpace X] [MetricCone X] [Had_100 X] {ι : Type} (c : ℝ≥0) (s : Finset ι)
    (u : ι → X) : c • prime_power_fiber_scaling_finset_sum s u = prime_power_fiber_scaling_finset_sum s fun i => c • u i := by
  unfold prime_power_fiber_scaling_finset_sum
  induction s.toList with
  | nil => simp
  | cons x l ih => simp only [List.map_cons, List.foldr_cons, smul_metric_cone_box, ih]

namespace FlatUltrafilterModel
variable (w : FlatUltrafilterModel)

theorem projection_coloring_sum {ι : Type} (s : Finset ι) (u : ι → w.A.M.F) :
    (prime_power_fiber_scaling_finset_sum s u).mul_volume_ball_le_lintegral_of_circle_average = ∑ i ∈ s, (u i).mul_volume_ball_le_lintegral_of_circle_average := by
  have key : ∀ l : List w.A.M.F, (l.foldr (· ⊞₂ ·) 0).mul_volume_ball_le_lintegral_of_circle_average = (l.map Mri_100.mul_volume_ball_le_lintegral_of_circle_average).sum := by
    intro l
    induction l with
    | nil => simpa using Mri_100.projection_eq_zero_of_galois
    | cons x l ih => simp only [List.foldr_cons, List.map_cons, List.sum_cons, Mri_100.filtration_sum_projection, ih]
  unfold prime_power_fiber_scaling_finset_sum
  rw [key, List.map_map, Finset.sum_map_toList]
  rfl

theorem cone_smul_coeff (P : Nat.Primes) {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : nonnegative_function_family_bound n a) (c : ℝ≥0)
    {E : characteristic_locus → ZMod ((P : ℕ) ^ n)} (hE : siegel_uniformization_1 E) :
    w.con_100 P n (fun m μ => c * a m μ) E = c • w.con_100 P n a E := by
  unfold FlatUltrafilterModel.con_100
  split_ifs with h7
  · rw [show (fun m μ => c * a m μ) = c • a from rfl, Cone.sum_filtration_increments_smul (w.sys P h7) ha c hE, Core.map_nnreal_smul]
  · exact (MetricCone.smul_zero_1 c).symm

theorem PeriodUniformization.smul {σ : Type} [Fintype σ] [DecidableEq σ] {ω : indexed_polynomial_family_parameter_condition} {n : ℕ} {ε e τ : ℝ}
    {a : σ → ℕ → ℝ → ℝ≥0} (ha : ∀ α, nonnegative_function_family_bound n (a α)) {V : σ → characteristic_locus → ℤ} {x : w.A.M.F}
    (h : w.PeriodUniformization ω n ε e τ a V x) (c : ℝ≥0) :
    w.PeriodUniformization ω n ε (c * e) τ (fun α m μ => c * a α m μ) V (c • x) := by
  unfold FlatUltrafilterModel.PeriodUniformization at h ⊢
  refine indexed_polynomial_family_parameter_condition.hol_101.mono _ h le_rfl fun P _ hP E hE hτ => ?_
  have hP' := hP E hE hτ
  have h_loc_10509 : ∀ α, siegel_uniformization_1 (E α) := (joint_iff_marginals_and_independence.1 hE).1
  unfold FlatUltrafilterModel.homogeneous_mem_span_of_degree_gt at hP' ⊢
  have height_bound_scaled_monomial : (prime_power_fiber_scaling_finset_sum Finset.univ fun α => w.con_100 P n (fun m μ => c * a α m μ) (E α)) =
      c • prime_power_fiber_scaling_finset_sum Finset.univ fun α => w.con_100 P n (a α) (E α) := by
    rw [smul_finset_sum]
    congr 1
    funext α
    exact w.cone_smul_coeff P (ha α) c (h_loc_10509 α)
  rw [DenseRationalPlaceSystem.map_to_residue_field_smul_2, height_bound_scaled_monomial, MetricCone.dist_smul_smul]
  exact mul_le_mul_of_nonneg_left hP' c.2

theorem equivariant_family_estimate_1 {σ : Type} [Fintype σ] [DecidableEq σ] {ω : indexed_polynomial_family_parameter_condition} {n : ℕ} {q : σ → ℕ} [∀ α, NeZero (q α)]
    {a : σ → ℕ → ℝ → ℝ≥0} {R B e τ ε δ : ℝ} (J : ∀ α, w.EquivariantApproximation ω (q α) n (a α) R B e τ ε) (ha : ∀ α, nonnegative_function_family_bound n (a α))
    (U : ∀ α, characteristic_locus → ZMod (q α)) (hU : ∀ α, siegel_uniformization_1 (U α)) (c : σ → ℝ≥0) (hc : ∀ α, c α ≤ 1) {N : ℕ} (hN : Fintype.card σ ≤ N) (hN1 : 1 ≤ N)
    (hR : 1 ≤ R) (hB : 0 ≤ B) (he : 0 < e) (he1 : e ≤ 1) (hε : 0 ≤ ε) (hδ : 0 < δ)
    (hΛ : 8 * (N * (R + 2)) * N ^ 3 * (N * B + 2000 * N * (N * (R + 2)) * Real.log (2 * (N * (R + 2)) / e)) /
      δ ^ 3 ≤ ω.Λ) :
    (prime_power_fiber_scaling_finset_sum Finset.univ fun α => c α • (J α).Y (U α)).mul_volume_ball_le_lintegral_of_circle_average = 0 ∧
    (∃ y, IsRat w.d y (2 * (N * (R + 2))) (N * B + 2000 * N * (N * (R + 2)) * Real.log (2 * (N * (R + 2)) / e)) ∧
      dist y (prime_power_fiber_scaling_finset_sum Finset.univ fun α => c α • (J α).Y (U α)) ≤ 20 * N * e ∧
      w.PeriodUniformization ω n (N * ε + δ) (41 * N * e + δ) τ (fun α m μ => c α * a α m μ) (fun α => exists_uniform_adjoint_residual_bound (U α)) y) ∧
    w.PeriodUniformization ω n (N * ε + δ) (21 * N * e + δ) τ (fun α m μ => c α * a α m μ) (fun α => exists_uniform_adjoint_residual_bound (U α)) (prime_power_fiber_scaling_finset_sum Finset.univ fun α => c α • (J α).Y (U α)) := by
  have hs : (Finset.univ : Finset σ).card ≤ N := by rw [Finset.card_univ]; exact hN
  obtain ⟨happ, hcomm⟩ := w.finite_weighted_fiber_bound Finset.univ hs hN1 (fun α => (J α).Y (U α)) c ω
    (fun α _ => (J α).mean (U α) (hU α)) (fun α _ => (J α).approx (U α) (hU α)) (fun α _ => hc α)
    hR hB he he1 hδ rfl hΛ
  have hcard : (Fintype.card σ : ℝ) ≤ N := by exact_mod_cast hN
  have h_loc_21451 : (prime_power_fiber_scaling_finset_sum Finset.univ fun α => c α • (J α).Y (U α)).mul_volume_ball_le_lintegral_of_circle_average = 0 := by
    rw [w.projection_coloring_sum]
    refine Finset.sum_eq_zero fun α _ => ?_
    rw [Mri_100.residue_weight_eq_succ, (J α).mean (U α) (hU α), mul_zero]
  have h_loc_15201 := ω.holds_outside_small_exception_finset Finset.univ (fun _ => ε)
    (fun α P => ∀ E : characteristic_locus → ZMod ((P : ℕ) ^ n), modular_event_bound τ E (exists_uniform_adjoint_residual_bound (U α)) →
      dist (w.A.map_105 P ((J α).Y (U α))) (w.con_100 P n (a α) E) ≤ e)
    (fun α _ => (J α).names (U α) (hU α))
  have h_loc_13512 : ∑ _α : σ, ε + δ ≤ N * ε + δ := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have := mul_le_mul_of_nonneg_right hcard hε
    linarith
  have h_loc_8028 : w.PeriodUniformization ω n (N * ε + δ) (21 * N * e + δ) τ (fun α m μ => c α * a α m μ) (fun α => exists_uniform_adjoint_residual_bound (U α))
      (prime_power_fiber_scaling_finset_sum Finset.univ fun α => c α • (J α).Y (U α)) := by
    unfold FlatUltrafilterModel.PeriodUniformization
    refine indexed_polynomial_family_parameter_condition.hol_101.mono _ (indexed_polynomial_family_parameter_condition.hol_101.eve_100 _ h_loc_15201 hcomm) h_loc_13512 fun P _ hP E hE hτ => ?_
    obtain ⟨hn, hc'⟩ := hP
    have h_loc_10509 : ∀ α, siegel_uniformization_1 (E α) := (joint_iff_marginals_and_independence.1 hE).1
    unfold FlatUltrafilterModel.homogeneous_mem_span_of_degree_gt
    have h_loc_5629 : ∀ α, dist (c α • w.A.map_105 P ((J α).Y (U α)))
        (w.con_100 P n (fun m μ => c α * a α m μ) (E α)) ≤ e := by
      intro α
      rw [w.cone_smul_coeff P (ha α) (c α) (h_loc_10509 α), MetricCone.dist_smul_smul]
      have h1 := hn α (Finset.mem_univ α) (E α) ⟨h_loc_10509 α, hτ α⟩
      have h2 : (c α : ℝ) ≤ 1 := by exact_mod_cast hc α
      exact (mul_le_mul_of_nonneg_right h2 dist_nonneg).trans (by linarith)
    have hsum : ∑ α, dist (c α • w.A.map_105 P ((J α).Y (U α)))
        (w.con_100 P n (fun m μ => c α * a α m μ) (E α)) ≤ N * e := by
      calc _ ≤ ∑ _α : σ, e := Finset.sum_le_sum fun α _ => h_loc_5629 α
        _ = Fintype.card σ * e := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ ≤ N * e := mul_le_mul_of_nonneg_right hcard he.le
    calc dist (w.A.map_105 P (prime_power_fiber_scaling_finset_sum Finset.univ fun α => c α • (J α).Y (U α)))
          (prime_power_fiber_scaling_finset_sum Finset.univ fun α => w.con_100 P n (fun m μ => c α * a α m μ) (E α))
        ≤ dist (w.A.map_105 P (prime_power_fiber_scaling_finset_sum Finset.univ fun α => c α • (J α).Y (U α)))
            (prime_power_fiber_scaling_finset_sum Finset.univ fun α => c α • w.A.map_105 P ((J α).Y (U α))) +
          dist (prime_power_fiber_scaling_finset_sum Finset.univ fun α => c α • w.A.map_105 P ((J α).Y (U α)))
            (prime_power_fiber_scaling_finset_sum Finset.univ fun α => w.con_100 P n (fun m μ => c α * a α m μ) (E α)) := dist_triangle _ _ _
      _ ≤ (20 * N * e + δ) + N * e := add_le_add hc' ((dist_finset_sum_le_sum_dist_1 _ _ _).trans hsum)
      _ = 21 * N * e + δ := by ring
  refine ⟨h_loc_21451, ?_, h_loc_8028⟩
  obtain ⟨y, hy, h_loc_14963⟩ := happ
  refine ⟨y, hy, h_loc_14963, ?_⟩
  unfold FlatUltrafilterModel.PeriodUniformization at h_loc_8028 ⊢
  refine indexed_polynomial_family_parameter_condition.hol_101.mono _ h_loc_8028 le_rfl fun P _ hP E hE hτ => ?_
  calc dist (w.A.map_105 P y) (w.homogeneous_mem_span_of_degree_gt P n (fun α m μ => c α * a α m μ) E)
      ≤ dist (w.A.map_105 P y) (w.A.map_105 P (prime_power_fiber_scaling_finset_sum Finset.univ fun α => c α • (J α).Y (U α))) +
        dist (w.A.map_105 P (prime_power_fiber_scaling_finset_sum Finset.univ fun α => c α • (J α).Y (U α)))
          (w.homogeneous_mem_span_of_degree_gt P n (fun α m μ => c α * a α m μ) E) := dist_triangle _ _ _
    _ ≤ 20 * N * e + (21 * N * e + δ) :=
        add_le_add ((Ari_102.PrimeLocalAnalysis.dist_map_to_residue_field_le P _ _).trans h_loc_14963) (hP E hE hτ)
    _ = 41 * N * e + δ := by ring

theorem family_fiber_approximation {σ : Type} [Fintype σ] [DecidableEq σ] (sc : RationalUltrascale) {q : σ → ℕ} [∀ α, NeZero (q α)]
    {a : σ → ℕ → ℝ → ℝ≥0} {R B e τ ε δ : ℝ} (J : ∀ α, w.EquivariantApproximation sc.ω (q α) sc.n (a α) R B e τ ε) (ha : ∀ α, nonnegative_function_family_bound sc.n (a α))
    (U : ∀ α, characteristic_locus → ZMod (q α)) (hU : ∀ α, siegel_uniformization_1 (U α)) (c : σ → ℝ≥0) (hc : ∀ α, c α ≤ 1) {N : ℕ} (hN : Fintype.card σ ≤ N) (hN1 : 1 ≤ N)
    (hR : 1 ≤ R) (hB : 0 ≤ B) (he : 0 < e) (he1 : e ≤ 1) (hε : 0 ≤ ε) (hδ : 0 < δ)
    (hΛ : 8 * (N * (R + 2)) * N ^ 3 * (N * B + 2000 * N * (N * (R + 2)) * Real.log (2 * (N * (R + 2)) / e)) /
      δ ^ 3 ≤ sc.ω.Λ)
    (hτ : sc.τ ≤ τ) (h_loc_13512 : N * ε + δ ≤ 1 / 10) (hlo_101 : 41 * N * e + δ ≤ sc.e)
    (hG : 2 * (N * (R + 2)) ≤ sc.G) (h_le_2615 : N * B + 2000 * N * (N * (R + 2)) * Real.log (2 * (N * (R + 2)) / e) ≤ sc.G) :
    w.galois_approximation_condition sc (fun α m μ => c α * a α m μ) (fun α => exists_uniform_adjoint_residual_bound (U α)) (prime_power_fiber_scaling_finset_sum Finset.univ fun α => c α • (J α).Y (U α)) := by
  obtain ⟨h_loc_21451, ⟨y, hy, h_loc_14963, _⟩, h_loc_8028⟩ :=
    w.equivariant_family_estimate_1 J ha U hU c hc hN hN1 hR hB he he1 hε hδ hΛ
  have lie_103 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hNe : 0 ≤ (N : ℝ) * e := mul_nonneg lie_103 he.le
  unfold FlatUltrafilterModel.galois_approximation_condition
  refine ⟨h_loc_21451, ⟨y, hy.mono hG h_le_2615, by linarith⟩, ?_⟩
  unfold FlatUltrafilterModel.PeriodUniformization at h_loc_8028
  refine indexed_polynomial_family_parameter_condition.hol_101.mono _ h_loc_8028 h_loc_13512 fun P _ hP E hE h_le_3157 => ?_
  unfold FlatUltrafilterModel.homogeneous_mem_span_of_degree_gt at hP
  exact (hP E hE fun α => (h_le_3157 α).trans hτ).trans (by linarith)

end FlatUltrafilterModel

end com_125
