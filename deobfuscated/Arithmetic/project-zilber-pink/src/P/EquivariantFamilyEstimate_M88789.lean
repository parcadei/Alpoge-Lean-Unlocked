module
public import P.PeriodUniformization_M74610
public import P.FiniteWeightedFiberBound_M12591
public import P.FiniteUnionLeSum_M19182
public import P.UniformizationCoord_M01095
public import P.HomogeneousSpanEqCoreRelation_M00286
public import P.ExistsDerivationOverAlgebraicExtension_M42796

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace com_125.Field.Quantitative_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125.Field

namespace FlatUltrafilterModel
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : FlatUltrafilterModel L)

private theorem finset_sum_character_smul_distrib {X : Type} [MetricSpace X] [MetricCone X] [Had_100 X] {ι : Type} (c : ℝ≥0)
    (s : Finset ι) (u : ι → X) : c • prime_power_fiber_scaling_finset_sum s u = prime_power_fiber_scaling_finset_sum s fun i => c • u i := by
  unfold prime_power_fiber_scaling_finset_sum
  induction s.toList with
  | nil => simp
  | cons x l ih => simp only [List.map_cons, List.foldr_cons, smul_metric_cone_box, ih]

private theorem cone_smul_1 (wei_121 : com_125.FlatUltrafilterModel) (P : Nat.Primes) {n : ℕ} {a : ℕ → ℝ → ℝ≥0}
    (ha : nonnegative_function_family_bound n a) (c : ℝ≥0) {E : characteristic_locus → ZMod ((P : ℕ) ^ n)} (hE : siegel_uniformization_1 E) :
    wei_121.con_100 P n (fun m μ => c * a m μ) E = c • wei_121.con_100 P n a E := by
  unfold com_125.FlatUltrafilterModel.con_100
  split_ifs with h7
  · rw [show (fun m μ => c * a m μ) = c • a from rfl, com_125.Cone.sum_filtration_increments_smul (wei_121.sys P h7) ha c hE, Core.map_nnreal_smul]
  · exact (MetricCone.smul_zero_1 c).symm

private theorem nonnegative_family_bound_const_mul {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : nonnegative_function_family_bound n a) (c : ℝ≥0) :
    nonnegative_function_family_bound n fun m μ => c * a m μ := by
  obtain ⟨hm, ⟨B, hB⟩, hmono, hz⟩ := ha
  refine ⟨fun m => (hm m).const_mul c, ⟨c * B, fun m μ => mul_le_mul_of_nonneg_left (hB m μ) c.2⟩,
    fun m μ => mul_le_mul_of_nonneg_left (hmono m μ) c.2, fun m hnm => ?_⟩
  funext μ
  simp [hz m hnm]

private theorem nonnegative_family_bound_zero (n : ℕ) : nonnegative_function_family_bound n (0 : ℕ → ℝ → ℝ≥0) :=
  ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩

theorem projection_coloring_sum {ι : Type} (s : Finset ι) (u : ι → w.W.M.F) :
    (prime_power_fiber_scaling_finset_sum s u).mul_volume_ball_le_lintegral_of_circle_average = ∑ i ∈ s, (u i).mul_volume_ball_le_lintegral_of_circle_average := by
  have key : ∀ l : List w.W.M.F, (l.foldr (· ⊞₂ ·) 0).mul_volume_ball_le_lintegral_of_circle_average = (l.map Mri_100.mul_volume_ball_le_lintegral_of_circle_average).sum := by
    intro l
    induction l with
    | nil => simpa using Mri_100.projection_eq_zero_of_galois
    | cons x l ih => simp only [List.foldr_cons, List.map_cons, List.sum_cons, Mri_100.filtration_sum_projection, ih]
  unfold prime_power_fiber_scaling_finset_sum
  rw [key, List.map_map, Finset.sum_map_toList]
  rfl

theorem PeriodUniformization.smul {ν : Type} [Fintype ν] [DecidableEq ν] {ω : indexed_polynomial_family_parameter_condition} {n : ℕ} {ε e τ : ℝ}
    {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (ha : ∀ i, nonnegative_function_family_bound n (a i)) {V : ν → characteristic_locus → 𝓞 L} {x : w.W.M.F}
    (h : w.PeriodUniformization ω n ε e τ a V x) (c : ℝ≥0) :
    w.PeriodUniformization ω n ε (c * e) τ (fun i m μ => c * a i m μ) V (c • x) := by
  classical
  letI : DecidableEq ν := fun a b => Classical.propDecidable (a = b)
  unfold FlatUltrafilterModel.PeriodUniformization at h ⊢
  refine indexed_polynomial_family_parameter_condition.hol_101.mono _ h le_rfl fun P _ hP E hE => ?_
  have hP' := hP E hE
  have h_loc_10509 : ∀ i, siegel_uniformization_1 (E i) := (joint_iff_marginals_and_independence.1 hE.1).1
  unfold com_125.FlatUltrafilterModel.homogeneous_mem_span_of_degree_gt at hP' ⊢
  have height_bound_scaled_monomial : (prime_power_fiber_scaling_finset_sum Finset.univ fun i => w.exists_derivation_over_algebraic_extension.con_100 P n (fun m μ => c * a i m μ) (E i)) =
      c • prime_power_fiber_scaling_finset_sum Finset.univ fun i => w.exists_derivation_over_algebraic_extension.con_100 P n (a i) (E i) := by
    rw [finset_sum_character_smul_distrib]
    congr 1
    funext i
    exact cone_smul_1 w.exists_derivation_over_algebraic_extension P (ha i) c (h_loc_10509 i)
  rw [w.residue_algebra_map_mul, height_bound_scaled_monomial]
  erw [MetricCone.dist_smul_smul]
  exact mul_le_mul_of_nonneg_left hP' c.2

theorem equivariant_family_estimate_1 {ν : Type} [Fintype ν] [DecidableEq ν] {ω : indexed_polynomial_family_parameter_condition} {n : ℕ} {q : ν → ℕ}
    [∀ α, NeZero (q α)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {R B e τ ε δ : ℝ}
    (J : ∀ i : ν × (L ≃ₐ[ℚ] L), w.EquivariantApproximation ω i.2 (q i.1) n (a i) R B e τ ε) (ha : ∀ i, nonnegative_function_family_bound n (a i))
    (U : ∀ α, characteristic_locus → mem_of_coordinate_extension w.D (q α)) (hU : ∀ α, siegel_uniformization_1 (U α)) (c : ν × (L ≃ₐ[ℚ] L) → ℝ≥0) (hc : ∀ i, c i ≤ 1)
    {N : ℕ} (hN : Fintype.card (ν × (L ≃ₐ[ℚ] L)) ≤ N) (hN1 : 1 ≤ N)
    (hR : 1 ≤ R) (hB : 0 ≤ B) (he : 0 < e) (he1 : e ≤ 1) (hε : 0 ≤ ε) (hδ : 0 < δ) (hω : w.GeneratedFunctionAlgebra ω)
    (hΛ : (Fintype.card w.D : ℝ) * (8 * (N * (R + 2)) * N ^ 3 * (N * B + w.extension_set_of_finset * N * (N * (R + 2)) * Real.log (2 * (N * (R + 2)) / e))) / δ ^ 3 ≤ ω.Λ) :
    (prime_power_fiber_scaling_finset_sum Finset.univ fun i => c i • (J i).Y (U i.1)).mul_volume_ball_le_lintegral_of_circle_average = 0 ∧
    (∃ y, w.IsRat y (2 * (N * (R + 2))) (N * B + w.extension_set_of_finset * N * (N * (R + 2)) * Real.log (2 * (N * (R + 2)) / e)) ∧
      dist y (prime_power_fiber_scaling_finset_sum Finset.univ fun i => c i • (J i).Y (U i.1)) ≤ 20 * N * e ∧
      w.PeriodUniformization ω n (N * ε + δ) (41 * N * e + δ) τ (fun i m μ => c i * a i m μ) (fun α => w.conjugate_integer_family 1 (U α)) y) ∧
    w.PeriodUniformization ω n (N * ε + δ) (21 * N * e + δ) τ (fun i m μ => c i * a i m μ) (fun α => w.conjugate_integer_family 1 (U α))
      (prime_power_fiber_scaling_finset_sum Finset.univ fun i => c i • (J i).Y (U i.1)) := by
  have hs : (Finset.univ : Finset (ν × (L ≃ₐ[ℚ] L))).card ≤ N := by rw [Finset.card_univ]; exact hN
  obtain ⟨happ, hcomm⟩ := w.finite_weighted_fiber_bound Finset.univ hs hN1 (fun i => (J i).Y (U i.1)) c ω hω
    (fun i _ => FlatUltrafilterModel.EquivariantApproximation.mul_volume_ball_le_lintegral_of_circle_average w (J i) (hU i.1)) (fun i _ => (J i).approx (U i.1) (hU i.1)) (fun i _ => hc i)
    hR hB he he1 hδ rfl hΛ
  have hcard : (Fintype.card (ν × (L ≃ₐ[ℚ] L)) : ℝ) ≤ N := by exact_mod_cast hN
  have h_loc_21451 : (prime_power_fiber_scaling_finset_sum Finset.univ fun i => c i • (J i).Y (U i.1)).mul_volume_ball_le_lintegral_of_circle_average = 0 := by
    rw [w.projection_coloring_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Mri_100.residue_weight_eq_succ, FlatUltrafilterModel.EquivariantApproximation.mul_volume_ball_le_lintegral_of_circle_average w (J i) (hU i.1), mul_zero]
  have form_nonneg_of_mem : ∀ i ∈ (Finset.univ : Finset (ν × (L ≃ₐ[ℚ] L))), ω.hol_101 ε fun P => ∀ E : characteristic_locus → ZMod ((P : ℕ) ^ n),
      w.prime_power_lift_condition_1 P n τ E (fun o => exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim i.2) (U i.1 o)) →
        dist (w.dist_le_of_rare_residue_error P ((J i).Y (U i.1))) (w.exists_derivation_over_algebraic_extension.con_100 P n (a i) E) ≤ e :=
    fun i _ => (J i).names (U i.1) (hU i.1)
  have h_loc_15201 := ω.holds_outside_small_exception_finset Finset.univ (fun _ => ε) _ form_nonneg_of_mem
  have h_loc_13512 : ∑ _i : ν × (L ≃ₐ[ℚ] L), ε + δ ≤ N * ε + δ := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact add_le_add_left (mul_le_mul_of_nonneg_right hcard hε) δ
  have h_loc_8028 : w.PeriodUniformization ω n (N * ε + δ) (21 * N * e + δ) τ (fun i m μ => c i * a i m μ) (fun α => w.conjugate_integer_family 1 (U α))
      (prime_power_fiber_scaling_finset_sum Finset.univ fun i => c i • (J i).Y (U i.1)) := by
    unfold FlatUltrafilterModel.PeriodUniformization
    refine indexed_polynomial_family_parameter_condition.hol_101.mono _ (indexed_polynomial_family_parameter_condition.hol_101.eve_100 _ h_loc_15201 hcomm) h_loc_13512 fun P _ hP E hE => ?_
    obtain ⟨hn, hc'⟩ := hP
    have h_loc_10509 : ∀ i, siegel_uniformization_1 (E i) := by
      letI : DecidableEq ν := fun a b => Classical.propDecidable (a = b)
      letI : DecidableEq (L ≃ₐ[ℚ] L) := fun a b => Classical.propDecidable (a = b)
      exact (joint_iff_marginals_and_independence.1 hE.1).1
    unfold com_125.FlatUltrafilterModel.homogeneous_mem_span_of_degree_gt
    have h_loc_5629 : ∀ i, dist (c i • w.dist_le_of_rare_residue_error P ((J i).Y (U i.1)))
        (w.exists_derivation_over_algebraic_extension.con_100 P n (fun m μ => c i * a i m μ) (E i)) ≤ e := by
      intro i
      rw [cone_smul_1 w.exists_derivation_over_algebraic_extension P (ha i) (c i) (h_loc_10509 i)]
      erw [MetricCone.dist_smul_smul]
      have hpr : thi_100 (fun o => E i o ≠ w.pow_100 P n (exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim i.2) (U i.1 o))) ≤ τ := by
        have h := hE.2 i.1 i.2
        simp only [← w.conjugate_integer_family_eq_smul] at h
        exact h
      have h1 := hn i (Finset.mem_univ i) (E i) ⟨h_loc_10509 i, hpr⟩
      have h2 : (c i : ℝ) ≤ 1 := by exact_mod_cast hc i
      exact (mul_le_mul_of_nonneg_right h2 dist_nonneg).trans (by linarith)
    have hsum : ∑ i, dist (c i • w.dist_le_of_rare_residue_error P ((J i).Y (U i.1)))
        (w.exists_derivation_over_algebraic_extension.con_100 P n (fun m μ => c i * a i m μ) (E i)) ≤ N * e := by
      calc _ ≤ ∑ _i : ν × (L ≃ₐ[ℚ] L), e := Finset.sum_le_sum fun i _ => h_loc_5629 i
        _ = Fintype.card (ν × (L ≃ₐ[ℚ] L)) * e := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ ≤ N * e := mul_le_mul_of_nonneg_right hcard he.le
    calc dist (w.dist_le_of_rare_residue_error P (prime_power_fiber_scaling_finset_sum Finset.univ fun i => c i • (J i).Y (U i.1)))
          (prime_power_fiber_scaling_finset_sum Finset.univ fun i => w.exists_derivation_over_algebraic_extension.con_100 P n (fun m μ => c i * a i m μ) (E i))
        ≤ dist (w.dist_le_of_rare_residue_error P (prime_power_fiber_scaling_finset_sum Finset.univ fun i => c i • (J i).Y (U i.1)))
            (prime_power_fiber_scaling_finset_sum Finset.univ fun i => c i • w.dist_le_of_rare_residue_error P ((J i).Y (U i.1))) +
          dist (prime_power_fiber_scaling_finset_sum Finset.univ fun i => c i • w.dist_le_of_rare_residue_error P ((J i).Y (U i.1)))
            (prime_power_fiber_scaling_finset_sum Finset.univ fun i => w.exists_derivation_over_algebraic_extension.con_100 P n (fun m μ => c i * a i m μ) (E i)) :=
          dist_triangle _ _ _
      _ ≤ (20 * N * e + δ) + N * e := add_le_add hc' ((dist_finset_sum_le_sum_dist_1 _ _ _).trans hsum)
      _ = 21 * N * e + δ := by ring
  refine ⟨h_loc_21451, ?_, h_loc_8028⟩
  obtain ⟨y, hy, h_loc_14963⟩ := happ
  refine ⟨y, hy, h_loc_14963, ?_⟩
  unfold FlatUltrafilterModel.PeriodUniformization at h_loc_8028 ⊢
  refine indexed_polynomial_family_parameter_condition.hol_101.mono _ h_loc_8028 le_rfl fun P _ hP E hE => ?_
  calc dist (w.dist_le_of_rare_residue_error P y) (w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n (fun i m μ => c i * a i m μ) E)
      ≤ dist (w.dist_le_of_rare_residue_error P y) (w.dist_le_of_rare_residue_error P (prime_power_fiber_scaling_finset_sum Finset.univ fun i => c i • (J i).Y (U i.1))) +
        dist (w.dist_le_of_rare_residue_error P (prime_power_fiber_scaling_finset_sum Finset.univ fun i => c i • (J i).Y (U i.1)))
          (w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n (fun i m μ => c i * a i m μ) E) := dist_triangle _ _ _
    _ ≤ 20 * N * e + (21 * N * e + δ) := add_le_add ((w.residue_projection_nonexpansive P _ _).trans h_loc_14963) (hP E hE)
    _ = 41 * N * e + δ := by ring

theorem family_fiber_approximation {ν : Type} [Fintype ν] [DecidableEq ν] (sc : RationalUltrascale) {q : ν → ℕ}
    [∀ α, NeZero (q α)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {R B e τ ε δ : ℝ}
    (J : ∀ i : ν × (L ≃ₐ[ℚ] L), w.EquivariantApproximation sc.ω i.2 (q i.1) sc.n (a i) R B e τ ε) (ha : ∀ i, nonnegative_function_family_bound sc.n (a i))
    (U : ∀ α, characteristic_locus → mem_of_coordinate_extension w.D (q α)) (hU : ∀ α, siegel_uniformization_1 (U α)) (c : ν × (L ≃ₐ[ℚ] L) → ℝ≥0) (hc : ∀ i, c i ≤ 1)
    {N : ℕ} (hN : Fintype.card (ν × (L ≃ₐ[ℚ] L)) ≤ N) (hN1 : 1 ≤ N)
    (hR : 1 ≤ R) (hB : 0 ≤ B) (he : 0 < e) (he1 : e ≤ 1) (hε : 0 ≤ ε) (hδ : 0 < δ) (hω : w.GeneratedFunctionAlgebra sc.ω)
    (hΛ : (Fintype.card w.D : ℝ) * (8 * (N * (R + 2)) * N ^ 3 * (N * B + w.extension_set_of_finset * N * (N * (R + 2)) * Real.log (2 * (N * (R + 2)) / e))) / δ ^ 3 ≤ sc.ω.Λ)
    (hτ : sc.τ ≤ τ) (h_loc_13512 : N * ε + δ ≤ 1 / 10) (hlo_101 : 41 * N * e + δ ≤ sc.e)
    (hG : 2 * (N * (R + 2)) ≤ sc.G) (h_le_2615 : N * B + w.extension_set_of_finset * N * (N * (R + 2)) * Real.log (2 * (N * (R + 2)) / e) ≤ sc.G) :
    w.galois_approximation_condition sc (fun i m μ => c i * a i m μ) (fun α => w.conjugate_integer_family 1 (U α))
      (prime_power_fiber_scaling_finset_sum Finset.univ fun i => c i • (J i).Y (U i.1)) := by
  obtain ⟨h_loc_21451, ⟨y, hy, h_loc_14963, _⟩, h_loc_8028⟩ :=
    w.equivariant_family_estimate_1 J ha U hU c hc hN hN1 hR hB he he1 hε hδ hω hΛ
  have lie_103 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hNe : 0 ≤ (N : ℝ) * e := mul_nonneg lie_103 he.le
  unfold FlatUltrafilterModel.galois_approximation_condition
  refine ⟨h_loc_21451, ⟨y, ⟨hy.fin, hy.mean, hy.range.mono hG, hy.ht.trans h_le_2615⟩, by linarith⟩, ?_⟩
  unfold FlatUltrafilterModel.PeriodUniformization at h_loc_8028
  refine indexed_polynomial_family_parameter_condition.hol_101.mono _ h_loc_8028 h_loc_13512 fun P _ hP E hE => ?_
  unfold com_125.FlatUltrafilterModel.homogeneous_mem_span_of_degree_gt at hP
  exact (hP E ⟨hE.1, fun α τ' => (hE.2 α τ').trans hτ⟩).trans (by linarith)

open Classical in
theorem uniform_tuple_homogeneous_identity {ν : Type} [Fintype ν] (β : (L ≃ₐ[ℚ] L)) (P : Nat.Primes) (n : ℕ)
    {b : ν → ℕ → ℝ → ℝ≥0} (hb : ∀ α, nonnegative_function_family_bound n (b α)) (E : ν × (L ≃ₐ[ℚ] L) → characteristic_locus → ZMod ((P : ℕ) ^ n))
    (hE : siegel_uniformization_1 fun o i => E i o) :
    w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n (galois_weight_extension β b) E = prime_power_fiber_scaling_finset_sum Finset.univ fun α => w.exists_derivation_over_algebraic_extension.con_100 P n (b α) (E (α, β)) := by
  unfold com_125.FlatUltrafilterModel.homogeneous_mem_span_of_degree_gt
  have hst : ∀ i, nonnegative_function_family_bound n (galois_weight_extension β b i) := by
    intro i
    unfold galois_weight_extension
    split_ifs
    · exact hb _
    · exact nonnegative_family_bound_zero n
  rw [← w.exists_derivation_over_algebraic_extension.uniformization_of_coordinate_family P n (galois_weight_extension β b) hst E hE Finset.univ (fun α => (α, β))
    (fun i _ j _ h => (Prod.ext_iff.1 h).1)
    (fun i hi => by
      unfold galois_weight_extension
      rw [if_neg]
      intro h'
      exact hi i.1 (Finset.mem_univ _) (Prod.ext rfl h'.symm))]
  simp [galois_weight_extension]

theorem family_equivariant_approximation {ν : Type} [Fintype ν] [DecidableEq ν] {ω : indexed_polynomial_family_parameter_condition} {n : ℕ} {q : ν → ℕ}
    [∀ α, NeZero (q α)] {β : (L ≃ₐ[ℚ] L)} {a : ν → ℕ → ℝ → ℝ≥0} {R B e τ ε δ : ℝ}
    (J : ∀ α, w.EquivariantApproximation ω β (q α) n (a α) R B e τ ε) (ha : ∀ α, nonnegative_function_family_bound n (a α))
    (U : ∀ α, characteristic_locus → mem_of_coordinate_extension w.D (q α)) (hU : ∀ α, siegel_uniformization_1 (U α)) (c : ν → ℝ≥0) (hc : ∀ α, c α ≤ 1)
    {N : ℕ} (hN : Fintype.card ν ≤ N) (hN1 : 1 ≤ N)
    (hR : 1 ≤ R) (hB : 0 ≤ B) (he : 0 < e) (he1 : e ≤ 1) (hε : 0 ≤ ε) (hδ : 0 < δ) (hω : w.GeneratedFunctionAlgebra ω)
    (hΛ : (Fintype.card w.D : ℝ) * (8 * (N * (R + 2)) * N ^ 3 * (N * B + w.extension_set_of_finset * N * (N * (R + 2)) * Real.log (2 * (N * (R + 2)) / e))) / δ ^ 3 ≤ ω.Λ) :
    (prime_power_fiber_scaling_finset_sum Finset.univ fun α => c α • (J α).Y (U α)).mul_volume_ball_le_lintegral_of_circle_average = 0 ∧
    (∃ y, w.IsRat y (2 * (N * (R + 2))) (N * B + w.extension_set_of_finset * N * (N * (R + 2)) * Real.log (2 * (N * (R + 2)) / e)) ∧
      dist y (prime_power_fiber_scaling_finset_sum Finset.univ fun α => c α • (J α).Y (U α)) ≤ 20 * N * e ∧
      w.PeriodUniformization ω n (N * ε + δ) (41 * N * e + δ) τ (galois_weight_extension β fun α m μ => c α * a α m μ) (fun α => w.conjugate_integer_family 1 (U α)) y) ∧
    w.PeriodUniformization ω n (N * ε + δ) (21 * N * e + δ) τ (galois_weight_extension β fun α m μ => c α * a α m μ) (fun α => w.conjugate_integer_family 1 (U α))
      (prime_power_fiber_scaling_finset_sum Finset.univ fun α => c α • (J α).Y (U α)) := by
  classical
  letI : DecidableEq ν := fun a b => Classical.propDecidable (a = b)
  have hs : (Finset.univ : Finset ν).card ≤ N := by rw [Finset.card_univ]; exact hN
  obtain ⟨happ, hcomm⟩ := w.finite_weighted_fiber_bound Finset.univ hs hN1 (fun α => (J α).Y (U α)) c ω hω
    (fun α _ => FlatUltrafilterModel.EquivariantApproximation.mul_volume_ball_le_lintegral_of_circle_average w (J α) (hU α)) (fun α _ => (J α).approx (U α) (hU α)) (fun α _ => hc α)
    hR hB he he1 hδ rfl hΛ
  have hcard : (Fintype.card ν : ℝ) ≤ N := by exact_mod_cast hN
  have h_loc_21451 : (prime_power_fiber_scaling_finset_sum Finset.univ fun α => c α • (J α).Y (U α)).mul_volume_ball_le_lintegral_of_circle_average = 0 := by
    rw [w.projection_coloring_sum]
    refine Finset.sum_eq_zero fun α _ => ?_
    rw [Mri_100.residue_weight_eq_succ, FlatUltrafilterModel.EquivariantApproximation.mul_volume_ball_le_lintegral_of_circle_average w (J α) (hU α), mul_zero]
  have h_loc_15201 := ω.holds_outside_small_exception_finset Finset.univ (fun _ => ε)
    (fun α P => ∀ E : characteristic_locus → ZMod ((P : ℕ) ^ n), w.prime_power_lift_condition_1 P n τ E (fun o => exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim β) (U α o)) →
      dist (w.dist_le_of_rare_residue_error P ((J α).Y (U α))) (w.exists_derivation_over_algebraic_extension.con_100 P n (a α) E) ≤ e)
    (fun α _ => (J α).names (U α) (hU α))
  have h_loc_13512 : ∑ _α : ν, ε + δ ≤ N * ε + δ := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have := mul_le_mul_of_nonneg_right hcard hε
    linarith
  have h_loc_8028 : w.PeriodUniformization ω n (N * ε + δ) (21 * N * e + δ) τ (galois_weight_extension β fun α m μ => c α * a α m μ)
      (fun α => w.conjugate_integer_family 1 (U α)) (prime_power_fiber_scaling_finset_sum Finset.univ fun α => c α • (J α).Y (U α)) := by
    unfold FlatUltrafilterModel.PeriodUniformization
    refine indexed_polynomial_family_parameter_condition.hol_101.mono _ (indexed_polynomial_family_parameter_condition.hol_101.eve_100 _ h_loc_15201 hcomm) h_loc_13512 fun P _ hP E hE => ?_
    obtain ⟨hn, hc'⟩ := hP
    have h_loc_10509 : ∀ i, siegel_uniformization_1 (E i) := (joint_iff_marginals_and_independence.1 hE.1).1
    rw [w.uniform_tuple_homogeneous_identity β P n (fun α => nonnegative_family_bound_const_mul (ha α) (c α)) E hE.1]
    have h_loc_5629 : ∀ α, dist (c α • w.dist_le_of_rare_residue_error P ((J α).Y (U α)))
        (w.exists_derivation_over_algebraic_extension.con_100 P n (fun m μ => c α * a α m μ) (E (α, β))) ≤ e := by
      intro α
      rw [cone_smul_1 w.exists_derivation_over_algebraic_extension P (ha α) (c α) (h_loc_10509 (α, β))]
      erw [MetricCone.dist_smul_smul]
      have hpr : thi_100 (fun o => E (α, β) o ≠ w.pow_100 P n (exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim β) (U α o))) ≤ τ := by
        have h := hE.2 α β
        simp only [← w.conjugate_integer_family_eq_smul] at h
        exact h
      have h1 := hn α (Finset.mem_univ α) (E (α, β)) ⟨h_loc_10509 (α, β), hpr⟩
      have h2 : (c α : ℝ) ≤ 1 := by exact_mod_cast hc α
      exact (mul_le_mul_of_nonneg_right h2 dist_nonneg).trans (by linarith)
    have hsum : ∑ α, dist (c α • w.dist_le_of_rare_residue_error P ((J α).Y (U α)))
        (w.exists_derivation_over_algebraic_extension.con_100 P n (fun m μ => c α * a α m μ) (E (α, β))) ≤ N * e := by
      calc _ ≤ ∑ _α : ν, e := Finset.sum_le_sum fun α _ => h_loc_5629 α
        _ = Fintype.card ν * e := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ ≤ N * e := mul_le_mul_of_nonneg_right hcard he.le
    calc dist (w.dist_le_of_rare_residue_error P (prime_power_fiber_scaling_finset_sum Finset.univ fun α => c α • (J α).Y (U α)))
          (prime_power_fiber_scaling_finset_sum Finset.univ fun α => w.exists_derivation_over_algebraic_extension.con_100 P n (fun m μ => c α * a α m μ) (E (α, β)))
        ≤ dist (w.dist_le_of_rare_residue_error P (prime_power_fiber_scaling_finset_sum Finset.univ fun α => c α • (J α).Y (U α)))
            (prime_power_fiber_scaling_finset_sum Finset.univ fun α => c α • w.dist_le_of_rare_residue_error P ((J α).Y (U α))) +
          dist (prime_power_fiber_scaling_finset_sum Finset.univ fun α => c α • w.dist_le_of_rare_residue_error P ((J α).Y (U α)))
            (prime_power_fiber_scaling_finset_sum Finset.univ fun α => w.exists_derivation_over_algebraic_extension.con_100 P n (fun m μ => c α * a α m μ) (E (α, β))) :=
          dist_triangle _ _ _
      _ ≤ (20 * N * e + δ) + N * e := add_le_add hc' ((dist_finset_sum_le_sum_dist_1 _ _ _).trans hsum)
      _ = 21 * N * e + δ := by ring
  refine ⟨h_loc_21451, ?_, h_loc_8028⟩
  obtain ⟨y, hy, h_loc_14963⟩ := happ
  refine ⟨y, hy, h_loc_14963, ?_⟩
  unfold FlatUltrafilterModel.PeriodUniformization at h_loc_8028 ⊢
  refine indexed_polynomial_family_parameter_condition.hol_101.mono _ h_loc_8028 le_rfl fun P _ hP E hE => ?_
  calc dist (w.dist_le_of_rare_residue_error P y) (w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n (galois_weight_extension β fun α m μ => c α * a α m μ) E)
      ≤ dist (w.dist_le_of_rare_residue_error P y) (w.dist_le_of_rare_residue_error P (prime_power_fiber_scaling_finset_sum Finset.univ fun α => c α • (J α).Y (U α))) +
        dist (w.dist_le_of_rare_residue_error P (prime_power_fiber_scaling_finset_sum Finset.univ fun α => c α • (J α).Y (U α)))
          (w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n (galois_weight_extension β fun α m μ => c α * a α m μ) E) := dist_triangle _ _ _
    _ ≤ 20 * N * e + (21 * N * e + δ) := add_le_add ((w.residue_projection_nonexpansive P _ _).trans h_loc_14963) (hP E hE)
    _ = 41 * N * e + δ := by ring

theorem equivariant_approximation_bound_2 {ν : Type} [Fintype ν] [DecidableEq ν] (sc : RationalUltrascale) {q : ν → ℕ}
    [∀ α, NeZero (q α)] {β : (L ≃ₐ[ℚ] L)} {a : ν → ℕ → ℝ → ℝ≥0} {R B e τ ε δ : ℝ}
    (J : ∀ α, w.EquivariantApproximation sc.ω β (q α) sc.n (a α) R B e τ ε) (ha : ∀ α, nonnegative_function_family_bound sc.n (a α))
    (U : ∀ α, characteristic_locus → mem_of_coordinate_extension w.D (q α)) (hU : ∀ α, siegel_uniformization_1 (U α)) (c : ν → ℝ≥0) (hc : ∀ α, c α ≤ 1)
    {N : ℕ} (hN : Fintype.card ν ≤ N) (hN1 : 1 ≤ N)
    (hR : 1 ≤ R) (hB : 0 ≤ B) (he : 0 < e) (he1 : e ≤ 1) (hε : 0 ≤ ε) (hδ : 0 < δ) (hω : w.GeneratedFunctionAlgebra sc.ω)
    (hΛ : (Fintype.card w.D : ℝ) * (8 * (N * (R + 2)) * N ^ 3 * (N * B + w.extension_set_of_finset * N * (N * (R + 2)) * Real.log (2 * (N * (R + 2)) / e))) / δ ^ 3 ≤ sc.ω.Λ)
    (hτ : sc.τ ≤ τ) (h_loc_13512 : N * ε + δ ≤ 1 / 10) (hlo_101 : 41 * N * e + δ ≤ sc.e)
    (hG : 2 * (N * (R + 2)) ≤ sc.G) (h_le_2615 : N * B + w.extension_set_of_finset * N * (N * (R + 2)) * Real.log (2 * (N * (R + 2)) / e) ≤ sc.G) :
    w.galois_approximation_condition sc (galois_weight_extension β fun α m μ => c α * a α m μ) (fun α => w.conjugate_integer_family 1 (U α))
      (prime_power_fiber_scaling_finset_sum Finset.univ fun α => c α • (J α).Y (U α)) := by
  obtain ⟨h_loc_21451, ⟨y, hy, h_loc_14963, _⟩, h_loc_8028⟩ :=
    w.family_equivariant_approximation J ha U hU c hc hN hN1 hR hB he he1 hε hδ hω hΛ (τ := τ)
  have lie_103 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hNe : 0 ≤ (N : ℝ) * e := mul_nonneg lie_103 he.le
  unfold FlatUltrafilterModel.galois_approximation_condition
  refine ⟨h_loc_21451, ⟨y, ⟨hy.fin, hy.mean, hy.range.mono hG, hy.ht.trans h_le_2615⟩, by linarith⟩, ?_⟩
  unfold FlatUltrafilterModel.PeriodUniformization at h_loc_8028
  refine indexed_polynomial_family_parameter_condition.hol_101.mono _ h_loc_8028 h_loc_13512 fun P _ hP E hE => ?_
  unfold com_125.FlatUltrafilterModel.homogeneous_mem_span_of_degree_gt at hP
  exact (hP E ⟨hE.1, fun α τ' => (hE.2 α τ').trans hτ⟩).trans (by linarith)

end FlatUltrafilterModel

end com_125.Field.Quantitative_1

