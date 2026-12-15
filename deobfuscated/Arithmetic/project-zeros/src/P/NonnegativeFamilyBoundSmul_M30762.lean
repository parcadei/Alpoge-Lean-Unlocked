module
public import P.SignedLevelBlockLift_M87529
public import P.FieldRangeLeOfRatiosGenerate_M29038
public import P.UniformizationRowSum_M79874
public import P.UniformizationRowSum_M01645
public import P.DenMulMatrixEqOne_M29024
public import P.MulVolumeBallLeLintegralOfCircleAverag_M17602
public import P.DisjointAverageNormDistBounds_M28661
public import P.AlgebraicIndependentOfAdjoinEqTop_M62551
import P.ReduceLieEquation_M12329
import P.ExistsValuationComparisonFamily_M93186

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.PrimeMeasureTheory.PrimeIntegration.PrimeDensity_5
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Ari_102.weighted_atlas_transform Matrix ExtendedRiemannHypothesis_1.PrimeReduction_3 ExtendedRiemannHypothesis_1.PrimeMeasureTheory

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} (ι : ℕ ↪ ℕ) {Ω : Fin_101.{0} (padic_matrix_set_transform p)} {X : EquivariantPrimeFamily m Ω (pri_101 p (recursive_weight_bound U) (recursive_weight_bound U))}
  {φ : Ω.toint_102.Hom W.M.toint_102} (hφ : Fin_101.is_measure_preserving φ) {c : Fin (r + 1) → ℕ → ℝ≥0}

theorem recursive_weight_le_prime (hUI : U ⊆ ima_100 p) (μ : ℝ) : recursive_weight_bound U μ ≤ (p : ℝ≥0) := by
  unfold recursive_weight_bound
  by_cases hμ : μ ∈ U
  · rw [Set.indicator_of_mem hμ, Real.toNNReal_le_iff_le_coe, NNReal.coe_natCast]
    have h := (hUI hμ).2
    have hp : (0 : ℝ) ≤ p := Nat.cast_nonneg p
    linarith
  · simp [Set.indicator_apply, hμ]

omit [NeZero p] in
theorem nonnegative_family_bound_smul_5 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : com_125.nonnegative_function_family_bound n a) (t : ℝ≥0) : com_125.nonnegative_function_family_bound n (t • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := ha
  refine ⟨fun k => (hm k).const_smul t, ⟨t * B, fun k μ => ?_⟩, fun k μ => ?_, fun k hk => ?_⟩
  · show t • a k μ ≤ t * B
    rw [smul_eq_mul]
    exact mul_le_mul' le_rfl (hB k μ)
  · show t • a (k + 1) μ ≤ t • a k μ
    rw [smul_eq_mul, smul_eq_mul]
    exact mul_le_mul' le_rfl (hd k μ)
  · show t • a k = 0
    rw [hz k hk, _root_.smul_zero]

theorem uniform_derivation_minors_1 : siegel_uniformization_1 fun ω (α : Fin (r + 1)) => derivation_minor_term (p := p) (m := m) ι r α ω := by
  have h := uniformization_of_basis_images (ι := ι) (1 : fib_100 p m) (r + 1)
  have e : (fun ω (l : Fin (r + 1)) => exists_valuation_comparison_family ι (PrimeLocalAnalysis.exists_fraction_of_adjoin_eq (1 : fib_100 p m) l) ω) =
      fun ω α => derivation_minor_term (p := p) (m := m) ι r α ω := by
    funext ω l
    simp only [derivation_minor_term]
    rw [PrimeLinearIndependence_1.is_algebraic_of_polynomial_relation]
  rwa [e] at h

theorem signed_level_realization_apply_1 (hU : IsOpen U) (hUI : U ⊆ ima_100 p) (ok : AffineRelationSystem p (recursive_weight_bound U) lam)
    (hX : ∀ N, weighted_bound_condition N → Fin_101.map_mem_cone_of_maps_generators φ (hφ Unit) (X.ζ N) = S.blo_106 (recursive_weight_bound U) lam ι N) :
    (indexed_signed_level_realization hφ (X := X) r).up.mul_volume_ball_le_lintegral_of_circle_average = 0 ∧ (indexed_signed_level_realization hφ (X := X) r).exi_145.mul_volume_ball_le_lintegral_of_circle_average = 0 := by
  have hT : sign_order_condition_1 (m + 1) (sign_order_data r (m + 1) (recursive_weight_bound U)) := by
    intro i
    have hb : com_125.nonnegative_function_family_bound (m + 1) (com_125.Cone.pri_103 (m + 1) (recursive_weight_bound U)) :=
      com_125.Cone.projection_bound_of_measurable (measurable_real_toNNReal.indicator hU.measurableSet)
        ⟨p, recursive_weight_le_prime hUI⟩ le_rfl
    show com_125.nonnegative_function_family_bound (m + 1) ((r - (i : ℕ)) • com_125.Cone.pri_103 (m + 1) (recursive_weight_bound U))
    rw [← Nat.cast_smul_eq_nsmul ℝ≥0]
    exact nonnegative_family_bound_smul_5 hb _
  have hd : (indexed_signed_level_realization hφ (X := X) r).exi_145.mul_volume_ball_le_lintegral_of_circle_average = 0 := by
    rw [(signed_level_block_lift S ι hφ (X := X) (r := r) hU hUI ok hX).2]
    exact ((com_125.Cone.equivariant_of_nonnegative_bounds S (fun i => hT (Fin.rev i))).preserved_under_nonneg_shift _ (uniform_derivation_minors_1 ι)).mul_volume_ball_le_lintegral_of_circle_average
  refine ⟨?_, hd⟩
  have h := (indexed_signed_level_realization hφ (X := X) r).adj_100.projection_action_add_1
  linarith

theorem derivation_minor_projection_eq_zero (hU : IsOpen U) (hUI : U ⊆ ima_100 p) (hc : coefficient_level_condition (m + 1) c) :
    (theta_signed_value S (m + 1) (eq_zero_of_forall_lie_eq_zero c U) (fun ω α => derivation_minor_term ι r α ω) 1).mul_volume_ball_le_lintegral_of_circle_average = 0 := by
  have hT : sign_order_condition_1 (m + 1) (eq_zero_of_forall_lie_eq_zero c U) := by
    intro i
    refine ⟨fun k => (measurable_real_toNNReal.indicator hU.measurableSet).const_smul (c i k),
      ⟨c i 0 * p, fun k μ => ?_⟩, fun k μ => ?_, fun k hk => ?_⟩
    · show c i k • recursive_weight_bound U μ ≤ c i 0 * p
      rw [smul_eq_mul]
      exact mul_le_mul' (hc.1 i (Nat.zero_le k)) (recursive_weight_le_prime hUI μ)
    · show c i (k + 1) • recursive_weight_bound U μ ≤ c i k • recursive_weight_bound U μ
      rw [smul_eq_mul, smul_eq_mul]
      exact mul_le_mul' (hc.1 i (Nat.le_succ k)) le_rfl
    · show c i k • recursive_weight_bound U = 0
      rw [hc.2 i k hk, _root_.zero_smul]
  exact ((com_125.Cone.equivariant_of_nonnegative_bounds S hT).preserved_under_nonneg_shift _ (witt_coefficient_submodule_membership.uniformization_int_smul (uniform_derivation_minors_1 ι) _)).mul_volume_ball_le_lintegral_of_circle_average

end ExtendedRiemannHypothesis_1.PrimeMeasureTheory.PrimeIntegration.PrimeDensity_5

end
