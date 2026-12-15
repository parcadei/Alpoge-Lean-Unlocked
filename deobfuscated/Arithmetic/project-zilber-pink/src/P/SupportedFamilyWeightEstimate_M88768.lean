module
public import P.SiegelUniformizationUnitShear_M54430
import P.DistinctIndexBoundOfSupport_M54359
import P.FiltrationSumLocalMean_M91812
import P.PolynomialExpressionBoundMapOfMonomial_M47207
import P.EventFunctionalMono_M01722
import P.LieRepresentationOfAdjointGeneration_M09290

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped NNReal
namespace com_125.Field
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone weighted_atlas_transform

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : Ari_102.Pri_101.DerivationEmbeddingInvariance D)
  {n : ℕ} {T pair_indexed_matrix lo hi : ℝ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁)
  (b : Option (σ₀ ⊕ σ₁) → ℕ → ℝ → ℝ≥0) (N : Finset (OnePoint (ZMod p)))

theorem supported_family_weight_estimate (hW : pri_102) (hT : 1 ≤ T) (hn : n * Real.log p ≤ T)
    (hcard : (Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) ≤ T)
    (hb : ∀ α, nonnegative_function_family_bound n (b α)) (weight_le : ∀ α m μ, (b α m μ : ℝ) ≤ pair_indexed_matrix)
    (hsupp : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < p)
    (hint : ∀ m μ, b (some (.inr j)) m μ ≤ b none m μ ∧ b none (m + 1) μ ≤ b (some (.inr j)) m μ)
    (h_loc_20540 : OnePoint.infty ∉ N) (hk : 3 ≤ N.card)
    (weight_difference_bound : ∀ m μ, (b none m μ : ℝ) - b (some (.inr j)) m μ ≠ 0 →
      (lo ≤ μ ∧ μ ≤ hi) ∧ 2 * μ / N.card ≤ (b none m μ : ℝ) - b (some (.inr j)) m μ ∧
        (b none m μ : ℝ) - b (some (.inr j)) m μ ≤ μ)
    (hlo : 0 < lo) (hlh : lo ≤ hi) (hhi : hi ≤ pair_indexed_matrix)
    (E : Option (σ₀ ⊕ σ₁) → characteristic_locus → ZMod (p ^ n)) (hE : siegel_uniformization_1 fun ω α => E α ω) :
    dist (real_place_factor p N (projective_weighted_value (residue_pair_measure_1 S n b E none (some (.inr j)))) OnePoint.infty)
      ((N.card : ℝ≥0) • Cone.homogeneous_mem_span_of_degree_gt S n b fun ω α => E (Equiv.swap none (some (.inr j)) α) ω) ≤ 2 * pair_indexed_matrix * T := by
  have eva_108 : (none : Option (σ₀ ⊕ σ₁)) ≠ some (.inr j) := by simp
  have hxs : ∀ s : ℤ, residue_pair_measure_1 S n b E none (some (.inr j)) s = Cone.homogeneous_mem_span_of_degree_gt S n b (fun ω =>
      Function.update (fun α => E α ω) none (E none ω + (s : ZMod (p ^ n)) * E (some (.inr j)) ω)) := by
    intro s
    unfold residue_pair_measure_1 row_transvection
    congr 1
    funext ω α
    by_cases h : α = none
    · subst h; simp
    · simp [Function.update_of_ne h]
  have hac : ∀ i, ∀ μ ∈ Ari_102.Pri_101.ima_100 p, b (some (.inr j)) i μ ≤ b none i μ ∧
      b none (i + 1) μ ≤ b (some (.inr j)) i μ := fun i μ _ => hint i μ
  have hd : ∀ m, ∀ μ ∈ Ari_102.Pri_101.ima_100 p, b none m μ = b (some (.inr j)) m μ ∨
      (2 * μ / N.card ≤ (b none m μ : ℝ) - b (some (.inr j)) m μ ∧
        (b none m μ : ℝ) - b (some (.inr j)) m μ ≤ μ) := by
    intro m μ _
    by_cases h0 : (b none m μ : ℝ) - b (some (.inr j)) m μ = 0
    · exact Or.inl (NNReal.coe_injective (sub_eq_zero.1 h0))
    · exact Or.inr (weight_difference_bound m μ h0).2
  have h_loc_4672 : ∀ v ∈ N, v ≠ OnePoint.infty := fun v wed_100 h => h_loc_20540 (h ▸ wed_100)
  have int_109 : Indep (fun ω α => E α ω) (fun _ : characteristic_locus => ()) := Ari_102.PrimeLocalAnalysis.ResidueSums.indep_const_of_loc hE.1
  have hy : ∀ v ∈ N, bou_100 (fun _ : characteristic_locus => ()) ((fun _ : OnePoint (ZMod p) => (0 : W.M.F)) v) :=
    fun _ _ => Ari_102.PrimeLocalAnalysis.ProjectiveKobayashiChain.bounded_parameter_set_at_zero _
  have hL : ∀ r, real_place_factor p N (projective_weighted_value (residue_pair_measure_1 S n b E none (some (.inr j)))) r =
      real_place_factor p N (fun v => Cone.homogeneous_mem_span_of_degree_gt S n b (fun ω => Function.update
        (fun α => E α ω) none (projective_linear_combination (fun ω' => E none ω') (fun ω' => E (some (.inr j)) ω') v ω)) ⊞₂
          (fun _ : OnePoint (ZMod p) => (0 : W.M.F)) v) r := by
    intro r
    refine Ari_102.PrimeLocalAnalysis.ContinuousMeasureTheory_1.real_place_factor_congr_1 N r fun v wed_100 => ?_
    induction v using OnePoint.rec with
    | infty => exact absurd wed_100 h_loc_20540
    | coe w =>
      rw [Ari_102.MetricCone.box_zero_eq_top]
      show residue_pair_measure_1 S n b E none (some (.inr j)) (w.val : ℤ) = _
      rw [hxs]
      simp only [Int.cast_natCast]
      rfl
  set t := Cone.combined_scale_bound N.card (b none) (b (some (.inr j))) with ht
  set A' := Function.update (Function.update b none (b none - t)) (some (.inr j)) (b (some (.inr j)) + t)
    with hA'
  have hlo_133 : real_place_factor p N (projective_weighted_value (residue_pair_measure_1 S n b E none (some (.inr j)))) OnePoint.infty =
      (N.card : ℝ≥0) • Cone.homogeneous_mem_span_of_degree_gt S n A' (fun ω α => E (Equiv.swap none (some (.inr j)) α) ω) := by
    rw [hL]
    refine (Cone.ProjectiveCones.interlaced_profile_comparison S hW hb eva_108 hac hk hd h_loc_4672 hE int_109 hy).trans ?_
    rw [Ari_102.PrimeLocalAnalysis.ContinuousMeasureTheory_1.finite_point_modification_zero_1, Ari_102.MetricCone.box_zero_eq_top]
  have hA : ∀ β, nonnegative_function_family_bound n (A' β) := distinct_index_bound_of_support hW hb eva_108 hk hsupp hac hd
  have hU : siegel_uniformization_1 fun ω α => E (Equiv.swap none (some (.inr j)) α) ω :=
    Cone.ProjectiveCones.uniform_swap_coordinates hE _ _
  have key := Cone.squared_distance_eq_sum S hA hb hU
  have h_loc_20222 := distinct_index_bound_of_nonneg hW hT hn hb eva_108 hk hhi hac weight_difference_bound hlo hlh
  rw [hlo_133, Ari_102.MetricCone.dist_smul_smul, NNReal.coe_natCast]
  have hX := dist_nonneg (x := Cone.homogeneous_mem_span_of_degree_gt S n A' (fun ω α => E (Equiv.swap none (some (.inr j)) α) ω))
    (y := Cone.homogeneous_mem_span_of_degree_gt S n b (fun ω α => E (Equiv.swap none (some (.inr j)) α) ω))
  rw [← key, Real.sqrt_sq hX] at h_loc_20222
  exact h_loc_20222

end com_125.Field
