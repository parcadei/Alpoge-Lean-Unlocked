module
public import P.OneLtAndLtPrimeOfMem_M51629
public import P.TransferPairSumEqCardSmul_M37220
public import P.FiltrationBreakpoints_M93973
public import P.LiftedFiltrationMono_M08120
public import P.TendstoCenteredValueLog_M94543

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125.Cone
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Had_100 weighted_atlas_transform

variable {p : ℕ} [Fact p.Prime]

theorem projective_combination_comp {n j : ℕ} (hj : j ≤ n) (E₁ E₂ : characteristic_locus → ZMod (p ^ n)) (v : OnePoint (ZMod p)) :
    dist_le_of_rare_residue_error p j ∘ projective_linear_combination E₁ E₂ v = projective_linear_combination (dist_le_of_rare_residue_error p j ∘ E₁) (dist_le_of_rare_residue_error p j ∘ E₂) v := by
  induction v using OnePoint.rec with
  | infty => rfl
  | coe s =>
    funext ω
    simp only [Function.comp, projective_linear_combination]
    rw [residue_reduction_add hj, reduce_prime_pow_mul hj]
    congr 2
    unfold dist_le_of_rare_residue_error
    rw [ZMod.val_natCast, ZMod.natCast_eq_natCast_iff', Nat.mod_mod_of_dvd _ (pow_dvd_pow p hj)]

theorem residue_projection_comp_cases {n j : ℕ} (E₁ E₂ : characteristic_locus → ZMod (p ^ n)) (v : OnePoint (ZMod p)) :
    dist_le_of_rare_residue_error p j ∘ projective_cases E₁ E₂ v = projective_cases (p := p) (dist_le_of_rare_residue_error p j ∘ E₁) (dist_le_of_rare_residue_error p j ∘ E₂) v := by
  induction v using OnePoint.rec with
  | infty => rfl
  | coe s => rfl

theorem scaled_window_bounds_and_support {η l : ℝ} (h_mem_156 : exists_group_factorization η l ⊆ ima_100 p) :
    Measurable ((lo η l).toNNReal • window_indicator η l) ∧ (∀ μ, ((lo η l).toNNReal • window_indicator η l) μ ≤ (lo η l).toNNReal) ∧
      ∀ μ ∉ ima_100 p, ((lo η l).toNNReal • window_indicator η l) μ = 0 := by
  refine ⟨(measurable_const.indicator measurableSet_Ioo).const_smul _, fun μ => ?_, fun μ hμ => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul, window_indicator]
    by_cases h : μ ∈ exists_group_factorization η l
    · simp [Set.indicator_of_mem h]
    · simp [Set.indicator_of_notMem h]
  · have : μ ∉ exists_group_factorization η l := fun h => hμ (h_mem_156 h)
    simp [window_indicator, Set.indicator_of_notMem this]

variable {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D) {n : ℕ} {N : Finset (OnePoint (ZMod p))}
  {E₁ E₂ : characteristic_locus → ZMod (p ^ n)}

theorem projective_weight_projection_succ {η l : ℝ} (h : PrimeLocalAnalysis.HomogeneousEliminationData p η l) (h_mem_156 : exists_group_factorization η l ⊆ ima_100 p) (L : FiltrationBreakpoints D η l) {m : ℕ}
    (hm : m < n) (hE : siegel_uniformization_1 (exi_114 E₁ E₂)) (v : OnePoint (ZMod p)) :
    projective_residue_weight S n (pri_103 (m + 1) ((lo η l).toNNReal • window_indicator η l)) (pri_103 m ((lo η l).toNNReal • window_indicator η l)) E₁ E₂ v =
      (lo η l).toNNReal • scaled_pair_sum (L.G (m + 1)) ((L.G m).up (m + 1)) (dist_le_of_rare_residue_error p (m + 1) ∘ E₁) (dist_le_of_rare_residue_error p (m + 1) ∘ E₂) v := by
  obtain ⟨hmeas, noe_100, h_mem_816⟩ := scaled_window_bounds_and_support h_mem_156
  have hU := (uniformization_projective_transform (p := p) hE v).1
  have h1 : siegel_uniformization_1 (projective_linear_combination E₁ E₂ v) := siegel_uniformization_1.exists_level_three_translate hU
  have h2 : siegel_uniformization_1 (projective_cases E₁ E₂ v) := siegel_uniformization_1.snd hU
  unfold projective_residue_weight scaled_pair_sum
  rw [projection_filtration_eq S hmeas ⟨_, noe_100⟩ hm h1, projection_filtration_eq S hmeas ⟨_, noe_100⟩ hm.le h2, tendsto_zero_of_supported h_mem_816,
    S.eisenstein_series_scale (residue_comparison_of_window_subset h_mem_156) _ hm h1, S.eisenstein_series_scale (residue_comparison_of_window_subset h_mem_156) _ hm.le h2, smul_metric_cone_box]
  congr 2
  · show S.Z (window_indicator η l) (m + 1) (dist_le_of_rare_residue_error p (m + 1) ∘ projective_linear_combination E₁ E₂ v) = _
    rw [projective_combination_comp hm, S.link η l h h_mem_156 L (m + 1) _ (by rw [← projective_combination_comp hm]; exact weighted_witt_coordinate_set_inclusion.uniform_reduce_prime_power hm h1)]
  · show S.Z (window_indicator η l) m (dist_le_of_rare_residue_error p m ∘ projective_cases E₁ E₂ v) = L.G m (dist_le_of_rare_residue_error p m ∘ projective_cases (dist_le_of_rare_residue_error p (m + 1) ∘ E₁) (dist_le_of_rare_residue_error p (m + 1) ∘ E₂) v)
    rw [S.link η l h h_mem_156 L m _ (weighted_witt_coordinate_set_inclusion.uniform_reduce_prime_power hm.le h2)]
    congr 1
    induction v using OnePoint.rec with
    | infty => funext ω; exact (residue_residue (Nat.le_succ m) hm _).symm
    | coe s => funext ω; exact (residue_residue (Nat.le_succ m) hm _).symm

end com_125.Cone
