module
public import P.PolynomialSumBound_M52273
public import P.MaskedCoefficientConditionOfBounds_M59638
public import P.IsTranscendenceBasisSumElim_M90161
public import P.DisjointAverageNormDistBounds_M28661
public import P.ExistsUniformTraceBound_M27058
public import P.CompactChartDensityGluing_M69642
public import P.FiniteCoordinateSubmoduleBound_M26030
public import P.UniformizationWeightedBound_M57945
public import P.ParameterConditionOfLoc_M13953
public import P.EventuallyNormSubFderivLeSecondVariabl_M36795
public import P.BoundedParameterSetOfLoc_M68071

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace com_125.Field.Quantitative_1.ScaleStepHypotheses
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.MetricCone com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : MaskedCoefficientBounds L)

open Classical in
theorem disjoint_local_divisor_estimate {extension_set_of_finset : ℝ} {m0 : ℕ} (hL : EquivariantRadialContraction h extension_set_of_finset m0) {Γ Δ : Type} {W₀ : characteristic_locus → Γ} {Z : characteristic_locus → Δ}
    (hW : Loc W₀) (int_109 : Loc Z) (matrix_field_condition : Indep W₀ Z) (ν : h.LocalDivisorSpaces) {P₁ P₂ : Finset (PadicComplexValuation L)}
    (hdisj : Disjoint P₁ P₂) (hsupp : ν.supp = P₁ ∪ P₂) (t : PadicComplexValuation L → h.W.M.F)
    (hn : ∀ p ∈ ν.supp, ν.n p = (h.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent (t p))
    (ht : ∀ p ∈ ν.supp, mem_polar_cone_1 (t p) ∧ satisfies_masked_bounds h (t p) ∧ bou_100 W₀ (t p))
    {F' : h.W.M.F} {a ρ : ℝ≥0} (hP₂ : ∀ p ∈ P₂, t p = a • F') (h_ne_zero_224 : F'.mul_volume_ball_le_lintegral_of_circle_average = 0) (h_arg_12401 : mem_polar_cone_1 F')
    (h_arg_11431 : bou_100 W₀ F') {Λ : ℝ} (hΛ : isi_100 F' ≤ Λ)
    {y ŷ S : h.W.M.F} {R B B₁ E U κ : ℝ} (hy : h.IsRat y R B) (hyf : is_admissible_point y) (h_le_8049 : dist y ŷ ≤ E)
    (h_arg_9441 : mem_polar_cone_1 ŷ) (h_arg_5858 : ŷ.mul_volume_ball_le_lintegral_of_circle_average = 0) (h_arg_14151 : bou_100 W₀ ŷ) (hU : h.local_divisor_weight ν y ≤ U)
    (h_loc_15685 : mem_polar_cone_1 S) (hS0 : S.mul_volume_ball_le_lintegral_of_circle_average = 0) (h_loc_8328 : bou_100 Z S)
    (h_lt_1192 : ∃ S₁ : h.W.M.F, h.IsRat S₁ R B ∧ is_admissible_point S₁ ∧ dist S₁ S ≤ κ)
    (hFa : ∃ f : h.W.M.F, h.IsRat f R B₁ ∧ is_admissible_point f ∧ dist f (ρ • F') ≤ κ)
    (hR : 1 ≤ R) (hB : 0 ≤ B) (hB₁ : 0 ≤ B₁) (hE : 0 ≤ E) (hκ : 0 < κ) (h_le_1469 : κ ≤ 1) (hρ : 0 < ρ) :
    0 ≤ U + B₁ + ∑ p ∈ P₁, h.log_place_weight p * (h.exists_alg_closed_valuation_extension p).b (ŷ ⊞₂ S) (ν.n p) +
      ∑ p ∈ P₂, h.log_place_weight p * (a * (matrix_family_bilinear_form (ŷ ⊞₂ S) F' + isi_100 (ŷ ⊞₂ S) ^ 2 / (2 * ρ))) +
      100 * extension_set_of_finset ^ 3 * R * Real.log (100 * extension_set_of_finset * R * (B + B₁ + 3) / κ) ^ 2 +
      10 * extension_set_of_finset * (E + κ) * h.local_divisor_measure ν := by
  obtain ⟨g, I₀, J₀, hIJ, h_loc_17559, h_loc_19782⟩ := FiniteWeights_9.exists_reindex_disjoint_dependencies matrix_field_condition
  have h_loc_6445 : ∀ x : h.W.M.F, isi_100 (g • x) = isi_100 x := fun x => by
    unfold isi_100
    conv_lhs => rw [← pri_109 g]
    exact _root_.dist_smul g x 0
  have log_height_rat_cast_le_1 : ∀ {x : h.W.M.F} {R' B' : ℝ}, h.IsRat x R' B' →
      h.IsRat (g • x) R' B' ∧ is_admissible_point (g • x) := fun hx =>
    ⟨is_rat_smul_1 h hx g, Ext.type_a_weight_parity_condition.parameter_condition_of_loc (is_rat_smul_1 h hx g).fin⟩
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ p ∈ ν.supp, mem_polar_cone_1 (g • t p) ∧ satisfies_masked_bounds h (g • t p) ∧ bou_100 (prime_power_lift_condition_reindex g W₀) (g • t p) := by
    intro p hp
    obtain ⟨h1, ⟨x, hx, hxu⟩, h3⟩ := ht p hp
    refine ⟨h1.g g, ⟨x.move g.1, hx.move g.2, ?_⟩, h3.smul g⟩
    rw [← hxu]
    exact (smul_eq_move_of_eventual_residue_model (W := h.W) g hx).symm
  have h_loc_22287 : ∀ p ∈ P₂, g • t p = a • (g • F') := fun p hp => by
    rw [hP₂ p hp, smul_comm]
  have h_exists_142 : ∃ S₁ : h.W.M.F, h.IsRat S₁ R B ∧ is_admissible_point S₁ ∧ dist S₁ (g • S) ≤ κ := by
    obtain ⟨S₁, h1, -, h3⟩ := h_lt_1192
    exact ⟨g • S₁, (log_height_rat_cast_le_1 h1).1, (log_height_rat_cast_le_1 h1).2, by rw [_root_.dist_smul]; exact h3⟩
  have h_loc_5270 : ∃ f : h.W.M.F, h.IsRat f R B₁ ∧ is_admissible_point f ∧ dist f (ρ • (g • F')) ≤ κ := by
    obtain ⟨f, h1, -, h3⟩ := hFa
    exact ⟨g • f, (log_height_rat_cast_le_1 h1).1, (log_height_rat_cast_le_1 h1).2, by rw [← smul_comm, _root_.dist_smul]; exact h3⟩
  have key := independent_coordinate_estimate h hL (hW.prime_power_lift_condition_reindex g) (int_109.prime_power_lift_condition_reindex g) (matrix_field_condition.prime_power_lift_condition_reindex g) h_loc_17559 h_loc_19782 hIJ (modify_divisor_spaces h ν t g)
    hdisj hsupp (fun p => g • t p) (fun p _ => rfl) exists_ad_nilpotent_eigenvector_of_row_pairings h_loc_22287 ((smul_preserves_invariants g F').2.trans h_ne_zero_224) (h_arg_12401.g g)
    (h_arg_11431.smul g) ((h_loc_6445 F').trans_le hΛ) (log_height_rat_cast_le_1 hy).1 (log_height_rat_cast_le_1 hy).2 ((_root_.dist_smul g y ŷ).trans_le h_le_8049)
    (h_arg_9441.g g) ((smul_preserves_invariants g ŷ).2.trans h_arg_5858) (h_arg_14151.smul g) ((galois_local_divisor_weight h ν t hn g hy.fin).trans_le hU)
    (h_loc_15685.g g) ((smul_preserves_invariants g S).2.trans hS0) (h_loc_8328.smul g) h_exists_142 h_loc_5270 hR hB hB₁ hE hκ h_le_1469 hρ
  have e1 : ∀ p ∈ P₁, h.log_place_weight p * (h.exists_alg_closed_valuation_extension p).b (g • ŷ ⊞₂ g • S) ((modify_divisor_spaces h ν t g).n p) =
      h.log_place_weight p * (h.exists_alg_closed_valuation_extension p).b (ŷ ⊞₂ S) (ν.n p) := by
    intro p hp
    have hp' : p ∈ ν.supp := by rw [hsupp]; exact Finset.mem_union_left _ hp
    rw [← smul_box_add]
    show _ * (h.exists_alg_closed_valuation_extension p).b (g • (ŷ ⊞₂ S)) ((h.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent (g • t p)) = _
    rw [finite_coordinate_submodule_bound, hn p hp']
  have e2 : ∀ p ∈ P₂, h.log_place_weight p * (a * (matrix_family_bilinear_form (g • ŷ ⊞₂ g • S) (g • F') + isi_100 (g • ŷ ⊞₂ g • S) ^ 2 / (2 * ρ))) =
      h.log_place_weight p * (a * (matrix_family_bilinear_form (ŷ ⊞₂ S) F' + isi_100 (ŷ ⊞₂ S) ^ 2 / (2 * ρ))) := by
    intro p _
    rw [← smul_box_add, bilinear_form_smul_invariant_1, h_loc_6445]
  rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2, galois_local_divisor_measure h ν t hn g] at key
  exact key

end com_125.Field.Quantitative_1.ScaleStepHypotheses
