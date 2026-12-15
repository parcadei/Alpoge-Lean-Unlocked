module
public import P.PolynomialSumBound_M52273
public import P.MaskedCoefficientConditionOfBounds_M59638
public import P.IsTranscendenceBasisSumElim_M90161
public import P.DisjointAverageNormDistBounds_M28661
public import P.ExistsUniformTraceBound_M27058
public import P.CompactChartDensityGluing_M69642
public import P.BilinearFormLeSelfPairing_M46228
public import P.ExistsIndexOfDistinctCoordinates_M85538
public import P.ExistsFinitePrimeApproximation_M74387
public import P.LocalDivisorWeightNonneg_M14591
public import P.ValueDirectSumGeLogCard_M72700
public import P.LogCoveringBound_M33588
public import P.EmbeddingComparisonOfLocalBounds_M73990
public import P.ExistsSupportedHeightApproximation_M68618
public import P.ExistsMaximalIdealOfValuation_M25131
public import P.ProjMem_M64211
public import P.MatrixFamilyPairingComm_M10674
public import P.FiltrationSumProjection_M65838
public import P.ScaleRadiusOneIff_M73340

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace com_125.Field.Quantitative_1.ScaleStepHypotheses
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.MetricCone com_125.Field

namespace ArithmeticGaloisAction
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : MaskedCoefficientBounds L)

theorem scale_radius_mono_1 {𝔏 : Type} [CompleteValuedLattice 𝔏] {y : Mri_100 𝔏} {δ R S : ℝ} (hy : scale_radius_condition_1 y δ R) (hRS : R ≤ S) :
    scale_radius_condition_1 y δ S := by
  obtain ⟨h1, h2, h3⟩ := hy
  refine ⟨h1, top_unique ?_, fun a ha => h3 a (lt_of_le_of_lt hRS ha)⟩
  rw [← h2]
  exact y.anti (neg_le_neg hRS)

theorem log_place_weight_nonneg (p : PadicComplexValuation L) : 0 ≤ h.log_place_weight p :=
  div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)

theorem projector_norm_le_add_dist {u v : h.W.M.F} (wed_100 : mem_polar_cone_1 v) : isi_100 (exi_148 u) ≤ dist u v := by
  have hl := (Had_100.lipschitz_with_proj ((isc_100 (X := h.W.M.F)).1.clo_100 (isc_100 (X := h.W.M.F)).2)).dist_le_mul u v
  have h0 : exi_148 v = 0 := (mem_polar_cone_iff_pairing_eq_zero v).mp wed_100
  unfold isi_100
  rw [← h0]
  simpa [exi_148] using hl

theorem uniformization_weighted_bound (x y : h.W.M.F) : isi_100 (x ⊞₂ y) ≤ isi_100 x + isi_100 y := by
  have := dist_translate_scaled_sum x y (0 : h.W.M.F) 0
  simpa only [isi_100, box_zero_eq_top] using this

open Classical in
theorem prime_matrix_vanishing (ν : h.LocalDivisorSpaces) (s : Finset (PadicComplexValuation L)) (u u' : h.W.M.F) {D : ℝ} (hD : dist u u' ≤ D) :
    ∑ p ∈ s, h.log_place_weight p * (h.exists_alg_closed_valuation_extension p).b u (ν.n p) ≤
      ∑ p ∈ s, h.log_place_weight p * (h.exists_alg_closed_valuation_extension p).b u' (ν.n p) + D * ∑ p ∈ s, h.log_place_weight p * dist (ν.n p) ProjectiveKobayashiChain.o := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun p _ => ?_
  have h1 := le_abs_self ((h.exists_alg_closed_valuation_extension p).b u (ν.n p) - (h.exists_alg_closed_valuation_extension p).b u' (ν.n p))
  have h2 := abs_pairing_sub_le_dist_mul_dist h p u u' (ν.compact_chart_density_gluing p)
  have h3 : dist u u' * dist (ν.n p) ProjectiveKobayashiChain.o ≤ D * dist (ν.n p) ProjectiveKobayashiChain.o :=
    mul_le_mul_of_nonneg_right hD dist_nonneg
  have h4 : (h.exists_alg_closed_valuation_extension p).b u (ν.n p) ≤ (h.exists_alg_closed_valuation_extension p).b u' (ν.n p) + D * dist (ν.n p) ProjectiveKobayashiChain.o := by linarith
  calc h.log_place_weight p * (h.exists_alg_closed_valuation_extension p).b u (ν.n p)
      ≤ h.log_place_weight p * ((h.exists_alg_closed_valuation_extension p).b u' (ν.n p) + D * dist (ν.n p) ProjectiveKobayashiChain.o) :=
        mul_le_mul_of_nonneg_left h4 (log_place_weight_nonneg h p)
    _ = h.log_place_weight p * (h.exists_alg_closed_valuation_extension p).b u' (ν.n p) + D * (h.log_place_weight p * dist (ν.n p) ProjectiveKobayashiChain.o) := by ring

end ArithmeticGaloisAction

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : MaskedCoefficientBounds L)

set_option maxHeartbeats 800000 in
open Classical in
theorem independent_coordinate_estimate {extension_set_of_finset : ℝ} {m0 : ℕ} (hL : EquivariantRadialContraction h extension_set_of_finset m0) {Γ Δ : Type} {W₀ : characteristic_locus → Γ} {Z : characteristic_locus → Δ}
    (hW : Loc W₀) (int_109 : Loc Z) (matrix_field_condition : Indep W₀ Z) {I₀ J₀ : Finset prime_measure_index}
    (h_loc_17559 : DependsOn W₀ (I₀ : Set prime_measure_index)) (h_loc_19782 : DependsOn Z (J₀ : Set prime_measure_index)) (hIJ : Disjoint I₀ J₀) (ν : h.LocalDivisorSpaces) {P₁ P₂ : Finset (PadicComplexValuation L)}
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
  obtain ⟨S₁, hS₁, h_arg_1850, h_loc_16387⟩ := h_lt_1192
  obtain ⟨f, hf, hff, h_inj_66⟩ := hFa
  have hc : 100 ≤ extension_set_of_finset := hL.hundred
  have hc0 : 0 ≤ extension_set_of_finset := by linarith
  obtain ⟨δ, h_arg_13908⟩ : ∃ δ : ℝ, δ = κ / (10 * (B + B₁ + 3)) := ⟨_, rfl⟩
  have hX : 0 < 10 * (B + B₁ + 3) := by linarith
  have hδ : 0 < δ := h_arg_13908 ▸ div_pos hκ hX
  have h_loc_2592 : δ * (10 * (B + B₁ + 3)) = κ := by rw [h_arg_13908]; field_simp
  have h_loc_10344 : 30 * δ ≤ κ := by nlinarith
  have hδ1 : δ ≤ 1 := by linarith
  have h_loc_22406 : δ ≤ κ / (B + 3) := by rw [le_div_iff₀ (by linarith)]; nlinarith
  have h_mem_695 : 6 * δ ≤ κ / (B + 3) := by rw [le_div_iff₀ (by linarith)]; nlinarith
  have hcR : R ≤ extension_set_of_finset * R := by nlinarith
  obtain ⟨g, g', I, J, hIJ', h_mem_530, h_lt_599, h_loc_6290, hIf, h_loc_8545⟩ := exists_index_of_distinct_coordinates h h_loc_17559 h_loc_19782 hIJ hyf hff h_arg_1850
  have hy' := is_rat_smul_1 h hy g
  have hf' := is_rat_smul_1 h hf g
  have h_loc_14959 := is_rat_smul_1 h hS₁ g'
  obtain ⟨y₁, real_coordinate_matrix_1, h_le_8109, exists_map_of_commuting_action, my, h_arg_6105, filtered_coefficient_height_estimate, exists_gl_of_dyadic_inverse, -, h_arg_14553⟩ := exists_finite_prime_approximation h hL (I₀ := J) hy' h_loc_6290 hδ hδ1 hR
  obtain ⟨f₁, lift_period_matrix, h_ne_zero_1153, admissible_weight_valuation_bound_1, matrix_coordinate_polynomial_of_nondegenerate, h_arg_7229, pf, transfer_definable_iff_from_distinguished_model, htf, -⟩ := exists_finite_prime_approximation h hL (I₀ := J) hf' hIf hδ hδ1 hR
  obtain ⟨S₀, h_arg_11902, h_arg_522, h_arg_7420, h_arg_7089, h_arg_11359⟩ :=
    GaloisSubobject.exists_supported_height_approximation h.toExt (R' := R + 2) hδ h_loc_14959.fin h_loc_14959.range (by linarith) h_loc_8545
  have h_loc_8792 : Disjoint (I ∪ real_coordinate_matrix_1 ∪ lift_period_matrix) J :=
    Finset.disjoint_union_left.2 ⟨Finset.disjoint_union_left.2 ⟨hIJ', h_le_8109⟩, h_ne_zero_1153⟩
  obtain ⟨Adj_101, h_arg_12438, h_arg_9508, ⟨invariant_pair_approx, h_arg_4660, h_loc_16190⟩, h_arg_3725, -, h_le_7055⟩ :=
    hL.finset_log_condition S₀ (2 * extension_set_of_finset * R + 4) B κ δ J (I ∪ real_coordinate_matrix_1 ∪ lift_period_matrix) h_arg_11902 (ArithmeticGaloisAction.scale_radius_mono_1 h_arg_522 (by linarith))
      h_arg_7420 (h_arg_7089.trans h_loc_14959.ht) h_loc_8792 (by linarith) hB hκ h_le_1469 hδ h_loc_22406
  have h_loc_7867 : supported_on_variables (I ∪ real_coordinate_matrix_1 ∪ lift_period_matrix) y₁ :=
    h_arg_6105.mono (by intro a ha; simp only [Finset.mem_union] at ha ⊢; tauto)
  have h_loc_6842 : supported_on_variables (I ∪ real_coordinate_matrix_1 ∪ lift_period_matrix) f₁ :=
    h_arg_7229.mono (by intro a ha; simp only [Finset.mem_union] at ha ⊢; tauto)
  have hxI : supported_on_variables (I ∪ real_coordinate_matrix_1 ∪ lift_period_matrix) (y₁ ⊞₂ f₁) := (supported_box_cone_and_closed _).1.box _ h_loc_7867 _ h_loc_6842
  have fx : h.type_a_weight_parity_condition (y₁ ⊞₂ f₁) := h.toExt.estimate_add_pairing_le exists_map_of_commuting_action admissible_weight_valuation_bound_1
  have homogeneous_relation_matrix : scale_radius_condition_1 (y₁ ⊞₂ f₁) δ (2 * extension_set_of_finset * R + 4) := by
    have := scale_radius_condition_1.box hδ my matrix_coordinate_polynomial_of_nondegenerate
    rwa [show extension_set_of_finset * R + 2 + (extension_set_of_finset * R + 2) = 2 * extension_set_of_finset * R + 4 by ring] at this
  have base_bound_of_witness : isi_100 (exi_148 (y₁ ⊞₂ f₁)) ≤ κ / (B + 3) := by
    rw [(h.toExt.kernel_projector_properties y₁ f₁ 0 1).2.1]
    linarith [ArithmeticGaloisAction.uniformization_weighted_bound h (exi_148 y₁) (exi_148 f₁)]
  have h_loc_6737 := h_le_7055 (y₁ ⊞₂ f₁) fx homogeneous_relation_matrix hxI base_bound_of_witness
  have height_bound_prod : (Adj_101 ⊞₂ y₁) ⊞₂ f₁ = Adj_101 ⊞₂ (y₁ ⊞₂ f₁) := by
    have h0 : supported_on_variables invariant_pair_approx (0 : h.W.M.F) := fun g _ _ _ => pri_109 g
    have := (h.toExt.embedding_comparison_of_local_bounds invariant_pair_approx (I ∪ real_coordinate_matrix_1 ∪ lift_period_matrix) h_loc_16190 Adj_101 0 y₁ f₁ h_arg_4660 h0 h_loc_7867 h_loc_6842).1
    simpa only [zero_box_add_1, box_zero_eq_top] using this
  have hchain := value_direct_sum_ge_log_card h hL ν hdisj hsupp
    (m := extension_set_of_finset + extension_set_of_finset * (2 * extension_set_of_finset * R + 4) * Real.log (2 * (2 * extension_set_of_finset * R + 4) / δ) ^ 2)
    (R₁ := 4 * extension_set_of_finset * R + 10) hδ (by linarith) h_arg_12438 exists_map_of_commuting_action admissible_weight_valuation_bound_1 (h.toExt.estimate_add_pairing_le h_arg_12438 exists_map_of_commuting_action)
    (ArithmeticGaloisAction.scale_radius_mono_1 h_arg_9508 (by linarith)) (ArithmeticGaloisAction.scale_radius_mono_1 my (by linarith))
    (ArithmeticGaloisAction.scale_radius_mono_1 matrix_coordinate_polynomial_of_nondegenerate (by linarith))
    (ArithmeticGaloisAction.scale_radius_mono_1 (scale_radius_condition_1.box hδ h_arg_9508 my) (by linarith)) (by rw [height_bound_prod]; linarith)
  have h_loc_3976 : g • ŷ = ŷ := h_arg_14151 g h_mem_530
  have h_le_396 : g' • S = S := h_loc_8328 g' h_lt_599
  have constantH_1 : g • (ρ • F') = ρ • F' := by rw [smul_comm, h_arg_11431 g h_mem_530]
  have h_le_6865 : isi_100 (exi_148 y) ≤ E := (ArithmeticGaloisAction.projector_norm_le_add_dist h h_arg_9441).trans h_le_8049
  have h_le_4117 : isi_100 (exi_148 (g • y)) ≤ E := by rw [(kernel_projector_smul g y).1]; exact h_le_6865
  have h_le_7320 : mem_polar_cone_1 (ρ • F') := h_arg_12401.smul ρ
  have small_conjugates_bound : isi_100 (exi_148 f) ≤ κ := (ArithmeticGaloisAction.projector_norm_le_add_dist h h_le_7320).trans h_inj_66
  have h_le_3918 : isi_100 (exi_148 (g • f)) ≤ κ := by rw [(kernel_projector_smul g f).1]; exact small_conjugates_bound
  have h_le_4536 : dist Adj_101 S ≤ 2 * κ + 2 * δ := by
    have e : dist (g' • S₁) S = dist S₁ S := by
      calc dist (g' • S₁) S = dist (g' • S₁) (g' • S) := by rw [h_le_396]
        _ = dist S₁ S := dist_smul _ _ _
    linarith [dist_triangle Adj_101 S₀ S, dist_triangle S₀ (g' • S₁) S]
  have h_le_7465 : dist y₁ ŷ ≤ (extension_set_of_finset + 1) * E + 3 * δ := by
    have e : dist (g • y) ŷ = dist y ŷ := by
      calc dist (g • y) ŷ = dist (g • y) (g • ŷ) := by rw [h_loc_3976]
        _ = dist y ŷ := dist_smul _ _ _
    linarith [dist_triangle y₁ (g • y) ŷ, mul_le_mul_of_nonneg_left h_le_4117 hc0]
  have h_le_6085 : dist f₁ (ρ • F') ≤ (extension_set_of_finset + 1) * κ + 3 * δ := by
    have e : dist (g • f) (ρ • F') = dist f (ρ • F') := by
      calc dist (g • f) (ρ • F') = dist (g • f) (g • (ρ • F')) := by rw [constantH_1]
        _ = dist f (ρ • F') := dist_smul _ _ _
    linarith [dist_triangle f₁ (g • f) (ρ • F'), mul_le_mul_of_nonneg_left h_le_3918 hc0]
  have h_le_3903 : dist (Adj_101 ⊞₂ y₁) (ŷ ⊞₂ S) ≤ (2 * κ + 2 * δ) + ((extension_set_of_finset + 1) * E + 3 * δ) := by
    rw [binary_sum_comm ŷ S]; linarith [dist_translate_scaled_sum Adj_101 y₁ S ŷ]
  have h_le_832 : dist ((Adj_101 ⊞₂ y₁) ⊞₂ f₁) ((ŷ ⊞₂ S) ⊞₂ ρ • F') ≤
      ((2 * κ + 2 * δ) + ((extension_set_of_finset + 1) * E + 3 * δ)) + ((extension_set_of_finset + 1) * κ + 3 * δ) := by
    linarith [dist_translate_scaled_sum (Adj_101 ⊞₂ y₁) f₁ (ŷ ⊞₂ S) (ρ • F')]
  have adj_101 : 0 ≤ h.local_divisor_measure ν := local_divisor_weight_nonneg h ν
  have hT : h.local_divisor_measure ν = (∑ p ∈ P₁, h.log_place_weight p * dist (ν.n p) ProjectiveKobayashiChain.o) +
      ∑ p ∈ P₂, h.log_place_weight p * dist (ν.n p) ProjectiveKobayashiChain.o := by
    rw [MaskedCoefficientBounds.local_divisor_measure, hsupp, Finset.sum_union hdisj]
  have h_lt_1038 : 0 ≤ ∑ p ∈ P₁, h.log_place_weight p * dist (ν.n p) ProjectiveKobayashiChain.o :=
    Finset.sum_nonneg fun p _ => mul_nonneg (ArithmeticGaloisAction.log_place_weight_nonneg h p) dist_nonneg
  have h_loc_17591 : 0 ≤ ∑ p ∈ P₂, h.log_place_weight p * dist (ν.n p) ProjectiveKobayashiChain.o :=
    Finset.sum_nonneg fun p _ => mul_nonneg (ArithmeticGaloisAction.log_place_weight_nonneg h p) dist_nonneg
  have con_105 : h.local_divisor_weight ν (g • y) = h.local_divisor_weight ν y :=
    local_divisor_weight_smul h ν t hn g (fun p hp => (ht p hp).2.2 g h_mem_530) hy.fin
  have h_le_716 : h.local_divisor_weight ν y₁ ≤ U + extension_set_of_finset * R * Real.log (2 * R / δ) + (extension_set_of_finset * E + 3 * δ) * h.local_divisor_measure ν := by
    have h1 := h_arg_14553 ν
    have h2 : (extension_set_of_finset * isi_100 (exi_148 (g • y)) + 3 * δ) * h.local_divisor_measure ν ≤ (extension_set_of_finset * E + 3 * δ) * h.local_divisor_measure ν :=
      mul_le_mul_of_nonneg_right (by linarith [mul_le_mul_of_nonneg_left h_le_4117 hc0]) adj_101
    linarith
  have h_le_3715 : 0 ≤ polynomial_sum_bound ν S := by
    unfold polynomial_sum_bound
    refine Finset.sum_nonneg fun p hp => mul_nonneg (ArithmeticGaloisAction.log_place_weight_nonneg h p) ?_
    rw [hn p hp]
    exact local_masked_estimate h hW int_109 matrix_field_condition h_loc_15685 h_loc_8328 (ht p hp).1 (ht p hp).2.2 (ht p hp).2.1 p
  have h_le_4245 : polynomial_sum_bound ν S - (2 * κ + 2 * δ) * h.local_divisor_measure ν ≤ polynomial_sum_bound ν Adj_101 := by
    have h1 := polynomial_sum_lipschitz h ν Adj_101 S
    have h2 := neg_abs_le (polynomial_sum_bound ν Adj_101 - polynomial_sum_bound ν S)
    have h3 : dist Adj_101 S * h.local_divisor_measure ν ≤ (2 * κ + 2 * δ) * h.local_divisor_measure ν :=
      mul_le_mul_of_nonneg_right h_le_4536 adj_101
    linarith
  have hP1 := ArithmeticGaloisAction.prime_matrix_vanishing h ν P₁ (Adj_101 ⊞₂ y₁) (ŷ ⊞₂ S) h_le_3903
  have hP2 := ArithmeticGaloisAction.prime_matrix_vanishing h ν P₂ ((Adj_101 ⊞₂ y₁) ⊞₂ f₁) ((ŷ ⊞₂ S) ⊞₂ ρ • F') h_le_832
  have h_loc_4302 := ArithmeticGaloisAction.prime_matrix_vanishing h ν P₂ (ρ • F') f₁ (D := (extension_set_of_finset + 1) * κ + 3 * δ)
    (by rw [dist_comm]; exact h_le_6085)
  have h_loc_21451 : (ŷ ⊞₂ S).mul_volume_ball_le_lintegral_of_circle_average = 0 := by rw [Mri_100.filtration_sum_projection, h_arg_5858, hS0, add_zero]
  have h_le_6114 : ∀ p ∈ P₂, ν.n p = (h.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent (a • F') := by
    intro p hp
    have hp' : p ∈ ν.supp := by rw [hsupp]; exact Finset.mem_union_right _ hp
    rw [hn p hp', hP₂ p hp]
  have h_le_2628 : ∑ p ∈ P₂, h.log_place_weight p * (h.exists_alg_closed_valuation_extension p).b ((ŷ ⊞₂ S) ⊞₂ ρ • F') (ν.n p) ≤
      ∑ p ∈ P₂, h.log_place_weight p * (a * (ρ * isi_100 F' ^ 2 + matrix_family_bilinear_form (ŷ ⊞₂ S) F' + isi_100 (ŷ ⊞₂ S) ^ 2 / (2 * ρ))) := by
    refine Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left ?_ (ArithmeticGaloisAction.log_place_weight_nonneg h p)
    rw [h_le_6114 p hp]
    exact bilinear_quadratic_bound (h.exists_alg_closed_valuation_extension p) h_loc_21451 h_ne_zero_224 hρ a
  have h_le_7482 : ∑ p ∈ P₂, h.log_place_weight p * (a * ρ * isi_100 F' ^ 2) ≤
      ∑ p ∈ P₂, h.log_place_weight p * (h.exists_alg_closed_valuation_extension p).b (ρ • F') (ν.n p) := by
    refine Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left ?_ (ArithmeticGaloisAction.log_place_weight_nonneg h p)
    rw [h_le_6114 p hp]
    exact bilinear_form_le_self_pairing (h.exists_alg_closed_valuation_extension p) h_ne_zero_224 ρ a
  have hsub : ∑ p ∈ P₂, h.log_place_weight p * (a * (ρ * isi_100 F' ^ 2 + matrix_family_bilinear_form (ŷ ⊞₂ S) F' + isi_100 (ŷ ⊞₂ S) ^ 2 / (2 * ρ))) -
      ∑ p ∈ P₂, h.log_place_weight p * (a * ρ * isi_100 F' ^ 2) =
      ∑ p ∈ P₂, h.log_place_weight p * (a * (matrix_family_bilinear_form (ŷ ⊞₂ S) F' + isi_100 (ŷ ⊞₂ S) ^ 2 / (2 * ρ))) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun p _ => by ring
  have h_loc_1826 := log_covering_bound hc hR hB hB₁ hκ h_le_1469
  rw [← h_arg_13908] at h_loc_1826
  have h_loc_16179 := combined_error_le hc hE hκ hδ.le h_loc_10344
  have h_le_363 := mul_le_mul_of_nonneg_right h_loc_16179 adj_101
  have matrix_geometry_eq : 0 ≤ ((extension_set_of_finset + 1) * κ + 3 * δ) * ∑ p ∈ P₁, h.log_place_weight p * dist (ν.n p) ProjectiveKobayashiChain.o :=
    mul_nonneg (by positivity) h_lt_1038
  rw [hT] at h_le_363 h_le_4245 h_le_716 ⊢
  linarith

end com_125.Field.Quantitative_1.ScaleStepHypotheses
