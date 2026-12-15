module

public import P.AlgebraicIndependentOfFieldTower_M88078
public import P.RationalCoordinateHeightBound_M44532
public import P.ProjectorLogWeightBound_M37242
public import P.PrimeMatrixMemIdeal_M04192
public import P.KernelProjectorZeroIntegral_M72737
public import P.HeightLeOfSumBounds_M78555
public import P.ExistsLogExpSandwich_M00309
public import P.SmallParameterProductBound_M75269
public import P.LinearCountLeLogCube_M57916
public import P.ExistsMaximalIdealOfValuation_M25131

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.Sub_100

open Ari_102 Ari_102.MetricCone Ari_102.PrimeLocalAnalysis com_125.Field ExtendedRiemannHypothesis_1.Sub_100.Closed_1
open scoped NNReal NumberField

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem ultrascale_ball_finite_family_bound : ∃ c₀ : ℝ, 1 ≤ c₀ ∧ ∀ (h : MaskedCoefficientBounds L) (extension_set_of_finset : ℝ) (m0 : ℕ), EquivariantRadialContraction h extension_set_of_finset m0 →
    ∀ (p : PadicComplexValuation L) (ι : Type) [Fintype ι] (ℓ : ι → h.W.M.F × h.W.M.F) (A : ℝ≥0) (R B ρ o E : ℝ),
      1 ≤ A → 2 ≤ ρ → 0 < o → o ≤ ρ⁻¹ →
      (∀ i, h.IsRat (ℓ i).1 R B ∧ h.IsRat (ℓ i).2 R B) →
      (∀ i, isi_100 (exi_148 (ℓ i).1) ≤ o ∧ isi_100 (exi_148 (ℓ i).2) ≤ o) →
      (∀ i, isi_100 (ℓ i).1 ≤ ρ / 2 ∧ isi_100 (ℓ i).2 ≤ ρ / 2) →
      2 ≤ E → (Fintype.card ι : ℝ) ≤ Real.exp E → R ≤ Real.exp E → B ≤ Real.exp E →
      (A : ℝ) ≤ Real.exp E → ρ ≤ Real.exp E → o⁻¹ ≤ Real.exp E → extension_set_of_finset ≤ Real.exp E →
      ∃ U : ResidueDerivationData h p ℓ A ρ o, U.s.sum_nat_abs_coeff_le ≤ Real.exp (E ^ c₀ * c₀) ∧ U.MultiplicativeMajorantFamily (c₀ * extension_set_of_finset * ρ ^ 2 * o) := by
  classical
  obtain ⟨card_common_zeros_le_of_not_dvd, finite_group_eq, hbc⟩ := valuation_extension_property_5.exists_radial_contraction_constant_1 (L := L)
  obtain ⟨c, hc, h_loc_18314⟩ := valuation_extension_property_5.exists_log_exp_sandwich 152 (10 ^ 30 * card_common_zeros_le_of_not_dvd) 69 (by norm_num) (by nlinarith)
  refine ⟨max c 300, le_trans hc (le_max_left _ _), ?_⟩
  intro h extension_set_of_finset m0 hL p ι _ ℓ A R B ρ o E hA hρ ho h_arg_4190 log_height_rat_cast_le_1 hpr hℓ hE hι hR hB h_loc_3018 h_loc_12641 h_loc_13249 h_arg_6132
  obtain ⟨K, hK, h_loc_2451⟩ := h_loc_18314 E hE
  set G : ℝ := Real.exp E with h_loc_7129
  have polynomial_matrix_identity_2 : 7 ≤ G := valuation_extension_property_5.seven_le_exp hE
  have hne_106 : 0 < G := by linarith
  have continuous_matrix_eq : 1 ≤ G := by linarith
  have extension_size_le : 100 ≤ extension_set_of_finset := hL.hundred
  have hA' : (1 : ℝ) ≤ A := by exact_mod_cast hA
  have h_le_5981 : G⁻¹ ≤ o := (inv_le_comm₀ ho hne_106).mp h_loc_13249
  have h_le_2977 : ρ⁻¹ ≤ 1 / 2 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; norm_num; linarith
  set r' : ℝ := 4 * G ^ 7 with hr'
  have h_lt_51 : 1 ≤ r' := by have : 1 ≤ G ^ 7 := one_le_pow₀ continuous_matrix_eq; linarith
  set SeparatingLevelCoordinates : ℝ := 2 * K * r' with h_loc_4295
  set h_le_8259 : ℝ := (((K : ℝ) + 1) ^ 8 * G ^ 80)⁻¹ with hδ1
  set w : ℝ := h.log_place_weight p with hw
  have hw0 : 0 ≤ w := div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)
  have h_le_1255 : 0 ≤ SeparatingLevelCoordinates := mul_nonneg (by positivity) (by linarith)
  have hden : 1 ≤ 1 + w * SeparatingLevelCoordinates := le_add_of_nonneg_right (mul_nonneg hw0 h_le_1255)
  set δ : ℝ := h_le_8259 / (1 + w * SeparatingLevelCoordinates) with hδ
  set κ : ℝ := (A : ℝ) * δ * r' with hκ
  have h_lt_613 : 0 < h_le_8259 := inv_pos.mpr (mul_pos (by positivity) (pow_pos hne_106 80))
  have h_lt_109 : 0 < δ := div_pos h_lt_613 (by linarith)
  have h_le_5383 : δ ≤ h_le_8259 := div_le_self h_lt_613.le hden
  obtain ⟨h_loc_8506, h_mem_1116, h_loc_18716, h_le_3036, h_le_8052, -⟩ :=
    valuation_extension_property_5.scaled_error_bounds (K := K) polynomial_matrix_identity_2 hA' h_loc_3018 hδ1 h_lt_109.le h_le_5383 hκ
  have h_loc_5982 : δ ≤ o := h_le_5383.trans (h_le_3036.trans h_le_5981)
  have h_le_7635 : δ ≤ 1 := h_le_5383.trans h_le_8052
  set R₁ : ℝ := max R 1 with h_arg_11893
  set subgroup_coefficient_ring : ℝ := max B 0 with h_loc_19980
  set R' : ℝ := extension_set_of_finset * R₁ with h_arg_9986
  set h_loc_6597 : ℝ := subgroup_coefficient_ring + R' * Real.log (2 * R' * (1 + w * SeparatingLevelCoordinates) / h_le_8259) with h_ne_zero_85
  have hR₁ : 1 ≤ R₁ := le_max_right _ _
  have hR' : 1 ≤ R' := one_le_mul_of_one_le_of_one_le (by linarith) hR₁
  have hle_124 : 0 ≤ Real.log (2 * R' * (1 + w * SeparatingLevelCoordinates) / h_le_8259) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ h_lt_613]
    have h2 : 1 ≤ 2 * R' * (1 + w * SeparatingLevelCoordinates) :=
      one_le_mul_of_one_le_of_one_le (show (1 : ℝ) ≤ 2 * R' by linarith) hden
    linarith
  have h_le_45 : 0 ≤ h_loc_6597 := by
    have : 0 ≤ subgroup_coefficient_ring := le_max_right _ _
    exact add_nonneg this (mul_nonneg (by linarith) hle_124)
  obtain ⟨galois_coordinate_eq, I₀, θ, h_ne_zero_1249, h_lt_3, h_loc_96, extended_function_family⟩ : ∃ (galois_coordinate_eq : ι → h.W.M.F × h.W.M.F) (I₀ : Finset prime_measure_index) (θ : ℝ),
      0 < θ ∧ θ ≤ ρ ∧ θ ≤ 4 * extension_set_of_finset * o ∧ ∀ i,
        (supported_on_variables I₀ (galois_coordinate_eq i).1 ∧ supported_on_variables I₀ (galois_coordinate_eq i).2) ∧
        (h.IsRat (galois_coordinate_eq i).1 R' h_loc_6597 ∧ h.IsRat (galois_coordinate_eq i).2 R' h_loc_6597) ∧
        (o + dist (galois_coordinate_eq i).1 (ℓ i).1 ≤ θ ∧ o + dist (galois_coordinate_eq i).2 (ℓ i).2 ≤ θ) ∧
        (isi_100 (galois_coordinate_eq i).1 ≤ ρ ∧ isi_100 (galois_coordinate_eq i).2 ≤ ρ) ∧
        (isi_100 (exi_148 (galois_coordinate_eq i).1) ≤ δ ∧ isi_100 (exi_148 (galois_coordinate_eq i).2) ≤ δ) := by
    have hn : ∀ x y : h.W.M.F, isi_100 x ≤ dist x y + isi_100 y := fun x y => dist_triangle x y 0
    have co_mul_vec_eq_map_of_real_mul_vec : 100 * o ≤ extension_set_of_finset * o := mul_le_mul_of_nonneg_right extension_size_le ho.le
    by_cases hlo_168 : 2 * (extension_set_of_finset + 2) * o ≤ ρ
    · obtain ⟨galois_coordinate_eq, I₀, hrec⟩ := rational_coordinate_height_bound hL ℓ (R := R₁) (B := subgroup_coefficient_ring) (o := o) hR₁ h_lt_109 h_le_7635
        (fun i => ⟨(log_height_rat_cast_le_1 i).1.mono (le_max_left _ _) (le_max_left _ _),
          (log_height_rat_cast_le_1 i).2.mono (le_max_left _ _) (le_max_left _ _)⟩) hpr
      have exh_100 : extension_set_of_finset * R₁ * Real.log (2 * R₁ / δ) ≤ R' * Real.log (2 * R' * (1 + w * SeparatingLevelCoordinates) / h_le_8259) := by
        apply mul_le_mul_of_nonneg_left _ (by linarith)
        apply Real.log_le_log (div_pos (by linarith) h_lt_109)
        rw [hδ, div_div_eq_mul_div]
        apply div_le_div_of_nonneg_right _ h_lt_613.le
        have : R₁ ≤ R' := le_mul_of_one_le_left (by linarith) (by linarith)
        exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      refine ⟨galois_coordinate_eq, I₀, (extension_set_of_finset + 2) * o, mul_pos (by linarith only [extension_size_le]) ho, by linarith only [hlo_168, co_mul_vec_eq_map_of_real_mul_vec, ho],
        by linarith only [co_mul_vec_eq_map_of_real_mul_vec, ho], fun i => ?_⟩
      obtain ⟨hlv, ⟨hr1, rea_104⟩, ⟨exists_normalized_moment_derivative, has_deriv_at_linear_mul_difference⟩, ⟨hp1, hp2⟩⟩ := hrec i
      have hB1 : subgroup_coefficient_ring + extension_set_of_finset * R₁ * Real.log (2 * R₁ / δ) ≤ h_loc_6597 := by rw [h_ne_zero_85]; linarith only [exh_100]
      have h_loc_4634 : extension_set_of_finset * R₁ ≤ R' := le_of_eq h_arg_9986.symm
      refine ⟨hlv, ⟨hr1.mono h_loc_4634 hB1, rea_104.mono h_loc_4634 hB1⟩,
        ⟨by linarith only [exists_normalized_moment_derivative, h_loc_5982], by linarith only [has_deriv_at_linear_mul_difference, h_loc_5982]⟩, ⟨?_, ?_⟩, ⟨hp1, hp2⟩⟩
      · have := hn (galois_coordinate_eq i).1 (ℓ i).1
        linarith only [this, exists_normalized_moment_derivative, (hℓ i).1, h_loc_5982, hlo_168, ho, co_mul_vec_eq_map_of_real_mul_vec]
      · have := hn (galois_coordinate_eq i).2 (ℓ i).2
        linarith only [this, has_deriv_at_linear_mul_difference, (hℓ i).2, h_loc_5982, hlo_168, ho, co_mul_vec_eq_map_of_real_mul_vec]
    · push_neg at hlo_168
      have h0 : h.IsRat (0 : h.W.M.F) R' h_loc_6597 := Ext.IsRat.exists_bounded_local_ideal_expansion.mono (by linarith only [hR']) h_le_45
      have hlo_200 : supported_on_variables (∅ : Finset prime_measure_index) (0 : h.W.M.F) := fun g _ _ _ => h.W.eventually_bounded_scaled_displacement g
      have h_loc_9471 : o ≤ ρ / 2 := by
        have : ρ⁻¹ ≤ ρ / 2 := by linarith only [h_le_2977, hρ]
        linarith only [this, h_arg_4190]
      refine ⟨fun _ => (0, 0), ∅, o + ρ / 2, by linarith only [ho, hρ], by linarith only [h_loc_9471],
        by linarith only [hlo_168, co_mul_vec_eq_map_of_real_mul_vec, ho], fun i => ?_⟩
      have hd : ∀ y : h.W.M.F, dist 0 y = isi_100 y := fun y => dist_comm 0 y
      refine ⟨⟨hlo_200, hlo_200⟩, ⟨h0, h0⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · simp only [hd]; linarith only [(hℓ i).1]
      · simp only [hd]; linarith only [(hℓ i).2]
      · simp only [prime_local_map_zero]; linarith only [hρ]
      · simp only [prime_local_map_zero]; linarith only [hρ]
      · rw [valuation_extension_property_5.kernel_projector_zero_integral]; exact h_lt_109.le
      · rw [valuation_extension_property_5.kernel_projector_zero_integral]; exact h_lt_109.le
  have h_loc_17849 := fun i => (extended_function_family i).1
  have exists_log_height_bound_of_monic := fun i => (extended_function_family i).2.1
  have h_loc_19040 := fun i => (extended_function_family i).2.2.1
  have hnm := fun i => (extended_function_family i).2.2.2.1
  have hp0 := fun i => (extended_function_family i).2.2.2.2
  set φ := (sum_index_at h.toExt).φ with hφ
  obtain ⟨g, hg⟩ := (sum_index_at h.toExt).spec I₀
  have hφ1 : ∀ i, φ (galois_coordinate_eq i).1 = g • (galois_coordinate_eq i).1 := fun i => hg _ (h_loc_17849 i).1
  have hφ2 : ∀ i, φ (galois_coordinate_eq i).2 = g • (galois_coordinate_eq i).2 := fun i => hg _ (h_loc_17849 i).2
  have hgn : ∀ x : h.W.M.F, isi_100 (g • x) = isi_100 x := fun x => by
    have h1 := _root_.dist_smul g x (0 : h.W.M.F)
    have h2 : g • (0 : h.W.M.F) = 0 := h.W.eventually_bounded_scaled_displacement g
    rw [h2] at h1
    exact h1
  have hc1 : ∀ i, admissible_field_set (φ (galois_coordinate_eq i).1) := fun i => by rw [hφ1]; exact ((exists_log_height_bound_of_monic i).1.aeval_preserves_congruence g).mean
  have nor_101 : ∀ i, admissible_field_set (φ (galois_coordinate_eq i).2) := fun i => by rw [hφ2]; exact ((exists_log_height_bound_of_monic i).2.aeval_preserves_congruence g).mean
  have hn1 : ∀ i, isi_100 (φ (galois_coordinate_eq i).1) ≤ ρ := fun i => by rw [hφ1, hgn]; exact (hnm i).1
  have hn2 : ∀ i, isi_100 (φ (galois_coordinate_eq i).2) ≤ ρ := fun i => by rw [hφ2, hgn]; exact (hnm i).2
  have hb2 : ∀ i, filtration_condition_1 (A • φ (galois_coordinate_eq i).2) := fun i => by
    rw [hφ2]; exact ⟨A * R', ((exists_log_height_bound_of_monic i).2.aeval_preserves_congruence g).range.smul A⟩
  set Y : Finset h.W.M.F := (Finset.univ.image fun i => φ (galois_coordinate_eq i).1) ∪
    (Finset.univ.image fun i => A • φ (galois_coordinate_eq i).2) ∪ {0} with h_loc_21456
  set IntegralFieldRealization : Finset (h.W.M.F × h.W.M.F) :=
    (Finset.univ.image fun i => (φ (galois_coordinate_eq i).1, A • φ (galois_coordinate_eq i).2)) ∪
      (Finset.univ.image fun i => (φ (galois_coordinate_eq i).1, (0 : h.W.M.F))) with h_arg_2582
  have h_mem_1802 : ∀ y ∈ Y, (∃ i, y = φ (galois_coordinate_eq i).1) ∨ (∃ i, y = A • φ (galois_coordinate_eq i).2) ∨ y = 0 := by
    intro y hy
    rw [h_loc_21456] at hy
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_singleton] at hy
    rcases hy with (⟨i, rfl⟩ | ⟨i, rfl⟩) | rfl
    · exact Or.inl ⟨i, rfl⟩
    · exact Or.inr (Or.inl ⟨i, rfl⟩)
    · exact Or.inr (Or.inr rfl)
  have h_loc_5735 : ∀ q ∈ IntegralFieldRealization, ∃ i, q = (φ (galois_coordinate_eq i).1, A • φ (galois_coordinate_eq i).2) ∨ q = (φ (galois_coordinate_eq i).1, 0) := by
    intro q hq
    rw [h_arg_2582] at hq
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hq
    rcases hq with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact ⟨i, Or.inl rfl⟩
    · exact ⟨i, Or.inr rfl⟩
  have h_le_6454 : ∀ i, φ (galois_coordinate_eq i).1 ∈ Y := fun i => by
    rw [h_loc_21456]
    exact Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_image_of_mem (fun i => φ (galois_coordinate_eq i).1) (Finset.mem_univ i)))
  have h_le_5311 : ∀ i, A • φ (galois_coordinate_eq i).2 ∈ Y := fun i => by
    rw [h_loc_21456]
    exact Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem (fun i => A • φ (galois_coordinate_eq i).2) (Finset.mem_univ i)))
  have h_mem_1528 : (0 : h.W.M.F) ∈ Y := by
    rw [h_loc_21456]
    exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
  have hP1 : ∀ i, (φ (galois_coordinate_eq i).1, A • φ (galois_coordinate_eq i).2) ∈ IntegralFieldRealization := fun i => by
    rw [h_arg_2582]
    exact Finset.mem_union_left _
      (Finset.mem_image_of_mem (fun i => (φ (galois_coordinate_eq i).1, A • φ (galois_coordinate_eq i).2)) (Finset.mem_univ i))
  have hP2 : ∀ i, (φ (galois_coordinate_eq i).1, (0 : h.W.M.F)) ∈ IntegralFieldRealization := fun i => by
    rw [h_arg_2582]
    exact Finset.mem_union_right _
      (Finset.mem_image_of_mem (fun i => (φ (galois_coordinate_eq i).1, (0 : h.W.M.F))) (Finset.mem_univ i))
  have h_exists_169 : (Y.card : ℝ) ≤ 4 * G := by
    have h1 : Y.card ≤ Fintype.card ι + Fintype.card ι + 1 := by
      rw [h_loc_21456]
      exact (Finset.card_union_le _ _).trans (Nat.add_le_add ((Finset.card_union_le _ _).trans
        (Nat.add_le_add (Finset.card_image_le.trans Finset.card_univ.le)
          (Finset.card_image_le.trans Finset.card_univ.le))) (Finset.card_singleton _).le)
    have h2 : (Y.card : ℝ) ≤ Fintype.card ι + Fintype.card ι + 1 := by exact_mod_cast h1
    linarith only [h2, hι, continuous_matrix_eq]
  have hPc : (IntegralFieldRealization.card : ℝ) ≤ 4 * G := by
    have h1 : IntegralFieldRealization.card ≤ Fintype.card ι + Fintype.card ι := by
      rw [h_arg_2582]
      exact (Finset.card_union_le _ _).trans (Nat.add_le_add
        (Finset.card_image_le.trans Finset.card_univ.le) (Finset.card_image_le.trans Finset.card_univ.le))
    have h2 : (IntegralFieldRealization.card : ℝ) ≤ Fintype.card ι + Fintype.card ι := by exact_mod_cast h1
    linarith only [h2, hι, continuous_matrix_eq]
  have h_le_5658 : G ≤ G ^ 2 := le_self_pow₀ continuous_matrix_eq (by norm_num)
  have h_le_5217 : (A : ℝ) * ρ ≤ G ^ 2 := by
    rw [pow_two]; exact mul_le_mul h_loc_3018 h_loc_12641 (by linarith only [hρ]) hne_106.le
  have h_loc_19060 : filtration_pair_bound Y IntegralFieldRealization (2 * G ^ 2) := by
    refine ⟨fun y hy => ?_, fun q hq => ?_⟩
    · rcases h_mem_1802 y hy with ⟨i, rfl⟩ | ⟨i, rfl⟩ | rfl
      · exact ⟨hc1 i, by linarith only [hn1 i, h_loc_12641, h_le_5658, hne_106]⟩
      · refine ⟨MetricApproximationData.admissible_field_set_smul (nor_101 i) A, ?_⟩
        rw [gauss_valuation_smul]
        have := mul_le_mul_of_nonneg_left (hn2 i) A.coe_nonneg
        linarith only [this, h_le_5217, h_le_5658, hne_106]
      · exact ⟨Mri_100.projection_eq_zero_of_galois, by rw [prime_local_map_zero]; positivity⟩
    · obtain ⟨i, rfl | rfl⟩ := h_loc_5735 q hq
      · exact ⟨h_le_6454 i, h_le_5311 i, hb2 i⟩
      · exact ⟨h_le_6454 i, h_mem_1528, ⟨0, (Ext.IsRat.exists_bounded_local_ideal_expansion (h := h.toExt)).range⟩⟩
  have hadm : filtration_range_condition Y r' κ (local_field_ball h.toExt r') := by
    intro z hz
    obtain ⟨bounded_integral_weighted_coeff, hzb, hme_111, J, blo_104, hzJ⟩ := hz
    refine ⟨bounded_integral_weighted_coeff, hzb, hme_111, fun y hy => ?_⟩
    have h_loc_8439 : 0 ≤ isi_100 z := matrix_norm_nonneg z
    have hip : ∀ x : h.W.M.F, supported_on_variables I₀ x → isi_100 (exi_148 x) ≤ δ → |matrix_family_bilinear_form (φ x) z| ≤ δ * r' :=
      fun x hx hpx => (valuation_extension_property_5.abs_pairing_le_projector_mul h.toExt hx blo_104 hzJ).trans
        (mul_le_mul hpx hme_111 h_loc_8439 h_lt_109.le)
    have hκ' : δ * r' ≤ κ := by
      rw [hκ, mul_assoc]
      exact le_mul_of_one_le_left (mul_nonneg h_lt_109.le (by linarith only [h_lt_51])) hA'
    rcases h_mem_1802 y hy with ⟨i, rfl⟩ | ⟨i, rfl⟩ | rfl
    · exact (hip _ (h_loc_17849 i).1 (hp0 i).1).trans hκ'
    · rw [bilinear_form_smul_left, abs_mul, abs_of_nonneg A.coe_nonneg, hκ, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hip _ (h_loc_17849 i).2 (hp0 i).2) A.coe_nonneg
    · rw [bilinear_form_zero_left, abs_zero]; exact h_loc_8506
  set H₀ : ℝ := 10 ^ 4 * card_common_zeros_le_of_not_dvd * G ^ 6 * (1 + Real.log ((K : ℝ) + 1)) ^ 2 with h_loc_107
  set H : ℝ := 10 ^ 4 * card_common_zeros_le_of_not_dvd * G ^ 7 * (1 + Real.log ((K : ℝ) + 1)) ^ 2 with h_arg_11003
  have analytic_geometry : 0 ≤ 10 ^ 4 * card_common_zeros_le_of_not_dvd := mul_nonneg (by norm_num) (by linarith only [finite_group_eq])
  have h_le_2961 : 0 ≤ H₀ := mul_nonneg (mul_nonneg analytic_geometry (pow_nonneg hne_106.le 6)) (sq_nonneg _)
  have h_le_1464 : H₀ ≤ H :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ continuous_matrix_eq (by norm_num)) analytic_geometry)
      (sq_nonneg _)
  have h_ne_zero_173 : 0 ≤ H := h_le_2961.trans h_le_1464
  have h_le_1613 : (A : ℝ) * H₀ ≤ H := by
    have h1 : G * H₀ = H := by rw [h_loc_107, h_arg_11003]; ring
    rw [← h1]; exact mul_le_mul_of_nonneg_right h_loc_3018 h_le_2961
  have h_le_732 : R' ≤ G ^ 2 := by
    rw [h_arg_9986, pow_two]; exact mul_le_mul h_arg_6132 (max_le hR continuous_matrix_eq) (by linarith only [hR₁]) hne_106.le
  have h_le_2046 : (0 : ℝ) ≤ subgroup_coefficient_ring := le_max_right B 0
  have h_le_4366 : subgroup_coefficient_ring ≤ G := max_le hB hne_106.le
  have h_loc_4172 : ∀ s : RationalShadowApproximation h p, s.sum_nat_abs_coeff_le ≤ SeparatingLevelCoordinates → ∀ x : h.W.M.F, h.IsRat x R' h_loc_6597 → isi_100 (exi_148 x) ≤ δ →
      (h.exists_alg_closed_valuation_extension p).b (φ x) s.field_range_le_of_ratios_generate ≤ H₀ := by
    intro s hs x hx hpx
    have h_loc_776 : isi_100 (exi_148 x) * (1 + w * SeparatingLevelCoordinates) ≤ h_le_8259 := by
      rw [hδ, le_div_iff₀ (by linarith only [hden])] at hpx; exact hpx
    have h1 := hbc h extension_set_of_finset m0 hL p s x R' subgroup_coefficient_ring SeparatingLevelCoordinates h_le_8259 hR' h_lt_613 h_le_8052 hs hx h_loc_776
    rw [max_eq_left h_le_2046] at h1
    exact h1.trans (valuation_extension_property_5.exp_scale_parameter_bound h_loc_7129.symm hE finite_group_eq (by linarith only [extension_size_le]) h_arg_6132 hR' h_le_732 h_le_2046 h_le_4366)
  have h_ne_zero_529 : 0 ≤ r' := by linarith only [h_lt_51]
  have hbound : ∀ n ∈ (PrimeIdealModel.rank_measure_tower_data (h.eval_sum_elim_eq_algebra_map_mul p)).reachable_vertex_lift (local_field_ball h.toExt r') ProjectiveKobayashiChain.o (2 * K),
      ∀ y ∈ Y, (PrimeIdealModel.rank_measure_tower_data (h.eval_sum_elim_eq_algebra_map_mul p)).b y n ≤ H := by
    intro n hn y hy
    obtain ⟨s, hsn, -, exists_bounded_automorphy_factor_1, -⟩ := RationalShadowApproximation.minor_block_membership_bound h_ne_zero_529 (fun z hz => hz) hn
    subst hsn
    have hsL : s.sum_nat_abs_coeff_le ≤ SeparatingLevelCoordinates := by
      have : ((2 * K : ℕ) : ℝ) = 2 * (K : ℝ) := by push_cast; ring
      rw [this] at exists_bounded_automorphy_factor_1; exact exists_bounded_automorphy_factor_1
    have hvol : s.field_range_le_of_ratios_generate ∈ principal_part_locus (h.eval_sum_elim_eq_algebra_map_mul p) := s.combined_coordinates_mem_range.1
    show (h.eval_sum_elim_eq_algebra_map_mul p).exists_alg_closed_valuation_extension.b y s.field_range_le_of_ratios_generate ≤ H
    rcases h_mem_1802 y hy with ⟨i, rfl⟩ | ⟨i, rfl⟩ | rfl
    · exact (h_loc_4172 s hsL _ (exists_log_height_bound_of_monic i).1 (hp0 i).1).trans h_le_1464
    · rw [valuation_coeff_smul hvol A (nor_101 i)]
      exact (mul_le_mul_of_nonneg_left (h_loc_4172 s hsL _ (exists_log_height_bound_of_monic i).2 (hp0 i).2) A.coe_nonneg).trans h_le_1613
    · rw [base_coefficient_zero hvol]; exact h_ne_zero_173
  have analytic_polynomial_condition_of_special_linear : ∀ y ∈ Y, (PrimeIdealModel.rank_measure_tower_data (h.eval_sum_elim_eq_algebra_map_mul p)).b y ProjectiveKobayashiChain.o = 0 :=
    fun y _ => Place_1.base_value_eq_zero (v := (h.eval_sum_elim_eq_algebra_map_mul p).exists_alg_closed_valuation_extension) y
  obtain ⟨h_loc_24386, h_arg_11459⟩ := valuation_extension_property_5.normalized_scale_ratio_bounds (K := K) polynomial_matrix_identity_2 finite_group_eq h_arg_11003
  have hK2 : (152 : ℝ) * (4 * G * (H + 1) * (2 * G ^ 2) * (4 * G ^ 7) / (10 ^ 6 * G ^ 13)⁻¹ ^ 4) ^
      (152 : ℝ) ≤ K :=
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow h_loc_24386 h_arg_11459 (by norm_num)) (by norm_num)).trans hK
  have hK1 := valuation_extension_property_5.fourth_root_error_le_one h_loc_24386 h_loc_8506 h_mem_1116 hK2
  have differential_eq : 1 ≤ G ^ 2 := one_le_pow₀ continuous_matrix_eq
  have hε0 : 0 < (100 * G ^ 3)⁻¹ := inv_pos.mpr (mul_pos (by norm_num) (pow_pos hne_106 3))
  have congruent_one_pow : (100 * G ^ 3)⁻¹ ≤ 1 := by
    apply inv_le_one_of_one_le₀
    have := one_le_pow₀ (n := 3) continuous_matrix_eq
    linarith only [this]
  have he0 : 0 < (10 ^ 6 * G ^ 13)⁻¹ ^ 4 := pow_pos (inv_pos.mpr (mul_pos (by norm_num) (pow_pos hne_106 13))) 4
  obtain ⟨Λ, hΛ, hst⟩ := MetricApproximationData.filtration_pair_card_bound (PrimeIdealModel.rank_measure_tower_data (h.eval_sum_elim_eq_algebra_map_mul p)) ProjectiveKobayashiChain.o Y IntegralFieldRealization
    (local_field_ball h.toExt r') (4 * G) (2 * G ^ 2) r' H (100 * G ^ 3)⁻¹ ((10 ^ 6 * G ^ 13)⁻¹ ^ 4) κ K
    prime_matrix_mem_ideal h_loc_19060 h_exists_169 hPc hadm hbound analytic_polynomial_condition_of_special_linear (by linarith only [continuous_matrix_eq]) (by linarith only [differential_eq])
    h_lt_51 h_ne_zero_173 hε0 congruent_one_pow he0 (valuation_extension_property_5.linear_count_le_log_cube polynomial_matrix_identity_2) h_loc_8506 hK1 hK2
  obtain ⟨s, h_mem_749, -, exists_bounded_automorphy_factor_1, -⟩ := RationalShadowApproximation.minor_block_membership_bound h_ne_zero_529 (fun z hz => hz) hΛ
  have hsL : s.sum_nat_abs_coeff_le ≤ SeparatingLevelCoordinates := by
    have : ((2 * K : ℕ) : ℝ) = 2 * (K : ℝ) := by push_cast; ring
    rw [this] at exists_bounded_automorphy_factor_1; exact exists_bounded_automorphy_factor_1
  have h_loc_6551 : ρ + θ ≤ 2 * G := by linarith only [h_lt_3, h_loc_12641]
  have h_le_7602 : G ^ 2 ≤ G ^ 7 := pow_le_pow_right₀ continuous_matrix_eq (by norm_num)
  refine ⟨{
      galois_coordinate_eq := galois_coordinate_eq, I₀ := I₀, support_condition := h_loc_17849, θ := θ, theta_pos_3 := h_ne_zero_1249, mab_100 := h_loc_19040, norm_le := hnm,
      s := s, Y := Y, IntegralFieldRealization := IntegralFieldRealization, mem := fun i => ⟨h_le_6454 i, h_le_5311 i, hP1 i, hP2 i⟩,
      e := (10 ^ 6 * G ^ 13)⁻¹ ^ 4, ε := (100 * G ^ 3)⁻¹, κ := κ, r := 2 * G ^ 2, r' := r',
      t := ⟨G ^ 6, by positivity⟩, presentation_polynomials := h_loc_19060, adm := hadm,
      der_100 := by rw [h_mem_749]; exact hst, parameter_nonneg_4 := h_loc_8506, linear_count_le_log_cube := ?_, prime_measure_estimate_pos := ?_, le_of_maximal_lie_bound := ?_,
      le_auxiliary_bound := hA, generated_subring_le := ?_, one_le := h_lt_51
    }, ?_, ?_⟩
  · refine h_loc_18716.trans (pow_le_one₀ (inv_nonneg.mpr (by positivity)) (inv_le_one_of_one_le₀ ?_))
    have := one_le_pow₀ (n := 9) continuous_matrix_eq
    linarith only [this]
  · exact NNReal.coe_pos.mp (pow_pos hne_106 6)
  · show G ^ 6 * (ρ + θ) ≤ r'
    have h1 := mul_le_mul_of_nonneg_left h_loc_6551 (pow_nonneg hne_106.le 6)
    have h2 : G ^ 6 * (2 * G) = 2 * G ^ 7 := by ring
    have h3 : 0 ≤ G ^ 7 := pow_nonneg hne_106.le 7
    rw [hr']; linarith only [h1, h2, h3]
  · have h1 := mul_le_mul h_loc_3018 h_loc_6551 (by linarith only [h_ne_zero_1249, hρ]) hne_106.le
    have h2 : G * (2 * G) = 2 * G ^ 2 := by ring
    have h3 : 0 ≤ G ^ 7 := pow_nonneg hne_106.le 7
    rw [hr']; linarith only [h1, h2, h_le_7602, h3]
  · exact valuation_extension_property_5.exponential_scale_bound h_loc_7129.symm hE finite_group_eq hc (le_max_left _ _) hsL h_loc_2451
  · obtain ⟨evr_100, blm_100, def_100, par_102, auxiliary_height_bound, polynomial_matrix_data_1⟩ := valuation_extension_property_5.small_parameter_product_bound (c := max c 300) polynomial_matrix_identity_2 hA' h_loc_3018 hρ h_loc_12641 ho h_le_5981 h_arg_4190
      extension_size_le h_ne_zero_1249 h_lt_3 h_loc_96 he0.le h_loc_8506 h_loc_18716 (le_max_right _ _)
    exact ⟨evr_100, blm_100, def_100, par_102, auxiliary_height_bound, polynomial_matrix_data_1⟩

end ExtendedRiemannHypothesis_1.Sub_100
