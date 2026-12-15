module

public import P.ExistsAnnihilatorModPrincipal_M91504
public import P.PairingSumEstimate_M99949
public import P.LocalSizeAddLe_M16512
public import P.LocalSizeAddLe_M12783
public import P.ExistsUniformEncodingBounds_M40757
public import P.ResidueSpecializationApply_M88534
public import P.ExistsUniformWittBound_M47611
public import P.ResidueSpecializationApply_M10689

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

namespace NumberFieldIntegration_1

theorem cone_scale_estimate {X : Type*} [MetricSpace X] [MetricCone X] [Had_100 X] {x₁ x₂ y₁ y₂ Φ R : X}
    {g Z T M K : ℝ} (int_109 : 100 ≤ Z) (hK : 1 ≤ K) (hM : 1 ≤ M) (pol_110 : (K ^ 2 * Z ^ 4) ^ 2 ≤ T)
    (polynomial_relation_iff : K ^ 2 * Z ^ 4 * M * Z ^ 2 ≤ T) (hg : g ≤ Z ^ 3) (hn₁ : isi_100 y₁ ^ 2 ≤ g + T⁻¹)
    (hn₂ : isi_100 y₂ ^ 2 ≤ g + T⁻¹) (hΦ : dist Φ R ≤ √g + (K ^ 2 * Z ^ 4)⁻¹)
    (hi₁ : g - (K ^ 2 * Z ^ 4)⁻¹ ≤ matrix_family_bilinear_form Φ x₁) (hi₂ : g - (K ^ 2 * Z ^ 4)⁻¹ ≤ matrix_family_bilinear_form Φ x₂)
    (hd₁ : dist x₁ y₁ ≤ (T ^ 2)⁻¹) (hd₂ : dist x₂ y₂ ≤ (T ^ 2)⁻¹) (hR : isi_100 R ≤ M * (Z * T))
    (hS : matrix_family_bilinear_form R (y₁ ⊞₂ y₂) ≤ isi_100 (y₁ ⊞₂ y₂) * (K ^ 2 * Z ^ 4)⁻¹) : dist y₁ y₂ ≤ K⁻¹ := by
  obtain ⟨W, hW⟩ : ∃ W : ℝ, W = K ^ 2 * Z ^ 4 := ⟨_, rfl⟩
  rw [← hW] at pol_110 polynomial_relation_iff hΦ hi₁ hi₂ hS
  have map_zeta_ratio : 1 ≤ Z := by linarith
  have h_loc_478 : 100 ≤ Z ^ 4 := int_109.trans (le_self_pow₀ map_zeta_ratio (by norm_num))
  have hK2 : 1 ≤ K ^ 2 := one_le_pow₀ hK
  have h_le_1958 : 100 ≤ W := by
    rw [hW]
    have := mul_le_mul hK2 h_loc_478 (by norm_num) (by linarith)
    linarith
  have h_loc_13875 : 0 < W := by linarith
  have h_loc_18580 : 0 < T := lt_of_lt_of_le (pow_pos h_loc_13875 2) pol_110
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = W⁻¹ := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = T⁻¹ := ⟨_, rfl⟩
  rw [← hw] at hΦ hi₁ hi₂ hS
  rw [← ht] at hn₁ hn₂
  have hw0 : 0 < w := by rw [hw]; exact inv_pos.2 h_loc_13875
  have exists_norm_reduction : w ≤ 1 / 100 := by
    rw [hw, one_div]
    exact inv_anti₀ (by norm_num) h_le_1958
  have exc_101 : 0 < t := by rw [ht]; exact inv_pos.2 h_loc_18580
  have hlo_166 : t ≤ w ^ 2 := by
    rw [ht, hw, inv_pow]
    exact inv_anti₀ (pow_pos h_loc_13875 2) pol_110
  have hww : w ^ 2 ≤ w / 100 := by
    have := mul_le_mul_of_nonneg_left exists_norm_reduction hw0.le
    rw [sq]
    linarith
  have h_loc_21978 : M * Z ^ 2 * t ≤ w := by
    rw [ht, hw, ← div_eq_mul_inv, div_le_iff₀ h_loc_18580, ← div_eq_inv_mul, le_div_iff₀ h_loc_13875]
    linarith
  have h_loc_10696 : T * t = 1 := by rw [ht]; exact mul_inv_cancel₀ h_loc_18580.ne'
  have has_deriv_at_linear_mul_difference : (T ^ 2)⁻¹ = t ^ 2 := by rw [ht, inv_pow]
  rw [has_deriv_at_linear_mul_difference] at hd₁ hd₂
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = √g := ⟨_, rfl⟩
  rw [← hs] at hΦ
  have hs0 : 0 ≤ s := by rw [hs]; exact Real.sqrt_nonneg _
  have h_ne_zero_1119 : s ≤ Z ^ 2 := by
    have neg_three_quarters_lt_im : Z ^ 3 ≤ Z ^ 4 := pow_le_pow_right₀ map_zeta_ratio (by norm_num)
    calc s = √g := hs
      _ ≤ √((Z ^ 2) ^ 2) := Real.sqrt_le_sqrt (by linarith [show (Z ^ 2) ^ 2 = Z ^ 4 by ring])
      _ = Z ^ 2 := Real.sqrt_sq (by positivity)
  have hgs : g ≤ s ^ 2 ∧ s ^ 2 ≤ g + t := by
    rcases le_or_gt 0 g with hg0 | hg0
    · rw [hs, Real.sq_sqrt hg0]
      exact ⟨le_rfl, by linarith⟩
    · rw [hs, Real.sqrt_eq_zero_of_nonpos hg0.le]
      have := sq_nonneg (isi_100 y₁)
      constructor <;> norm_num <;> linarith
  have hy : ∀ y : X, isi_100 y ^ 2 ≤ g + t → isi_100 y ≤ s + w := by
    intro y hy
    by_contra h
    push_neg at h
    have h1 := mul_self_lt_mul_self (add_nonneg hs0 hw0.le) h
    have h2 : (s + w) * (s + w) = s ^ 2 + w ^ 2 + 2 * (s * w) := by ring
    have h3 : isi_100 y * isi_100 y = isi_100 y ^ 2 := by ring
    have h4 := mul_nonneg hs0 hw0.le
    linarith [hgs.1]
  have hq : ∀ x y : X, matrix_family_bilinear_form Φ x - (dist Φ R + isi_100 R) * dist x y ≤ matrix_family_bilinear_form Φ y := by
    intro x y
    have q := pairing_mixed_sub_le Φ R x y
    have a := pairing_sub_profile_bound R x y
    have e : (dist Φ R + isi_100 R) * dist x y = dist Φ R * dist x y + isi_100 R * dist x y := by ring
    linarith [le_abs_self (matrix_family_bilinear_form R x - matrix_family_bilinear_form R y)]
  have hlo_101 : ∀ x y : X, dist x y ≤ t ^ 2 → (dist Φ R + isi_100 R) * dist x y ≤ 2 * w := by
    intro x y hxy
    have h0 := dist_nonneg (x := x) (y := y)
    have hlo_118 := matrix_norm_nonneg R
    have hb : 0 ≤ Z ^ 2 + 1 + M * (Z * T) :=
      add_nonneg (by positivity) (mul_nonneg (by linarith) (mul_nonneg (by linarith) h_loc_18580.le))
    have h1 : (dist Φ R + isi_100 R) * dist x y ≤ (Z ^ 2 + 1 + M * (Z * T)) * t ^ 2 :=
      mul_le_mul (by linarith) hxy h0 hb
    have h2 : (Z ^ 2 + 1 + M * (Z * T)) * t ^ 2 = (Z ^ 2 + 1) * t * t + M * Z * (T * t) * t := by ring
    rw [h_loc_10696, mul_one] at h2
    have h5 : Z ^ 2 * t ≤ M * Z ^ 2 * t := by
      have := mul_le_mul_of_nonneg_right hM (mul_nonneg (sq_nonneg Z) exc_101.le)
      linarith
    have abv_100 : (Z ^ 2 + 1) * t = Z ^ 2 * t + t := by ring
    have h3 : (Z ^ 2 + 1) * t ≤ 1 := by linarith
    have h7 := mul_le_mul_of_nonneg_right h3 exc_101.le
    have hp : 0 ≤ M * Z * t := mul_nonneg (mul_nonneg (by linarith) (by linarith)) exc_101.le
    have h_loc_9582 := mul_le_mul_of_nonneg_left int_109 hp
    have h_loc_102 : M * Z * t * Z = M * Z ^ 2 * t := by ring
    linarith
  have hy₁ := hy y₁ hn₁
  have hy₂ := hy y₂ hn₂
  have h_loc_18946 := hq x₁ y₁
  have h_loc_21862 := hq x₂ y₂
  have he₁ := hlo_101 x₁ y₁ hd₁
  have he₂ := hlo_101 x₂ y₂ hd₂
  have analytic_polynomial_condition_of_special_linear := matrix_norm_nonneg (y₁ ⊞₂ y₂)
  have hS' := mul_le_mul_of_nonneg_left (show w ≤ 4 * w by linarith) analytic_polynomial_condition_of_special_linear
  have key := pairing_sum_estimate_1 (x₁ := y₁) (x₂ := y₂) (Φ := Φ) (R := R) (s := s) (ε := 4 * w) hs0
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith [hgs.2]) (by linarith [hgs.2])
    (by linarith)
  have hfin : 8 * (4 * w) * (3 * s + 2 * (4 * w) + 1) ≤ (K⁻¹) ^ 2 := by
    have hZ2 : 10000 ≤ Z ^ 2 := by
      have := mul_le_mul int_109 int_109 (by norm_num) (by linarith)
      rw [sq]
      linarith
    have hA : 3 * s + 2 * (4 * w) + 1 ≤ 4 * Z ^ 2 := by linarith
    have h1 := mul_le_mul_of_nonneg_left hA (by linarith : (0 : ℝ) ≤ 8 * (4 * w))
    have hz : 128 * Z ^ 2 * (Z ^ 4)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one (pow_pos (by linarith) 4)]
      have := mul_le_mul_of_nonneg_right (show (128 : ℝ) ≤ Z ^ 2 by linarith) (sq_nonneg Z)
      linarith [show Z ^ 4 = Z ^ 2 * Z ^ 2 by ring]
    have h2 : 128 * Z ^ 2 * w ≤ (K⁻¹) ^ 2 := by
      rw [hw, hW, inv_pow]
      calc 128 * Z ^ 2 * (K ^ 2 * Z ^ 4)⁻¹ = (K ^ 2)⁻¹ * (128 * Z ^ 2 * (Z ^ 4)⁻¹) := by
            rw [mul_inv]; ring
        _ ≤ (K ^ 2)⁻¹ * 1 := mul_le_mul_of_nonneg_left hz (by positivity)
        _ = (K ^ 2)⁻¹ := mul_one _
    have e : 8 * (4 * w) * (4 * Z ^ 2) = 128 * Z ^ 2 * w := by ring
    linarith
  exact (pow_le_pow_iff_left₀ dist_nonneg (inv_nonneg.2 (by linarith)) two_ne_zero).1 (key.trans hfin)

end NumberFieldIntegration_1

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem finite_encoding_criterion : ∀ κ k : ℕ, ∃ k' c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c →
    ∀ (m r : ℕ) (a : galois_weight_type L) {ν : Type} [Fintype ν] [DecidableEq ν] (b : ν → galois_weight_type L) (q : ν → ℕ)
      [∀ i, NeZero (q i)] (sequence_index_bound : ∀ i, characteristic_locus → mem_of_coordinate_extension E.w.D (q i)) (Ê : characteristic_locus → mem_of_coordinate_extension E.w.D (E.P ^ r))
      (H₁ H₂ : characteristic_locus → mem_of_coordinate_extension E.w.D (E.slice_count r)) (A₁ A₂ : characteristic_locus → mem_of_coordinate_extension E.w.D E.top) (Φ : E.S.R.F),
      (Fintype.card ν : ℝ) ≤ E.Z ^ κ → 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → galois_weight_type.power_series_evaluation_condition E.g m a →
      (r : ℝ) ≤ E.Z ^ 3 → (∀ i, E.EncodingSizeBounds m (b i) (q i)) →
      siegel_uniformization_1 (fun ω => (Ê ω, H₁ ω, H₂ ω, fun i => sequence_index_bound i ω)) → siegel_uniformization_1 A₁ → siegel_uniformization_1 A₂ →
      thi_100 (fun ω => E.w.conjugate_integer_family 1 A₁ ω ≠ E.w.conjugate_integer_family 1 Ê ω + ((E.P ^ r : ℕ) : 𝓞 L) * E.w.conjugate_integer_family 1 H₁ ω) ≤ E.sc.τ / 4 →
      thi_100 (fun ω => E.w.conjugate_integer_family 1 A₂ ω ≠ E.w.conjugate_integer_family 1 Ê ω + ((E.P ^ r : ℕ) : 𝓞 L) * E.w.conjugate_integer_family 1 H₂ ω) ≤ E.sc.τ / 4 →
      dist Φ (E.S.dist_le_of_rare_residue_error (E.residue_family_element b q sequence_index_bound)) ≤ Real.sqrt (galois_weight_pairing_2 m a a) + (E.Z ^ k')⁻¹ →
      galois_weight_pairing_2 m a a - (E.Z ^ k')⁻¹ ≤ matrix_family_bilinear_form Φ (E.commute_or_bounded_common_multiple a E.top A₁) →
      galois_weight_pairing_2 m a a - (E.Z ^ k')⁻¹ ≤ matrix_family_bilinear_form Φ (E.commute_or_bounded_common_multiple a E.top A₂) →
      E.galois_weight_condition m r (E.Z ^ k)⁻¹ a := by
  intro κ k
  obtain ⟨c₁, hS⟩ := NumberFieldIntegration_1.exists_affine_relation_threshold (L := L) κ (2 * k + 4)
  obtain ⟨c₂, hN⟩ := NumberFieldIntegration_1.sq_common_multiple_le_pairing_add (L := L)
  obtain ⟨c₃, h_mem_1729⟩ := NumberFieldIntegration_1.encoding_size_bounds_family (L := L)
  obtain ⟨c₄, hG⟩ := NumberFieldIntegration_1.galois_self_pairing_le_cube (L := L)
  obtain ⟨h_loc_8047, hF⟩ := NumberFieldIntegration_1.exists_uniform_encoding_bounds (L := L)
  obtain ⟨c₆, hA⟩ := NumberFieldIntegration_1.encoding_size_bounds_exponent (L := L)
  obtain ⟨h_loc_2858, h_loc_13445⟩ := NumberFieldIntegration_1.combine_coordinates_comm (L := L)
  obtain ⟨h_loc_12923, hUp⟩ := NumberFieldIntegration_1.uniform_combine_coordinates (L := L)
  obtain ⟨h_le_2325, dedekind_valuation⟩ := NumberFieldIntegration_1.uniform_slice_pair (L := L)
  obtain ⟨h_loc_1473, h_ne_zero_818⟩ := NumberFieldIntegration_1.exists_uniform_witt_bound_1 (L := L)
  obtain ⟨h_arg_1428, hT⟩ := NumberFieldIntegration_1.joint_slice_uniformization_bound (L := L)
  refine ⟨2 * k + 4, c₁ + c₂ + c₃ + c₄ + h_loc_8047 + c₆ + h_loc_2858 + h_loc_12923 + h_le_2325 + h_loc_1473 + h_arg_1428 + (4 * k + κ + 20), ?_⟩
  intro E hE m r a ν _ _ b q _ sequence_index_bound Ê H₁ H₂ A₁ A₂ Φ hν hm1 h_loc_17113 hmn ha hr hb hU hA₁ hA₂ hp₁ hp₂ hΦ hi₁ hi₂
  have ok : ∀ c' : ℕ, c' ≤ c₁ + c₂ + c₃ + c₄ + h_loc_8047 + c₆ + h_loc_2858 + h_loc_12923 + h_le_2325 + h_loc_1473 + h_arg_1428 + (4 * k + κ + 20) →
      E.AffineRelationSystem c' := fun c' h => BlowupSequenceOpenCover.AffineRelationSystem.mono h hE
  obtain ⟨hU', h_loc_369, h_arg_4359, h_arg_10108, hUX⟩ := NumberFieldIntegration_1.uniform_box_image hU
  have h_loc_15316 : E.EncodingSizeBounds m a E.top := hF E (ok _ (by omega)) m a hm1 hmn h_loc_17113 ha
  have hu₁ := dedekind_valuation E (ok _ (by omega)) r Ê H₁ hr h_arg_4359
  have hu₂ := dedekind_valuation E (ok _ (by omega)) r Ê H₂ hr h_arg_10108
  have h_loc_15330 := hA E (ok _ (by omega)) m r a Ê H₁ A₁ h_loc_15316 hr h_arg_4359 hA₁ hp₁
  have h_loc_19642 := hA E (ok _ (by omega)) m r a Ê H₂ A₂ h_loc_15316 hr h_arg_10108 hA₂ hp₂
  have hn₁ := hN E (ok _ (by omega)) m E.top a (E.combine_residues_mod_target r Ê H₁ E.top) h_loc_15316 hu₁
  have hn₂ := hN E (ok _ (by omega)) m E.top a (E.combine_residues_mod_target r Ê H₂ E.top) h_loc_15316 hu₂
  have hfix := h_ne_zero_818 E (ok _ (by omega)) m r a Ê H₁ H₂ h_loc_15316 hr h_loc_369
  have h_loc_6021 := hS E (ok _ (by omega)) m b q sequence_index_bound (fun ω => (Ê ω, H₁ ω, H₂ ω)) _ hν hb hU' hfix
  have hnR := h_mem_1729 E (ok _ (by omega)) m b q sequence_index_bound hb hUX
  have h_loc_3952 := hG E (ok _ (by omega)) m a ha h_loc_17113
  have int_109 : 100 ≤ E.Z := E.number_field_measure_eq
  have map_zeta_ratio : 1 ≤ E.Z := by linarith
  have h_le_5949 : E.Z ^ (4 * k + κ + 20) ≤ E.sc.T := (ok _ (by omega)).2.1
  have h_le_2487 : (E.Z ^ k) ^ 2 * E.Z ^ 4 = E.Z ^ (2 * k + 4) := by ring
  have pol_110 : ((E.Z ^ k) ^ 2 * E.Z ^ 4) ^ 2 ≤ E.sc.T := by
    rw [h_le_2487, ← pow_mul]
    exact (pow_le_pow_right₀ map_zeta_ratio (by omega)).trans h_le_5949
  have polynomial_relation_iff : (E.Z ^ k) ^ 2 * E.Z ^ 4 * E.Z ^ κ * E.Z ^ 2 ≤ E.sc.T := by
    rw [h_le_2487, ← pow_add, ← pow_add]
    exact (pow_le_pow_right₀ map_zeta_ratio (by omega)).trans h_le_5949
  have hR : isi_100 (E.S.dist_le_of_rare_residue_error (E.residue_family_element b q sequence_index_bound)) ≤ E.Z ^ κ * (E.Z * E.sc.T) :=
    hnR.trans (mul_le_mul_of_nonneg_right hν (mul_nonneg (by linarith) (le_trans (pow_nonneg (by linarith) _) h_le_5949)))
  rw [← h_le_2487] at hΦ hi₁ hi₂ h_loc_6021
  have h_loc_8553 := NumberFieldIntegration_1.cone_scale_estimate int_109 (one_le_pow₀ map_zeta_ratio) (one_le_pow₀ map_zeta_ratio) pol_110 polynomial_relation_iff h_loc_3952 hn₁ hn₂
    hΦ hi₁ hi₂ h_loc_15330 h_loc_19642 hR h_loc_6021
  have h_loc_7251 := hUp E (ok _ (by omega)) r Ê H₁ H₂ hr h_loc_369
  refine hT E (ok _ (by omega)) m r _ a h_loc_15316 (E.combine_residues_mod_target r Ê H₁ E.top) H₂ h_loc_7251 ?_
  rw [h_loc_13445 E (ok _ (by omega)) r Ê H₁ H₂ hr]
  exact h_loc_8553

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover

end
