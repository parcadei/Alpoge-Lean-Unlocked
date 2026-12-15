module

public import P.DyadicRootCertificates_M44890
public import P.SeparatedScaleBounds_M23067
public import P.SquareCornerBoundsMap_M16091
public import P.ExistsFamilyScalingBound_M53457
public import P.IntegrableIndicatorInvIoc_M45220
public import P.AdmissibleTruncatedSub_M48000
public import P.SqrtLogEstimate_M72006
public import P.ResidueConditionMono_M52460

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.CutOutInWeight_1.LieSubalgebraReduction

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility

private theorem affine_relation_scale {σ : Type} {P : σ → RootEnumerationCertificate} {m : ℕ} {k₀ k₁ : ℤ} (θ : ℝ≥0)
    (hP : ∀ α, (P α).AffineRelationSystem m k₀ k₁) (α : σ) : (scale_root_certificates_1 θ P α).AffineRelationSystem m k₀ k₁ := by
  obtain ⟨h1, h2, h3, h4⟩ := hP α
  refine ⟨fun k a b hab => ?_, fun i k => ?_, fun i k hi => ?_, fun i k eva_108 => ?_⟩
  · show min (P α b k) θ ≤ min (P α a k) θ
    exact min_le_min_right θ (h1 k hab)
  · show min (P α i k) θ ≤ 1
    exact (min_le_left _ _).trans (h2 i k)
  · show min (P α i k) θ = 0
    rw [h3 i k hi]
    exact min_eq_left bot_le
  · refine h4 i k fun h0 => eva_108 ?_
    show min (P α i k) θ = 0
    rw [h0]
    exact min_eq_left bot_le

private theorem half_scaled_certificate_sum {σ : Type} (P : σ → RootEnumerationCertificate) :
    scale_root_certificates_2 2 (Sum.elim (scale_root_certificates_1 (1 / 2) P) (scale_root_certificates (1 / 2) P)) = double_root_certificate P := by
  funext x
  cases x <;> rfl

private theorem log_nat_two_pow (k : ℕ) : Real.log ((2 ^ k : ℕ) : ℝ) = k * Real.log 2 := by
  push_cast
  rw [Real.log_pow]

private theorem log_nat_two_pow_mono {k l : ℕ} (exists_compatible_local_transform : k ≤ l) :
    Real.log ((2 ^ k : ℕ) : ℝ) ≤ Real.log ((2 ^ l : ℕ) : ℝ) := by
  rw [log_nat_two_pow, log_nat_two_pow]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast exists_compatible_local_transform) (Real.log_nonneg (by norm_num))

private theorem dyadic_mul_pow_le {T : ℝ} {a b j : ℕ} (hT : 1 ≤ T) (h_loc_547 : T ^ 10 ≤ (2 : ℝ) ^ j)
    (hab : a + j ≤ b) : ((2 ^ a : ℕ) : ℝ) * T ^ 4 ≤ ((2 ^ b : ℕ) : ℝ) := by
  push_cast
  have h4 : T ^ 4 ≤ T ^ 10 := pow_le_pow_right₀ hT (by norm_num)
  calc (2 : ℝ) ^ a * T ^ 4 ≤ 2 ^ a * 2 ^ j := mul_le_mul_of_nonneg_left (h4.trans h_loc_547) (by positivity)
    _ = 2 ^ (a + j) := (pow_add 2 a j).symm
    _ ≤ 2 ^ b := pow_le_pow_right₀ (by norm_num) hab

theorem exists_uniform_modular_scale_bound : ∃ c : ℕ, ∀ {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc z : ℝ}
    {σ : Type} [Fintype σ] [DecidableEq σ] {P : σ → RootEnumerationCertificate} {D R o ε S S₁ hle_112 : ℝ} (e j : ℕ),
    prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc → sc.e ≤ (sc.T ^ c)⁻¹ → finite_ball_condition w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc →
    (∀ α, (P α).AffineRelationSystem m k₀ k₁) → zc ≤ Real.log ((2 ^ (e - 2 * j) : ℕ) : ℝ) → e * Real.log 2 ≤ z → 1 ≤ z →
    2 * (Fintype.card σ : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ) → FiniteIndexData.SeparatedScaleBounds S S₁ hle_112 →
    2 * (Fintype.card σ : ℝ) * z ≤ S₁ → 10 ^ 5 * Real.sqrt (Fintype.card σ * z) * Real.log S₁ ≤ S₁ →
    10 ^ 12 * (S₁ ^ 6 * Real.log S) ≤ S → R ≤ S₁ / 8 → D ≤ S / 10 ^ 11 →
    e * Real.log 2 + 60 * Real.log sc.T ≤ U →
    lo + (c + 30) * Real.log sc.T ≤ U - 30 * Real.log sc.T → zc ≤ lo → 1 ≤ Fintype.card σ → U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) → sc.T ^ 10 ≤ (2 : ℝ) ^ j → (2 : ℝ) ^ j ≤ 2 * sc.T ^ 10 →
    2 * j ≤ e →
    ∀ s : RationalBoxApproximation w sc h η P (fun _ => 2 ^ e) D R o ε,
      ∃ s' : RationalBoxApproximation w sc h η (double_root_certificate P) (fun _ => 2 ^ (e - 2 * j)) (2 * D + 50 * S₁ ^ 6 * Real.log S)
          (2 * R + 5000 * Real.sqrt (Fintype.card σ * z) * Real.log S₁ + hle_112) (2 * o + 70 * hle_112)
          (2 * ε + 4 * o₁ sc),
        s'.y = exists_algebraically_closed_lift 1 (fun _ => 2 ^ (e - 2 * j))
          ((prime_power_residue_family_condition.invariant_siegel_sum (1 / 2) (fun _ : σ => 2 ^ (e - j)) s.y).smul 2) ∧
        ∀ δ : ℝ, prime_power_residue_family_condition.siegel_scale_bounds sc (root_window_weight h η P) s.y lo U δ →
          prime_power_residue_family_condition.siegel_scale_bounds sc (root_window_weight h η (double_root_certificate P)) s'.y lo (U - 30 * Real.log sc.T) (2 * δ + 4 * o₁ sc) := by
  obtain ⟨c₁, hsplit⟩ := ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.exists_residue_scaling_bound
  obtain ⟨c₂, eval_weighted_homogeneous_smul_1⟩ := exists_family_scaling_bound
  obtain ⟨c₃, hres⟩ := ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.exists_ultrascale_exponent
  refine ⟨max c₁ (max c₂ c₃), ?_⟩
  intro w sc h η m k₀ k₁ lo U zc z σ _ _ P D R o ε S S₁ hle_112 e j hT hce hSup hP bounded_integral_weighted_coeff h_lt_176 coordinate_height_bound_one hcard h_loc_4634
    h_loc_14249 h_loc_24654 hS hR hD hU hlo h_loc_6987 h_cont_80 hUT h_loc_547 h_loc_10535 h_le_6828 s
  rw [← half_scaled_certificate_sum P]
  have pol_110 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have polynomial_relation_iff : (2 : ℝ) ≤ sc.T := le_trans ((by norm_num : (2 : ℝ) ≤ 10).trans (le_self_pow₀ (by norm_num) (by norm_num))) hT.1
  have hL : 0 ≤ Real.log sc.T := Real.log_nonneg pol_110
  have h_loc_12517 : ∀ c, c ≤ max c₁ (max c₂ c₃) → sc.e ≤ (sc.T ^ c)⁻¹ := fun c hc =>
    hce.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ pol_110 hc))
  have h_loc_2220 := h_loc_4634.bound_refl
  have h_loc_6710 := h_loc_4634.power_lower_bound
  have hδ1 := h_loc_4634.inv_scale_le
  have hδ2 := h_loc_4634.inv_le_one_1
  have prime_bound_le : 0 ≤ hle_112 := le_trans (by positivity) hδ1
  have h_le_6265 : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
  have h_le_6312 : 0 ≤ Real.log S₁ := Real.log_nonneg (by linarith)
  have hy0 : 0 ≤ S₁ ^ 6 * Real.log S := mul_nonneg (by positivity) h_le_6265
  have hx0 : 0 ≤ Real.sqrt (Fintype.card σ * z) * Real.log S₁ :=
    mul_nonneg (Real.sqrt_nonneg _) h_le_6312
  have hcz : 0 ≤ (Fintype.card σ : ℝ) * z := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have h_le_1152 : (Fintype.card (σ ⊕ σ) : ℝ) = 2 * Fintype.card σ := by
    rw [Fintype.card_sum]
    push_cast
    ring
  have hσ2 : 1 ≤ Fintype.card (σ ⊕ σ) := by
    rw [Fintype.card_sum]; omega
  have hloc : ∀ c' : ℕ, c' ≤ max c₁ (max c₂ c₃) →
      lo + (c' + 30) * Real.log sc.T ≤ U - 30 * Real.log sc.T := fun c' hc' => by
    have hm := mul_le_mul_of_nonneg_right
      (show (c' : ℝ) ≤ ((max c₁ (max c₂ c₃) : ℕ) : ℝ) by exact_mod_cast hc') hL
    linarith
  have h_le_7863 : Real.sqrt (Fintype.card (σ ⊕ σ) * z) = Real.sqrt 2 * Real.sqrt (Fintype.card σ * z) := by
    rw [h_le_1152, mul_assoc, Real.sqrt_mul (by norm_num)]
  have det_eq_weight_two_minor : Real.sqrt 2 ≤ 3 / 2 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  have hx2 : Real.sqrt 2 * (Real.sqrt (Fintype.card σ * z) * Real.log S₁) ≤
      3 / 2 * (Real.sqrt (Fintype.card σ * z) * Real.log S₁) := mul_le_mul_of_nonneg_right det_eq_weight_two_minor hx0
  have h_loc_10870 : ∀ {k : ℕ}, k ≤ e → Real.log ((2 ^ k : ℕ) : ℝ) ≤ e * Real.log 2 := fun hk =>
    (log_nat_two_pow_mono hk).trans (le_of_eq (log_nat_two_pow e))
  have h_le_2976 : zc ≤ Real.log ((2 ^ (e - j) : ℕ) : ℝ) := bounded_integral_weighted_coeff.trans (log_nat_two_pow_mono (by omega))
  have h_ne_zero_1266 : zc ≤ Real.log ((2 ^ e : ℕ) : ℝ) := bounded_integral_weighted_coeff.trans (log_nat_two_pow_mono (by omega))
  have h_loc_22309 : ∀ α : σ ⊕ σ,
      zc ≤ Real.log ((Sum.elim (fun _ : σ => 2 ^ e) (fun _ : σ => 2 ^ (e - j)) α : ℕ) : ℝ) := by
    rintro (a | a)
    exacts [h_ne_zero_1266, h_le_2976]
  have h_mem_1551 : ∀ α : σ ⊕ σ,
      Real.log ((Sum.elim (fun _ : σ => 2 ^ e) (fun _ : σ => 2 ^ (e - j)) α : ℕ) : ℝ) ≤ e * Real.log 2 := by
    rintro (a | a)
    exacts [h_loc_10870 le_rfl, h_loc_10870 (by omega)]
  have hP' : ∀ α, (Sum.elim (scale_root_certificates_1 (1 / 2) P) (scale_root_certificates (1 / 2) P) α).AffineRelationSystem m k₀ k₁ := by
    rintro (a | a)
    exacts [affine_relation_scale _ hP a, affine_relations_scale _ hP a]
  have hκ : ∀ α i k, (2 : ℝ≥0) * Sum.elim (scale_root_certificates_1 (1 / 2) P) (scale_root_certificates (1 / 2) P) α i k ≤ 1 := by
    rintro (a | a) i k
    · show 2 * min (P a i k) (1 / 2) ≤ 1
      calc (2 : ℝ≥0) * min (P a i k) (1 / 2) ≤ 2 * (1 / 2) := by gcongr; exact min_le_right _ _
        _ = 1 := by norm_num
    · show 2 * (P a i k - 1 / 2) ≤ 1
      have h1 : P a i k - 1 / 2 ≤ 1 / 2 := by
        rw [tsub_le_iff_right, add_halves]
        exact (hP a).2.1 i k
      calc (2 : ℝ≥0) * (P a i k - 1 / 2) ≤ 2 * (1 / 2) := by gcongr
        _ = 1 := by norm_num
  have hθ : (sc.T)⁻¹ ≤ ((1 / 2 : ℝ≥0) : ℝ) := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    norm_num
    linarith
  obtain ⟨s₁, hy₁, hab₁⟩ := hsplit (w := w) (sc := sc) (h := h) (η := η) (m := m) (k₀ := k₀) (k₁ := k₁)
    (lo := lo) (U := U) (zc := zc) (z := z) (P := P) (q := fun _ => 2 ^ e) (1 / 2)
    (fun _ => 2 ^ (e - j)) hT (h_loc_12517 c₁ (le_max_left _ _)) hSup hP (fun _ => h_ne_zero_1266)
    (fun _ => (h_loc_10870 le_rfl).trans h_lt_176) coordinate_height_bound_one (by linarith) h_loc_4634 (by linarith) (by linarith)
    (by linarith) (fun _ => by linarith [h_loc_10870 (le_refl e)]) (by linarith [hloc c₁ (le_max_left _ _)]) h_loc_6987 hUT hθ
    (by norm_num) (fun _ => dyadic_mul_pow_le pol_110 h_loc_547 (by omega)) (fun _ => h_le_2976) h_cont_80 (by linarith) s
  obtain ⟨s₂, hy₂, hab₂⟩ := eval_weighted_homogeneous_smul_1 (w := w) (sc := sc) (h := h) (η := η) (m := m) (k₀ := k₀) (k₁ := k₁)
    (lo := lo) (U := U - 10 * Real.log sc.T) (zc := zc) (z := z) (σ := σ ⊕ σ)
    (P := Sum.elim (scale_root_certificates_1 (1 / 2) P) (scale_root_certificates (1 / 2) P))
    (q := Sum.elim (fun _ : σ => 2 ^ e) (fun _ : σ => 2 ^ (e - j))) (2 : ℝ≥0) hT
    (h_loc_12517 c₂ (le_trans (le_max_left _ _) (le_max_right _ _))) (finite_ball_condition.mono (by linarith) hSup) hP' h_loc_22309
    (fun α => (h_mem_1551 α).trans h_lt_176) coordinate_height_bound_one (by rw [h_le_1152]; linarith) h_loc_4634 (by push_cast; linarith)
    (by rw [h_le_1152]; linarith) (by push_cast; linarith) (fun α => by linarith [h_mem_1551 α])
    (by linarith [hloc c₂ (le_trans (le_max_left _ _) (le_max_right _ _))]) h_loc_6987 hσ2
    (by linarith) (by norm_num) (by norm_num) hκ s₁
  obtain ⟨s₃, h_ne_zero_942, h_le_5520⟩ := hres (w := w) (sc := sc) (h := h) (η := η) (m := m) (k₀ := k₀) (k₁ := k₁)
    (lo := lo) (U := U - 10 * Real.log sc.T - 10 * Real.log sc.T) (zc := zc) (z := z) (σ := σ ⊕ σ)
    (P := scale_root_certificates_2 2 (Sum.elim (scale_root_certificates_1 (1 / 2) P) (scale_root_certificates (1 / 2) P)))
    (q := Sum.elim (fun _ : σ => 2 ^ e) (fun _ : σ => 2 ^ (e - j))) (fun _ => 2 ^ (e - 2 * j)) hT
    (h_loc_12517 c₃ (le_trans (le_max_right _ _) (le_max_right _ _))) (finite_ball_condition.mono (by linarith) hSup)
    (fun α => by rw [half_scaled_certificate_sum P]; exact affine_relation_sum_index hP α) h_loc_22309 (fun α => (h_mem_1551 α).trans h_lt_176) coordinate_height_bound_one
    (by rw [h_le_1152]; linarith) h_loc_4634 (by push_cast; linarith) (by rw [h_le_1152]; linarith)
    (by push_cast; linarith) (fun α => by linarith [h_mem_1551 α])
    (by linarith [hloc c₃ (le_trans (le_max_right _ _) (le_max_right _ _))]) h_loc_6987 (by linarith)
    (by
      rintro (a | a)
      exacts [dyadic_mul_pow_le pol_110 h_loc_547 (by omega), dyadic_mul_pow_le pol_110 h_loc_547 (by omega)])
    (fun _ => bounded_integral_weighted_coeff) hσ2 s₂
  obtain ⟨s₄, h_arg_14350⟩ := RationalBoxApproximation.mono (D' := 2 * D + 50 * S₁ ^ 6 * Real.log S)
    (R' := 2 * R + 5000 * Real.sqrt (Fintype.card σ * z) * Real.log S₁ + hle_112) (o' := 2 * o + 70 * hle_112)
    (ε' := 2 * ε + 4 * o₁ sc) (by push_cast; linarith) (by rw [h_le_7863]; push_cast; linarith)
    (by push_cast; linarith) (by push_cast; linarith) s₃
  refine ⟨s₄, ?_, fun δ hδ => ?_⟩
  · rw [h_arg_14350, h_ne_zero_942, hy₂, hy₁]
  · rw [h_arg_14350]
    exact residue_condition_mono (by linarith) (by push_cast; linarith) (h_le_5520 _ (hab₂ _ (hab₁ δ hδ)))

end ExtendedRiemannHypothesis_1.CutOutInWeight_1.LieSubalgebraReduction
