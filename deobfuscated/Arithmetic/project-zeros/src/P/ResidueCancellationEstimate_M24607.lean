module
public import P.UnimodularLiftExtension_M34624

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace ExtendedRiemannHypothesis_1.BlockNormalForm
open com_125 Ari_102 MetricCone weighted_atlas_transform

variable {A : DenseRationalPlaceSystem} (P : Nat.Primes)

theorem residue_cancellation_estimate {k : ℕ} (D : weighted_atlas_transform.Data_1 A.M k) {lo hi : ℝ≥0} (hlo : 0 < lo) (hlh : lo ≤ hi)
    (h_loc_12721 : (hi / lo : ℝ) ≤ 19 / 10) {T₀ h_loc_7208 F₁ : A.M.F} (F₂ : Fin 2 → A.M.F)
    (hT : A.map_105 P T₀ ⊞₂ A.map_105 P h_loc_7208 = 0)
    (hF : ∀ v, A.map_105 P F₁ ⊞₂ A.map_105 P (F₂ v) = A.map_105 P T₀) {R q : ℕ} (hq : 2 * R ≤ q) {y : A.M.F}
    (x : Fin 2 → A.M.F) (hy : is_bounded_integral_filtration y R) (hx : ∀ v, is_bounded_integral_filtration (x v) R) {δ : ℝ} (h_loc_14963 : dist y (hi • F₁) ≤ δ)
    (hxd : ∀ v, dist (x v) (lo • F₂ v) ≤ δ) {α₁ α₂ b r : ℝ}
    (h₁ : α₁ ≤ D.exi_107.matrix_action_weight (projective_point_matrix OnePoint.infty) y R - D.exi_107.coefficient_bound_of_algebraic_independence)
    (h₂ : ∀ v : Fin 2, α₂ ≤ D.exi_107.matrix_action_weight (gal_200 ((v : ℕ) : ℤ)) (x v) R) (hb : -b ≤ ∑ w, matrix_family_bilinear_form (D.z w) h_loc_7208)
    (hr : isi_100 (D.exi_107.exi_113 (0, 1)) ≤ r) :
    ∑ v : ZMod P, valuation_neighborhood_condition P D.exi_107 v q ≤
      20 * max ((hi : ℝ) * b - α₁ - (hi / lo : ℝ) * α₂ + (1 + (hi / lo : ℝ)) * δ * r) 0 := by
  classical
  set κ : ℝ := (hi / lo : ℝ) with h_arg_9161
  have h_loc_22453 : (0 : ℝ) < lo := by exact_mod_cast hlo
  have h_loc_8506 : 0 ≤ κ := div_nonneg (NNReal.coe_nonneg hi) h_loc_22453.le
  have h_loc_5101 : κ * lo = hi := by rw [h_arg_9161]; field_simp
  have hr0 : 0 ≤ r := le_trans (MetricCone.matrix_norm_nonneg _) hr
  set o' : ℝ := (hi : ℝ) * b - α₁ - κ * α₂ + (1 + κ) * δ * r with ho'
  have key : ∀ v' : Fin 2, ∑ w, valuation_neighborhood_condition P D.exi_107 w q ≤ κ * valuation_neighborhood_condition P D.exi_107 ((((v' : ℕ) : ℤ)) : ZMod P) q + o' := by
    intro v'
    set p : prime_field_alg_closure P × prime_field_alg_closure P := (kronecker_mul_vec_apply_1 P ((((v' : ℕ) : ℤ)) : ZMod P), 1) with h_arg_135
    have hp : p ≠ 0 := fun h0 => one_ne_zero (congrArg Prod.snd h0)
    set H := residue_pair_value_2 P D.exi_107 p with hH
    have hp' : ((0 : ℚ), (1 : ℚ)) ≠ 0 := fun h0 => one_ne_zero (congrArg Prod.snd h0)
    have h_le_6175 : isi_100 H ≤ r := by
      have h_loc_11455 := theta_level_eq_1 P D.exi_107 hp hp'
      have h1 : isi_100 H ^ 2 = isi_100 (D.exi_107.exi_113 (0, 1)) ^ 2 := by
        rw [Mri_100.norm_sq_eq_integral_sq, Mri_100.norm_sq_eq_integral_sq, hH, h_loc_11455]
      have ha := MetricCone.matrix_norm_nonneg H
      have hb' := MetricCone.matrix_norm_nonneg (D.exi_107.exi_113 (0, 1))
      nlinarith
    have hI := valuation_neighborhood_le_bilinear P D.exi_107 hy q hp
    have h_loc_18809 := valuation_neighborhood_add_bound P D.exi_107 ((v' : ℕ) : ℤ) (hx v') hq
    have hpos := residue_pair_value_estimate P D hp h_loc_7208
    have h_mem_599 := MetricCone.pairing_box_add_of_opposite H (A.map_105 P T₀) (A.map_105 P h_loc_7208)
    rw [hT, MetricCone.bilinear_form_zero_right] at h_mem_599
    have h_loc_13928 := MetricCone.pairing_box_add_of_opposite H (A.map_105 P F₁) (A.map_105 P (F₂ v'))
    rw [hF v'] at h_loc_13928
    have hy1 : |matrix_family_bilinear_form H (A.map_105 P y) - matrix_family_bilinear_form H (A.map_105 P (hi • F₁))| ≤ isi_100 H * dist (A.map_105 P y) (A.map_105 P (hi • F₁)) :=
      MetricCone.pairing_sub_profile_bound _ _ _
    have hx1 : |matrix_family_bilinear_form H (A.map_105 P (x v')) - matrix_family_bilinear_form H (A.map_105 P (lo • F₂ v'))| ≤
        isi_100 H * dist (A.map_105 P (x v')) (A.map_105 P (lo • F₂ v')) := MetricCone.pairing_sub_profile_bound _ _ _
    have hdy : dist (A.map_105 P y) (A.map_105 P (hi • F₁)) ≤ δ := le_trans (Ari_102.PrimeLocalAnalysis.dist_map_to_residue_field_le P _ _) h_loc_14963
    have hdx : dist (A.map_105 P (x v')) (A.map_105 P (lo • F₂ v')) ≤ δ :=
      le_trans (Ari_102.PrimeLocalAnalysis.dist_map_to_residue_field_le P _ _) (hxd v')
    rw [DenseRationalPlaceSystem.map_to_residue_field_smul_2, MetricCone.matrix_family_bilinear_form_smul_right] at hy1
    rw [DenseRationalPlaceSystem.map_to_residue_field_smul_2] at hdy
    rw [DenseRationalPlaceSystem.map_to_residue_field_smul_2, MetricCone.matrix_family_bilinear_form_smul_right] at hx1
    rw [DenseRationalPlaceSystem.map_to_residue_field_smul_2] at hdx
    have hny : isi_100 H * dist (A.map_105 P y) (hi • A.map_105 P F₁) ≤ r * δ :=
      mul_le_mul h_le_6175 hdy dist_nonneg hr0
    have hnx : isi_100 H * dist (A.map_105 P (x v')) (lo • A.map_105 P (F₂ v')) ≤ r * δ :=
      mul_le_mul h_le_6175 hdx dist_nonneg hr0
    have hy2 := (abs_le.1 hy1).2
    have hx2 := (abs_le.1 hx1).2
    have hc : (lo : ℝ) * matrix_family_bilinear_form H (A.map_105 P (F₂ v')) ≥ α₂ - valuation_neighborhood_condition P D.exi_107 ((((v' : ℕ) : ℤ)) : ZMod P) q - r * δ := by
      have := h₂ v'; linarith
    have hc' : (hi : ℝ) * matrix_family_bilinear_form H (A.map_105 P (F₂ v')) ≥
        κ * (α₂ - valuation_neighborhood_condition P D.exi_107 ((((v' : ℕ) : ℤ)) : ZMod P) q - r * δ) := by
      have := mul_le_mul_of_nonneg_left hc h_loc_8506
      rw [← h_loc_5101]; nlinarith [this]
    have hbt : matrix_family_bilinear_form H (A.map_105 P T₀) ≤ b := by linarith
    have ha : (hi : ℝ) * matrix_family_bilinear_form H (A.map_105 P F₁) ≤ (hi : ℝ) * (b - matrix_family_bilinear_form H (A.map_105 P (F₂ v'))) :=
      mul_le_mul_of_nonneg_left (by linarith) (NNReal.coe_nonneg hi)
    rw [ho']
    nlinarith [h₁, hI, h_loc_18809, hy2, hny, hc', ha]
  have com_109 : ∑ w, valuation_neighborhood_condition P D.exi_107 w q ≤ κ * valuation_neighborhood_condition P D.exi_107 0 q + o' := by simpa using key 0
  have shifted_commutator_sandwich_eq_zero : ∑ w, valuation_neighborhood_condition P D.exi_107 w q ≤ κ * valuation_neighborhood_condition P D.exi_107 1 q + o' := by simpa using key 1
  have hei_103 : (0 : ZMod P) ≠ 1 := by
    haveI : Fact (1 < (P : ℕ)) := ⟨P.2.one_lt⟩
    exact zero_ne_one
  have h_loc_4651 : valuation_neighborhood_condition P D.exi_107 0 q + valuation_neighborhood_condition P D.exi_107 1 q ≤ ∑ w, valuation_neighborhood_condition P D.exi_107 w q := by
    have := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ ({0, 1} : Finset (ZMod P)))
      (fun w _ _ => neighborhood_value_nonneg P D.exi_107 w q)
    rwa [Finset.sum_pair hei_103] at this
  have hm0 := neighborhood_value_nonneg P D.exi_107 0 q
  have hm1 := neighborhood_value_nonneg P D.exi_107 1 q
  have hmax : o' ≤ max o' 0 := le_max_left _ _
  rcases le_total (valuation_neighborhood_condition P D.exi_107 0 q) (valuation_neighborhood_condition P D.exi_107 1 q) with h | h
  · have := mul_le_mul_of_nonneg_right h_loc_12721 hm0
    linarith
  · have := mul_le_mul_of_nonneg_right h_loc_12721 hm1
    linarith

theorem residue_data_extension {k : ℕ} (hk : 1 ≤ k) (D : weighted_atlas_transform.Data_1 A.M k) (h_loc_3007 : weighted_atlas_transform.Data_1 A.M (k + 1))
    (Isr_100 : Fin 2 → weighted_atlas_transform.Data_1 A.M (k + 1))
    (hgi : ∀ w : Fin k, h_loc_3007.g w.castSucc = D.g w) (hzi : ∀ w : Fin k, h_loc_3007.z w.castSucc = D.z w)
    (h_integrable_31 : ∀ w : Fin k, h_loc_3007.R w.castSucc = D.R w)
    (h_loc_6259 : ∀ v (w : Fin k), (Isr_100 v).g w.castSucc = D.g w) (bounded_specialize_integer_variables : ∀ v (w : Fin k), (Isr_100 v).z w.castSucc = D.z w)
    (h_loc_16840 : ∀ v (w : Fin k), (Isr_100 v).R w.castSucc = D.R w)
    {lo hi : ℝ≥0} (hlo : 0 < lo) (hlh : lo ≤ hi) (h_loc_12721 : (hi / lo : ℝ) ≤ 19 / 10)
    {T₀ h_loc_7208 F₁ : A.M.F} (F₂ : Fin 2 → A.M.F) (hT : A.map_105 P T₀ ⊞₂ A.map_105 P h_loc_7208 = 0)
    (hF : ∀ v, A.map_105 P F₁ ⊞₂ A.map_105 P (F₂ v) = A.map_105 P T₀) {R q : ℕ} (hq : 2 * R ≤ q) {y : A.M.F}
    (x : Fin 2 → A.M.F) (hy : is_bounded_integral_filtration y R) (hx : ∀ v, is_bounded_integral_filtration (x v) R)
    (h_loc_8979 : h_loc_3007.g (Fin.last k) = projective_point_matrix OnePoint.infty) (h_loc_2755 : h_loc_3007.z (Fin.last k) = y)
    (h_mem_1243 : h_loc_3007.R (Fin.last k) = R)
    (hgl : ∀ v : Fin 2, (Isr_100 v).g (Fin.last k) = gal_200 ((v : ℕ) : ℤ)) (h_le_1280 : ∀ v, (Isr_100 v).z (Fin.last k) = x v)
    (h_loc_10868 : ∀ v, (Isr_100 v).R (Fin.last k) = R)
    {δ : ℝ} (h_loc_14963 : dist y (hi • F₁) ≤ δ) (hxd : ∀ v, dist (x v) (lo • F₂ v) ≤ δ)
    {IsBoundedIndependentPresentation D₁ m₁ m₂ err : ℝ} (hlo_101 : 0 ≤ err)
    (hz : ∀ w, (k : ℝ) ^ 2 * isi_100 (D.z w) ^ 2 ≤ (k : ℝ) ^ 2 * IsBoundedIndependentPresentation + err)
    (hh : isi_100 (D.exi_107.exi_113 (0, 1)) ^ 2 ≤ (k : ℝ) ^ 2 * IsBoundedIndependentPresentation - 2 * k * D₁ + err)
    (hinf : (k : ℝ) ^ 2 * IsBoundedIndependentPresentation + 2 * k * hi * m₁ - err ≤ isi_100 (h_loc_3007.exi_107.exi_113 (0, 1)) ^ 2)
    (wed_100 : ∀ v, (k : ℝ) ^ 2 * IsBoundedIndependentPresentation - 2 * k * D₁ + 2 * k * lo * m₂ - err ≤ isi_100 ((Isr_100 v).exi_107.exi_113 (0, 1)) ^ 2)
    (hb : -(k * hi * (m₁ + m₂)) - err ≤ hi * ∑ w, matrix_family_bilinear_form (D.z w) h_loc_7208)
    (h_loc_7254 : isi_100 y ^ 2 ≤ err) (hxn : ∀ v, isi_100 (x v) ^ 2 ≤ err) (hδ : δ * isi_100 (D.exi_107.exi_113 (0, 1)) ≤ err) :
    ∑ v : ZMod P, valuation_neighborhood_condition P D.exi_107 v q ≤ 300 * err := by
  have hp : ((0 : ℚ), (1 : ℚ)) ≠ 0 := by simp
  have h_loc_22453 : (0 : ℝ) < lo := by exact_mod_cast hlo
  have h_loc_4268 : (0 : ℝ) < hi := lt_of_lt_of_le h_loc_22453 (by exact_mod_cast hlh)
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have valuation_condition_of_analytic_hypotheses : (0 : ℝ) < (k : ℝ) ^ 2 := by positivity
  set r := isi_100 (D.exi_107.exi_113 (0, 1)) with h_arg_1849
  have h_le_3333 : 0 ≤ IsBoundedIndependentPresentation + err / (k : ℝ) ^ 2 := by
    have h0 := hz ⟨0, hk⟩
    have : 0 ≤ (k : ℝ) ^ 2 * IsBoundedIndependentPresentation + err := le_trans (by positivity) h0
    have : 0 ≤ ((k : ℝ) ^ 2 * IsBoundedIndependentPresentation + err) / (k : ℝ) ^ 2 := div_nonneg this valuation_condition_of_analytic_hypotheses.le
    calc (0 : ℝ) ≤ ((k : ℝ) ^ 2 * IsBoundedIndependentPresentation + err) / (k : ℝ) ^ 2 := this
      _ = IsBoundedIndependentPresentation + err / (k : ℝ) ^ 2 := by field_simp
  have hζ : ∀ w, isi_100 (D.z w) ≤ Real.sqrt (IsBoundedIndependentPresentation + err / (k : ℝ) ^ 2) := by
    intro w
    have h1 : isi_100 (D.z w) ^ 2 ≤ IsBoundedIndependentPresentation + err / (k : ℝ) ^ 2 := by
      have h2 := hz w
      calc isi_100 (D.z w) ^ 2 = ((k : ℝ) ^ 2 * isi_100 (D.z w) ^ 2) / (k : ℝ) ^ 2 := by field_simp
        _ ≤ ((k : ℝ) ^ 2 * IsBoundedIndependentPresentation + err) / (k : ℝ) ^ 2 := by gcongr
        _ = IsBoundedIndependentPresentation + err / (k : ℝ) ^ 2 := by field_simp
    have h3 := Real.abs_le_sqrt h1
    rwa [abs_of_nonneg (MetricCone.matrix_norm_nonneg _)] at h3
  have con_105 := local_test_quadratic_bound D hζ hp
  rw [Real.sq_sqrt h_le_3333] at con_105
  have h_le_2147 : D.exi_107.coefficient_bound_of_algebraic_independence ≤ ((k : ℝ) ^ 2 * IsBoundedIndependentPresentation + err - r ^ 2) / 2 := by
    have : (k : ℝ) ^ 2 * (IsBoundedIndependentPresentation + err / (k : ℝ) ^ 2) = (k : ℝ) ^ 2 * IsBoundedIndependentPresentation + err := by field_simp
    rw [this] at con_105
    exact con_105
  have hci := extended_pair_norm_bound D h_loc_3007 hgi hzi h_integrable_31 hp
  rw [h_loc_8979, h_loc_2755, h_mem_1243] at hci
  have h₁ : (k : ℝ) * hi * m₁ - 2 * err ≤ D.exi_107.matrix_action_weight (projective_point_matrix OnePoint.infty) y R - D.exi_107.coefficient_bound_of_algebraic_independence := by
    nlinarith [hci, hinf, h_loc_7254, h_le_2147]
  have h₂ : ∀ w : Fin 2, (k : ℝ) * lo * m₂ - 2 * err ≤ D.exi_107.matrix_action_weight (gal_200 ((w : ℕ) : ℤ)) (x w) R := by
    intro w
    have h_le_1258 := extended_pair_norm_bound D (Isr_100 w) (h_loc_6259 w) (bounded_specialize_integer_variables w) (h_loc_16840 w) hp
    rw [hgl w, h_le_1280 w, h_loc_10868 w] at h_le_1258
    nlinarith [h_le_1258, wed_100 w, hxn w, hh]
  have hb' : -((k : ℝ) * (m₁ + m₂) + err / hi) ≤ ∑ w, matrix_family_bilinear_form (D.z w) h_loc_7208 := by
    have : -((k : ℝ) * (m₁ + m₂) + err / hi) = (-(k * hi * (m₁ + m₂)) - err) / hi := by
      field_simp
      ring
    rw [this, div_le_iff₀ h_loc_4268]
    linarith [hb]
  have key := residue_cancellation_estimate P D hlo hlh h_loc_12721 F₂ hT hF hq x hy hx h_loc_14963 hxd h₁ h₂ hb' le_rfl
  have hq' : (0 : ℝ) ≤ (hi / lo : ℝ) := by positivity
  have ho : (hi : ℝ) * ((k : ℝ) * (m₁ + m₂) + err / hi) - ((k : ℝ) * hi * m₁ - 2 * err) -
      (hi / lo : ℝ) * ((k : ℝ) * lo * m₂ - 2 * err) + (1 + (hi / lo : ℝ)) * δ * r ≤ 15 * err := by
    have e1 : (hi : ℝ) * ((k : ℝ) * (m₁ + m₂) + err / hi) = k * hi * (m₁ + m₂) + err := by
      field_simp
    have e2 : (hi / lo : ℝ) * ((k : ℝ) * lo * m₂ - 2 * err) = k * hi * m₂ - (hi / lo : ℝ) * (2 * err) := by
      field_simp
    rw [e1, e2]
    have : (1 + (hi / lo : ℝ)) * δ * r ≤ (1 + (hi / lo : ℝ)) * err := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hδ (by positivity)
    nlinarith [this, hq', hlo_101, mul_le_mul_of_nonneg_right h_loc_12721 hlo_101]
  calc ∑ v : ZMod P, valuation_neighborhood_condition P D.exi_107 v q ≤ 20 * max _ 0 := key
    _ ≤ 20 * (15 * err) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact max_le ho (by positivity)
    _ = 300 * err := by ring

end ExtendedRiemannHypothesis_1.BlockNormalForm
