module
public import P.UniformScaleEstimate_M87392
public import P.FiniteWeightedFiberBound_M01786
public import P.SiegelUniformizationCoordinate_M48199
public import P.CartierImageOfWeightedFiber_M35879
public import P.ExistsUniformNodeBound_M84754
public import P.ExistsWeightApproximation_M67128
public import P.LocalizedIndicatorWeightSubEq_M07097
public import P.IntegralBoundLeOne_M09622

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.FiniteEventMeasure

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.Filter

theorem weighted_fiber_estimate_smul {w : com_125.FlatUltrafilterModel} {x : w.A.M.F} {R D e : ℝ} (h : w.WeightedFiberEstimate x R D e) (c : ℝ≥0) :
    w.WeightedFiberEstimate (c • x) (c * R) (c * D) (c * e) := by
  obtain ⟨y, hy, hd⟩ := h
  refine ⟨c • y, IsRat.smul w.exists_bihomogeneous_coordinates hy c, ?_⟩
  rw [MetricCone.dist_smul_smul]
  exact mul_le_mul_of_nonneg_left hd c.2

theorem polynomial_parameter_estimate {w : com_125.FlatUltrafilterModel} {σ : Type} [Fintype σ] (x : σ → w.A.M.F) (c : σ → ℝ≥0)
    (K : ℝ≥0) (hK : 1 ≤ K) (hc : ∀ i, c i ≤ K) (ω : indexed_polynomial_family_parameter_condition) {G e₀ : ℝ} (hG : 1 ≤ G) (he₀ : 0 < e₀)
    (polynomial_height_condition_holds_8 : (K : ℝ) * e₀ ≤ 1) (hx0 : ∀ i, (x i).mul_volume_ball_le_lintegral_of_circle_average = 0) (hx : ∀ i, w.WeightedFiberEstimate (x i) G G e₀)
    (hΛ : 8 * (((Fintype.card σ + 1 : ℕ) : ℝ) * (K * G + 2)) * ((Fintype.card σ + 1 : ℕ) : ℝ) ^ 3 *
      (((Fintype.card σ + 1 : ℕ) : ℝ) * (K * G) + 2000 * ((Fintype.card σ + 1 : ℕ) : ℝ) *
        (((Fintype.card σ + 1 : ℕ) : ℝ) * (K * G + 2)) *
        Real.log (2 * (((Fintype.card σ + 1 : ℕ) : ℝ) * (K * G + 2)) / (K * e₀))) / 1 ^ 3 ≤ ω.Λ) :
    w.WeightedFiberEstimate (prime_power_fiber_scaling_finset_sum Finset.univ fun i => c i • x i)
      (2 * (((Fintype.card σ + 1 : ℕ) : ℝ) * (K * G + 2)))
      (((Fintype.card σ + 1 : ℕ) : ℝ) * (K * G) + 2000 * ((Fintype.card σ + 1 : ℕ) : ℝ) *
        (((Fintype.card σ + 1 : ℕ) : ℝ) * (K * G + 2)) *
        Real.log (2 * (((Fintype.card σ + 1 : ℕ) : ℝ) * (K * G + 2)) / (K * e₀)))
      (20 * ((Fintype.card σ + 1 : ℕ) : ℝ) * (K * e₀)) := by
  have hK0 : (0 : ℝ≥0) < K := lt_of_lt_of_le one_pos hK
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hcx : (fun i => c i • x i) = fun i => (c i / K) • (K • x i) := by
    funext i
    rw [smul_smul, div_mul_cancel₀ _ hK0.ne']
  rw [hcx]
  refine (com_125.FlatUltrafilterModel.finite_weighted_fiber_bound w Finset.univ (N := Fintype.card σ + 1) (by simp) (by omega)
    (fun i => K • x i) (fun i => c i / K) ω (R₀ := K * G) (B₀ := K * G) (e₀ := K * e₀) (e₁ := 1)
    (fun i _ => by rw [Mri_100.residue_weight_eq_succ, hx0 i, mul_zero])
    (fun i _ => weighted_fiber_estimate_smul (hx i) K)
    (fun i _ => by rw [div_le_one hK0]; exact hc i)
    (by nlinarith) (by positivity) (by positivity) polynomial_height_condition_holds_8 one_pos rfl hΛ).1

theorem scaled_invariant_pair_bound {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ}
    [∀ α, NeZero (q α)] {a : ℕ → ℝ → ℝ≥0} (J : ∀ α, w.InvariantPairApproximation sc (q α) a) (c : σ → ℝ≥0) (K : ℝ≥0) (hK : 1 ≤ K)
    (hc : ∀ i, c i ≤ K) {e₀ : ℝ} (he₀ : 0 < e₀) (hee : sc.e ≤ e₀) (polynomial_height_condition_holds_8 : (K : ℝ) * e₀ ≤ 1)
    (hΛ : 8 * (((Fintype.card σ + 1 : ℕ) : ℝ) * (K * sc.G + 2)) * ((Fintype.card σ + 1 : ℕ) : ℝ) ^ 3 *
      (((Fintype.card σ + 1 : ℕ) : ℝ) * (K * sc.G) + 2000 * ((Fintype.card σ + 1 : ℕ) : ℝ) *
        (((Fintype.card σ + 1 : ℕ) : ℝ) * (K * sc.G + 2)) *
        Real.log (2 * (((Fintype.card σ + 1 : ℕ) : ℝ) * (K * sc.G + 2)) / (K * e₀))) / 1 ^ 3 ≤ sc.ω.Λ) :
    FiniteIndexData.cartier_image_condition (Inv_100.wei_100 fun α => Inv_100.smul (c α) (J α).toEquivariantApproximation.toInv_100)
      (2 * (((Fintype.card σ + 1 : ℕ) : ℝ) * (K * sc.G + 2)))
      (((Fintype.card σ + 1 : ℕ) : ℝ) * (K * sc.G) + 2000 * ((Fintype.card σ + 1 : ℕ) : ℝ) *
        (((Fintype.card σ + 1 : ℕ) : ℝ) * (K * sc.G + 2)) *
        Real.log (2 * (((Fintype.card σ + 1 : ℕ) : ℝ) * (K * sc.G + 2)) / (K * e₀)))
      (20 * ((Fintype.card σ + 1 : ℕ) : ℝ) * (K * e₀)) := by
  intro X hX
  have h_loc_2332 : ∀ α, siegel_uniformization_1 (fun o => X o α) := com_125.siegel_uniformization_coordinate_3 (X := fun α o => X o α) hX
  have hG : (1 : ℝ) ≤ sc.G := by linarith [sc.hundred_le_thirtieth_power, sc.cubic_splitting_bound]
  exact polynomial_parameter_estimate (fun α => (J α).Y fun o => X o α) c K hK hc sc.ω hG he₀ polynomial_height_condition_holds_8
    (fun α => (J α).mean _ (h_loc_2332 α)) (fun α => FlatUltrafilterModel.WeightedFiberEstimate.mono w ((J α).approx _ (h_loc_2332 α)) le_rfl le_rfl hee) hΛ

open Ari_102.weighted_atlas_transform in
theorem exists_form_vanishing_on_translates_1 : ∃ C : ℝ, 0 ≤ C ∧ ∀ (w : com_125.FlatUltrafilterModel) (dou_100 : Fin 3 → w.A.M.F) (R₀ : ℕ)
    (hz : ∀ v, weighted_atlas_transform.is_bounded_integral_filtration (dou_100 v) R₀), (∀ v, w.A.type_a_weight_parity_condition (dou_100 v)) → 1 ≤ R₀ →
    w.d.D ((FiniteIndexData.tra_117 zero_one_two_injective dou_100 R₀ hz).exi_107.exi_113 ((((1, 0) : ℤ × ℤ).1 : ℚ), (((1, 0) : ℤ × ℤ).2 : ℚ))) ≤
      ∑ v, w.d.D (dou_100 v) + C * (R₀ : ℝ) ^ 2 := by
  obtain ⟨C, hC⟩ := ExtendedRiemannHypothesis_1.AdicLiftingConditions.PolynomialDeterminants.exists_uniform_node_bound
  refine ⟨45 * max C 0, by positivity, fun w dou_100 R₀ hz hfin hR => ?_⟩
  let E : DenseRationalPlaceSystem.IntegralUnimodularTuple w.A 3 := com_125.bounded_ratio_data (fun v => FiniteIndexData.projective_point_matrix ((![0, 1, 2] : Fin 3 → ℤ) v))
    (fun v => FiniteIndexData.projective_point_det_ne_zero _) (FiniteIndexData.pairwise_projective_cross_products_ne_1 zero_one_two_injective) dou_100 R₀ hz hfin
    (Finset.univ.sup fun v => valued_linear_size (FiniteIndexData.projective_point_matrix ((![0, 1, 2] : Fin 3 → ℤ) v)))
    (fun v => Finset.le_sup (f := fun v => valued_linear_size (FiniteIndexData.projective_point_matrix ((![0, 1, 2] : Fin 3 → ℤ) v)))
      (Finset.mem_univ v))
  have hoff : E.uniform_polynomial_criterion ((1 : ℚ), (0 : ℚ)) := by
    refine ⟨by simp, fun v => ?_⟩
    rw [generators_eq_homogeneous_polynomial E.toData_1 (fun v => E.cast v)]
    simp [homogeneous_polynomial_of_coeffs, E, com_125.bounded_ratio_data, FiniteIndexData.projective_point_matrix]
  have key := hC w.A w.d 3 E ![0, 1, 2] 2 R₀ (by norm_num) zero_one_two_injective (by norm_num)
    (fun v => by fin_cases v <;> simp) (fun v => rfl) (fun v => rfl) hR
  have hE : FiniteIndexData.tra_117 zero_one_two_injective dou_100 R₀ hz = E.toData_1 := rfl
  simp only [Int.cast_one, Int.cast_zero]
  rw [hE, weighted_atlas_transform.Data_1.fiber_value_eq_of_criterion E.toData_1 hoff]
  have hn : ∀ v, isi_100 (E.z v) ≤ R₀ := fun v =>
    AverageEstimates.height_le_of_filtration w.A.mass (by positivity) (com_125.filtration_level_of_bounded_integral (hz v))
  have hS2 : ∑ v, isi_100 (E.z v) ^ 2 ≤ 3 * (R₀ : ℝ) ^ 2 := by
    calc ∑ v, isi_100 (E.z v) ^ 2 ≤ ∑ _v : Fin 3, (R₀ : ℝ) ^ 2 :=
          Finset.sum_le_sum fun v _ => pow_le_pow_left₀ (MetricCone.matrix_norm_nonneg _) (hn v) 2
      _ = 3 * (R₀ : ℝ) ^ 2 := by simp
  have hS0 : 0 ≤ ∑ v, isi_100 (E.z v) ^ 2 := Finset.sum_nonneg fun v _ => by positivity
  have hR1 : (1 : ℝ) ≤ R₀ := by exact_mod_cast hR
  have h_lt_43 : Real.log (2 * ((2 : ℕ) : ℝ)) ≤ 3 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 * ((2 : ℕ) : ℝ) by norm_num)
    norm_num at this ⊢
    linarith
  have h_le_6344 : 0 ≤ Real.log (2 * ((2 : ℕ) : ℝ)) := Real.log_nonneg (by norm_num)
  have h_le_5368 : Real.log (2 * ((3 : ℕ) : ℝ) * R₀) ≤ 6 * R₀ := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 * ((3 : ℕ) : ℝ) * R₀ by positivity)
    norm_num at this ⊢
    linarith
  have h_le_8160 : 0 ≤ Real.log (2 * ((3 : ℕ) : ℝ) * R₀) := Real.log_nonneg (by push_cast; nlinarith)
  have analytic_geometry : 0 ≤ max C 0 := le_max_right _ _
  have t1 : C * ((3 : ℕ) : ℝ) * Real.log (2 * ((2 : ℕ) : ℝ)) * ∑ v, isi_100 (E.z v) ^ 2 ≤
      max C 0 * 3 * 3 * (3 * (R₀ : ℝ) ^ 2) := by
    calc C * ((3 : ℕ) : ℝ) * Real.log (2 * ((2 : ℕ) : ℝ)) * ∑ v, isi_100 (E.z v) ^ 2
        ≤ max C 0 * ((3 : ℕ) : ℝ) * Real.log (2 * ((2 : ℕ) : ℝ)) * ∑ v, isi_100 (E.z v) ^ 2 := by
          gcongr
          exact le_max_left _ _
      _ ≤ max C 0 * 3 * 3 * (3 * (R₀ : ℝ) ^ 2) := by
          push_cast
          gcongr
          have := h_lt_43
          norm_num at this ⊢
          linarith
  have t2 : C * ((3 : ℕ) : ℝ) * R₀ * Real.log (2 * ((3 : ℕ) : ℝ) * R₀) ≤
      max C 0 * 3 * R₀ * (6 * R₀) := by
    calc C * ((3 : ℕ) : ℝ) * R₀ * Real.log (2 * ((3 : ℕ) : ℝ) * R₀)
        ≤ max C 0 * ((3 : ℕ) : ℝ) * R₀ * Real.log (2 * ((3 : ℕ) : ℝ) * R₀) := by
          gcongr
          exact le_max_left _ _
      _ ≤ max C 0 * 3 * R₀ * (6 * R₀) := by
          push_cast
          gcongr
          simpa using h_le_5368
  have hsum : ∑ v, w.d.D (E.z v) = ∑ v, w.d.D (dou_100 v) := rfl
  have commutator_of_weight_vector := key
  rw [hsum] at commutator_of_weight_vector
  change w.d.D (E.exi_113 (1, 0)) ≤ _
  nlinarith [commutator_of_weight_vector, t1, t2]

theorem degree_cost_le_iterate {A T G N K : ℝ} (hA : 100 ≤ A) (h_le_675 : A ^ 40 ≤ T) (hle_120 : T ≤ G) (hN1 : 1 ≤ N)
    (hN : N ≤ 3 * A ^ 2) (hK1 : 1 ≤ K) (hK : K ≤ A) :
    K * (T ^ 2)⁻¹ ≤ 1 ∧ N * (K * G + 2) ≤ G ^ 2 / 100 ∧
      N * (K * G) + 2000 * N * (N * (K * G + 2)) * Real.log (2 * (N * (K * G + 2)) / (K * (T ^ 2)⁻¹)) ≤
        G ^ 8 ∧
      8 * (N * (K * G + 2)) * N ^ 3 * (N * (K * G) + 2000 * N * (N * (K * G + 2)) *
        Real.log (2 * (N * (K * G + 2)) / (K * (T ^ 2)⁻¹))) / 1 ^ 3 ≤ G ^ 14 ∧
      100 * A * N * (K * (T ^ 2)⁻¹) ≤ 1 / T ∧
      0 ≤ Real.log (2 * (N * (K * G + 2)) / (K * (T ^ 2)⁻¹)) := by
  have hA1 : (1 : ℝ) ≤ A := by linarith
  have h_loc_2316 : ∀ k : ℕ, k ≤ 40 → A ^ k ≤ T := fun k hk => (pow_le_pow_right₀ hA1 hk).trans h_le_675
  have h_le_8763 := h_loc_2316 6 (by norm_num)
  have matrix_submodule_law := h_loc_2316 5 (by norm_num)
  have complex_derivative_eq := h_loc_2316 3 (by norm_num)
  have hA2 : A ^ 2 ≥ 10000 := by nlinarith
  have h_loc_22210 : 100 ≤ T := le_trans (by nlinarith [h_loc_2316 1 (by norm_num)]) (h_loc_2316 1 (by norm_num))
  have adj_101 : 0 < T := by linarith
  have h_le_50 : 100 ≤ G := by linarith
  have hne_106 : 0 < G := by linarith
  have hKG : K ≤ G := by nlinarith [h_loc_2316 1 (by norm_num)]
  have h_le_6807 : N ≤ A ^ 3 := by nlinarith
  have h_loc_18399 : N ≤ G := by linarith
  have lie_103 : 0 < N := by linarith
  have hK0 : 0 < K := by linarith
  have hS : N * (K * G + 2) ≤ G ^ 2 / 100 := by
    have h1 : K * G + 2 ≤ 2 * A * G := by nlinarith
    have h2 : N * (K * G + 2) ≤ 3 * A ^ 2 * (2 * A * G) :=
      mul_le_mul hN h1 (by positivity) (by positivity)
    have h_le_735 : 0 < A ^ 3 := pow_pos (by linarith) 3
    have h3 : 600 * A ^ 3 ≤ A ^ 5 := by
      have : A ^ 5 = A ^ 2 * A ^ 3 := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right (by linarith) h_le_735.le
    have h4 : A ^ 5 ≤ G := matrix_submodule_law.trans hle_120
    have h5 : 600 * A ^ 3 * G ≤ G * G := mul_le_mul_of_nonneg_right (h3.trans h4) hne_106.le
    have abv_100 : 3 * A ^ 2 * (2 * A * G) = 6 * A ^ 3 * G := by ring
    rw [abv_100] at h2
    have h7 : G ^ 2 / 100 = G * G / 100 := by ring
    rw [h7, le_div_iff₀ (by norm_num)]
    nlinarith
  have hS0 : 0 < N * (K * G + 2) := by positivity
  have exh_100 : Real.log (2 * (N * (K * G + 2)) / (K * (T ^ 2)⁻¹)) ≤ G ^ 4 := by
    have hx : 0 < 2 * (N * (K * G + 2)) / (K * (T ^ 2)⁻¹) := by positivity
    refine (Real.log_le_sub_one_of_pos hx).trans ?_
    have he : 2 * (N * (K * G + 2)) / (K * (T ^ 2)⁻¹) = 2 * (N * (K * G + 2)) * T ^ 2 / K := by
      field_simp
    rw [he, sub_le_iff_le_add, div_le_iff₀ hK0]
    have polynomial_relation_iff : T ^ 2 ≤ G ^ 2 := pow_le_pow_left₀ adj_101.le hle_120 2
    have : 2 * (N * (K * G + 2)) * T ^ 2 ≤ 2 * (G ^ 2 / 100) * G ^ 2 := by gcongr
    nlinarith [pow_pos hne_106 4]
  have hle_124 : 0 ≤ Real.log (2 * (N * (K * G + 2)) / (K * (T ^ 2)⁻¹)) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ (by positivity)]
    have : K * (T ^ 2)⁻¹ ≤ 1 := by
      rw [mul_inv_le_iff₀ (by positivity)]
      nlinarith
    have h_le_1943 : 0 ≤ K * G := by positivity
    have h2 : 1 * (K * G + 2) ≤ N * (K * G + 2) := mul_le_mul_of_nonneg_right hN1 (by linarith)
    linarith
  have hH : N * (K * G) + 2000 * N * (N * (K * G + 2)) *
      Real.log (2 * (N * (K * G + 2)) / (K * (T ^ 2)⁻¹)) ≤ G ^ 8 := by
    have h1 : N * (K * G) ≤ G ^ 3 := by
      calc N * (K * G) ≤ G * (G * G) := by gcongr
        _ = G ^ 3 := by ring
    have h2 : 2000 * N * (N * (K * G + 2)) * Real.log (2 * (N * (K * G + 2)) / (K * (T ^ 2)⁻¹)) ≤
        2000 * G * (G ^ 2 / 100) * G ^ 4 := by gcongr
    have h3 : G ^ 3 + 2000 * G * (G ^ 2 / 100) * G ^ 4 ≤ G ^ 8 := by
      have e1 : 2000 * G * (G ^ 2 / 100) * G ^ 4 = 20 * G ^ 7 := by ring
      have e2 : G ^ 8 = G * G ^ 7 := by ring
      have h_loc_3245 : G ^ 3 ≤ G ^ 7 := pow_le_pow_right₀ (by linarith) (by norm_num)
      have h_loc_9582 : 100 * G ^ 7 ≤ G * G ^ 7 := mul_le_mul_of_nonneg_right h_le_50 (by positivity)
      have h_loc_102 : 0 ≤ G ^ 7 := by positivity
      rw [e1, e2]
      linarith
    linarith
  refine ⟨?_, hS, hH, ?_, ?_, hle_124⟩
  · rw [mul_inv_le_iff₀ (by positivity)]
    nlinarith
  · have size_le_theta_pow : N ^ 3 ≤ G ^ 3 := pow_le_pow_left₀ lie_103.le h_loc_18399 3
    have h_ne_zero_173 : 0 ≤ N * (K * G) + 2000 * N * (N * (K * G + 2)) *
        Real.log (2 * (N * (K * G + 2)) / (K * (T ^ 2)⁻¹)) := by positivity
    rw [one_pow, div_one]
    calc 8 * (N * (K * G + 2)) * N ^ 3 * (N * (K * G) + 2000 * N * (N * (K * G + 2)) *
          Real.log (2 * (N * (K * G + 2)) / (K * (T ^ 2)⁻¹)))
        ≤ 8 * (G ^ 2 / 100) * G ^ 3 * G ^ 8 := by gcongr
      _ ≤ G ^ 14 := by
          have e1 : 8 * (G ^ 2 / 100) * G ^ 3 * G ^ 8 = 8 / 100 * G ^ 13 := by ring
          have e2 : G ^ 14 = G * G ^ 13 := by ring
          have h_loc_9582 : 100 * G ^ 13 ≤ G * G ^ 13 := mul_le_mul_of_nonneg_right h_le_50 (by positivity)
          have : 0 ≤ G ^ 13 := by positivity
          rw [e1, e2]
          linarith
  · have h1 : 100 * A * N * K ≤ 300 * A ^ 4 := by
      have : 100 * A * N * K ≤ 100 * A * (3 * A ^ 2) * A := by gcongr
      have e : 100 * A * (3 * A ^ 2) * A = 300 * A ^ 4 := by ring
      linarith
    have h2 : 300 * A ^ 4 ≤ T := by
      have e : A ^ 6 = A ^ 2 * A ^ 4 := by ring
      have h : 300 * A ^ 4 ≤ A ^ 2 * A ^ 4 :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      linarith
    calc 100 * A * N * (K * (T ^ 2)⁻¹) = (100 * A * N * K) * (T ^ 2)⁻¹ := by ring
      _ ≤ T * (T ^ 2)⁻¹ := mul_le_mul_of_nonneg_right (h1.trans h2) (by positivity)
      _ = 1 / T := by
          rw [pow_two, mul_inv, ← mul_assoc, mul_inv_cancel₀ adj_101.ne', one_mul, one_div]

end ExtendedRiemannHypothesis_1.FiniteEventMeasure
