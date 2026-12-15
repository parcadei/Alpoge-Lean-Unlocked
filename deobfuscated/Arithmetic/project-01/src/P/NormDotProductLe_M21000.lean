import P.SubstitutionOfIntegralPolynomialTests_M98322
import P.LaplacianNormSq_M00542
import P.ContinuousComplexCoordinateFunction_M80399
import P.NormDotProductLe_M48704
import P.CircleAverageComm_M26253
import P.CircleIntegrableCircleAverage_M98231

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open w_arith.Hyperbolic_1.DifferentialIntegration.polynomial_elimination_base_hypothesis
open w_arith.Hyperbolic_1.Log_1.DifferentialIntegration.polynomial_elimination_base_hypothesis

namespace w_arith.Hyperbolic_1.Log_1

variable {N n : ℕ}

private theorem norm_dot_product_le_1 {P : ℕ} (u v : Space_1 P) : ‖u ⬝ᵥ v‖ ≤ P * (‖u‖ * ‖v‖) := by
  unfold dotProduct
  refine (norm_sum_le _ _).trans ?_
  calc ∑ i, ‖u i * v i‖ ≤ ∑ _i : Fin P, ‖u‖ * ‖v‖ := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [norm_mul]
        exact mul_le_mul (norm_le_pi_norm u i) (norm_le_pi_norm v i) (norm_nonneg _) (norm_nonneg _)
    _ = P * (‖u‖ * ‖v‖) := by simp

private theorem linear_independent_of_small_perturbation {m P : ℕ} (l w v : Fin m → Space_1 P) (A ε : ℝ)
    (hl : ∀ a, ‖l a‖ ≤ A) (h_loc_16134 : ∀ a b, l a ⬝ᵥ w b = if a = b then 1 else 0)
    (wed_100 : ∀ b, ‖w b - v b‖ ≤ ε) (hA : 0 ≤ A) (h_loc_18716 : m * (P * (A * ε)) ≤ 1 / 2) :
    LinearIndependent ℂ v := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hlo_102 : ∀ a, g a = ∑ b, g b * (l a ⬝ᵥ (w b - v b)) := by
    intro a
    have h1 : l a ⬝ᵥ (∑ b, g b • v b) = 0 := by rw [hg, dotProduct_zero]
    rw [dotProduct_sum] at h1
    simp only [dotProduct_smul, smul_eq_mul] at h1
    simp only [dotProduct_sub, mul_sub, Finset.sum_sub_distrib, h1, sub_zero, h_loc_16134]
    simp
  have hb : ∀ a, ‖g a‖ ≤ ‖g‖ / 2 := by
    intro a
    rw [hlo_102 a]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ b, ‖g b * (l a ⬝ᵥ (w b - v b))‖ ≤ ∑ _b : Fin m, ‖g‖ * (P * (A * ε)) := by
          refine Finset.sum_le_sum fun b _ => ?_
          rw [norm_mul]
          refine mul_le_mul (norm_le_pi_norm g b) ?_ (norm_nonneg _) (norm_nonneg _)
          refine (norm_dot_product_le_1 _ _).trans ?_
          exact mul_le_mul_of_nonneg_left (mul_le_mul (hl a) (wed_100 b) (norm_nonneg _) hA) (Nat.cast_nonneg _)
      _ = ‖g‖ * (m * (P * (A * ε))) := by simp; ring
      _ ≤ ‖g‖ * (1 / 2) := mul_le_mul_of_nonneg_left h_loc_18716 (norm_nonneg _)
      _ = ‖g‖ / 2 := by ring
  have hg0 : ‖g‖ ≤ ‖g‖ / 2 := (pi_norm_le_iff_of_nonneg (by positivity)).2 hb
  have h_ne_zero_105 : ‖g‖ = 0 := le_antisymm (by linarith [norm_nonneg g]) (norm_nonneg g)
  intro a
  have := norm_le_pi_norm g a
  rw [h_ne_zero_105] at this
  exact norm_le_zero_iff.1 this

private theorem continuous_marked_specialization (C : Pair N n) :
    Continuous (fun p : Space_1 N × (Fin n → Space_1 C.R) => C.specialization_at_marked_point p.1 p.2) := by
  refine continuous_pi fun b => ?_
  refine Fin.cases ?_ (fun j => ?_) b
  · simp only [Pair.specialization_at_marked_point, Fin.cons_zero]
    exact continuous_pi fun a => (MvPolynomial.continuous_eval _).comp continuous_fst
  · simp only [Pair.specialization_at_marked_point, Fin.cons_succ]
    refine continuous_pi fun l => ?_
    simp only [coordinate_representation_binop]
    refine continuous_finsetSum _ fun i _ => ?_
    have h1 : Continuous fun a : Space_1 N × (Fin n → Space_1 C.R) => a.2 j i := by fun_prop
    exact h1.mul ((MvPolynomial.continuous_eval (C.value i l)).comp continuous_fst)

private theorem smooth_family_bound_on_closed_ball (C : Pair N n) (ρ T : ℝ) (hρ : 0 < ρ) :
    ∃ s₁ > 0, s₁ ≤ ρ ∧ ∀ (X : ℂ → Space_1 N) c L (V : ℂ → Space_1 N) Y, C.complex_coordinate_family_condition_1 T X c L → analytic_growth_bound T V →
      C.SmoothHomogeneousFamily ρ T X V Y → ∀ t ∈ ball (0 : ℂ) s₁, ∀ z ∈ closedBall (0 : ℂ) 1, C.Dua_100 (Y t z) (c z) := by
  set T₁ : ℝ := max T 1 with hT₁
  have h_le_3032 : 1 ≤ T₁ := le_max_right _ _
  have h_lt_1038 : 0 < T₁ := by linarith
  have h_le_2019 : T ≤ T₁ := le_max_left _ _
  set ε : ℝ := 1 / (2 * (((n : ℝ) + 1) * (((C.P : ℝ) + 1) * T₁))) with hε
  have h_lt_1201 : 0 < ε := by positivity
  have h_loc_18716 : ((n + 1 : ℕ) : ℝ) * ((C.P : ℝ) * (T₁ * ε)) ≤ 1 / 2 := by
    have h1 : ((n + 1 : ℕ) : ℝ) * ((C.P : ℝ) * (T₁ * ε)) ≤ ((n : ℝ) + 1) * (((C.P : ℝ) + 1) * T₁) * ε := by
      push_cast
      have : (C.P : ℝ) * (T₁ * ε) ≤ ((C.P : ℝ) + 1) * T₁ * ε := by nlinarith
      nlinarith
    have h2 : ((n : ℝ) + 1) * (((C.P : ℝ) + 1) * T₁) * ε = 1 / 2 := by
      rw [hε]; field_simp
    linarith
  set S := closedBall (0 : Space_1 N × (Fin n → Space_1 C.R)) (T₁ + 1) with hS
  obtain ⟨δ₁, hδ₁, hU⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_closedBall _ _).uniformContinuousOn_of_continuous (continuous_marked_specialization C).continuousOn) ε h_lt_1201
  set s₁ : ℝ := min (min ρ 1) (min δ₁ 1 / (3 * T₁)) with hs₁
  have h_lt_1084 : 0 < s₁ := lt_min (lt_min hρ one_pos) (by positivity)
  refine ⟨s₁, h_lt_1084, (min_le_left _ _).trans (min_le_left _ _), ?_⟩
  intro X c L V Y hX hV hY t ht z hz
  have ht' : ‖t‖ < s₁ := by simpa using ht
  have h_lt_718 : ‖t‖ < ρ := ht'.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have mem_base_of_mem_dvr_localizations : ‖t‖ < 1 := ht'.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have h_lt_1323 : 3 * T₁ * ‖t‖ < min δ₁ 1 := by
    have h := ht'.trans_le (min_le_right _ _)
    rw [lt_div_iff₀ (by positivity)] at h
    linarith
  have denominator_mul_height_le_prod : t ∈ ball (0 : ℂ) ρ := by rw [mem_ball_zero_iff]; exact h_lt_718
  obtain ⟨h_mem_543, W, R, hW, hR⟩ := hY
  obtain ⟨h_loc_7742, h_loc_17860, -⟩ := hR t denominator_mul_height_le_prod
  have h_loc_21766 : ‖X z‖ ≤ T₁ := (hX.2.1.2.1 z hz).trans h_le_2019
  have hcz : ‖c z‖ ≤ T₁ := (hX.2.2.1.2.1 z hz).trans h_le_2019
  have h_le_440 : ‖V z‖ ≤ T₁ := (hV.2.1 z hz).trans h_le_2019
  have h_loc_23649 : ‖W z‖ ≤ T₁ := (hW.2.1 z hz).trans h_le_2019
  have h_le_1608 : ‖R t z‖ ≤ T₁ := (h_loc_7742.2.1 z hz).trans h_le_2019
  have hdiff : ‖Y t z - X z‖ ≤ 3 * T₁ * ‖t‖ := by
    rw [h_loc_17860 z hz]
    have heq : X z + t • V z + t ^ 2 • W z + t ^ 3 • R t z - X z = t • V z + t ^ 2 • W z + t ^ 3 • R t z := by
      abel
    rw [heq]
    have h0 : 0 ≤ ‖t‖ := norm_nonneg _
    have h2 : ‖t‖ ^ 2 ≤ ‖t‖ := by nlinarith
    have h3 : ‖t‖ ^ 3 ≤ ‖t‖ := by nlinarith
    calc ‖t • V z + t ^ 2 • W z + t ^ 3 • R t z‖ ≤ ‖t‖ * T₁ + ‖t‖ ^ 2 * T₁ + ‖t‖ ^ 3 * T₁ := by
          refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
          · rw [norm_smul]; exact mul_le_mul_of_nonneg_left h_le_440 h0
          · rw [norm_smul, norm_pow]; exact mul_le_mul_of_nonneg_left h_loc_23649 (by positivity)
          · rw [norm_smul, norm_pow]; exact mul_le_mul_of_nonneg_left h_le_1608 (by positivity)
      _ ≤ 3 * T₁ * ‖t‖ := by nlinarith
  have exists_normalized_moment_derivative : ‖Y t z - X z‖ < δ₁ := by linarith [min_le_left δ₁ 1]
  have has_deriv_at_linear_mul_difference : ‖Y t z - X z‖ < 1 := by linarith [min_le_right δ₁ 1]
  have h_mem_2435 : (X z, c z) ∈ S := by
    rw [hS, mem_closedBall, dist_zero_right, Prod.norm_def]
    exact max_le (by linarith) (by linarith)
  have h_mem_620 : (Y t z, c z) ∈ S := by
    rw [hS, mem_closedBall, dist_zero_right, Prod.norm_def]
    refine max_le ?_ (by linarith)
    have := norm_le_insert' (Y t z) (X z)
    linarith
  have hdist : dist (X z, c z) (Y t z, c z) < δ₁ := by
    rw [Prod.dist_eq, dist_self, dist_eq_norm, norm_sub_rev]
    exact max_lt exists_normalized_moment_derivative hδ₁
  have h_loc_8553 := hU _ h_mem_2435 _ h_mem_620 hdist
  rw [dist_eq_norm] at h_loc_8553
  refine ⟨(h_mem_543 t denominator_mul_height_le_prod z hz).2, ?_⟩
  refine linear_independent_of_small_perturbation (L z) (C.specialization_at_marked_point (X z) (c z)) (C.specialization_at_marked_point (Y t z) (c z)) T₁ ε
    (fun a => (norm_le_pi_norm (L z) a).trans ((hX.2.2.2.2.1 z hz).trans h_le_2019)) (hX.1 z hz).2
    (fun b => ?_) h_lt_1038.le h_loc_18716
  have := norm_le_pi_norm (C.specialization_at_marked_point (X z) (c z) - C.specialization_at_marked_point (Y t z) (c z)) b
  rw [Pi.sub_apply] at this
  exact this.trans h_loc_8553.le

private theorem gram_form_real_smul (C : ConeMatrixWitness N n) (δ : ℝ) (φ : Space_1 N → ℝ) (y V : Space_1 N) (r : ℝ) :
    C.gram_form_eq_quadratic_of_sum δ φ y (r • V) = r ^ 2 * C.gram_form_eq_quadratic_of_sum δ φ y V := by
  unfold ConeMatrixWitness.gram_form_eq_quadratic_of_sum
  rw [HyperbolicDifferentiation.hermitian_potential_smul_1, HyperbolicDifferentiation.fiber_integral_sum_smul_1, HyperbolicDifferentiation.quadratic_weight_smul]
  ring

theorem base_hypothesis_holds_1 : polynomial_elimination_base_hypothesis := by
  intro hG h_loc_23519 intermediate_field_matrix_2 local_measure_eq N n C δ φ ρ T hφ hρ η hη
  obtain ⟨ρ₁, h_le_7006, h_arg_9931, transcendence_basis_scaled_option⟩ := smooth_family_bound_on_closed_ball C.toPair ρ T hρ
  obtain ⟨s₀, hs₀, complex_function_pairing⟩ := ContinuousPairEstimates.analytic_family_growth_estimate local_measure_eq C δ φ ρ T hφ hρ η hη
  have h_loc_7036 := (local_measure_eq N n C δ φ hφ).2.2.2
  have h_loc_1671 := (local_measure_eq N n C δ φ hφ).2.2.1
  filter_upwards [Ioo_mem_nhdsGT (lt_min h_le_7006 hs₀)] with s hs
  intro X c L V Y hX hV hY
  have hs0 : 0 < s := hs.1
  have h_lt_555 : s < ρ₁ := hs.2.trans_le (min_le_left _ _)
  have h_lt_279 : s < s₀ := hs.2.trans_le (min_le_right _ _)
  have hb := transcendence_basis_scaled_option X c L V Y hX hV hY
  have h_loc_20075 : ball (0 : ℂ) ρ₁ ⊆ ball (0 : ℂ) ρ := ball_subset_ball h_arg_9931
  obtain ⟨W, R, -, h_loc_7534⟩ := hY.2
  have h_mem_543 : ∀ t ∈ ball (0 : ℂ) ρ₁, ∀ z ∈ closedBall (0 : ℂ) 1,
      AnalyticAt ℂ (fun p : ℂ × ℂ => Y p.1 p.2) (t, z) :=
    fun t ht z hz => (hY.1 t (h_loc_20075 ht) z hz).1
  have h_mem_1528 : ∀ t ∈ ball (0 : ℂ) ρ₁, Y t 0 = X 0 := fun t ht => (h_loc_7534 t (h_loc_20075 ht)).2.2.1
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) ρ₁ := mem_ball_self h_le_7006
  have hYX : ∀ z ∈ closedBall (0 : ℂ) 1, Y 0 z = X z := fun z hz => by
    simpa using (h_loc_7534 0 (h_loc_20075 h0)).2.1 z hz
  have hcan : AnalyticOnNhd ℂ c (closedBall 0 1) := hX.2.2.1.1
  obtain ⟨P, hP⟩ : ∃ P : ℂ → ℂ → ℝ, P = fun t z => C.box_approximation_bound δ φ (Y t z) (c z) := ⟨_, rfl⟩
  have hchar : ∀ t ∈ ball (0 : ℂ) ρ₁, C.complex_curve_bound δ φ (Y t) =
      Real.circleAverage (P t) 0 1 - C.box_approximation_bound δ φ (X 0) (c 0) := by
    intro t ht
    subst hP
    rw [h_loc_7036 (Y t) c (fun z hz => (h_mem_543 t ht z hz).comp (analyticAt_const.prod analyticAt_id)) hcan
      (fun z hz => hb t ht z hz), h_mem_1528 t ht]
  have h_loc_19867 : C.complex_curve_bound δ φ X = Real.circleAverage (P 0) 0 1 - C.box_approximation_bound δ φ (X 0) (c 0) := by
    subst hP
    rw [h_loc_7036 X c hX.2.1.1 hcan (fun z hz => by rw [← hYX z hz]; exact hb 0 h0 z hz)]
    congr 1
    apply Real.circleAverage_congr_sphere
    intro z hz
    rw [abs_one] at hz
    simp only [hYX z (sphere_subset_closedBall hz)]
  have h_mem_1940 : ∀ p ∈ closedBall (0 : ℂ) s ×ˢ sphere (0 : ℂ) 1, p.1 ∈ ball (0 : ℂ) ρ₁ ∧ p.2 ∈ closedBall (0 : ℂ) 1 :=
    fun p hp => ⟨closedBall_subset_ball h_lt_555 hp.1, sphere_subset_closedBall hp.2⟩
  have hPc : ContinuousOn (fun p : ℂ × ℂ => P p.1 p.2) (closedBall (0 : ℂ) s ×ˢ sphere (0 : ℂ) 1) := by
    subst hP
    exact ContinuousPairEstimates.continuous_on_frame h_loc_23519 C.toPair δ φ hφ _ Y c
      (fun p hp => (h_mem_543 p.1 (h_mem_1940 p hp).1 p.2 (h_mem_1940 p hp).2).continuousAt.continuousWithinAt)
      (fun p hp => ((hcan p.2 (h_mem_1940 p hp).2).continuousAt.comp continuous_snd.continuousAt).continuousWithinAt)
      (fun p hp => hb p.1 (h_mem_1940 p hp).1 p.2 (h_mem_1940 p hp).2)
  have habs : |s| = s := abs_of_pos hs0
  have h_cont_77 : ContinuousOn (fun p : ℂ × ℂ => P p.1 p.2) (sphere (0 : ℂ) |s| ×ˢ sphere (0 : ℂ) 1) :=
    hPc.mono (prod_mono (by rw [habs]; exact sphere_subset_closedBall) le_rfl)
  obtain ⟨hint, hswap⟩ := MeasureContinuity_6.circle_average_comm P s h_cont_77
  have h_loc_6706 := MeasureContinuity_4.circle_integrable_circle_average P s h_cont_77
  have h_cont_60 : ContinuousOn (P 0) (sphere (0 : ℂ) 1) :=
    hPc.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun z hz => ⟨mem_closedBall_self hs0.le, hz⟩)
  have h_loc_14728 := ContinuousPairEstimates.continuous_on_gram_form local_measure_eq C δ φ T hφ X c L V hX hV
  have hK : EqOn (fun t => C.complex_curve_bound δ φ (Y t))
      (fun t => Real.circleAverage (P t) 0 1 - C.box_approximation_bound δ φ (X 0) (c 0)) (sphere (0 : ℂ) |s|) := by
    intro t ht
    rw [habs] at ht
    exact hchar t (sphere_subset_ball h_lt_555 ht)
  have h_integrable_37 : CircleIntegrable (fun t => Real.circleAverage (P t) 0 1 - C.box_approximation_bound δ φ (X 0) (c 0)) 0 s :=
    hint.sub (circleIntegrable_const _ _ _)
  refine ⟨(circleIntegrable_congr hK).2 h_integrable_37, ?_⟩
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ z ∈ sphere (0 : ℂ) |1|, Real.circleAverage (fun t => P t z) 0 s ≤
      P 0 z + s ^ 2 * (C.gram_form_eq_quadratic_of_sum δ φ (X z) (V z) + η) := by
    intro z hz
    subst hP
    rw [abs_one] at hz
    have bounded_integral_weighted_coeff : z ∈ closedBall (0 : ℂ) 1 := sphere_subset_closedBall hz
    have hmem : ∀ u ∈ closedBall (0 : ℂ) 1, (s : ℂ) * u ∈ ball (0 : ℂ) ρ₁ := by
      intro u hu
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, habs]
      rw [mem_closedBall_zero_iff] at hu
      nlinarith
    have hopen : IsOpen {u : ℂ | (s : ℂ) * u ∈ ball (0 : ℂ) ρ₁} :=
      isOpen_ball.preimage (continuous_const.mul continuous_id)
    have coefficient_linear_map_3 : ∀ u : ℂ, AnalyticAt ℂ (fun u : ℂ => ((s : ℂ) * u, z)) u := fun u => by fun_prop
    have h_mem_1021 : ∀ u ∈ closedBall (0 : ℂ) 1, AnalyticAt ℂ (fun u => Y ((s : ℂ) * u) z) u := fun u hu =>
      AnalyticAt.comp (g := fun p : ℂ × ℂ => Y p.1 p.2) (f := fun u : ℂ => ((s : ℂ) * u, z))
        (h_mem_543 _ (hmem u hu) z bounded_integral_weighted_coeff) (coefficient_linear_map_3 u)
    have hbu : ∀ u ∈ closedBall (0 : ℂ) 1, ∀ᶠ v in 𝓝 u, C.Dua_100 (Y ((s : ℂ) * v) z) ((fun _ : ℂ => c z) v) :=
      fun u hu => Filter.eventually_of_mem (hopen.mem_nhds (hmem u hu)) fun v wed_100 => hb _ wed_100 z bounded_integral_weighted_coeff
    have blo_104 := ContinuousDerivative_7.circle_average_sub_le hG (fun u => C.box_approximation_bound δ φ (Y ((s : ℂ) * u) z) (c z))
      (s ^ 2 * (C.gram_form_eq_quadratic_of_sum δ φ (X z) (V z) + η))
      (fun u hu => (h_loc_1671 _ (fun _ => c z) u (h_mem_1021 u hu) analyticAt_const (hbu u hu)).1) (by
        intro u hu
        have hu' : u ∈ closedBall (0 : ℂ) 1 := ball_subset_closedBall hu
        rw [(h_loc_1671 _ (fun _ => c z) u (h_mem_1021 u hu') analyticAt_const (hbu u hu')).2]
        have hd : deriv (fun u => Y ((s : ℂ) * u) z) u = (s : ℂ) • deriv (fun t => Y t z) ((s : ℂ) * u) :=
          deriv_comp_mul_left (f := fun t => Y t z) (c := (s : ℂ)) (x := u)
        rw [hd, Complex.coe_smul, gram_form_real_smul]
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg s)
        apply complex_function_pairing X c L V Y hX hV hY _ _ z hz
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, habs]
        rw [mem_ball_zero_iff] at hu
        nlinarith)
    rw [Real.circleAverage_eq_circleAverage_zero_one]
    simp only [mul_zero, add_zero] at blo_104 ⊢
    linarith
  have h_integrable_38 : CircleIntegrable (fun z => P 0 z + s ^ 2 * (C.gram_form_eq_quadratic_of_sum δ φ (X z) (V z) + η)) 0 1 :=
    (h_cont_60.add (continuousOn_const.mul (h_loc_14728.add continuousOn_const))).circleIntegrable zero_le_one
  have hmono := Real.circleAverage_mono h_loc_6706 h_integrable_38 exists_ad_nilpotent_eigenvector_of_row_pairings
  have hsplit : Real.circleAverage (fun z => P 0 z + s ^ 2 * (C.gram_form_eq_quadratic_of_sum δ φ (X z) (V z) + η)) 0 1 =
      Real.circleAverage (P 0) 0 1 + s ^ 2 * (Real.circleAverage (fun z => C.gram_form_eq_quadratic_of_sum δ φ (X z) (V z)) 0 1 + η) := by
    have hf1 : CircleIntegrable (P 0) 0 1 := h_cont_60.circleIntegrable zero_le_one
    have hf2 : CircleIntegrable (fun z => C.gram_form_eq_quadratic_of_sum δ φ (X z) (V z)) 0 1 := h_loc_14728.circleIntegrable zero_le_one
    rw [Real.circleAverage_fun_add (f₂ := fun z => s ^ 2 * (C.gram_form_eq_quadratic_of_sum δ φ (X z) (V z) + η)) hf1
      ((continuousOn_const.mul (h_loc_14728.add continuousOn_const)).circleIntegrable zero_le_one)]
    congr 1
    have e : (fun z => s ^ 2 * (C.gram_form_eq_quadratic_of_sum δ φ (X z) (V z) + η)) = fun z => s ^ 2 • (C.gram_form_eq_quadratic_of_sum δ φ (X z) (V z) + η) := rfl
    rw [e, Real.circleAverage_fun_smul, Real.circleAverage_fun_add hf2 (circleIntegrable_const η 0 1),
      Real.circleAverage_const, smul_eq_mul]
  rw [Real.circleAverage_congr_sphere hK, Real.circleAverage_fun_sub hint (circleIntegrable_const _ _ _),
    Real.circleAverage_const, hswap, h_loc_19867]
  linarith

end w_arith.Hyperbolic_1.Log_1
