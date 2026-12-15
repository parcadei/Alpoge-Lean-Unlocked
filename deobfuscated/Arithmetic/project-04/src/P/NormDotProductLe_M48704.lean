import P.SubstitutionOfIntegralPolynomialTests_M98322
import P.ContinuousComplexCoordinateFunction_M80399

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open w_arith.Hyperbolic_1.DifferentialIntegration.polynomial_elimination_base_hypothesis

namespace w_arith.Hyperbolic_1.Log_1.DifferentialIntegration.polynomial_elimination_base_hypothesis.ContinuousPairEstimates

variable {N n : ℕ}

private theorem norm_dot_product_le_1 {m : ℕ} (u v : Fin m → ℂ) : ‖u ⬝ᵥ v‖ ≤ m * (‖u‖ * ‖v‖) := by
  unfold dotProduct
  calc ‖∑ i, u i * v i‖ ≤ ∑ i, ‖u i * v i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin m, ‖u‖ * ‖v‖ := Finset.sum_le_sum fun i _ => by
        rw [norm_mul]
        exact mul_le_mul (norm_le_pi_norm u i) (norm_le_pi_norm v i) (norm_nonneg _) (norm_nonneg _)
    _ = m * (‖u‖ * ‖v‖) := by simp

theorem analytic_family_norm_lower_bound (C : Pair N n) (T : ℝ) :
    ∃ r₀ > 0, ∀ (X : ℂ → Space_1 N) c L, C.complex_coordinate_family_condition_1 T X c L → ∀ z ∈ closedBall (0 : ℂ) 1, r₀ ≤ ‖X z‖ := by
  set T₁ : ℝ := max T 1 with hT₁
  have h_lt_1038 : 0 < T₁ := lt_of_lt_of_le one_pos (le_max_right _ _)
  set e : Space_1 N → Space_1 C.P := fun y a => MvPolynomial.eval y (C.euler a) with he
  have normalized_weight_parameter_eq : Continuous e := continuous_pi fun a => MvPolynomial.continuous_eval _
  have he0 : e 0 = 0 := by
    funext a
    show MvPolynomial.eval 0 (C.euler a) = 0
    rw [MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq]
    exact (C.degrees.2.2 a).coeff_eq_zero (by simp)
  set A : ℝ := (C.P : ℝ) * T₁ + 1 with hA
  have h_ne_zero_861 : 0 < A := by positivity
  obtain ⟨r₀, hr₀, hr⟩ := Metric.continuousAt_iff.1 (normalized_weight_parameter_eq.continuousAt (x := 0)) (1 / A) (by positivity)
  refine ⟨r₀, hr₀, fun X c L hX z hz => ?_⟩
  by_contra hlt
  push Not at hlt
  have h_lt_176 : ‖e (X z)‖ < 1 / A := by
    have := hr (x := X z) (by rw [dist_zero_right]; exact hlt)
    rwa [he0, dist_zero_right] at this
  have h1 := (hX.1 z hz).2 0 0
  simp only [ite_true] at h1
  have wed_100 : C.specialization_at_marked_point (X z) (c z) 0 = e (X z) := by simp [Pair.specialization_at_marked_point, he]
  rw [wed_100] at h1
  have hL : ‖L z 0‖ ≤ T₁ := ((norm_le_pi_norm (L z) 0).trans (hX.2.2.2.2.1 z hz)).trans (le_max_left _ _)
  have h2 := norm_dot_product_le_1 (L z 0) (e (X z))
  rw [h1, norm_one] at h2
  have h3 : (C.P : ℝ) * (‖L z 0‖ * ‖e (X z)‖) ≤ C.P * (T₁ * (1 / A)) := by
    gcongr
  have h4 : (C.P : ℝ) * (T₁ * (1 / A)) < 1 := by
    have : (C.P : ℝ) * (T₁ * (1 / A)) = (C.P * T₁) / A := by ring
    rw [this, div_lt_one h_ne_zero_861, hA]; linarith
  linarith

theorem continuous_on_frame (h_loc_23519 : PrimeFamilyEstimates) (C : Pair N n) (δ : ℝ) (φ : Space_1 N → ℝ)
    (hφ : field_point_condition φ) (S : Set (ℂ × ℂ)) (Y : ℂ → ℂ → Space_1 N) (c : ℂ → Fin n → Space_1 C.R)
    (hY : ContinuousOn (fun p : ℂ × ℂ => Y p.1 p.2) S) (hc : ContinuousOn (fun p : ℂ × ℂ => c p.2) S)
    (hb : ∀ p ∈ S, C.Dua_100 (Y p.1 p.2) (c p.2)) :
    ContinuousOn (fun p : ℂ × ℂ => C.box_approximation_bound δ φ (Y p.1 p.2) (c p.2)) S := by
  have com_102 : Continuous (fun q : Space_1 N × (Fin n → Space_1 C.R) => C.specialization_at_marked_point q.1 q.2) := by
    refine continuous_pi fun b => ?_
    refine Fin.cases ?_ (fun j => ?_) b
    · simp only [Pair.specialization_at_marked_point, Fin.cons_zero]
      exact continuous_pi fun a => (MvPolynomial.continuous_eval _).comp continuous_fst
    · show Continuous fun q : Space_1 N × (Fin n → Space_1 C.R) => coordinate_representation_binop C.value q.1 (q.2 j)
      unfold coordinate_representation_binop
      refine continuous_pi fun l => continuous_finsetSum _ fun i _ => ?_
      have h := MvPolynomial.continuous_eval (C.value i l)
      fun_prop
  intro p hp
  obtain ⟨hy, hli⟩ := hb p hp
  have hy0 : Y p.1 p.2 ≠ 0 := hy.1
  have hg : sum_100 (C.specialization_at_marked_point (Y p.1 p.2) (c p.2)) ≠ 0 := ((((h_loc_23519 C.P (n + 1)).1 _).2.1).2 hli).ne'
  have hn : exists_bounded_radical_certificate (Y p.1 p.2) ≠ 0 := by
    intro h0
    apply hy0
    funext i
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => by positivity)).1 h0 i (Finset.mem_univ i)
    simpa using this
  have hφc : ContinuousAt φ (Y p.1 p.2) :=
    (hφ.1.continuousOn).continuousAt (isOpen_compl_singleton.mem_nhds hy0)
  unfold Pair.box_approximation_bound
  have h_cont_66 : ContinuousOn (fun q : ℂ × ℂ => C.specialization_at_marked_point (Y q.1 q.2) (c q.2)) S :=
    com_102.comp_continuousOn (f := fun q : ℂ × ℂ => (Y q.1 q.2, c q.2)) (hY.prodMk hc)
  have h1 : ContinuousWithinAt (fun q : ℂ × ℂ => sum_100 (C.specialization_at_marked_point (Y q.1 q.2) (c q.2))) S p :=
    ((HyperbolicDifferentiation.continuous_inner_product_bound (N := C.P) (k := n + 1)).comp_continuousOn h_cont_66) p hp
  have h2 : ContinuousWithinAt (fun q : ℂ × ℂ => exists_bounded_radical_certificate (Y q.1 q.2)) S p :=
    HyperbolicDifferentiation.continuous_complex_coordinate_function.continuousAt.comp_continuousWithinAt (hY p hp)
  have h3 : ContinuousWithinAt (fun q : ℂ × ℂ => φ (Y q.1 q.2)) S p :=
    ContinuousAt.comp_continuousWithinAt (g := φ) (f := fun q : ℂ × ℂ => Y q.1 q.2) hφc (hY p hp)
  exact (((h1.log hg).const_mul _).sub ((h2.log hn).const_mul _)).add h3

theorem continuous_on_gram_form (local_measure_eq : DifferentialExactnessHypotheses) (C : ConeMatrixWitness N n) (δ : ℝ) (φ : Space_1 N → ℝ) (T : ℝ)
    (hφ : field_point_condition φ) (X : ℂ → Space_1 N) c L (V : ℂ → Space_1 N) (hX : C.complex_coordinate_family_condition_1 T X c L) (hV : analytic_growth_bound T V) :
    ContinuousOn (fun z => C.gram_form_eq_quadratic_of_sum δ φ (X z) (V z)) (sphere 0 1) := by
  obtain ⟨⟨H, h_loc_1738, hH⟩, -⟩ := local_measure_eq N n C δ φ hφ
  have h_mem_1423 : ∀ z ∈ sphere (0 : ℂ) 1, X z ∈ C.homogeneous_system_of_integral_extension := fun z hz => (hX.1 z (sphere_subset_closedBall hz)).1
  have h_loc_8274 : ContinuousOn X (sphere 0 1) := hX.2.1.1.continuousOn.mono sphere_subset_closedBall
  have hVc : ContinuousOn V (sphere 0 1) := hV.1.continuousOn.mono sphere_subset_closedBall
  have h_cont_93 : ContinuousOn (fun z => H (X z)) (sphere 0 1) := h_loc_1738.comp h_loc_8274 h_mem_1423
  have hq : ContinuousOn (fun z => exists_hermitian_quadratic_potential (Matrix.of (H (X z))) (V z)) (sphere 0 1) :=
    HyperbolicDifferentiation.continuous_hermitian_potential.comp_continuousOn (f := fun z => (H (X z), V z)) (h_cont_93.prodMk hVc)
  refine hq.congr fun z hz => ?_
  exact (hH (X z) (h_mem_1423 z hz)).2 (V z)

theorem analytic_family_growth_estimate (local_measure_eq : DifferentialExactnessHypotheses) (C : ConeMatrixWitness N n) (δ : ℝ) (φ : Space_1 N → ℝ) (ρ T : ℝ)
    (hφ : field_point_condition φ) (hρ : 0 < ρ) (η : ℝ) (hη : 0 < η) :
    ∃ s₀ > 0, ∀ (X : ℂ → Space_1 N) c L (V : ℂ → Space_1 N) Y, C.complex_coordinate_family_condition_1 T X c L → analytic_growth_bound T V →
      C.SmoothHomogeneousFamily ρ T X V Y → ∀ t ∈ ball (0 : ℂ) s₀, ∀ z ∈ sphere (0 : ℂ) 1,
        C.gram_form_eq_quadratic_of_sum δ φ (Y t z) (deriv (fun t' => Y t' z) t) ≤ C.gram_form_eq_quadratic_of_sum δ φ (X z) (V z) + η := by
  obtain ⟨⟨H, h_loc_1738, hH⟩, -⟩ := local_measure_eq N n C δ φ hφ
  set T₁ : ℝ := max T 1 with hT₁
  have h_le_3032 : 1 ≤ T₁ := le_max_right _ _
  have h_lt_1038 : 0 < T₁ := by linarith
  have h_le_2019 : T ≤ T₁ := le_max_left _ _
  obtain ⟨r₀, h_lt_1276, hr₀⟩ := analytic_family_norm_lower_bound C.toPair T
  set c₀ : ℝ := min (r₀ / 2) T₁ with hc₀
  have h_lt_923 : 0 < c₀ := lt_min (by positivity) h_lt_1038
  have h_le_5016 : c₀ ≤ T₁ := min_le_right _ _
  set K : Set (Space_1 N) := {y | (∀ j, MvPolynomial.eval y (C.eqn j) = 0) ∧ c₀ ≤ ‖y‖ ∧ ‖y‖ ≤ 2 * T₁} with hK
  have h_subset_74 : K ⊆ C.homogeneous_system_of_integral_extension := fun y hy => ⟨fun h0 => by
      have := hy.2.1; rw [h0, norm_zero] at this; linarith, hy.1⟩
  have hKc : IsCompact K := by
    apply Metric.isCompact_of_isClosed_isBounded
    · have h_loc_5 : K = (⋂ j, {y : Space_1 N | MvPolynomial.eval y (C.eqn j) = 0}) ∩
          ({y | c₀ ≤ ‖y‖} ∩ {y | ‖y‖ ≤ 2 * T₁}) := by
        ext y; simp [hK]
      rw [h_loc_5]
      exact (isClosed_iInter fun j => isClosed_eq (MvPolynomial.continuous_eval _) continuous_const).inter
        ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
    · exact (Metric.isBounded_closedBall (x := (0 : Space_1 N)) (r := 2 * T₁)).subset fun y hy => by
        simpa using hy.2.2
  set S := K ×ˢ closedBall (0 : Space_1 N) (T₁ + 1) with hS
  have hSc : IsCompact S := hKc.prod (isCompact_closedBall _ _)
  have hco_100 : ContinuousOn (fun p : Space_1 N × Space_1 N => exists_hermitian_quadratic_potential (Matrix.of (H p.1)) p.2) S :=
    HyperbolicDifferentiation.continuous_hermitian_potential.comp_continuousOn (f := fun p : Space_1 N × Space_1 N => (H p.1, p.2))
      (((h_loc_1738.mono h_subset_74).comp continuousOn_fst fun p hp => hp.1).prodMk continuousOn_snd)
  obtain ⟨δ₀, hδ₀, hU⟩ :=
    Metric.uniformContinuousOn_iff.1 (hSc.uniformContinuousOn_of_continuous hco_100) η hη
  set K1 : ℝ := T₁ * (1 + ρ + ρ ^ 2) with h_arg_9506
  set K0 : ℝ := T₁ * (1 + ρ) with h_arg_7316
  have hK1 : 0 < K1 := by positivity
  have hK0 : 0 < K0 := by positivity
  set m : ℝ := min δ₀ (min c₀ 1) with h_le_3771
  have hm : 0 < m := lt_min hδ₀ (lt_min h_lt_923 one_pos)
  have h_loc_17929 : m ≤ δ₀ := min_le_left _ _
  have parabolic_automorphism_and_mul_inv : m ≤ c₀ := (min_le_right _ _).trans (min_le_left _ _)
  have hm1 : m ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨min (ρ / 2) (m / (2 * (K1 + 4 * K0))), lt_min (by positivity) (by positivity), ?_⟩
  intro X c L V Y hX hV hY t ht z hz
  set s₀ := min (ρ / 2) (m / (2 * (K1 + 4 * K0))) with hs₀
  have h_le_8519 : s₀ ≤ ρ / 2 := min_le_left _ _
  have h_le_775 : s₀ * (2 * (K1 + 4 * K0)) ≤ m := by
    have := min_le_right (ρ / 2) (m / (2 * (K1 + 4 * K0)))
    rwa [le_div_iff₀ (by positivity)] at this
  have h_lt_880 : 0 < s₀ := lt_min (by positivity) (by positivity)
  have ht' : ‖t‖ < s₀ := by simpa using ht
  have h_lt_718 : t ∈ ball (0 : ℂ) ρ := by rw [mem_ball_zero_iff]; linarith
  have coordinate_height_bound_one : z ∈ closedBall (0 : ℂ) 1 := sphere_subset_closedBall hz
  obtain ⟨h_mem_543, W, R, hW, hR⟩ := hY
  have h_loc_21766 : ‖X z‖ ≤ T := hX.2.1.2.1 z coordinate_height_bound_one
  have h_le_440 : ‖V z‖ ≤ T := hV.2.1 z coordinate_height_bound_one
  have h_loc_23649 : ‖W z‖ ≤ T := hW.2.1 z coordinate_height_bound_one
  have h_mem_121 : X z ∈ C.homogeneous_system_of_integral_extension := (hX.1 z coordinate_height_bound_one).1
  have h_mem_2190 : Y t z ∈ C.homogeneous_system_of_integral_extension := (h_mem_543 t h_lt_718 z coordinate_height_bound_one).2
  have h_le_3967 : 2 * c₀ ≤ ‖X z‖ := by
    have := hr₀ X c L hX z coordinate_height_bound_one
    have : 2 * c₀ ≤ r₀ := by rw [hc₀]; linarith [min_le_left (r₀ / 2) T₁]
    linarith
  have h_loc_18451 : ∀ w ∈ ball (0 : ℂ) ρ, ‖Y w z - X z - w • V z‖ ≤ ‖w‖ ^ 2 * K0 := by
    intro w hw
    obtain ⟨h_loc_17074, h_le_5722, -⟩ := hR w hw
    have h_le_1608 : ‖R w z‖ ≤ T := h_loc_17074.2.1 z coordinate_height_bound_one
    have h_lt_517 : ‖w‖ < ρ := by simpa using hw
    rw [h_le_5722 z coordinate_height_bound_one]
    have heq : X z + w • V z + w ^ 2 • W z + w ^ 3 • R w z - X z - w • V z = w ^ 2 • W z + w ^ 3 • R w z := by
      abel
    rw [heq]
    calc ‖w ^ 2 • W z + w ^ 3 • R w z‖ ≤ ‖w‖ ^ 2 * T + ‖w‖ ^ 3 * T := by
          refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [norm_smul, norm_pow]; exact mul_le_mul_of_nonneg_left h_loc_23649 (by positivity)
          · rw [norm_smul, norm_pow]; exact mul_le_mul_of_nonneg_left h_le_1608 (by positivity)
      _ ≤ ‖w‖ ^ 2 * K0 := by
          rw [h_arg_7316]
          have h0 : 0 ≤ ‖w‖ := norm_nonneg _
          have h3 : ‖w‖ ^ 3 * T ≤ ‖w‖ ^ 3 * T₁ := mul_le_mul_of_nonneg_left h_le_2019 (by positivity)
          have h4 : ‖w‖ ^ 3 * T₁ ≤ ‖w‖ ^ 2 * (ρ * T₁) := by
            calc ‖w‖ ^ 3 * T₁ = ‖w‖ ^ 2 * (‖w‖ * T₁) := by ring
              _ ≤ ‖w‖ ^ 2 * (ρ * T₁) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h_lt_517.le h_lt_1038.le) (by positivity)
          have h5 : ‖w‖ ^ 2 * T ≤ ‖w‖ ^ 2 * T₁ := mul_le_mul_of_nonneg_left h_le_2019 (by positivity)
          nlinarith [pow_nonneg h0 2]
  have exists_normalized_moment_derivative : ‖Y t z - X z‖ ≤ ‖t‖ * K1 := by
    have h1 := h_loc_18451 t h_lt_718
    have h2 : ‖t • V z‖ ≤ ‖t‖ * T₁ := by
      rw [norm_smul]; exact mul_le_mul_of_nonneg_left (h_le_440.trans h_le_2019) (norm_nonneg _)
    have h3 : ‖Y t z - X z‖ ≤ ‖t‖ * T₁ + ‖t‖ ^ 2 * K0 := by
      have : Y t z - X z = (Y t z - X z - t • V z) + t • V z := by abel
      rw [this]; exact (norm_add_le _ _).trans (by linarith)
    have h_le_5629 : ‖t‖ ≤ ρ := by linarith
    refine h3.trans ?_
    rw [h_arg_9506, h_arg_7316]
    have h0 : 0 ≤ ‖t‖ := norm_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left h_le_5629 (by positivity : (0 : ℝ) ≤ ‖t‖ * T₁ * (1 + ρ))]
  have h_le_8416 : ∀ w ∈ ball (0 : ℂ) ρ, DifferentiableAt ℂ (fun w => Y w z) w := fun w hw =>
    ((h_mem_543 w hw z coordinate_height_bound_one).1.comp (f := fun w : ℂ => (w, z)) (analyticAt_id.prod analyticAt_const)).differentiableAt
  have hderiv : deriv (fun w => Y w z - X z - w • V z) t = deriv (fun w => Y w z) t - V z := by
    have := (((h_le_8416 t h_lt_718).hasDerivAt.sub_const (X z)).sub ((hasDerivAt_id t).smul_const (V z)))
    rw [one_smul] at this
    exact this.deriv
  have has_deriv_at_linear_mul_difference : ‖deriv (fun w => Y w z) t - V z‖ ≤ s₀ * (4 * K0) := by
    rw [← hderiv]
    have hdiff : DifferentiableOn ℂ (fun w => Y w z - X z - w • V z) (ball 0 ρ) := fun w hw =>
      (((h_le_8416 w hw).sub_const (X z)).sub (differentiableAt_id.smul_const (V z))).differentiableWithinAt
    have hsub : closedBall t s₀ ⊆ ball (0 : ℂ) ρ := by
      intro w hw
      rw [mem_closedBall, dist_eq_norm] at hw
      rw [mem_ball_zero_iff]
      have := norm_le_insert' w t
      linarith [norm_sub_norm_le w t]
    have hc := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le h_lt_880 (hdiff.diffContOnCl_ball hsub)
      (C := (2 * s₀) ^ 2 * K0) (fun w hw => by
        have hwb := hsub (sphere_subset_closedBall hw)
        refine (h_loc_18451 w hwb).trans (mul_le_mul_of_nonneg_right ?_ hK0.le)
        rw [mem_sphere, dist_eq_norm] at hw
        have : ‖w‖ ≤ 2 * s₀ := by linarith [norm_le_insert' w t, norm_sub_norm_le w t]
        exact pow_le_pow_left₀ (norm_nonneg _) this 2)
    refine hc.trans (le_of_eq ?_)
    field_simp
    ring
  have h_le_2932 : s₀ * K1 ≤ m / 2 := by nlinarith
  have h_le_8651 : s₀ * (4 * K0) ≤ m / 2 := by nlinarith
  have h_le_3660 : ‖t‖ * K1 ≤ m / 2 := (mul_le_mul_of_nonneg_right ht'.le hK1.le).trans h_le_2932
  have h_mem_1612 : (Y t z, deriv (fun w => Y w z) t) ∈ S := by
    refine ⟨⟨h_mem_2190.2, ?_, ?_⟩, ?_⟩
    · have := norm_sub_norm_le (X z) (Y t z)
      rw [norm_sub_rev] at this
      linarith
    · have := norm_le_insert' (Y t z) (X z)
      linarith
    · rw [mem_closedBall, dist_zero_right]
      have := norm_le_insert' (deriv (fun w => Y w z) t) (V z)
      linarith
  have h_mem_378 : (X z, V z) ∈ S := by
    refine ⟨⟨h_mem_121.2, ?_, ?_⟩, ?_⟩
    · linarith
    · linarith
    · rw [mem_closedBall, dist_zero_right]; linarith
  have hdist : dist (Y t z, deriv (fun w => Y w z) t) (X z, V z) < δ₀ := by
    rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm]
    exact max_lt (by linarith) (by linarith)
  have hlt := hU _ h_mem_1612 _ h_mem_378 hdist
  rw [Real.dist_eq] at hlt
  rw [(hH (Y t z) h_mem_2190).2, (hH (X z) h_mem_121).2]
  linarith [le_abs_self (exists_hermitian_quadratic_potential (Matrix.of (H (Y t z))) (deriv (fun w => Y w z) t) - exists_hermitian_quadratic_potential (Matrix.of (H (X z))) (V z))]


end w_arith.Hyperbolic_1.Log_1.DifferentialIntegration.polynomial_elimination_base_hypothesis.ContinuousPairEstimates
