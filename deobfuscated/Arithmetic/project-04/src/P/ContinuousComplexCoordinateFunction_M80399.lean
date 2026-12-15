import P.SubstitutionOfIntegralPolynomialTests_M61363

open MeasureTheory Metric Set Filter Topology Complex

namespace w_arith.Hyperbolic_1.DifferentialIntegration.polynomial_elimination_base_hypothesis.HyperbolicDifferentiation

theorem hermitian_potential_smul_1 {k : ℕ} (M : Matrix (Fin k) (Fin k) ℂ) (V : Space_1 k) (r : ℝ) :
    exists_hermitian_quadratic_potential M (r • V) = r ^ 2 * exists_hermitian_quadratic_potential M V := by
  unfold exists_hermitian_quadratic_potential
  have h1 : star (r • V) = r • star V := by
    ext i; simp [Pi.smul_apply]
  rw [h1]
  have h2 : M.mulVec (r • V) = r • M.mulVec V := by
    rw [← Complex.coe_smul, Matrix.mulVec_smul, Complex.coe_smul]
  rw [h2, smul_dotProduct, dotProduct_smul, smul_smul, Complex.smul_re]
  ring

theorem quadratic_form_smul_6 {k : ℕ} (V : Space_1 k) (r : ℝ) : exists_bounded_radical_certificate (r • V) = r ^ 2 * exists_bounded_radical_certificate V := by
  unfold exists_bounded_radical_certificate
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [mul_pow]

theorem fiber_integral_sum_smul_1 {N : ℕ} (y V : Space_1 N) (r : ℝ) : measurable_fiber_integral_sum y (r • V) = r ^ 2 * measurable_fiber_integral_sum y V := by
  unfold measurable_fiber_integral_sum
  rw [quadratic_form_smul_6, dotProduct_smul, norm_smul]
  simp [mul_pow]
  ring

theorem quadratic_weight_smul {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (f : E → ℝ) (y v : E) (r : ℝ) :
    mem_weight_subgroup_of_block_diagonal f y (r • v) = r ^ 2 * mem_weight_subgroup_of_block_diagonal f y v := by
  unfold mem_weight_subgroup_of_block_diagonal
  rw [smul_comm I r v]
  simp only [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  ring

theorem gram_form_real_smul {N n : ℕ} (C : ConeMatrixWitness N n) (δ : ℝ) (φ : Space_1 N → ℝ) (y V : Space_1 N) (r : ℝ) :
    C.gram_form_eq_quadratic_of_sum δ φ y (r • V) = r ^ 2 * C.gram_form_eq_quadratic_of_sum δ φ y V := by
  unfold ConeMatrixWitness.gram_form_eq_quadratic_of_sum
  rw [hermitian_potential_smul_1, fiber_integral_sum_smul_1, quadratic_weight_smul]
  ring

theorem continuous_complex_coordinate_function {k : ℕ} : Continuous (fun v : Space_1 k => exists_bounded_radical_certificate v) := by
  unfold exists_bounded_radical_certificate; fun_prop

theorem continuous_inner_product_bound {N k : ℕ} : Continuous (fun B : Fin k → Space_1 N => sum_100 B) := by
  unfold sum_100
  refine Complex.continuous_re.comp (Continuous.matrix_det ?_)
  refine continuous_pi fun a => continuous_pi fun b => ?_
  simp only [Matrix.of_apply, dotProduct]
  fun_prop

theorem continuous_on_frame (h_loc_23519 : PrimeFamilyEstimates) {N n : ℕ} (C : Cone N n) (δ : ℝ) (φ : Space_1 N → ℝ)
    (hφ : field_point_condition φ) (S : Set (ℂ × ℂ)) (Y : ℂ → ℂ → Space_1 N) (F : ℂ → ℂ → Fin (n + 1) → Space_1 N)
    (hY : ContinuousOn (fun p : ℂ × ℂ => Y p.1 p.2) S) (hF : ContinuousOn (fun p : ℂ × ℂ => F p.1 p.2) S)
    (hfr : ∀ p ∈ S, C.IntegralDifferentialBasis (Y p.1 p.2) (F p.1 p.2)) :
    ContinuousOn (fun p : ℂ × ℂ => box_approximation_bound δ φ (Y p.1 p.2) (F p.1 p.2)) S := by
  intro p hp
  obtain ⟨hy, -, hli⟩ := hfr p hp
  have hy0 : Y p.1 p.2 ≠ 0 := hy.1
  have hg : sum_100 (F p.1 p.2) ≠ 0 := ((((h_loc_23519 N (n + 1)).1 (F p.1 p.2)).2.1).2 hli).ne'
  have hn : exists_bounded_radical_certificate (Y p.1 p.2) ≠ 0 := by
    intro h0
    apply hy0
    funext i
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => by positivity)).1 h0 i (Finset.mem_univ i)
    simpa using this
  have hφc : ContinuousAt φ (Y p.1 p.2) :=
    (hφ.1.continuousOn).continuousAt (isOpen_compl_singleton.mem_nhds hy0)
  unfold box_approximation_bound
  have h1 : ContinuousWithinAt (fun q : ℂ × ℂ => sum_100 (F q.1 q.2)) S p :=
    continuous_inner_product_bound.continuousAt.comp_continuousWithinAt (hF p hp)
  have h2 : ContinuousWithinAt (fun q : ℂ × ℂ => exists_bounded_radical_certificate (Y q.1 q.2)) S p :=
    continuous_complex_coordinate_function.continuousAt.comp_continuousWithinAt (hY p hp)
  have h3 : ContinuousWithinAt (fun q : ℂ × ℂ => φ (Y q.1 q.2)) S p :=
    ContinuousAt.comp_continuousWithinAt (g := φ) (f := fun q : ℂ × ℂ => Y q.1 q.2) hφc (hY p hp)
  exact (((h1.log hg).const_mul _).sub ((h2.log hn).const_mul _)).add h3

theorem continuous_hermitian_potential {N : ℕ} :
    Continuous (fun p : (Fin N → Fin N → ℂ) × Space_1 N => exists_hermitian_quadratic_potential (Matrix.of p.1) p.2) := by
  unfold exists_hermitian_quadratic_potential
  simp only [dotProduct, Matrix.mulVec, Matrix.of_apply]
  fun_prop

theorem continuous_on_gram_form (local_measure_eq : DifferentialExactnessHypotheses) {N n : ℕ} (C : ConeMatrixWitness N n) (δ : ℝ) (φ : Space_1 N → ℝ) (T : ℝ)
    (hφ : field_point_condition φ) (X : ℂ → Space_1 N) B L (V : ℂ → Space_1 N) (hX : C.analytic_frame_condition T X B L) (hV : analytic_growth_bound T V) :
    ContinuousOn (fun z => C.gram_form_eq_quadratic_of_sum δ φ (X z) (V z)) (sphere 0 1) := by
  obtain ⟨⟨H, h_loc_1738, hH⟩, -⟩ := local_measure_eq N n C δ φ hφ
  have h_mem_1423 : ∀ z ∈ sphere (0 : ℂ) 1, X z ∈ C.homogeneous_system_of_integral_extension := fun z hz =>
    ((hX.1 z (sphere_subset_closedBall hz)).1).1
  have h_loc_8274 : ContinuousOn X (sphere 0 1) := hX.2.1.1.continuousOn.mono sphere_subset_closedBall
  have hVc : ContinuousOn V (sphere 0 1) := hV.1.continuousOn.mono sphere_subset_closedBall
  have h_cont_93 : ContinuousOn (fun z => H (X z)) (sphere 0 1) := h_loc_1738.comp h_loc_8274 h_mem_1423
  have hq : ContinuousOn (fun z => exists_hermitian_quadratic_potential (Matrix.of (H (X z))) (V z)) (sphere 0 1) :=
    continuous_hermitian_potential.comp_continuousOn (f := fun z => (H (X z), V z)) (h_cont_93.prodMk hVc)
  refine hq.congr fun z hz => ?_
  exact ((hH (X z) (h_mem_1423 z hz)).2 (V z))

theorem analytic_family_growth_estimate (local_measure_eq : DifferentialExactnessHypotheses) {N n : ℕ} (C : ConeMatrixWitness N n) (δ : ℝ) (φ : Space_1 N → ℝ) (ρ T : ℝ)
    (hφ : field_point_condition φ) (hρ : 0 < ρ) (η : ℝ) (hη : 0 < η) :
    ∃ s₀ > 0, ∀ (X : ℂ → Space_1 N) B L (V : ℂ → Space_1 N) Y, C.analytic_frame_condition T X B L → analytic_growth_bound T V →
      C.SmoothHomogeneousFamily ρ T X V Y → ∀ t ∈ ball (0 : ℂ) s₀, ∀ z ∈ sphere (0 : ℂ) 1,
        C.gram_form_eq_quadratic_of_sum δ φ (Y t z) (deriv (fun t' => Y t' z) t) ≤ C.gram_form_eq_quadratic_of_sum δ φ (X z) (V z) + η := by
  obtain ⟨⟨H, h_loc_1738, hH⟩, -⟩ := local_measure_eq N n C δ φ hφ
  set T₁ : ℝ := max T 1 with hT₁
  have h_le_3032 : 1 ≤ T₁ := le_max_right _ _
  have h_lt_1038 : 0 < T₁ := by linarith
  have h_le_2019 : T ≤ T₁ := le_max_left _ _
  set c₀ : ℝ := 1 / (2 * ((N : ℝ) + 1) * T₁) with hc₀
  have h_le_1119 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have h_lt_923 : 0 < c₀ := by positivity
  have h_loc_9514 : 2 * c₀ = 1 / (((N : ℝ) + 1) * T₁) := by rw [hc₀]; field_simp
  have h_le_5016 : c₀ ≤ T₁ := by
    have h1 : 1 / (((N : ℝ) + 1) * T₁) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have : (1 : ℝ) ≤ (N : ℝ) + 1 := by linarith [(N.cast_nonneg : (0 : ℝ) ≤ N)]
      nlinarith
    linarith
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
    continuous_hermitian_potential.comp_continuousOn (f := fun p : Space_1 N × Space_1 N => (H p.1, p.2))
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
  intro X B L V Y hX hV hY t ht z hz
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
  have h_mem_121 : X z ∈ C.homogeneous_system_of_integral_extension := (hX.1 z coordinate_height_bound_one).1.1
  have h_mem_2190 : Y t z ∈ C.homogeneous_system_of_integral_extension := (h_mem_543 t h_lt_718 z coordinate_height_bound_one).2
  have h_le_3967 : 2 * c₀ ≤ ‖X z‖ := by
    have h1 := (hX.1 z coordinate_height_bound_one).2 0 0
    simp only [ite_true, Fin.cons_zero] at h1
    have hL : ‖L z‖ ≤ T := hX.2.2.2.2.1 z coordinate_height_bound_one
    have hle : (1 : ℝ) ≤ N * (T₁ * ‖X z‖) := by
      have h2 : ‖L z 0 ⬝ᵥ X z‖ ≤ ∑ i, ‖L z 0 i‖ * ‖X z i‖ := by
        unfold dotProduct
        exact (norm_sum_le _ _).trans (le_of_eq (by simp))
      rw [h1, norm_one] at h2
      refine h2.trans ?_
      calc ∑ i, ‖L z 0 i‖ * ‖X z i‖ ≤ ∑ _i : Fin N, T₁ * ‖X z‖ := by
            refine Finset.sum_le_sum fun i _ => mul_le_mul ?_ (norm_le_pi_norm _ i) (norm_nonneg _) h_lt_1038.le
            exact ((norm_le_pi_norm (L z 0) i).trans (norm_le_pi_norm (L z) 0)).trans (hL.trans h_le_2019)
        _ = N * (T₁ * ‖X z‖) := by simp
    rw [h_loc_9514, div_le_iff₀ (by positivity)]
    nlinarith [norm_nonneg (X z)]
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

end w_arith.Hyperbolic_1.DifferentialIntegration.polynomial_elimination_base_hypothesis.HyperbolicDifferentiation
