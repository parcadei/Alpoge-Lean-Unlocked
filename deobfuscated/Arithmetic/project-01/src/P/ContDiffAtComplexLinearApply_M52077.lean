import P.ExistsIntegralLiftOfInteger_M40516

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AnalyticFieldExtensions_1.F.AnalyticDifferential_3

noncomputable section

open Filter Topology

theorem complex_linear_map_identity {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] (f : E → F)
    (log_height_add_le_of_finrank_le : ∀ x y, f (x + y) = f x + f y) (aeval_smul_of_homogeneous_2 : ∀ (c : ℂ) x, f (c • x) = c • f x) (x : E) :
    AnalyticAt ℂ f x :=
  (LinearMap.toContinuousLinearMap
    ({ toFun := f, map_add' := log_height_add_le_of_finrank_le, map_smul' := fun c y => aeval_smul_of_homogeneous_2 c y } : E →ₗ[ℂ] F)).analyticAt x

theorem fderiv_eq_deriv_line {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {F : E → ℂ}
    {w : E} (h : DifferentiableAt ℂ F w) (v : E) :
    fderiv ℂ F w v = deriv (fun u : ℂ => F (w + u • v)) 0 := by
  have hl : HasDerivAt (fun u : ℂ => w + u • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add w
  have hF := h.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℂ) hl (by simp)
  exact hF.deriv.symm

theorem eventually_neg_rpow_lt {T : ℕ → ℝ} (hT : Tendsto T IrreducibleChartCriterion atTop) {η : ℝ} (hη : 0 < η) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ m in IrreducibleChartCriterion, T m ^ (-η) < ε :=
  ((tendsto_rpow_neg_atTop hη).comp hT).eventually (gt_mem_nhds hε)

theorem eventually_norm_lambda_lt {ℓ : ℕ} (π : HomogeneousEliminationData ℓ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ m in IrreducibleChartCriterion, ‖π.lam m‖ < ε := by
  have := π.tendsto_lambda_at_top.eventually (Metric.ball_mem_nhds (0 : Fin π.r → ℂ) hε)
  simpa using this

theorem eventually_small_evaluation {N ℓ : ℕ} {T : ℕ → ℝ} (hT : Tendsto T IrreducibleChartCriterion atTop) {S : UltrafilterSpecialization N ℓ} {π : HomogeneousEliminationData ℓ}
    (hA : SmallRangeSequence T π S) {ε : ℝ} (hε : 0 < ε) : power_series_evaluation_condition S (fun m x => ‖π.exists_fixed_tripotent_of_idempotent m x.2‖ < ε) := by
  filter_upwards [hA 1, eventually_neg_rpow_lt hT one_pos hε] with m h1 h2 x hx
  exact (h1 x hx).trans_lt h2

theorem continuous_arg {N ℓ : ℕ} (π : HomogeneousEliminationData ℓ) (m : ℕ) : Continuous (π.arg (N := N) m) := by
  unfold HomogeneousEliminationData.arg HomogeneousEliminationData.exists_fixed_tripotent_of_idempotent eval_product_coeff_relation
  fun_prop

def extend_map_prod_id {a b a' b' N : ℕ} (R : (Fin a' → ℂ) × (Fin b' → ℂ) → (Fin a → ℂ) × (Fin b → ℂ))
    (w : (Fin a' → ℂ) × (Fin b' → ℂ) × (Fin N → ℂ)) : (Fin a → ℂ) × (Fin b → ℂ) × (Fin N → ℂ) :=
  ((R (w.1, w.2.1)).1, (R (w.1, w.2.1)).2, w.2.2)

theorem analytic_at_extend_map_prod_id {a b a' b' N : ℕ}
    {R : (Fin a' → ℂ) × (Fin b' → ℂ) → (Fin a → ℂ) × (Fin b → ℂ)}
    {w : (Fin a' → ℂ) × (Fin b' → ℂ) × (Fin N → ℂ)} (hR : AnalyticAt ℂ R (w.1, w.2.1)) :
    AnalyticAt ℂ (extend_map_prod_id R) w := by
  have hp : AnalyticAt ℂ (fun w : (Fin a' → ℂ) × (Fin b' → ℂ) × (Fin N → ℂ) => (w.1, w.2.1)) w :=
    analyticAt_fst.prod (analyticAt_fst.comp analyticAt_snd)
  have h : AnalyticAt ℂ (fun w : (Fin a' → ℂ) × (Fin b' → ℂ) × (Fin N → ℂ) => R (w.1, w.2.1)) w :=
    hR.comp_of_eq hp rfl
  exact (analyticAt_fst.comp h).prod ((analyticAt_snd.comp h).prod
    (analyticAt_snd.comp analyticAt_snd))

theorem extend_map_zero_zero_right {a b a' b' N : ℕ}
    {R : (Fin a' → ℂ) × (Fin b' → ℂ) → (Fin a → ℂ) × (Fin b → ℂ)} (hlo_118 : R 0 = 0)
    (v : Fin N → ℂ) : extend_map_prod_id R ((0 : Fin a' → ℂ), (0 : Fin b' → ℂ), v) = (0, 0, v) := by
  have h_loc_19828 : R (0, 0) = 0 := hlo_118
  simp [extend_map_prod_id, h_loc_19828]

theorem extend_prod_id_zero {a b a' b' N : ℕ}
    {R : (Fin a' → ℂ) × (Fin b' → ℂ) → (Fin a → ℂ) × (Fin b → ℂ)} (hlo_118 : R 0 = 0) :
    extend_map_prod_id (N := N) R 0 = 0 := by
  exact extend_map_zero_zero_right (N := N) hlo_118 0

theorem extend_map_add_smul {a b a' b' N : ℕ}
    (R : (Fin a' → ℂ) × (Fin b' → ℂ) → (Fin a → ℂ) × (Fin b → ℂ))
    (w : (Fin a' → ℂ) × (Fin b' → ℂ) × (Fin N → ℂ)) (u : ℂ) (v : Fin N → ℂ) :
    extend_map_prod_id R (w + u • ((0 : Fin a' → ℂ), (0 : Fin b' → ℂ), v)) =
      extend_map_prod_id R w + u • ((0 : Fin a → ℂ), (0 : Fin b → ℂ), v) := by
  simp [extend_map_prod_id]

theorem extend_prod_id_argument {N ℓ : ℕ} {π' π : HomogeneousEliminationData ℓ}
    {R : (Fin π'.r → ℂ) × (Fin π'.p → ℂ) → (Fin π.r → ℂ) × (Fin π.p → ℂ)} {m : ℕ}
    (hm : ∀ E : Fin ℓ → ℂ, (π.lam m, π.exists_fixed_tripotent_of_idempotent m E) = R (π'.lam m, π'.exists_fixed_tripotent_of_idempotent m E)) (y : X N ℓ) :
    extend_map_prod_id R (π'.arg m y) = π.arg m y := by
  simp only [extend_map_prod_id, HomogeneousEliminationData.arg]
  rw [← hm y.2]

def cont_diff_at_complex_linear_apply {ℓ : ℕ} (π₁ π₂ : HomogeneousEliminationData ℓ) : HomogeneousEliminationData ℓ where
  r := π₁.r + π₂.r
  p := π₁.p + π₂.p
  lam m := Fin.append (π₁.lam m) (π₂.lam m)
  c m := Fin.append (π₁.c m) (π₂.c m)
  κ := Fin.append π₁.κ π₂.κ
  map_c_four_cube_ne_c_six_sq m j := by
    refine Fin.addCases (motive := fun j => Fin.append (π₁.c m) (π₂.c m) j ≠ 0)
      (fun i => ?_) (fun i => ?_) j
    · rw [Fin.append_left]; exact π₁.map_c_four_cube_ne_c_six_sq m i
    · rw [Fin.append_right]; exact π₂.map_c_four_cube_ne_c_six_sq m i
  tendsto_lambda_at_top := by
    refine tendsto_pi_nhds.2 fun j => ?_
    refine Fin.addCases
      (motive := fun j => Tendsto (fun m => Fin.append (π₁.lam m) (π₂.lam m) j) IrreducibleChartCriterion (𝓝 0))
      (fun i => ?_) (fun i => ?_) j
    · simp only [Fin.append_left]; exact tendsto_pi_nhds.1 π₁.tendsto_lambda_at_top i
    · simp only [Fin.append_right]; exact tendsto_pi_nhds.1 π₂.tendsto_lambda_at_top i

variable {ℓ : ℕ}

theorem append_lambda_cast_add (π₁ π₂ : HomogeneousEliminationData ℓ) (m : ℕ) (i : Fin π₁.r) :
    (cont_diff_at_complex_linear_apply π₁ π₂).lam m (Fin.castAdd π₂.r i) = π₁.lam m i := Fin.append_left _ _ _

theorem combined_parameter_right (π₁ π₂ : HomogeneousEliminationData ℓ) (m : ℕ) (i : Fin π₂.r) :
    (cont_diff_at_complex_linear_apply π₁ π₂).lam m (Fin.natAdd π₁.r i) = π₂.lam m i := Fin.append_right _ _ _

theorem combined_coefficient_right (π₁ π₂ : HomogeneousEliminationData ℓ) (m : ℕ) (i : Fin π₂.p) :
    (cont_diff_at_complex_linear_apply π₁ π₂).c m (Fin.natAdd π₁.p i) = π₂.c m i := Fin.append_right _ _ _

theorem combined_kappa_right (π₁ π₂ : HomogeneousEliminationData ℓ) (i : Fin π₂.p) :
    (cont_diff_at_complex_linear_apply π₁ π₂).κ (Fin.natAdd π₁.p i) = π₂.κ i := Fin.append_right _ _ _

theorem combined_evaluation_left (π₁ π₂ : HomogeneousEliminationData ℓ) (m : ℕ) (E : Fin ℓ → ℂ) (j : Fin π₁.p) :
    (cont_diff_at_complex_linear_apply π₁ π₂).exists_fixed_tripotent_of_idempotent m E (Fin.castAdd π₂.p j) = π₁.exists_fixed_tripotent_of_idempotent m E j := by
  show Fin.append (π₁.c m) (π₂.c m) (Fin.castAdd π₂.p j) *
      eval_product_coeff_relation (∑ i, ((Fin.append π₁.κ π₂.κ (Fin.castAdd π₂.p j) i : ℚ) : ℂ) * E i) = _
  rw [Fin.append_left, Fin.append_left]; rfl

theorem combined_evaluation_right (π₁ π₂ : HomogeneousEliminationData ℓ) (m : ℕ) (E : Fin ℓ → ℂ) (j : Fin π₂.p) :
    (cont_diff_at_complex_linear_apply π₁ π₂).exists_fixed_tripotent_of_idempotent m E (Fin.natAdd π₁.p j) = π₂.exists_fixed_tripotent_of_idempotent m E j := by
  show Fin.append (π₁.c m) (π₂.c m) (Fin.natAdd π₁.p j) *
      eval_product_coeff_relation (∑ i, ((Fin.append π₁.κ π₂.κ (Fin.natAdd π₁.p j) i : ℚ) : ℂ) * E i) = _
  rw [Fin.append_right, Fin.append_right]; rfl

theorem finite_matrix_family_comp (π₁ π₂ : HomogeneousEliminationData ℓ) : finite_matrix_family_condition (cont_diff_at_complex_linear_apply π₁ π₂) π₁ := by
  refine ⟨fun w => (fun i => w.1 (Fin.castAdd π₂.r i), fun j => w.2 (Fin.castAdd π₂.p j)),
    complex_linear_map_identity _ (fun _ _ => rfl) (fun _ _ => rfl) 0, rfl, Eventually.of_forall fun m E => ?_⟩
  exact Prod.ext (funext fun i => (append_lambda_cast_add π₁ π₂ m i).symm)
    (funext fun j => (combined_evaluation_left π₁ π₂ m E j).symm)

theorem appended_family_compatibility (π₁ π₂ : HomogeneousEliminationData ℓ) : finite_matrix_family_condition (cont_diff_at_complex_linear_apply π₁ π₂) π₂ := by
  refine ⟨fun w => (fun i => w.1 (Fin.natAdd π₁.r i), fun j => w.2 (Fin.natAdd π₁.p j)),
    complex_linear_map_identity _ (fun _ _ => rfl) (fun _ _ => rfl) 0, rfl, Eventually.of_forall fun m E => ?_⟩
  exact Prod.ext (funext fun i => (combined_parameter_right π₁ π₂ m i).symm)
    (funext fun j => (combined_evaluation_right π₁ π₂ m E j).symm)

theorem small_range_combined_sequence {N : ℕ} {T : ℕ → ℝ} {S : UltrafilterSpecialization N ℓ} {π₁ π₂ : HomogeneousEliminationData ℓ} (h₁ : SmallRangeSequence T π₁ S)
    (h₂ : ∀ C : ℝ, power_series_evaluation_condition S (fun m x => ∀ j, ‖π₂.exists_fixed_tripotent_of_idempotent m x.2 j‖ ≤ T m ^ (-C))) :
    SmallRangeSequence T (cont_diff_at_complex_linear_apply π₁ π₂) S := by
  intro C
  filter_upwards [h₁ C, h₂ C] with m hm₁ hm₂ x hx
  have h0 : 0 ≤ T m ^ (-C) := (norm_nonneg _).trans (hm₁ x hx)
  refine (pi_norm_le_iff_of_nonneg h0).2 fun j => ?_
  refine Fin.addCases (motive := fun j => ‖(cont_diff_at_complex_linear_apply π₁ π₂).exists_fixed_tripotent_of_idempotent m x.2 j‖ ≤ T m ^ (-C))
    (fun i => ?_) (fun i => ?_) j
  · rw [combined_evaluation_left]; exact (norm_le_pi_norm _ i).trans (hm₁ x hx)
  · rw [combined_evaluation_right]; exact hm₂ x hx i

theorem analytic_polynomial_extension_3 : AnalyticFieldExtensions_1.F.eventual_power_series_evaluation_transfer := by
  intro N ℓ T hT S π Q hB hA hQ
  obtain ⟨ε, hε, h_loc_9439⟩ := Metric.eventually_nhds_iff_ball.1 hQ
  obtain ⟨η, hη, h_arg_3574⟩ := hB
  filter_upwards [eventually_norm_lambda_lt π hε, eventually_small_evaluation hT hA hε, eventually_neg_rpow_lt hT hη hε, h_arg_3574]
    with m h1 h2 h3 h4 x hx
  have hw : π.arg m x ∈ Metric.ball (0 : π.W N) ε := by
    rw [mem_ball_zero_iff]
    show ‖(π.lam m, π.exists_fixed_tripotent_of_idempotent m x.2, x.1)‖ < ε
    simp only [Prod.norm_mk]
    exact max_lt h1 (max_lt (h2 x hx) ((h4 x hx).trans_lt h3))
  exact ((continuous_arg π m).continuousAt.eventually_mem (Metric.isOpen_ball.mem_nhds hw)).mono
    fun y hy => h_loc_9439 _ hy

theorem analytic_polynomial_specialization_1 : AnalyticFieldExtensions_1.F.finite_matrix_family_condition_trans := AnalyticFieldExtensions_1.F.analytic_polynomial_condition_holds_3

theorem analytic_polynomial_continuation : AnalyticFieldExtensions_1.F.integral_lift_analytic_polynomial_condition := by
  intro N ℓ T S π₁ π₂
  refine ⟨cont_diff_at_complex_linear_apply π₁ π₂, finite_matrix_family_comp π₁ π₂, appended_family_compatibility π₁ π₂, fun h₁ h₂ => small_range_combined_sequence h₁ ?_⟩
  intro C
  filter_upwards [h₂ C] with m hm x hx j
  exact (norm_le_pi_norm _ j).trans (hm x hx)

theorem analytic_polynomial_relation_8 : AnalyticFieldExtensions_1.F.integral_lift_analytic_polynomial_growth := by
  intro N ℓ S π' π Φ f ⟨R, hR, hlo_118, h_le_8075⟩ ⟨hΦ, γ, hγ, h_mem_1067⟩
  refine ⟨fun w => Φ (extend_map_prod_id R w), ?_, γ, hγ, ?_⟩
  · exact hΦ.comp_of_eq (analytic_at_extend_map_prod_id hR) (extend_prod_id_zero hlo_118)
  · filter_upwards [h_mem_1067, h_le_8075] with m hm h_loc_23855 x hx
    filter_upwards [hm x hx] with y hy
    rw [hy, extend_prod_id_argument h_loc_23855 y]

theorem finite_coordinate_extension : AnalyticFieldExtensions_1.F.eventual_integral_matrix_candidates_eq := by
  intro N ℓ T hT S s π' π A P ⟨hsN, h_loc_5708, hP⟩ ⟨R, hR, hlo_118, h_le_8075⟩ hA'
  have h_analytic_28 : ∀ᶠ z in 𝓝 (0 : (Fin π'.r → ℂ) × (Fin π'.p → ℂ)), AnalyticAt ℂ R z :=
    hR.eventually_analyticAt
  obtain ⟨ε, hε, h_le_3574⟩ := Metric.eventually_nhds_iff_ball.1 h_analytic_28
  have h_loc_18716 : power_series_evaluation_condition S (fun m x => AnalyticAt ℂ R (π'.lam m, π'.exists_fixed_tripotent_of_idempotent m x.2)) := by
    filter_upwards [eventually_norm_lambda_lt π' hε, eventually_small_evaluation hT hA' hε] with m h1 h2 x hx
    apply h_le_3574
    rw [mem_ball_zero_iff]
    simp only [Prod.norm_mk]
    exact max_lt h1 (h2 x hx)
  have hgt : Tendsto (extend_map_prod_id (N := N) R) (𝓝 0) (𝓝 0) := by
    have := (analytic_at_extend_map_prod_id (N := N) (w := 0) hR).continuousAt.tendsto
    rwa [extend_prod_id_zero hlo_118] at this
  refine ⟨fun j w => P j (extend_map_prod_id R w), ⟨hsN, hA', fun j => ?_⟩, ?_⟩
  · obtain ⟨hPa, hlo_138, hnd, h_arg_9548⟩ := hP j
    refine ⟨hPa.comp_of_eq (analytic_at_extend_map_prod_id hR) (extend_prod_id_zero hlo_118),
      ?_, ?_, ?_⟩
    · exact (hgt.eventually hlo_138).mono fun w hw => hw
    · have h_loc_24996 : (fun u : ℂ => P j (extend_map_prod_id R ((0 : Fin π'.r → ℂ), (0 : Fin π'.p → ℂ),
          u • A.symm (period_pairing_sequence N j)))) = fun u : ℂ => P j (0, 0, u • A.symm (period_pairing_sequence N j)) :=
        funext fun u => by rw [extend_map_zero_zero_right hlo_118]
      show ¬ ((fun u : ℂ => P j (extend_map_prod_id R ((0 : Fin π'.r → ℂ), (0 : Fin π'.p → ℂ),
          u • A.symm (period_pairing_sequence N j)))) =ᶠ[𝓝 0] fun _ => 0)
      rw [h_loc_24996]; exact hnd
    · filter_upwards [h_arg_9548, h_le_8075, h_loc_18716] with m hm h_loc_23855 h_le_8298 x hx
      obtain ⟨hz, eva_108⟩ := hm x hx
      have h_loc_9650 := extend_prod_id_argument (N := N) h_loc_23855 x
      refine ⟨by show P j (extend_map_prod_id R (π'.arg m x)) = 0; rw [h_loc_9650]; exact hz, ?_⟩
      have h_loc_13041 : DifferentiableAt ℂ (P j) (extend_map_prod_id R (π'.arg m x)) := by
        rw [h_loc_9650]
        by_contra hd
        exact eva_108 (by rw [fderiv_zero_of_not_differentiableAt hd]; rfl)
      have hgd : DifferentiableAt ℂ (extend_map_prod_id (N := N) R) (π'.arg m x) :=
        (analytic_at_extend_map_prod_id (h_le_8298 x hx)).differentiableAt
      have hd : DifferentiableAt ℂ (fun w => P j (extend_map_prod_id R w)) (π'.arg m x) := h_loc_13041.comp _ hgd
      rw [fderiv_eq_deriv_line hd]
      have hl : (fun u : ℂ => P j (extend_map_prod_id R (π'.arg m x + u •
          ((0 : Fin π'.r → ℂ), (0 : Fin π'.p → ℂ), A.symm (period_pairing_sequence N j))))) =
          fun u : ℂ => P j (π.arg m x + u • ((0 : Fin π.r → ℂ), (0 : Fin π.p → ℂ),
            A.symm (period_pairing_sequence N j))) :=
        funext fun u => by rw [extend_map_add_smul, h_loc_9650]
      rw [hl, ← fderiv_eq_deriv_line (by rw [← h_loc_9650]; exact h_loc_13041)]
      exact eva_108
  · filter_upwards [h_le_8075] with m h_loc_23855
    ext y
    simp only [integral_matrix_candidates, Set.mem_ofPred_eq]
    exact forall_congr' fun j => by rw [extend_prod_id_argument h_loc_23855 y]

theorem finite_coordinate_specialization : AnalyticFieldExtensions_1.F.analytic_polynomial_vanishing_3 := by
  intro N ℓ T S π k μ hμ
  let π₂ : HomogeneousEliminationData ℓ := ⟨k, 0, μ, fun _ => Fin.elim0, fun j => Fin.elim0 j, fun _ j => Fin.elim0 j, hμ⟩
  refine ⟨cont_diff_at_complex_linear_apply π π₂, finite_matrix_family_comp π π₂, ⟨fun i => Fin.natAdd π.r i, fun m i => combined_parameter_right π π₂ m i⟩,
    fun h => small_range_combined_sequence h fun C => Eventually.of_forall fun m x _ j => Fin.elim0 j⟩

theorem finite_coordinate_relation : AnalyticFieldExtensions_1.F.analytic_polynomial_extension := by
  intro N ℓ T hT S π k c' κ' hc'
  let π₂ : HomogeneousEliminationData ℓ := ⟨0, k, fun _ => 0, c', κ', hc', tendsto_const_nhds⟩
  refine ⟨cont_diff_at_complex_linear_apply π π₂, finite_matrix_family_comp π π₂,
    ⟨fun i => Fin.natAdd π.p i, fun i => ⟨combined_kappa_right π π₂ i, fun m => combined_coefficient_right π π₂ m i⟩⟩,
    fun h hnew => small_range_combined_sequence h fun C => ?_⟩
  filter_upwards [hnew C] with m hm x hx j
  exact hm x hx j

theorem finite_coordinate_reduction : AnalyticFieldExtensions_1.F.analytic_polynomial_representation := by
  intro ℓ π j b hb hbt
  let π₂ : HomogeneousEliminationData ℓ := ⟨1, 1, fun m _ => b m, fun m _ => π.c m j / b m, fun _ => π.κ j,
    fun m _ => div_ne_zero (π.map_c_four_cube_ne_c_six_sq m j) (hb m), tendsto_pi_nhds.2 fun _ => hbt⟩
  exact ⟨cont_diff_at_complex_linear_apply π π₂, finite_matrix_family_comp π π₂, ⟨Fin.natAdd π.r 0, fun m => combined_parameter_right π π₂ m 0⟩,
    Fin.natAdd π.p 0, combined_kappa_right π π₂ 0, fun m => combined_coefficient_right π π₂ m 0⟩


theorem append_elimination_lambda_left (π : HomogeneousEliminationData ℓ) (b : ℕ → Fin π.p → ℂ) (hb : ∀ m j, b m j ≠ 0)
    (homogeneous_pred : Tendsto (fun m => Fin.append (π.lam m) (b m)) IrreducibleChartCriterion (𝓝 0)) (m : ℕ) :
    (π.append_elimination_data b hb homogeneous_pred).lam m = Fin.append (π.lam m) (b m) := rfl

theorem restricted_evaluation_eq (π : HomogeneousEliminationData ℓ) (b : ℕ → Fin π.p → ℂ) (hb : ∀ m j, b m j ≠ 0)
    (homogeneous_pred : Tendsto (fun m => Fin.append (π.lam m) (b m)) IrreducibleChartCriterion (𝓝 0)) (m : ℕ) (E : Fin ℓ → ℂ)
    (j : Fin π.p) : (π.append_elimination_data b hb homogeneous_pred).exists_fixed_tripotent_of_idempotent m E j = π.exists_fixed_tripotent_of_idempotent m E j / b m j := by
  show π.c m j / b m j * eval_product_coeff_relation (∑ i, ((π.κ j i : ℚ) : ℂ) * E i) =
    π.c m j * eval_product_coeff_relation (∑ i, ((π.κ j i : ℚ) : ℂ) * E i) / b m j
  ring

theorem tendsto_append_zero_1 (π : HomogeneousEliminationData ℓ) (b : ℕ → Fin π.p → ℂ) (hbt : Tendsto b IrreducibleChartCriterion (𝓝 0)) :
    Tendsto (fun m => Fin.append (π.lam m) (b m)) IrreducibleChartCriterion (𝓝 0) := by
  refine tendsto_pi_nhds.2 fun j => ?_
  refine Fin.addCases
    (motive := fun j => Tendsto (fun m => Fin.append (π.lam m) (b m) j) IrreducibleChartCriterion (𝓝 0))
    (fun i => ?_) (fun i => ?_) j
  · simp only [Fin.append_left]; exact tendsto_pi_nhds.1 π.tendsto_lambda_at_top i
  · simp only [Fin.append_right]; exact tendsto_pi_nhds.1 hbt i

def degree_height_bounds_mul_1 (r p : ℕ) (w : (Fin (r + p) → ℂ) × (Fin p → ℂ)) : (Fin r → ℂ) × (Fin p → ℂ) :=
  (fun i => w.1 (Fin.castAdd p i), fun j => w.1 (Fin.natAdd r j) * w.2 j)

theorem analytic_at_coordinate_origin (r p : ℕ) : AnalyticAt ℂ (degree_height_bounds_mul_1 r p) 0 := by
  have h1 : AnalyticAt ℂ (fun w : (Fin (r + p) → ℂ) × (Fin p → ℂ) =>
      fun i : Fin r => w.1 (Fin.castAdd p i)) 0 :=
    complex_linear_map_identity _ (fun _ _ => rfl) (fun _ _ => rfl) 0
  have h2 : AnalyticAt ℂ (fun w : (Fin (r + p) → ℂ) × (Fin p → ℂ) =>
      fun j : Fin p => w.1 (Fin.natAdd r j) * w.2 j) 0 := by
    refine analyticAt_pi_iff.2 fun j => ?_
    have ha : AnalyticAt ℂ (fun w : (Fin (r + p) → ℂ) × (Fin p → ℂ) => w.1 (Fin.natAdd r j)) 0 :=
      complex_linear_map_identity _ (fun _ _ => rfl) (fun _ _ => rfl) 0
    have hc : AnalyticAt ℂ (fun w : (Fin (r + p) → ℂ) × (Fin p → ℂ) => w.2 j) 0 :=
      complex_linear_map_identity _ (fun _ _ => rfl) (fun _ _ => rfl) 0
    exact ha.mul hc
  exact h1.prod h2

theorem coordinate_map_zero_1 (r p : ℕ) : degree_height_bounds_mul_1 r p 0 = 0 := by
  ext i <;> simp [degree_height_bounds_mul_1]

theorem finite_coordinate_compatibility : AnalyticFieldExtensions_1.F.small_range_sequence_append_elimination := by
  intro N ℓ T hT S π b hb hbt h_loc_2699
  have homogeneous_pred := tendsto_append_zero_1 π b hbt
  refine ⟨homogeneous_pred, ⟨degree_height_bounds_mul_1 π.r π.p, analytic_at_coordinate_origin π.r π.p, coordinate_map_zero_1 π.r π.p,
    Eventually.of_forall fun m E => ?_⟩, fun hA C => ?_⟩
  · refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
    · show π.lam m i = (π.append_elimination_data b hb homogeneous_pred).lam m (Fin.castAdd π.p i)
      rw [append_elimination_lambda_left, Fin.append_left]
    · show π.exists_fixed_tripotent_of_idempotent m E j = (π.append_elimination_data b hb homogeneous_pred).lam m (Fin.natAdd π.r j) * (π.append_elimination_data b hb homogeneous_pred).exists_fixed_tripotent_of_idempotent m E j
      rw [append_elimination_lambda_left, Fin.append_right, restricted_evaluation_eq, mul_div_assoc']
      exact (mul_div_cancel_left₀ _ (hb m j)).symm
  · filter_upwards [hA (C + 1), h_loc_2699, hT.eventually_gt_atTop 0] with m hm hmb hTm x hx
    have h0 : 0 ≤ T m ^ (-C) := (Real.rpow_pos_of_pos hTm _).le
    have hsplit : T m ^ (-C) = T m ^ (-(C + 1)) * T m := by
      rw [← Real.rpow_add_one hTm.ne']; ring_nf
    refine (pi_norm_le_iff_of_nonneg h0).2 fun j => ?_
    rw [show (π.append_elimination_data b hb homogeneous_pred).exists_fixed_tripotent_of_idempotent m x.2 j = π.exists_fixed_tripotent_of_idempotent m x.2 j / b m j from restricted_evaluation_eq π b hb homogeneous_pred m x.2 j,
      div_eq_mul_inv, norm_mul, hsplit]
    exact mul_le_mul ((norm_le_pi_norm _ j).trans (hm x hx)) (hmb j) (norm_nonneg _)
      (Real.rpow_pos_of_pos hTm _).le

end

open Filter Topology

namespace AnalyticMapIdentities

theorem exists_elimination_subinterval {α : Type} [DecidableEq α] (s : Finset α) (c : Finset (Finset α))
    (hc : ∀ x ∈ s, ∃ B ∈ c, x ∈ B) (hs : s.Nonempty) :
    ∃ B ∈ c, s.card ≤ c.card * (s ∩ B).card := by
  obtain ⟨x, hx⟩ := hs
  obtain ⟨constantZero_1, hB0, -⟩ := hc x hx
  obtain ⟨B, hB, hmax⟩ := c.exists_max_image (fun B => (s ∩ B).card) ⟨constantZero_1, hB0⟩
  refine ⟨B, hB, ?_⟩
  have h1 : s ⊆ c.biUnion (fun B => s ∩ B) := by
    intro y hy
    obtain ⟨B', hB', h_mem_1751⟩ := hc y hy
    exact Finset.mem_biUnion.2 ⟨B', hB', Finset.mem_inter.2 ⟨hy, h_mem_1751⟩⟩
  calc s.card ≤ (c.biUnion (fun B => s ∩ B)).card := Finset.card_le_card h1
    _ ≤ ∑ B' ∈ c, (s ∩ B').card := Finset.card_biUnion_le
    _ ≤ ∑ _B' ∈ c, (s ∩ B).card := Finset.sum_le_sum fun B' hB' => hmax B' hB'
    _ = c.card * (s ∩ B).card := by rw [Finset.sum_const, smul_eq_mul]

theorem half_rpow_le_of_mul {t η a n : ℝ} (ht : 0 < t) (ha : 0 ≤ a) (hn : n ≤ t ^ (η / 2))
    (h : t ^ η ≤ n * a) : t ^ (η / 2) ≤ a := by
  have hp : 0 < t ^ (η / 2) := Real.rpow_pos_of_pos ht _
  have he : t ^ η = t ^ (η / 2) * t ^ (η / 2) := by rw [← Real.rpow_add ht, add_halves]
  have h2 : t ^ (η / 2) * t ^ (η / 2) ≤ t ^ (η / 2) * a :=
    calc t ^ (η / 2) * t ^ (η / 2) = t ^ η := he.symm
      _ ≤ n * a := h
      _ ≤ t ^ (η / 2) * a := mul_le_mul_of_nonneg_right hn ha
  exact le_of_mul_le_mul_left h2 hp

theorem nonempty_of_rpow_le_card {α : Type} {s : Finset α} {t η : ℝ} (ht : 0 < t)
    (h : t ^ η ≤ (s.card : ℝ)) : s.Nonempty := by
  rw [← Finset.card_pos]
  exact_mod_cast (Real.rpow_pos_of_pos ht η).trans_le h

end AnalyticMapIdentities

theorem analytic_polynomial_regularity_holds : AnalyticFieldExtensions_1.F.analytic_polynomial_regularity_1 := by
  classical
  intro α T hT S ι hι F hS hcov
  obtain ⟨η, hη, h_le_6695⟩ := hS
  have ten_101 : Tendsto (fun m => T m ^ (η / 2)) IrreducibleChartCriterion atTop :=
    (tendsto_rpow_atTop (half_pos hη)).comp hT
  have exi_115 : ∀ᶠ m in IrreducibleChartCriterion, ∃ i, T m ^ (η / 2) ≤ ((S m ∩ F i m).card : ℝ) := by
    filter_upwards [hT.eventually_gt_atTop 0, ten_101.eventually_ge_atTop (Fintype.card ι : ℝ),
      h_le_6695, hcov] with m hm hn h_loc_22687 commute_adjoin_of_commute_pow
    have eva_108 : (S m).Nonempty := AnalyticMapIdentities.nonempty_of_rpow_le_card hm h_loc_22687
    obtain ⟨B, hB, hc⟩ := AnalyticMapIdentities.exists_elimination_subinterval (S m) (Finset.univ.image fun i => F i m)
      (fun x hx => by
        obtain ⟨i, hi⟩ := commute_adjoin_of_commute_pow x hx
        exact ⟨F i m, Finset.mem_image_of_mem _ (Finset.mem_univ i), hi⟩) eva_108
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hB
    refine ⟨i, AnalyticMapIdentities.half_rpow_le_of_mul hm (Nat.cast_nonneg _) hn ?_⟩
    have hcard : (Finset.univ.image fun i => F i m).card ≤ Fintype.card ι :=
      Finset.card_image_le.trans_eq Finset.card_univ
    calc T m ^ η ≤ ((S m).card : ℝ) := h_loc_22687
      _ ≤ ((Fintype.card ι * (S m ∩ F i m).card : ℕ) : ℝ) := by
          exact_mod_cast hc.trans (Nat.mul_le_mul_right _ hcard)
      _ = (Fintype.card ι : ℝ) * ((S m ∩ F i m).card : ℝ) := by push_cast; ring
  have h1 : (⋃ i ∈ (Set.univ : Set ι), {m | T m ^ (η / 2) ≤ ((S m ∩ F i m).card : ℝ)}) ∈
      (Filter.hyperfilter ℕ : Filter ℕ) := by
    refine Filter.mem_of_superset exi_115 ?_
    intro m hm
    obtain ⟨i, hi⟩ := hm
    exact Set.mem_biUnion (Set.mem_univ i) hi
  obtain ⟨i, -, hi⟩ := (Ultrafilter.finite_biUnion_mem_iff Set.finite_univ).1 h1
  exact ⟨i, fun m => S m ∩ F i m, fun m => Finset.inter_subset_left,
    ⟨η / 2, half_pos hη, hi⟩, fun m => Finset.inter_subset_right⟩

theorem analytic_extension_finset_condition : AnalyticFieldExtensions_1.F.analytic_polynomial_estimate_2 := by
  classical
  intro α T hT S η hη hS local_orbit_comparison hcov
  have hex : ∀ m, ∃ B : Finset α, (∀ x ∈ S m, ∃ B' ∈ local_orbit_comparison m, x ∈ B') → (S m).Nonempty →
      B ∈ local_orbit_comparison m ∧ (S m).card ≤ (local_orbit_comparison m).card * (S m ∩ B).card := by
    intro m
    by_cases h1 : ∀ x ∈ S m, ∃ B' ∈ local_orbit_comparison m, x ∈ B'
    · by_cases h2 : (S m).Nonempty
      · obtain ⟨B, hB, hc⟩ := AnalyticMapIdentities.exists_elimination_subinterval (S m) (local_orbit_comparison m) h1 h2
        exact ⟨B, fun _ _ => ⟨hB, hc⟩⟩
      · exact ⟨∅, fun _ h => absurd h h2⟩
    · exact ⟨∅, fun h => absurd h h1⟩
  choose ProductCoordinateModel hBf using hex
  have key : ∀ᶠ m in IrreducibleChartCriterion, ProductCoordinateModel m ∈ local_orbit_comparison m ∧ T m ^ (η / 2) ≤ ((S m ∩ ProductCoordinateModel m).card : ℝ) := by
    filter_upwards [hT.eventually_gt_atTop 0, hS, hcov] with m hm h_loc_22687 commute_adjoin_of_commute_pow
    obtain ⟨hB, hc⟩ := hBf m commute_adjoin_of_commute_pow.2 (AnalyticMapIdentities.nonempty_of_rpow_le_card hm h_loc_22687)
    refine ⟨hB, AnalyticMapIdentities.half_rpow_le_of_mul hm (Nat.cast_nonneg _) commute_adjoin_of_commute_pow.1 ?_⟩
    calc T m ^ η ≤ ((S m).card : ℝ) := h_loc_22687
      _ ≤ (((local_orbit_comparison m).card * (S m ∩ ProductCoordinateModel m).card : ℕ) : ℝ) := by exact_mod_cast hc
      _ = ((local_orbit_comparison m).card : ℝ) * ((S m ∩ ProductCoordinateModel m).card : ℝ) := by push_cast; ring
  exact ⟨fun m => S m ∩ ProductCoordinateModel m, fun m => Finset.inter_subset_left,
    ⟨η / 2, half_pos hη, key.mono fun m hm => hm.2⟩,
    key.mono fun m hm => ⟨ProductCoordinateModel m, hm.1, Finset.inter_subset_right⟩⟩

end AnalyticFieldExtensions_1.F.AnalyticDifferential_3
