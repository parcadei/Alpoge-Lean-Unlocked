import P.ExistsIntegralLiftOfInteger_M40516

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AnalyticFieldExtensions_1.F.AnalyticIteratedDerivative

noncomputable section

open Filter Topology

theorem tendsto_nhds_within_of_eventually {α E : Type} [TopologicalSpace α] [TopologicalSpace E] {g : α → E}
    {a : α} {x : E} {Z : Set E} (hc : ContinuousAt g a) (ha : g a = x)
    (int_109 : ∀ᶠ y in 𝓝 a, g y ∈ Z) : Tendsto g (𝓝 a) (𝓝[Z] x) := by
  subst ha
  exact tendsto_nhdsWithin_iff.2 ⟨hc.tendsto, int_109⟩

theorem presentation_transform_trans {N ℓ : ℕ} {S₁ S₂ S₃ : UltrafilterSpecialization N ℓ} (h₁ : presentation_transform_compatible S₁ S₂) (h₂ : presentation_transform_compatible S₂ S₃) :
    presentation_transform_compatible S₁ S₃ := fun m => (h₁ m).trans (h₂ m)

theorem base_of_compatible_transform {N ℓ : ℕ} {T : ℕ → ℝ} {S S' : UltrafilterSpecialization N ℓ} (h : Base T S) (hs : presentation_transform_compatible S' S) :
    Base T S' := by
  obtain ⟨η, hη, h⟩ := h
  exact ⟨η, hη, power_series_condition_restrict h hs⟩

theorem laurent_chain_of_compatible_transform {N ℓ s : ℕ} {T : ℕ → ℝ} {S S' : UltrafilterSpecialization N ℓ} {π : HomogeneousEliminationData ℓ}
    {A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)} {P : Fin s → π.W N → ℂ} (h : LaurentChainConditions T S s π A P)
    (hs : presentation_transform_compatible S' S) : LaurentChainConditions T S' s π A P :=
  ⟨h.1, fun C => power_series_condition_restrict (h.2.1 C) hs, fun j =>
    ⟨(h.2.2 j).1, (h.2.2 j).2.1, (h.2.2 j).2.2.1, power_series_condition_restrict (h.2.2 j).2.2.2 hs⟩⟩

theorem exists_power_series_witness {N ℓ : ℕ} {T : ℕ → ℝ} (hT : Tendsto T IrreducibleChartCriterion atTop) {S : UltrafilterSpecialization N ℓ}
    (h : ContainsSpecialLinear_1 T S) : ∃ m, ∃ x, x ∈ S m := by
  obtain ⟨η, -, hb⟩ := h
  obtain ⟨m, hm, h1⟩ := (hb.and (hT.eventually_ge_atTop 1)).exists
  have h0 : (0 : ℝ) < T m ^ η := Real.rpow_pos_of_pos (by linarith) η
  have hc : 0 < (S m).card := by exact_mod_cast (lt_of_lt_of_le h0 hm)
  obtain ⟨x, hx⟩ := Finset.card_pos.1 hc
  exact ⟨m, x, hx⟩

def elimination_on_chart_overlap (ℓ : ℕ) : HomogeneousEliminationData ℓ where
  r := 0
  p := 0
  lam := fun _ => 0
  c := fun _ j => j.elim0
  κ := fun j => j.elim0
  map_c_four_cube_ne_c_six_sq := fun _ j => j.elim0
  tendsto_lambda_at_top := tendsto_const_nhds

theorem tower_constants_zero {N ℓ : ℕ} (T : ℕ → ℝ) (hT : Tendsto T IrreducibleChartCriterion atTop) (S : UltrafilterSpecialization N ℓ) :
    Tow_100 T S 0 := by
  refine ⟨elimination_on_chart_overlap ℓ, LinearEquiv.refl ℂ _, fun j => j.elim0, Nat.zero_le _, ?_, fun j => j.elim0⟩
  intro C
  filter_upwards [hT.eventually_ge_atTop 1] with m hm x _
  have h0 : (elimination_on_chart_overlap ℓ).exists_fixed_tripotent_of_idempotent m x.2 = 0 := funext fun j => j.elim0
  rw [h0, norm_zero]
  exact Real.rpow_nonneg (by linarith) _

theorem specialization_growth_zero {N ℓ : ℕ} (h_arg_13364 : analytic_polynomial_condition_6) (h_arg_8181 : specialization_growth_one_and_coordinates) (T : ℕ → ℝ) (hT : Tendsto T IrreducibleChartCriterion atTop)
    (S : UltrafilterSpecialization N ℓ) : specialization_growth_condition_2 T S (fun _ _ => (0 : ℂ)) := by
  have h := h_arg_13364 N ℓ T hT S (fun _ => 0) _ (h_arg_8181 N ℓ T hT S).1
  simpa using h

theorem specialization_growth_finset_sum {N ℓ : ℕ} (h_arg_1470 : analytic_polynomial_bound_2) (h_arg_13364 : analytic_polynomial_condition_6) (h_arg_8181 : specialization_growth_one_and_coordinates) (T : ℕ → ℝ)
    (hT : Tendsto T IrreducibleChartCriterion atTop) (S : UltrafilterSpecialization N ℓ) {ι : Type} (s : Finset ι)
    (g : ι → ℕ → X N ℓ → ℂ) (hg : ∀ i ∈ s, specialization_growth_condition_2 T S (g i)) :
    specialization_growth_condition_2 T S (fun m x => ∑ i ∈ s, g i m x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using specialization_growth_zero h_arg_13364 h_arg_8181 T hT S
  | insert b s hb ih =>
    have h1 := hg b (Finset.mem_insert_self b s)
    have h2 := ih (fun i hi => hg i (Finset.mem_insert_of_mem hi))
    have h3 := h_arg_1470 N ℓ T hT S _ _ h1 h2
    simpa [Finset.sum_insert hb] using h3

theorem specialization_growth_sum {N ℓ : ℕ} (h_arg_13709 : analytic_polynomial_bound_1) (h_arg_8181 : specialization_growth_one_and_coordinates) (T : ℕ → ℝ)
    (hT : Tendsto T IrreducibleChartCriterion atTop) (S : UltrafilterSpecialization N ℓ) {ι : Type} (s : Finset ι)
    (g : ι → ℕ → X N ℓ → ℂ) (hg : ∀ i ∈ s, specialization_growth_condition_2 T S (g i)) :
    specialization_growth_condition_2 T S (fun m x => ∏ i ∈ s, g i m x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (h_arg_8181 N ℓ T hT S).1
  | insert b s hb ih =>
    have h1 := hg b (Finset.mem_insert_self b s)
    have h2 := ih (fun i hi => hg i (Finset.mem_insert_of_mem hi))
    have h3 := h_arg_13709 N ℓ T hT S _ _ h1 h2
    simpa [Finset.prod_insert hb] using h3

theorem analytic_specialization_matrix_condition {N ℓ : ℕ} (h_arg_1470 : analytic_polynomial_bound_2) (h_arg_13709 : analytic_polynomial_bound_1) (h_arg_13364 : analytic_polynomial_condition_6) (h_arg_8181 : specialization_growth_one_and_coordinates) (T : ℕ → ℝ)
    (hT : Tendsto T IrreducibleChartCriterion atTop) (S : UltrafilterSpecialization N ℓ) {n : Type} [Fintype n] [DecidableEq n]
    (InvolutionPreservingRepresentation : n → n → ℕ → X N ℓ → ℂ) (hM : ∀ a b, specialization_growth_condition_2 T S (InvolutionPreservingRepresentation a b)) :
    specialization_growth_condition_2 T S (fun m x => (Matrix.of fun a b => InvolutionPreservingRepresentation a b m x).det) := by
  have key : (fun m x => (Matrix.of fun a b => InvolutionPreservingRepresentation a b m x).det) =
      fun m x => ∑ σ ∈ (Finset.univ : Finset (Equiv.Perm n)),
        (fun (σ : Equiv.Perm n) (m : ℕ) (x : X N ℓ) =>
          ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i ∈ Finset.univ, InvolutionPreservingRepresentation (σ i) i m x) σ m x := by
    funext m x
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Units.smul_def, zsmul_eq_mul]
    rfl
  rw [key]
  refine specialization_growth_finset_sum h_arg_1470 h_arg_13364 h_arg_8181 T hT S _ _ fun σ _ => ?_
  exact h_arg_13364 N ℓ T hT S (fun _ => ((Equiv.Perm.sign σ : ℤ) : ℂ)) _
    (specialization_growth_sum h_arg_13709 h_arg_8181 T hT S Finset.univ (fun i => InvolutionPreservingRepresentation (σ i) i) fun i _ => hM _ _)

theorem complex_linear_map_identity {ℓ : ℕ} (κ : Fin ℓ → ℂ) (inverse_matrix_relations : Fin ℓ → ℂ) :
    AnalyticAt ℂ (fun E : Fin ℓ → ℂ => ∑ i, κ i * E i) inverse_matrix_relations := by
  have h := (∑ i, κ i • (ContinuousLinearMap.proj i : (Fin ℓ → ℂ) →L[ℂ] ℂ)).analyticAt inverse_matrix_relations
  have e : (fun E : Fin ℓ → ℂ => ∑ i, κ i * E i) =
      ⇑(∑ i, κ i • (ContinuousLinearMap.proj i : (Fin ℓ → ℂ) →L[ℂ] ℂ)) := by
    funext E
    rw [sum_apply]
    rfl
  rw [e]
  exact h

theorem analytic_at_scaled_linear_eval {ℓ : ℕ} (a : ℂ) (κ : Fin ℓ → ℂ) (inverse_matrix_relations : Fin ℓ → ℂ) :
    AnalyticAt ℂ (fun E : Fin ℓ → ℂ => a * eval_product_coeff_relation (∑ i, κ i * E i)) inverse_matrix_relations := by
  have he : AnalyticAt ℂ (fun E : Fin ℓ → ℂ =>
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ∑ i, κ i * E i)) inverse_matrix_relations :=
    (analyticAt_const.mul (complex_linear_map_identity κ inverse_matrix_relations)).cexp'
  exact analyticAt_const.mul he

theorem analytic_coordinate_projection {ℓ : ℕ} (π : HomogeneousEliminationData ℓ) (m : ℕ) (inverse_matrix_relations : Fin ℓ → ℂ) :
    AnalyticAt ℂ (π.exists_fixed_tripotent_of_idempotent m) inverse_matrix_relations :=
  analyticAt_pi_iff.2 fun j => analytic_at_scaled_linear_eval (π.c m j) (fun i => ((π.κ j i : ℚ) : ℂ)) inverse_matrix_relations

theorem analytic_at_argument {N ℓ : ℕ} (π : HomogeneousEliminationData ℓ) (m : ℕ) (y : X N ℓ) :
    AnalyticAt ℂ (π.arg m) y := by
  have h1 : AnalyticAt ℂ (fun z : X N ℓ => π.exists_fixed_tripotent_of_idempotent m z.2) y :=
    (analytic_coordinate_projection π m y.2).comp analyticAt_snd
  have h2 : AnalyticAt ℂ (fun z : X N ℓ => (π.exists_fixed_tripotent_of_idempotent m z.2, z.1)) y := h1.prod analyticAt_fst
  exact (analyticAt_const (v := π.lam m)).prod h2

theorem continuous_at_elimination_value {N ℓ s : ℕ} (π : HomogeneousEliminationData ℓ) (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ))
    (P : Fin s → π.W N → ℂ) (m : ℕ) (x : X N ℓ)
    (hP : ∀ j, AnalyticAt ℂ (P j) (π.arg m x)) : ContinuousAt (elimination_value π A P m) x := by
  have h_loc_19477 : ∀ j, AnalyticAt ℂ (homogeneous_component_function π P m j) x := fun j => (hP j).comp (analytic_at_argument π m x)
  have hc : ∀ j k : Fin s, ContinuousAt (fun z => fderiv ℂ (homogeneous_component_function π P m j) z (linear_equiv_coordinate A k)) x :=
    fun j k => (h_loc_19477 j).fderiv.continuousAt.clm_apply continuousAt_const
  have dif_105 : Continuous (fun B : Matrix (Fin s) (Fin s) ℂ => B.det) := continuous_id.matrix_det
  have hM : ContinuousAt
      (fun z => Matrix.of fun j k : Fin s => fderiv ℂ (homogeneous_component_function π P m j) z (linear_equiv_coordinate A k)) x := by
    exact continuousAt_pi.2 fun j => continuousAt_pi.2 fun k => hc j k
  exact dif_105.continuousAt.comp hM


def ConvexEquivariantParametrization {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {M r : ℕ}
    (L : Fin r → E →L[ℂ] ℂ) (Ψ : (Fin M → ℂ) → E) : (Fin M → ℂ) → (Fin r → ℂ) :=
  fun y => ContinuousLinearMap.pi L (Ψ y)

theorem local_parametrization_of_injective_fderiv {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (projective_scalar_extension : analytic_polynomial_lift_condition) {M r : ℕ} (Z : Set E) (x : E) (Ψ : (Fin M → ℂ) → E)
    (hΨ : AnalyticAt ℂ Ψ 0) (h_loc_9102 : Ψ 0 = x) (hinj : Function.Injective (fderiv ℂ Ψ 0))
    (int_109 : ∀ᶠ y in 𝓝 0, Ψ y ∈ Z) (local_section_transform : E → ℂ) (h_mem_999 : ContinuousAt local_section_transform x) (hJx : local_section_transform x ≠ 0)
    (L : Fin r → E →L[ℂ] ℂ) (D : Fin r → Fin M → E → ℂ)
    (hD : ∀ c j, ∀ᶠ y in 𝓝 0,
      L c (fderiv ℂ Ψ y (Pi.single j 1)) * local_section_transform (Ψ y) = D c j (Ψ y)) :
    (∃ (q : ℕ) (I : Fin q → Fin r) (J : Fin q → Fin M), q ≤ r ∧
        (Matrix.of fun a b => D (I a) (J b) x).det = 0 ∧
        ∃ᶠ z in 𝓝[Z] x, (Matrix.of fun a b => D (I a) (J b) z).det ≠ 0) ∨
    (∃ γ : ℂ → E, AnalyticAt ℂ γ 0 ∧ γ 0 = x ∧ deriv γ 0 ≠ 0 ∧
        ∀ᶠ u in 𝓝 0, γ u ∈ Z ∧ ∀ c, L c (γ u) = L c x) ∨
    (M ≤ r ∧ (r ≤ M → ∃ Θ : (Fin r → ℂ) → E, AnalyticAt ℂ Θ 0 ∧ Θ 0 = x ∧
        ∀ᶠ w in 𝓝 0, Θ w ∈ Z ∧ ∀ c, L c (Θ w) = L c x + w c)) := by
  classical
  have h_mem_309 : AnalyticAt ℂ (ConvexEquivariantParametrization L Ψ) 0 := ((ContinuousLinearMap.pi L).analyticAt _).comp hΨ
  have h_loc_21379 : ∀ᶠ y in 𝓝 (0 : Fin M → ℂ), DifferentiableAt ℂ Ψ y :=
    hΨ.eventually_analyticAt.mono fun y hy => hy.differentiableAt
  have hentry : ∀ y, DifferentiableAt ℂ Ψ y → ∀ v c,
      fderiv ℂ (ConvexEquivariantParametrization L Ψ) y v c = L c (fderiv ℂ Ψ y v) := by
    intro y hy v c
    have h1 : HasFDerivAt (ConvexEquivariantParametrization L Ψ) ((ContinuousLinearMap.pi L).comp (fderiv ℂ Ψ y)) y :=
      (ContinuousLinearMap.pi L).hasFDerivAt.comp y hy.hasFDerivAt
    rw [h1.fderiv]
    rfl
  have h_ne_zero_1114 : ∀ c, ConvexEquivariantParametrization L Ψ 0 c = L c x := fun c => by rw [← h_loc_9102]; rfl
  have h_loc_21243 : ∀ (q : ℕ) (I : Fin q → Fin r) (J : Fin q → Fin M), ∀ᶠ y in 𝓝 (0 : Fin M → ℂ),
      (Matrix.of fun a b => D (I a) (J b) (Ψ y)).det =
        local_section_transform (Ψ y) ^ q *
          (Matrix.of fun a b => fderiv ℂ (ConvexEquivariantParametrization L Ψ) y (Pi.single (J b) 1) (I a)).det := by
    intro q I J
    have h1 : ∀ᶠ y in 𝓝 (0 : Fin M → ℂ), ∀ a b,
        L (I a) (fderiv ℂ Ψ y (Pi.single (J b) 1)) * local_section_transform (Ψ y) = D (I a) (J b) (Ψ y) :=
      Filter.eventually_all.2 fun a => Filter.eventually_all.2 fun b => hD _ _
    filter_upwards [h1, h_loc_21379] with y hy h_loc_14963
    have h2 : (Matrix.of fun a b => D (I a) (J b) (Ψ y)) =
        local_section_transform (Ψ y) • (Matrix.of fun a b => fderiv ℂ (ConvexEquivariantParametrization L Ψ) y (Pi.single (J b) 1) (I a)) := by
      ext a b
      rw [Matrix.smul_apply, Matrix.of_apply, Matrix.of_apply, smul_eq_mul, hentry y h_loc_14963,
        ← hy a b, mul_comm]
    rw [h2, Matrix.det_smul, Fintype.card_fin]
  have hT : Tendsto Ψ (𝓝 0) (𝓝[Z] x) := tendsto_nhds_within_of_eventually hΨ.continuousAt h_loc_9102 int_109
  have h_loc_4412 : ∀ᶠ y in 𝓝 (0 : Fin M → ℂ), local_section_transform (Ψ y) ≠ 0 := by
    have hc : ContinuousAt (fun y => local_section_transform (Ψ y)) 0 :=
      ContinuousAt.comp (g := local_section_transform) (by rw [h_loc_9102]; exact h_mem_999) hΨ.continuousAt
    exact hc.tendsto.eventually_ne (by rw [h_loc_9102]; exact hJx)
  by_cases hrank : Module.finrank ℂ (LinearMap.range (fderiv ℂ (ConvexEquivariantParametrization L Ψ) 0).toLinearMap) < M
  · by_cases stable_subspace_of_commuting_span : ∀ (q : ℕ) (I : Fin q → Fin r) (J : Fin q → Fin M),
        (Matrix.of fun a b => fderiv ℂ (ConvexEquivariantParametrization L Ψ) 0 (Pi.single (J b) 1) (I a)).det = 0 →
        ∀ᶠ y in 𝓝 0,
          (Matrix.of fun a b => fderiv ℂ (ConvexEquivariantParametrization L Ψ) y (Pi.single (J b) 1) (I a)).det = 0
    · right; left
      obtain ⟨h_ne_zero_397, h_le_6446, h_ne_zero_669, h_le_6031, h_arg_947⟩ := projective_scalar_extension M r (ConvexEquivariantParametrization L Ψ) h_mem_309 stable_subspace_of_commuting_span hrank
      have h_analytic_24 : AnalyticAt ℂ Ψ (h_ne_zero_397 0) := by rw [h_ne_zero_669]; exact hΨ
      refine ⟨fun u => Ψ (h_ne_zero_397 u), h_analytic_24.comp h_le_6446, by simp only [h_ne_zero_669, h_loc_9102], ?_, ?_⟩
      · have hd : HasDerivAt (Ψ ∘ h_ne_zero_397) (fderiv ℂ Ψ (h_ne_zero_397 0) (deriv h_ne_zero_397 0)) 0 :=
          HasFDerivAt.comp_hasDerivAt (x := (0 : ℂ)) h_analytic_24.differentiableAt.hasFDerivAt
            h_le_6446.differentiableAt.hasDerivAt
        show deriv (Ψ ∘ h_ne_zero_397) 0 ≠ 0
        rw [hd.deriv, h_ne_zero_669]
        intro h0
        exact h_le_6031 (hinj (h0.trans (map_zero _).symm))
      · have hγt : Tendsto h_ne_zero_397 (𝓝 0) (𝓝 0) := by
          have := h_le_6446.continuousAt.tendsto
          rwa [h_ne_zero_669] at this
        filter_upwards [hγt.eventually int_109, h_arg_947] with u hu1 hu2
        refine ⟨hu1, fun c => ?_⟩
        have h3 := congrFun hu2 c
        rw [h_ne_zero_1114 c] at h3
        exact h3
    · left
      push Not at stable_subspace_of_commuting_span
      obtain ⟨q, I, J, h0, hnot⟩ := stable_subspace_of_commuting_span
      have hq : q ≤ r := by
        by_contra hlt
        push Not at hlt
        obtain ⟨a, a', eva_108, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt I (by simpa using hlt)
        refine (Filter.not_eventually.2 hnot) (Filter.Eventually.of_forall fun y => ?_)
        refine Matrix.det_zero_of_row_eq eva_108 ?_
        funext b
        simp only [Matrix.of_apply, heq]
      refine ⟨q, I, J, hq, ?_, ?_⟩
      · have h1 := (h_loc_21243 q I J).self_of_nhds
        rw [h_loc_9102] at h1
        rw [h1, h0, mul_zero]
      · refine Filter.not_eventually.1 fun exi_115 => (Filter.not_eventually.2 hnot) ?_
        filter_upwards [hT.eventually exi_115, h_loc_21243 q I J, h_loc_4412] with y h1 h2 h3
        rw [h2] at h1
        exact (mul_eq_zero.1 h1).resolve_left (pow_ne_zero _ h3)
  · right; right
    push Not at hrank
    have hrn := LinearMap.finrank_range_add_finrank_ker (fderiv ℂ (ConvexEquivariantParametrization L Ψ) 0).toLinearMap
    rw [Module.finrank_fin_fun] at hrn
    have exists_det_difference_representation : LinearMap.ker (fderiv ℂ (ConvexEquivariantParametrization L Ψ) 0).toLinearMap = ⊥ :=
      Submodule.finrank_eq_zero.1 (by omega)
    have h_inj_1 : Function.Injective (fderiv ℂ (ConvexEquivariantParametrization L Ψ) 0).toLinearMap :=
      LinearMap.ker_eq_bot.1 exists_det_difference_representation
    have hMr : M ≤ r := by
      have := LinearMap.finrank_le_finrank_of_injective h_inj_1
      simpa using this
    refine ⟨hMr, fun hrM => ?_⟩
    have hfr : Module.finrank ℂ (Fin M → ℂ) = Module.finrank ℂ (Fin r → ℂ) := by
      simp only [Module.finrank_fin_fun]; omega
    have hsurj : Function.Surjective (fderiv ℂ (ConvexEquivariantParametrization L Ψ) 0).toLinearMap :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfr).1 h_inj_1
    let f' : (Fin M → ℂ) ≃L[ℂ] (Fin r → ℂ) :=
      (LinearEquiv.ofBijective (fderiv ℂ (ConvexEquivariantParametrization L Ψ) 0).toLinearMap
        ⟨h_inj_1, hsurj⟩).toContinuousLinearEquiv
    have h_loc_5425 : (f' : (Fin M → ℂ) →L[ℂ] (Fin r → ℂ)) = fderiv ℂ (ConvexEquivariantParametrization L Ψ) 0 := by
      ext v : 1
      rfl
    have hGf : HasFDerivAt (ConvexEquivariantParametrization L Ψ) (f' : (Fin M → ℂ) →L[ℂ] (Fin r → ℂ)) 0 := by
      rw [h_loc_5425]; exact h_mem_309.differentiableAt.hasFDerivAt
    have hcd : ContDiffAt ℂ (⊤ : WithTop ℕ∞) (ConvexEquivariantParametrization L Ψ) 0 := h_mem_309.contDiffAt
    have hn : (⊤ : WithTop ℕ∞) ≠ 0 := ne_of_gt (WithTop.coe_lt_top (0 : ℕ∞))
    have hstrict : HasStrictFDerivAt (ConvexEquivariantParametrization L Ψ) (f' : (Fin M → ℂ) →L[ℂ] (Fin r → ℂ)) 0 :=
      hcd.hasStrictFDerivAt' hGf hn
    obtain ⟨φ, h_analytic_56, h_le_170, hright⟩ : ∃ φ : (Fin r → ℂ) → (Fin M → ℂ),
        AnalyticAt ℂ φ (ConvexEquivariantParametrization L Ψ 0) ∧ φ (ConvexEquivariantParametrization L Ψ 0) = 0 ∧
          ∀ᶠ w in 𝓝 (ConvexEquivariantParametrization L Ψ 0), ConvexEquivariantParametrization L Ψ (φ w) = w :=
      ⟨hcd.localInverse hGf hn, (hcd.to_localInverse hGf hn).analyticAt,
        hcd.localInverse_apply_image hGf hn, hstrict.eventually_right_inverse⟩
    refine ⟨fun w => Ψ (φ (ConvexEquivariantParametrization L Ψ 0 + w)), ?_, ?_, ?_⟩
    · have h1 : AnalyticAt ℂ (fun w : Fin r → ℂ => ConvexEquivariantParametrization L Ψ 0 + w) 0 :=
        analyticAt_const.add analyticAt_id
      have h2 : AnalyticAt ℂ φ (ConvexEquivariantParametrization L Ψ 0 + 0) := by rw [add_zero]; exact h_analytic_56
      have h3 : AnalyticAt ℂ Ψ ((fun w => φ (ConvexEquivariantParametrization L Ψ 0 + w)) 0) := by
        show AnalyticAt ℂ Ψ (φ (ConvexEquivariantParametrization L Ψ 0 + 0))
        rw [add_zero, h_le_170]; exact hΨ
      exact AnalyticAt.comp (f := fun w => φ (ConvexEquivariantParametrization L Ψ 0 + w)) h3 (h2.comp h1)
    · show Ψ (φ (ConvexEquivariantParametrization L Ψ 0 + 0)) = x
      rw [add_zero, h_le_170, h_loc_9102]
    · have mem_base_of_mem_dvr_localizations : Tendsto (fun w : Fin r → ℂ => ConvexEquivariantParametrization L Ψ 0 + w) (𝓝 0) (𝓝 (ConvexEquivariantParametrization L Ψ 0)) := by
        simpa using (continuous_const_add (ConvexEquivariantParametrization L Ψ 0)).tendsto (0 : Fin r → ℂ)
      have height_pair_one : Tendsto φ (𝓝 (ConvexEquivariantParametrization L Ψ 0)) (𝓝 0) := by
        have := h_analytic_56.continuousAt.tendsto
        rwa [h_le_170] at this
      filter_upwards [mem_base_of_mem_dvr_localizations.eventually hright, (height_pair_one.comp mem_base_of_mem_dvr_localizations).eventually int_109] with w hw1 exists_norm_reduction
      refine ⟨exists_norm_reduction, fun c => ?_⟩
      have h4 := congrFun hw1 c
      rw [Pi.add_apply, h_ne_zero_1114 c] at h4
      exact h4


def append_coordinate_forms {N ℓ h_loc_15835 k : ℕ} (h : X N ℓ →ₗ[ℂ] (Fin h_loc_15835 → ℂ)) (J : Fin k → Fin N) :
    Fin (h_loc_15835 + k) → (X N ℓ →ₗ[ℂ] ℂ) :=
  Fin.addCases (motive := fun _ => X N ℓ →ₗ[ℂ] ℂ)
    (fun i => (LinearMap.proj i : (Fin h_loc_15835 → ℂ) →ₗ[ℂ] ℂ).comp h)
    (fun i => (LinearMap.proj (J i) : (Fin N → ℂ) →ₗ[ℂ] ℂ).comp
      (LinearMap.fst ℂ (Fin N → ℂ) (Fin ℓ → ℂ)))

theorem append_cast_add {N ℓ h_loc_15835 k : ℕ} (h : X N ℓ →ₗ[ℂ] (Fin h_loc_15835 → ℂ)) (J : Fin k → Fin N)
    (i : Fin h_loc_15835) (z : X N ℓ) : append_coordinate_forms h J (Fin.castAdd k i) z = h z i := by
  simp [append_coordinate_forms]

theorem append_nat_add {N ℓ h_loc_15835 k : ℕ} (h : X N ℓ →ₗ[ℂ] (Fin h_loc_15835 → ℂ)) (J : Fin k → Fin N)
    (i : Fin k) (z : X N ℓ) : append_coordinate_forms h J (Fin.natAdd h_loc_15835 i) z = z.1 (J i) := by
  simp [append_coordinate_forms]

def coordinate_projection_1 (N s ℓ : ℕ) : (Fin (N - s + ℓ) → ℂ) →L[ℂ] (analytic_index_type N s ℓ → ℂ) :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (finSumFinEquiv i)

theorem coordinate_projection_apply_1 {N s ℓ : ℕ} (y : Fin (N - s + ℓ) → ℂ) (i : analytic_index_type N s ℓ) :
    coordinate_projection_1 N s ℓ y i = y (finSumFinEquiv i) := rfl

theorem coordinate_projection_single {N s ℓ : ℕ} (j : Fin (N - s + ℓ)) :
    coordinate_projection_1 N s ℓ (Pi.single j 1) = Pi.single (finSumFinEquiv.symm j) 1 := by
  funext i
  rw [coordinate_projection_apply_1]
  by_cases hij : finSumFinEquiv i = j
  · have hi : i = finSumFinEquiv.symm j := by rw [← hij]; simp
    subst hi
    simp
  · have hi : i ≠ finSumFinEquiv.symm j := fun hh => hij (by rw [hh]; simp)
    rw [Pi.single_eq_of_ne hij, Pi.single_eq_of_ne hi]

theorem coordinate_projection_injective {N s ℓ : ℕ} : Function.Injective (coordinate_projection_1 N s ℓ) := by
  intro y y' hy
  funext j
  have h1 := congrFun hy (finSumFinEquiv.symm j)
  simpa [coordinate_projection_apply_1] using h1

def compatible_presentation_maps (h_loc_15835 k : ℕ) : (Fin k → ℂ) →L[ℂ] (Fin (h_loc_15835 + k) → ℂ) :=
  ContinuousLinearMap.pi fun c => Fin.addCases (motive := fun _ => (Fin k → ℂ) →L[ℂ] ℂ)
    (fun _ => 0) (fun i => ContinuousLinearMap.proj i) c

theorem padded_vector_cast_add {h_loc_15835 k : ℕ} (v : Fin k → ℂ) (i : Fin h_loc_15835) : compatible_presentation_maps h_loc_15835 k v (Fin.castAdd k i) = 0 := by
  simp [compatible_presentation_maps]

theorem padded_vector_nat_add {h_loc_15835 k : ℕ} (v : Fin k → ℂ) (i : Fin k) :
    compatible_presentation_maps h_loc_15835 k v (Fin.natAdd h_loc_15835 i) = v i := by
  simp [compatible_presentation_maps]

abbrev automorphy_coefficient_locus (r M : ℕ) : Type := Σ q : Fin (r + 1), (Fin q → Fin r) × (Fin q → Fin M)

def auxiliary_matrix_minor {N ℓ s h_loc_15835 k : ℕ} (π : HomogeneousEliminationData ℓ) (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ))
    (P : Fin s → π.W N → ℂ) (h : ℕ → X N ℓ →ₗ[ℂ] (Fin h_loc_15835 → ℂ)) (J : Fin k → Fin N)
    (σ : automorphy_coefficient_locus (h_loc_15835 + k) (N - s + ℓ)) : ℕ → X N ℓ → ℂ :=
  fun m z => (Matrix.of fun a b : Fin σ.1 =>
    analytic_functional_value π A P (append_coordinate_forms (h m) J (σ.2.1 a)) m (finSumFinEquiv.symm (σ.2.2 b)) z).det

theorem homogeneous_elimination_transform (projective_scalar_extension : analytic_polynomial_lift_condition) {N ℓ s a h_loc_15835 k : ℕ} (π : HomogeneousEliminationData ℓ)
    (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (P : Fin s → π.W N → ℂ)
    (f : Fin a → ℕ → X N ℓ → ℂ) (h : ℕ → X N ℓ →ₗ[ℂ] (Fin h_loc_15835 → ℂ)) (J : Fin k → Fin N)
    (hsN : s ≤ N) (hℓ₁ : h_loc_15835 ≤ ℓ) (h_loc_9335 : ¬ (1 ≤ k ∧ N - s + 1 ≤ k))
    (h_arg_11502 : ¬ (s = N ∧ k = 0 ∧ ℓ = h_loc_15835)) (m : ℕ) (x : X N ℓ) (hfx : ∀ i, f i m x = 0)
    (hPa : ∀ j, AnalyticAt ℂ (P j) (π.arg m x))
    (hG : elimination_value π A P m x ≠ 0 ∧
      ∃ Ψ : (analytic_index_type N s ℓ → ℂ) → X N ℓ, AnalyticAt ℂ Ψ 0 ∧ Ψ 0 = x ∧
        Function.Injective (fderiv ℂ Ψ 0) ∧
        (∀ᶠ y in 𝓝 0, Ψ y ∈ integral_matrix_candidates π P m ∧ transformed_coordinates A s (Ψ y) = transformed_coordinates A s x + y) ∧
        ∀ (g : X N ℓ →ₗ[ℂ] ℂ) (i : analytic_index_type N s ℓ), ∀ᶠ y in 𝓝 0,
          fderiv ℂ (fun y' => g (Ψ y')) y (Pi.single i 1) * elimination_value π A P m (Ψ y) =
            analytic_functional_value π A P g m i (Ψ y)) :
    (∃ i, f i m x = 0 ∧ ∃ᶠ y in 𝓝[integral_matrix_candidates π P m] x, f i m y ≠ 0) ∨
    (∃ σ : automorphy_coefficient_locus (h_loc_15835 + k) (N - s + ℓ), auxiliary_matrix_minor π A P h J σ m x = 0 ∧
        ∃ᶠ y in 𝓝[integral_matrix_candidates π P m] x, auxiliary_matrix_minor π A P h J σ m y ≠ 0) ∨
    (∃ y : ℂ → X N ℓ, AnalyticAt ℂ y 0 ∧ y 0 = x ∧ deriv y 0 ≠ 0 ∧
        ∀ᶠ u in 𝓝 0, (∀ i, f i m (y u) = 0) ∧ h m (y u) = h m x ∧
          (fun i => (y u).1 (J i)) = fun i => x.1 (J i)) ∨
    (1 ≤ k ∧ ∃ Θ : (Fin k → ℂ) → X N ℓ, AnalyticAt ℂ Θ 0 ∧ Θ 0 = x ∧
        ∀ᶠ v in 𝓝 0, (∀ i, f i m (Θ v) = 0) ∧ h m (Θ v) = h m x ∧
          (fun i => (Θ v).1 (J i)) = fun i => x.1 (J i) + v i) := by
  classical
  by_cases hF : ∃ i, f i m x = 0 ∧ ∃ᶠ y in 𝓝[integral_matrix_candidates π P m] x, f i m y ≠ 0
  · exact Or.inl hF
  right
  have hfz : ∀ i, ∀ᶠ y in 𝓝[integral_matrix_candidates π P m] x, f i m y = 0 := by
    intro i
    by_contra hc
    exact hF ⟨i, hfx i, Filter.not_eventually.1 hc⟩
  obtain ⟨hJx, Ψ, h_analytic_54, h_loc_9102, h_inj_41, h_loc_21379, local_valuation_transfer_of_variable_family⟩ := hG
  have h_mem_1411 : Tendsto (coordinate_projection_1 N s ℓ) (𝓝 0) (𝓝 0) := by
    have h1 := (coordinate_projection_1 N s ℓ).continuous.tendsto 0
    rwa [map_zero] at h1
  have h_analytic_8 : AnalyticAt ℂ Ψ (coordinate_projection_1 N s ℓ 0) := by rw [map_zero]; exact h_analytic_54
  have h_analytic_7 : AnalyticAt ℂ (fun y => Ψ (coordinate_projection_1 N s ℓ y)) 0 :=
    AnalyticAt.comp (f := coordinate_projection_1 N s ℓ) h_analytic_8 ((coordinate_projection_1 N s ℓ).analyticAt 0)
  have h_ne_zero_908 : (fun y => Ψ (coordinate_projection_1 N s ℓ y)) 0 = x := by
    show Ψ (coordinate_projection_1 N s ℓ 0) = x
    rw [map_zero, h_loc_9102]
  have h_le_556 : ∀ᶠ y in 𝓝 (0 : analytic_index_type N s ℓ → ℂ), DifferentiableAt ℂ Ψ y :=
    h_analytic_54.eventually_analyticAt.mono fun y hy => hy.differentiableAt
  have hfd : ∀ y, DifferentiableAt ℂ Ψ (coordinate_projection_1 N s ℓ y) →
      fderiv ℂ (fun y => Ψ (coordinate_projection_1 N s ℓ y)) y = (fderiv ℂ Ψ (coordinate_projection_1 N s ℓ y)).comp (coordinate_projection_1 N s ℓ) :=
    fun y hy => (hy.hasFDerivAt.comp y (coordinate_projection_1 N s ℓ).hasFDerivAt).fderiv
  have h_inj_163 : Function.Injective (fderiv ℂ (fun y => Ψ (coordinate_projection_1 N s ℓ y)) 0) := by
    rw [hfd 0 (by rw [map_zero]; exact h_analytic_54.differentiableAt), map_zero,
      ContinuousLinearMap.coe_comp]
    exact h_inj_41.comp coordinate_projection_injective
  have h_loc_12092 : ∀ᶠ y in 𝓝 (0 : Fin (N - s + ℓ) → ℂ), Ψ (coordinate_projection_1 N s ℓ y) ∈ integral_matrix_candidates π P m :=
    h_mem_1411.eventually (h_loc_21379.mono fun y hy => hy.1)
  have h_mem_999 := continuous_at_elimination_value π A P m x hPa
  have hD : ∀ (c : Fin (h_loc_15835 + k)) (j : Fin (N - s + ℓ)),
      ∀ᶠ y in 𝓝 (0 : Fin (N - s + ℓ) → ℂ),
        (append_coordinate_forms (h m) J c).toContinuousLinearMap
            (fderiv ℂ (fun y => Ψ (coordinate_projection_1 N s ℓ y)) y (Pi.single j 1)) *
          elimination_value π A P m (Ψ (coordinate_projection_1 N s ℓ y)) =
        analytic_functional_value π A P (append_coordinate_forms (h m) J c) m (finSumFinEquiv.symm j) (Ψ (coordinate_projection_1 N s ℓ y)) := by
    intro c j
    filter_upwards [h_mem_1411.eventually (local_valuation_transfer_of_variable_family (append_coordinate_forms (h m) J c) (finSumFinEquiv.symm j)),
      h_mem_1411.eventually h_le_556] with y h1 h2
    rw [hfd y h2, ContinuousLinearMap.comp_apply, coordinate_projection_single, ← h1]
    congr 1
    have h3 : HasFDerivAt (fun y' => (append_coordinate_forms (h m) J c) (Ψ y'))
        ((append_coordinate_forms (h m) J c).toContinuousLinearMap.comp (fderiv ℂ Ψ (coordinate_projection_1 N s ℓ y)))
        (coordinate_projection_1 N s ℓ y) :=
      (append_coordinate_forms (h m) J c).toContinuousLinearMap.hasFDerivAt.comp _ h2.hasFDerivAt
    rw [h3.fderiv]
    rfl
  rcases local_parametrization_of_injective_fderiv projective_scalar_extension (integral_matrix_candidates π P m) x (fun y => Ψ (coordinate_projection_1 N s ℓ y)) h_analytic_7 h_ne_zero_908 h_inj_163 h_loc_12092
      (elimination_value π A P m) h_mem_999 hJx (fun c => (append_coordinate_forms (h m) J c).toContinuousLinearMap)
      (fun c j => analytic_functional_value π A P (append_coordinate_forms (h m) J c) m (finSumFinEquiv.symm j)) hD with
    ⟨q, I, J', hq, h0, hfr⟩ | ⟨γ, h_le_6446, h_ne_zero_669, h_le_6031, h_arg_947⟩ | ⟨hMr, hinv⟩
  · left
    exact ⟨⟨⟨q, Nat.lt_succ_of_le hq⟩, I, J'⟩, h0, hfr⟩
  · right; left
    have h_loc_11227 : Tendsto γ (𝓝 0) (𝓝[integral_matrix_candidates π P m] x) :=
      tendsto_nhds_within_of_eventually h_le_6446.continuousAt h_ne_zero_669 (h_arg_947.mono fun u hu => hu.1)
    refine ⟨γ, h_le_6446, h_ne_zero_669, h_le_6031, ?_⟩
    filter_upwards [h_arg_947, Filter.eventually_all.2 fun i => h_loc_11227.eventually (hfz i)] with u hu hf
    refine ⟨hf, ?_, ?_⟩
    · funext i
      have h1 := hu.2 (Fin.castAdd k i)
      simpa [append_cast_add] using h1
    · funext i
      have h1 := hu.2 (Fin.natAdd h_loc_15835 i)
      simpa [append_nat_add] using h1
  · right; right
    have hk : 1 ≤ k := by
      by_contra matrix_comparison_of_local_data
      exact h_arg_11502 ⟨by omega, by omega, by omega⟩
    have hrM : h_loc_15835 + k ≤ N - s + ℓ := by
      by_contra hc
      exact h_loc_9335 ⟨hk, by omega⟩
    obtain ⟨Θ, h_le_1707, h_le_3767, h_arg_4572⟩ := hinv hrM
    refine ⟨hk, ?_⟩
    have h_loc_24784 : Tendsto (compatible_presentation_maps h_loc_15835 k) (𝓝 0) (𝓝 0) := by
      have h1 := (compatible_presentation_maps h_loc_15835 k).continuous.tendsto 0
      rwa [map_zero] at h1
    have h_analytic_9 : AnalyticAt ℂ Θ (compatible_presentation_maps h_loc_15835 k 0) := by rw [map_zero]; exact h_le_1707
    have h_analytic : AnalyticAt ℂ (fun v => Θ (compatible_presentation_maps h_loc_15835 k v)) 0 :=
      AnalyticAt.comp (f := compatible_presentation_maps h_loc_15835 k) h_analytic_9 ((compatible_presentation_maps h_loc_15835 k).analyticAt 0)
    have h_loc_17312 : Θ (compatible_presentation_maps h_loc_15835 k 0) = x := by rw [map_zero, h_le_3767]
    have exi_115 := h_loc_24784.eventually h_arg_4572
    have h_loc_10516 : Tendsto (fun v => Θ (compatible_presentation_maps h_loc_15835 k v)) (𝓝 0) (𝓝[integral_matrix_candidates π P m] x) :=
      tendsto_nhds_within_of_eventually h_analytic.continuousAt h_loc_17312 (exi_115.mono fun v wed_100 => wed_100.1)
    refine ⟨fun v => Θ (compatible_presentation_maps h_loc_15835 k v), h_analytic, h_loc_17312, ?_⟩
    filter_upwards [exi_115, Filter.eventually_all.2 fun i => h_loc_10516.eventually (hfz i)] with v wed_100 hf
    refine ⟨hf, ?_, ?_⟩
    · funext i
      have h1 := wed_100.2 (Fin.castAdd k i)
      simpa [append_cast_add, padded_vector_cast_add] using h1
    · funext i
      have h1 := wed_100.2 (Fin.natAdd h_loc_15835 i)
      simpa [append_nat_add, padded_vector_nat_add] using h1


def LatticeSpanningWitness {N ℓ a h_loc_15835 k : ℕ} (T : ℕ → ℝ) (f : Fin a → ℕ → X N ℓ → ℂ)
    (h : ℕ → X N ℓ →ₗ[ℂ] (Fin h_loc_15835 → ℂ)) (J : Fin k → Fin N) (S' : UltrafilterSpecialization N ℓ) : Prop :=
  specialization_growth_condition T S' ∨
  (1 ≤ k ∧ ∃ D : ℕ, ∀ᶠ m in IrreducibleChartCriterion, ∃ G : MvPolynomial (Fin k) ℂ, G ≠ 0 ∧ G.totalDegree ≤ D ∧
     ∀ x ∈ S' m, MvPolynomial.eval (fun i => x.1 (J i)) G = 0) ∨
  (0 < ℓ ∧ ℓ = h_loc_15835 ∧ ∀ C : ℝ, ∀ᶠ m in IrreducibleChartCriterion, ∃ t0 : Fin N → ℂ, ∀ x ∈ S' m,
     ‖x.1 - t0‖ ≤ T m ^ (-C)) ∨
  power_series_evaluation_condition S' (fun m x => ∃ y : ℂ → X N ℓ, AnalyticAt ℂ y 0 ∧ y 0 = x ∧ deriv y 0 ≠ 0 ∧
          ∀ᶠ u in 𝓝 0, (∀ i, f i m (y u) = 0) ∧ h m (y u) = h m x ∧
            (fun i => (y u).1 (J i)) = fun i => x.1 (J i)) ∨
  (1 ≤ k ∧ power_series_evaluation_condition S' (fun m x => ∃ Θ : (Fin k → ℂ) → X N ℓ, AnalyticAt ℂ Θ 0 ∧ Θ 0 = x ∧
     ∀ᶠ v in 𝓝 0, (∀ i, f i m (Θ v) = 0) ∧ h m (Θ v) = h m x ∧
       (fun i => (Θ v).1 (J i)) = fun i => x.1 (J i) + v i))

def augmented_coordinate_family_1 {N ℓ s a h_loc_15835 k : ℕ} (π : HomogeneousEliminationData ℓ) (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ))
    (P : Fin s → π.W N → ℂ) (f : Fin a → ℕ → X N ℓ → ℂ) (h : ℕ → X N ℓ →ₗ[ℂ] (Fin h_loc_15835 → ℂ))
    (J : Fin k → Fin N) : Fin a ⊕ (automorphy_coefficient_locus (h_loc_15835 + k) (N - s + ℓ) ⊕ (Unit ⊕ Unit)) → ℕ → X N ℓ → Prop
  | Sum.inl i => fun m x => f i m x = 0 ∧ ∃ᶠ y in 𝓝[integral_matrix_candidates π P m] x, f i m y ≠ 0
  | Sum.inr (Sum.inl σ) => fun m x => auxiliary_matrix_minor π A P h J σ m x = 0 ∧
      ∃ᶠ y in 𝓝[integral_matrix_candidates π P m] x, auxiliary_matrix_minor π A P h J σ m y ≠ 0
  | Sum.inr (Sum.inr (Sum.inl _)) => fun m x =>
      ∃ y : ℂ → X N ℓ, AnalyticAt ℂ y 0 ∧ y 0 = x ∧ deriv y 0 ≠ 0 ∧
        ∀ᶠ u in 𝓝 0, (∀ i, f i m (y u) = 0) ∧ h m (y u) = h m x ∧
          (fun i => (y u).1 (J i)) = fun i => x.1 (J i)
  | Sum.inr (Sum.inr (Sum.inr _)) => fun m x =>
      1 ≤ k ∧ ∃ Θ : (Fin k → ℂ) → X N ℓ, AnalyticAt ℂ Θ 0 ∧ Θ 0 = x ∧
        ∀ᶠ v in 𝓝 0, (∀ i, f i m (Θ v) = 0) ∧ h m (Θ v) = h m x ∧
          (fun i => (Θ v).1 (J i)) = fun i => x.1 (J i) + v i

theorem analytic_elimination_criterion (hS : analytic_polynomial_and_relation_conditions) (hPf : analytic_polynomial_regularity_1) (h_arg_11296 : eventual_power_series_evaluation_transfer) (h_arg_1470 : analytic_polynomial_bound_2) (h_arg_13709 : analytic_polynomial_bound_1)
    (h_arg_13364 : analytic_polynomial_condition_6) (h_arg_8181 : specialization_growth_one_and_coordinates) (h_arg_4157 : analytic_elimination_condition) (h_arg_9989 : analytic_polynomial_approximation) (h_le_2568 : analytic_polynomial_vanishing_2) (h_loc_1919 : analytic_polynomial_elimination)
    (hL2 : nondegenerate_matrix_conditions) (h_arg_7003 : laurent_chain_obstruction_at_zero) (h_arg_2817 : special_linear_family_concentration) {N ℓ a h_loc_15835 k : ℕ} (T : ℕ → ℝ)
    (hT : Tendsto T IrreducibleChartCriterion atTop) (f : Fin a → ℕ → X N ℓ → ℂ) (h : ℕ → X N ℓ →ₗ[ℂ] (Fin h_loc_15835 → ℂ))
    (hℓ₁ : h_loc_15835 ≤ ℓ) (J : Fin k → Fin N) (blo_104 : Function.Injective J) :
    ∀ (d s : ℕ) (S1 : UltrafilterSpecialization N ℓ), N - s = d → ContainsSpecialLinear_1 T S1 → Base T S1 →
      (∀ i, specialization_growth_condition_2 T S1 (f i)) → (∀ i, power_series_evaluation_condition S1 (fun m x => f i m x = 0)) → power_series_evaluation_condition S1 (coordinate_threshold_condition T J) →
      Tow_100 T S1 s → ∃ S' : UltrafilterSpecialization N ℓ, presentation_transform_compatible S' S1 ∧ ContainsSpecialLinear_1 T S' ∧ LatticeSpanningWitness T f h J S' := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro s S1 hd contains_special_linear_2 h_exists_155 h_inj_66 eq_zero_of_rat_mul_integral hInt h_loc_8193
  classical
  obtain ⟨π, A, P, h_le_893⟩ := h_loc_8193
  have hsN : s ≤ N := h_le_893.1
  have exists_positive_recurrence_sequence : ∀ paired_coordinate_locus_1 : UltrafilterSpecialization N ℓ, presentation_transform_compatible paired_coordinate_locus_1 S1 →
      (∃ TypeARootRelations : UltrafilterSpecialization N ℓ, presentation_transform_compatible TypeARootRelations paired_coordinate_locus_1 ∧ ContainsSpecialLinear_1 T TypeARootRelations ∧ (specialization_growth_condition T TypeARootRelations ∨ Tow_100 T TypeARootRelations (s + 1))) →
      ∃ S' : UltrafilterSpecialization N ℓ, presentation_transform_compatible S' S1 ∧ ContainsSpecialLinear_1 T S' ∧ LatticeSpanningWitness T f h J S' := by
    rintro paired_coordinate_locus_1 h21 ⟨TypeARootRelations, h32, finite_module_eq, hW | combined_bound_eq⟩
    · exact ⟨TypeARootRelations, presentation_transform_trans h32 h21, finite_module_eq, Or.inl hW⟩
    · have hs1 : s + 1 ≤ N := by
        obtain ⟨_, _, _, ht⟩ := combined_bound_eq
        exact ht.1
      have h31 := presentation_transform_trans h32 h21
      obtain ⟨binary_relation_polynomials, h_loc_24111, finsupp_identity, hO⟩ := ih (N - (s + 1)) (by omega) (s + 1) TypeARootRelations rfl finite_module_eq
        (base_of_compatible_transform h_exists_155 h31) (fun i => h_arg_4157 N ℓ T S1 TypeARootRelations (f i) h31 (h_inj_66 i))
        (fun i => power_series_condition_restrict (eq_zero_of_rat_mul_integral i) h31) (power_series_condition_restrict hInt h31) combined_bound_eq
      exact ⟨binary_relation_polynomials, presentation_transform_trans h_loc_24111 h31, finsupp_identity, hO⟩
  by_cases h_arg_3221 : 1 ≤ k ∧ N - s + 1 ≤ k
  · obtain ⟨D, hD⟩ := hL2 hS N ℓ s k T hT S1 π A P h_exists_155 h_le_893 h_arg_3221.1 h_arg_3221.2 J blo_104 hInt
    exact ⟨S1, presentation_transform_compatible_refl S1, contains_special_linear_2, Or.inr (Or.inl ⟨h_arg_3221.1, D, hD⟩)⟩
  by_cases h_le_1583 : s = N ∧ k = 0 ∧ ℓ = h_loc_15835
  · obtain ⟨h_loc_14037, matrix_comparison_of_local_data, hℓ⟩ := h_le_1583
    subst h_loc_14037
    by_cases h_ne_zero_134 : ℓ = 0
    · exact (h_arg_7003 hS _ ℓ T hT S1 π A P h_ne_zero_134 contains_special_linear_2 h_exists_155 h_le_893).elim
    · obtain ⟨S', hsub, hB', nonvanishing_on_closed_ball_of_frequently⟩ := h_arg_2817 hS _ ℓ T hT S1 π A P contains_special_linear_2 h_exists_155 h_le_893
      exact ⟨S', hsub, hB', Or.inr (Or.inr (Or.inl ⟨Nat.pos_of_ne_zero h_ne_zero_134, hℓ, nonvanishing_on_closed_ball_of_frequently⟩))⟩
  have h_mem_251 := h_le_2568 N ℓ s T hT S1 π A P h_exists_155 h_le_893
  have hF0 := h_arg_11296 N ℓ T hT S1 π (fun w => ∀ j, AnalyticAt ℂ (P j) w) h_exists_155 h_le_893.2.1
    (Filter.eventually_all.2 fun j => (h_le_893.2.2 j).1.eventually_analyticAt)
  have h_loc_12763 : power_series_evaluation_condition S1 (fun m x => ∀ i, f i m x = 0) :=
    (Filter.eventually_all.2 eq_zero_of_rat_mul_integral).mono fun m hm x hx i => hm i x hx
  have hcov : ∀ᶠ m in IrreducibleChartCriterion, ∀ x ∈ S1 m,
      ∃ c : Fin a ⊕ (automorphy_coefficient_locus (h_loc_15835 + k) (N - s + ℓ) ⊕ (Unit ⊕ Unit)),
        x ∈ (S1 m).filter (fun x => augmented_coordinate_family_1 π A P f h J c m x) := by
    filter_upwards [h_mem_251, hF0, h_loc_12763] with m h1 h2 h3 x hx
    rcases homogeneous_elimination_transform hS.2.2.2 π A P f h J hsN hℓ₁ h_arg_3221 h_le_1583 m x (h3 x hx)
        (h2 x hx).self_of_nhds (h1 x hx) with ⟨i, hi⟩ | ⟨σ, hσ⟩ | h4 | h5
    · exact ⟨Sum.inl i, Finset.mem_filter.2 ⟨hx, hi⟩⟩
    · exact ⟨Sum.inr (Sum.inl σ), Finset.mem_filter.2 ⟨hx, hσ⟩⟩
    · exact ⟨Sum.inr (Sum.inr (Sum.inl ())), Finset.mem_filter.2 ⟨hx, h4⟩⟩
    · exact ⟨Sum.inr (Sum.inr (Sum.inr ())), Finset.mem_filter.2 ⟨hx, h5⟩⟩
  obtain ⟨c, paired_coordinate_locus_1, h21, submodule_independence, h_loc_7101⟩ := exists_piece_of_eventual_cover hPf N ℓ T hT S1
    (Fin a ⊕ (automorphy_coefficient_locus (h_loc_15835 + k) (N - s + ℓ) ⊕ (Unit ⊕ Unit)))
    (fun c m => (S1 m).filter (fun x => augmented_coordinate_family_1 π A P f h J c m x)) contains_special_linear_2 hcov
  have h_mem_2340 : ∀ m, ∀ x ∈ paired_coordinate_locus_1 m, augmented_coordinate_family_1 π A P f h J c m x :=
    fun m x hx => (Finset.mem_filter.1 (h_loc_7101 m hx)).2
  have h_loc_5839 := base_of_compatible_transform h_exists_155 h21
  have h_loc_20478 := laurent_chain_of_compatible_transform h_le_893 h21
  rcases c with i | σ | u | u
  · exact exists_positive_recurrence_sequence paired_coordinate_locus_1 h21 (h_arg_9989 hS N ℓ s T hT paired_coordinate_locus_1 π A P (f i) submodule_independence h_loc_5839 h_loc_20478
      (h_arg_4157 N ℓ T S1 paired_coordinate_locus_1 (f i) h21 (h_inj_66 i)) (Filter.Eventually.of_forall fun m x hx => h_mem_2340 m x hx))
  · have h_loc_8167 : specialization_growth_condition_2 T paired_coordinate_locus_1 (auxiliary_matrix_minor π A P h J σ) :=
      analytic_specialization_matrix_condition h_arg_1470 h_arg_13709 h_arg_13364 h_arg_8181 T hT paired_coordinate_locus_1
        (fun a b m => analytic_functional_value π A P (append_coordinate_forms (h m) J (σ.2.1 a)) m (finSumFinEquiv.symm (σ.2.2 b)))
        (fun a b => h_loc_1919 N ℓ s T hT paired_coordinate_locus_1 π A P h_loc_5839 h_loc_20478 (fun m => append_coordinate_forms (h m) J (σ.2.1 a))
          (finSumFinEquiv.symm (σ.2.2 b)))
    exact exists_positive_recurrence_sequence paired_coordinate_locus_1 h21 (h_arg_9989 hS N ℓ s T hT paired_coordinate_locus_1 π A P (auxiliary_matrix_minor π A P h J σ) submodule_independence h_loc_5839 h_loc_20478 h_loc_8167
      (Filter.Eventually.of_forall fun m x hx => h_mem_2340 m x hx))
  · exact ⟨paired_coordinate_locus_1, h21, submodule_independence, Or.inr (Or.inr (Or.inr (Or.inl
      (Filter.Eventually.of_forall fun m x hx => h_mem_2340 m x hx))))⟩
  · obtain ⟨m0, x0, hx0⟩ := exists_power_series_witness hT submodule_independence
    have hk : 1 ≤ k := (h_mem_2340 m0 x0 hx0).1
    exact ⟨paired_coordinate_locus_1, h21, submodule_independence, Or.inr (Or.inr (Or.inr (Or.inr
      ⟨hk, Filter.Eventually.of_forall fun m x hx => (h_mem_2340 m x hx).2⟩)))⟩

theorem holomorphic_family_compact_estimate : analytic_image_condition_3 := by
  intro hS hPf h_arg_941 h_arg_11296 h_arg_12704 h_arg_8375 h_arg_13472 h_arg_8868 h_arg_7039 h_arg_13266 h_arg_8344 h_arg_1470 h_arg_13709 h_arg_13364 h_arg_10426 h_arg_8181 h_arg_4157
    h_arg_9989 h_le_2568 h_loc_1919 hL2 h_arg_7003 h_arg_2817 N ℓ a h_loc_15835 k T hT S contains_special_linear_2 h_exists_155 f h_inj_66 eq_zero_of_rat_mul_integral h hℓ₁ J blo_104 hInt
  exact analytic_elimination_criterion hS hPf h_arg_11296 h_arg_1470 h_arg_13709 h_arg_13364 h_arg_8181 h_arg_4157 h_arg_9989 h_le_2568 h_loc_1919 hL2 h_arg_7003 h_arg_2817 T hT f h hℓ₁
    J blo_104 (N - 0) 0 S rfl contains_special_linear_2 h_exists_155 h_inj_66 eq_zero_of_rat_mul_integral hInt (tower_constants_zero T hT S)

end

end AnalyticFieldExtensions_1.F.AnalyticIteratedDerivative

namespace AnalyticFieldExtensions_1.F

theorem analytic_image_condition_1 : analytic_image_condition_3 := AnalyticIteratedDerivative.holomorphic_family_compact_estimate

end AnalyticFieldExtensions_1.F
