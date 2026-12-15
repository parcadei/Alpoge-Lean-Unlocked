import P.ExistsIntegralLiftOfInteger_M40516

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AnalyticFieldExtensions_1.F.bounded_monic_multiple

noncomputable section

open Filter Topology AnalyticFieldExtensions_1.F

section Deriv

variable {r p N : ℕ}

def parameterized_complex_function (v : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ))
    (h : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) → ℂ) :
    (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) → ℂ :=
  fun y => fderiv ℂ h y v

theorem analytic_at_directional_deriv {h : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) → ℂ}
    {x : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ)} (hh : AnalyticAt ℂ h x)
    (v : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ)) : AnalyticAt ℂ (parameterized_complex_function v h) x :=
  ((ContinuousLinearMap.apply ℂ ℂ v).analyticAt _).comp hh.fderiv

theorem analytic_at_iterated_derivative {h : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) → ℂ}
    {x : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ)} (hh : AnalyticAt ℂ h x)
    (v : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ)) (i : ℕ) :
    AnalyticAt ℂ ((parameterized_complex_function v)^[i] h) x := by
  induction i with
  | zero => simpa using hh
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact analytic_at_directional_deriv ih v

def coordinate_projection_2 (j : ℕ) : (Fin N → ℂ) →ₗ[ℂ] (Fin N → ℂ) where
  toFun := exists_zero_free_specialization_1 j
  map_add' := by
    intro a b; funext i; simp only [exists_zero_free_specialization_1, Pi.add_apply]; split_ifs <;> simp
  map_smul' := by
    intro c a; funext i; simp only [exists_zero_free_specialization_1, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> simp

def coordinate_linear_operator (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (j : ℕ) :
    ((Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ)) →L[ℂ] ((Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ)) :=
  (ContinuousLinearMap.fst ℂ _ _).prod
    ((ContinuousLinearMap.fst ℂ _ _ ∘L ContinuousLinearMap.snd ℂ _ _).prod
      (LinearMap.toContinuousLinearMap (A.symm.toLinearMap ∘ₗ coordinate_projection_2 j ∘ₗ A.toLinearMap) ∘L
        ContinuousLinearMap.snd ℂ _ _ ∘L ContinuousLinearMap.snd ℂ _ _))

theorem conjugated_projection_apply (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (j : ℕ)
    (w : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ)) :
    coordinate_linear_operator A j w = (w.1, w.2.1, A.symm (exists_zero_free_specialization_1 j (A w.2.2))) := rfl

theorem vanishing_of_projection_fixed {A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)} {j : ℕ}
    {h : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) → ℂ} (hh : AnalyticAt ℂ h 0) (hd : linear_transform_condition A j h)
    (v : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ)) (wed_100 : coordinate_linear_operator A j v = v) : linear_transform_condition A j (parameterized_complex_function v h) := by
  have e : h =ᶠ[𝓝 0] h ∘ coordinate_linear_operator A j := hd
  have e' := e.fderiv (𝕜 := ℂ)
  have hc : Tendsto (coordinate_linear_operator (r := r) (p := p) A j) (𝓝 0) (𝓝 0) := by
    simpa using (coordinate_linear_operator (r := r) (p := p) A j).continuous.tendsto 0
  have ha : ∀ᶠ y in 𝓝 0, AnalyticAt ℂ h (coordinate_linear_operator A j y) := hc.eventually hh.eventually_analyticAt
  unfold linear_transform_condition
  filter_upwards [e', ha] with y hy hay
  simp only [parameterized_complex_function]
  rw [hy, fderiv_comp y hay.differentiableAt (coordinate_linear_operator A j).differentiableAt, ContinuousLinearMap.fderiv,
    ContinuousLinearMap.comp_apply, wed_100]
  rfl

theorem deriv_vanish_of_projection_fixed {A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)} {j : ℕ}
    {h : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) → ℂ} (hh : AnalyticAt ℂ h 0) (hd : linear_transform_condition A j h)
    (v : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ)) (wed_100 : coordinate_linear_operator A j v = v) (i : ℕ) :
    linear_transform_condition A j ((parameterized_complex_function v)^[i] h) := by
  induction i with
  | zero => simpa using hd
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact vanishing_of_projection_fixed (analytic_at_iterated_derivative hh v i) ih v wed_100

theorem eventually_deriv_ray {h : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) → ℂ} (hh : AnalyticAt ℂ h 0)
    (v : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ)) :
    ∀ᶠ u in 𝓝 (0 : ℂ), deriv (fun u : ℂ => h (u • v)) u = parameterized_complex_function v h (u • v) := by
  have hc : Tendsto (fun u : ℂ => u • v) (𝓝 0) (𝓝 0) := by
    have hcont : Continuous fun u : ℂ => u • v := continuous_id.smul continuous_const
    have := hcont.tendsto 0
    rwa [zero_smul] at this
  filter_upwards [hc.eventually hh.eventually_analyticAt] with u hu
  have h1 : HasDerivAt (fun u : ℂ => u • v) ((1 : ℂ) • v) u := (hasDerivAt_id u).smul_const v
  have h2 := hu.differentiableAt.hasFDerivAt.comp_hasDerivAt u h1
  rw [one_smul] at h2
  exact h2.deriv

def admissible_polynomial_family_estimate (v : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ))
    (h : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) → ℂ) (i : ℕ) : ℂ → ℂ :=
  fun u => (parameterized_complex_function v)^[i] h (u • v)

theorem eventually_deriv_eq_succ {h : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) → ℂ} (hh : AnalyticAt ℂ h 0)
    (v : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ)) (i : ℕ) :
    deriv (admissible_polynomial_family_estimate v h i) =ᶠ[𝓝 0] admissible_polynomial_family_estimate v h (i + 1) := by
  filter_upwards [eventually_deriv_ray (analytic_at_iterated_derivative hh v i) v] with u hu
  show deriv (fun u => (parameterized_complex_function v)^[i] h (u • v)) u = (parameterized_complex_function v)^[i + 1] h (u • v)
  rw [hu, Function.iterate_succ_apply']

theorem eventually_eq_iterated_deriv {h : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) → ℂ} (hh : AnalyticAt ℂ h 0)
    (v : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ)) (i : ℕ) :
    admissible_polynomial_family_estimate v h i =ᶠ[𝓝 0] iteratedDeriv i (admissible_polynomial_family_estimate v h 0) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [iteratedDeriv_succ]
    exact (eventually_deriv_eq_succ hh v i).symm.trans ih.deriv

theorem eventually_zero_add_order {h : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) → ℂ} (hh : AnalyticAt ℂ h 0)
    (v : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ)) (i : ℕ)
    (h0 : admissible_polynomial_family_estimate v h i =ᶠ[𝓝 0] fun _ => (0 : ℂ)) (k : ℕ) :
    admissible_polynomial_family_estimate v h (i + k) =ᶠ[𝓝 0] fun _ => (0 : ℂ) := by
  induction k with
  | zero => simpa using h0
  | succ k ih =>
    have := ih.deriv
    rw [deriv_const'] at this
    exact (eventually_deriv_eq_succ hh v (i + k)).symm.trans this

theorem exists_deriv_ne_zero {h : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) → ℂ} (hh : AnalyticAt ℂ h 0)
    (v : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ))
    (eva_108 : ¬ admissible_polynomial_family_estimate v h 0 =ᶠ[𝓝 0] fun _ => (0 : ℂ)) : ∃ d, admissible_polynomial_family_estimate v h d 0 ≠ 0 := by
  by_contra hcon
  simp only [not_exists, ne_eq, not_not] at hcon
  apply eva_108
  have hg : AnalyticAt ℂ (admissible_polynomial_family_estimate v h 0) 0 := by
    have hl : AnalyticAt ℂ (fun u : ℂ => u • v) 0 := analyticAt_id.smul analyticAt_const
    exact AnalyticAt.comp_of_eq hh hl (by simp)
  obtain ⟨R, hR, h_loc_13567⟩ := hg.exists_ball_analyticOnNhd
  have hd : ∀ n, iteratedDeriv n (admissible_polynomial_family_estimate v h 0) 0 = 0 := fun n =>
    ((eventually_eq_iterated_deriv hh v n).eq_of_nhds).symm.trans (hcon n)
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hR] with z hz
  rw [← Complex.taylorSeries_eq_on_ball' hz h_loc_13567.differentiableOn]
  simp [hd]

end Deriv

section valuation_tower_compatibility_4

variable {N : ℕ}

theorem period_sequence_apply (j : ℕ) (i : Fin N) : period_pairing_sequence N j i = if (i : ℕ) = j then 1 else 0 := rfl

theorem finite_polynomial_system_estimate (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (s : ℕ) (hs : s < N) (w : Fin N → ℂ)
    (hw0 : A w ⟨s, hs⟩ ≠ 0) (hw1 : ∀ i : Fin N, (i : ℕ) < s → A w i = 0) :
    ∃ A' : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ), A'.symm (period_pairing_sequence N s) = w ∧
      (∀ j : ℕ, j < s → A'.symm (period_pairing_sequence N j) = A.symm (period_pairing_sequence N j)) ∧
      ∀ j : ℕ, j ≤ s → ∀ t, A'.symm (exists_zero_free_specialization_1 j (A' t)) = A.symm (exists_zero_free_specialization_1 j (A t)) := by
  set c0 := A w ⟨s, hs⟩ with hc0
  set v : Fin N → ℂ := A w - period_pairing_sequence N s with wed_100
  have hvs : v ⟨s, hs⟩ = c0 - 1 := by simp [wed_100, period_sequence_apply, hc0]
  have h_loc_23293 : ∀ i : Fin N, (i : ℕ) < s → v i = 0 := by
    intro i hi
    have : (i : ℕ) ≠ s := by omega
    simp [wed_100, period_sequence_apply, hw1 i hi, this]
  let M : (Fin N → ℂ) →ₗ[ℂ] (Fin N → ℂ) :=
    { toFun := fun u => u + u ⟨s, hs⟩ • v
      map_add' := by intro a b; funext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      map_smul' := by
        intro c a; funext i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  let Mi : (Fin N → ℂ) →ₗ[ℂ] (Fin N → ℂ) :=
    { toFun := fun u => u - (u ⟨s, hs⟩ / c0) • v
      map_add' := by intro a b; funext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
      map_smul' := by
        intro c a; funext i
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  have hM : ∀ u, M u = u + u ⟨s, hs⟩ • v := fun u => rfl
  have h_loc_12217 : ∀ u, Mi u = u - (u ⟨s, hs⟩ / c0) • v := fun u => rfl
  have h1 : M.comp Mi = LinearMap.id := by
    apply LinearMap.ext; intro u; funext i
    simp only [LinearMap.comp_apply, hM, h_loc_12217, LinearMap.id_apply, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, hvs]
    field_simp
    ring
  have h2 : Mi.comp M = LinearMap.id := by
    apply LinearMap.ext; intro u; funext i
    simp only [LinearMap.comp_apply, hM, h_loc_12217, LinearMap.id_apply, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, hvs]
    field_simp
    ring
  let h_loc_17856 : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ) := LinearEquiv.ofLinearMap M Mi h1 h2
  have h_le_2281 : ∀ u, h_loc_17856 u = u + u ⟨s, hs⟩ • v := fun u => rfl
  have hcomm : ∀ j : ℕ, j ≤ s → ∀ u, h_loc_17856 (exists_zero_free_specialization_1 j u) = exists_zero_free_specialization_1 j (h_loc_17856 u) := by
    intro j hj u; funext i
    simp only [h_le_2281, exists_zero_free_specialization_1, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hsj : ¬ ((⟨s, hs⟩ : Fin N) : ℕ) < j := by simp; omega
    rw [if_neg hsj]
    split_ifs with hi
    · rw [h_loc_23293 i (by omega)]; ring
    · rfl
  refine ⟨A.trans h_loc_17856.symm, ?_, ?_, ?_⟩
  · rw [LinearEquiv.symm_trans_apply, LinearEquiv.symm_symm, h_le_2281]
    have : period_pairing_sequence N s ⟨s, hs⟩ = 1 := by simp [period_sequence_apply]
    rw [this, one_smul, wed_100, add_sub_cancel, LinearEquiv.symm_apply_apply]
  · intro j hj
    rw [LinearEquiv.symm_trans_apply, LinearEquiv.symm_symm, h_le_2281]
    have : period_pairing_sequence N j ⟨s, hs⟩ = 0 := by simp [period_sequence_apply]; omega
    rw [this, zero_smul, add_zero]
  · intro j hj t
    rw [LinearEquiv.symm_trans_apply, LinearEquiv.symm_symm, LinearEquiv.trans_apply, hcomm j hj,
      LinearEquiv.apply_symm_apply]

end valuation_tower_compatibility_4

end

end AnalyticFieldExtensions_1.F.bounded_monic_multiple

namespace AnalyticFieldExtensions_1.F.bounded_monic_multiple

noncomputable section

open Filter Topology AnalyticFieldExtensions_1.F

theorem finish (h_arg_11296 : eventual_power_series_evaluation_transfer) (h_arg_11089 : analytic_polynomial_regularity_1) {N ℓ s : ℕ} {T : ℕ → ℝ} (hT : Tendsto T IrreducibleChartCriterion atTop)
    {S : UltrafilterSpecialization N ℓ} {π : HomogeneousEliminationData ℓ} {A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)} {P : Fin s → π.W N → ℂ}
    {Φ : π.W N → ℂ} (hB : ContainsSpecialLinear_1 T S) (h_exists_155 : Base T S) (h_loc_8193 : LaurentChainConditions T S s π A P)
    (hΦ : AnalyticAt ℂ Φ 0) (hD : linear_transform_condition A s Φ) (hz : power_series_evaluation_condition S (fun m x => Φ (π.arg m x) = 0))
    (hs : s < N) (w : Fin N → ℂ) (hw0 : A w ⟨s, hs⟩ ≠ 0)
    (hw1 : ∀ i : Fin N, (i : ℕ) < s → A w i = 0)
    (eva_108 : ¬ (fun u : ℂ => Φ (0, 0, u • w)) =ᶠ[𝓝 0] fun _ => (0 : ℂ)) :
    ∃ S' : UltrafilterSpecialization N ℓ, presentation_transform_compatible S' S ∧ ContainsSpecialLinear_1 T S' ∧ Tow_100 T S' (s + 1) := by
  classical
  set v0 : π.W N := (0, 0, w) with height_cons_one_le_sum
  have h_loc_17868 : ∀ u : ℂ, u • v0 = ((0 : Fin π.r → ℂ), (0 : Fin π.p → ℂ), u • w) := by
    intro u; simp [height_cons_one_le_sum, Prod.smul_mk]
  have hgl : ∀ k : ℕ, admissible_polynomial_family_estimate v0 Φ k = fun u => (parameterized_complex_function v0)^[k] Φ (0, 0, u • w) := by
    intro k; funext u; simp only [admissible_polynomial_family_estimate, h_loc_17868]
  have hne' : ¬ admissible_polynomial_family_estimate v0 Φ 0 =ᶠ[𝓝 0] fun _ => (0 : ℂ) := by
    rw [hgl 0]; simpa using eva_108
  have h_loc_11329 : exists_zero_free_specialization_1 s (A w) = A w := by
    funext i; simp only [exists_zero_free_specialization_1]; split_ifs with h
    · exact (hw1 i h).symm
    · rfl
  have h_loc_10308 : coordinate_linear_operator (r := π.r) (p := π.p) A s v0 = v0 := by
    rw [conjugated_projection_apply]; simp [height_cons_one_le_sum, h_loc_11329]
  obtain ⟨d, hd⟩ := exists_deriv_ne_zero hΦ v0 hne'
  have has_matrix_derivative_at_ratio : (parameterized_complex_function v0)^[d] Φ 0 ≠ 0 := by simpa [admissible_polynomial_family_estimate] using hd
  have exi_115 : ∀ᶠ y in 𝓝 (0 : π.W N), (parameterized_complex_function v0)^[d] Φ y ≠ 0 :=
    (analytic_at_iterated_derivative hΦ v0 d).continuousAt.eventually_ne has_matrix_derivative_at_ratio
  have h_mem_1067 := h_arg_11296 N ℓ T hT S π _ h_exists_155 h_loc_8193.2.1 exi_115
  let F : Fin d → UltrafilterSpecialization N ℓ := fun i m => (S m).filter (fun x =>
    (parameterized_complex_function v0)^[(i : ℕ)] Φ (π.arg m x) = 0 ∧ (parameterized_complex_function v0)^[(i : ℕ) + 1] Φ (π.arg m x) ≠ 0)
  have hcov : ∀ᶠ m in IrreducibleChartCriterion, ∀ x ∈ S m, ∃ i, x ∈ F i m := by
    filter_upwards [hz, h_mem_1067] with m hm1 par_101 x hx
    have h1 := hm1 x hx
    have h2 := (par_101 x hx).self_of_nhds
    have hex : ∃ k, (parameterized_complex_function v0)^[k] Φ (π.arg m x) ≠ 0 := ⟨d, h2⟩
    have matrix_comparison_of_local_data : Nat.find hex ≠ 0 := by
      intro h0
      have := Nat.find_spec hex
      rw [h0, Function.iterate_zero, id] at this
      exact this h1
    have entry_bound_and_exists_pullback : Nat.find hex ≤ d := Nat.find_min' hex h2
    refine ⟨⟨Nat.find hex - 1, by omega⟩, ?_⟩
    simp only [F, Finset.mem_filter]
    refine ⟨hx, ?_, ?_⟩
    · have := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
      simpa using this
    · have e : Nat.find hex - 1 + 1 = Nat.find hex := by omega
      simp only [e]; exact Nat.find_spec hex
  obtain ⟨i, S', hsub, h_arg_6799, h_loc_2810⟩ := h_arg_11089 (X N ℓ) T hT S (Fin d) F hB hcov
  obtain ⟨A', h_arg_1741, h_arg_11091, h_arg_11193⟩ := finite_polynomial_system_estimate A s hs w hw0 hw1
  have h_loc_3402 : power_series_evaluation_condition S' (fun m x => (parameterized_complex_function v0)^[(i : ℕ)] Φ (π.arg m x) = 0 ∧
      (parameterized_complex_function v0)^[(i : ℕ) + 1] Φ (π.arg m x) ≠ 0) :=
    Filter.Eventually.of_forall fun m x hx => (Finset.mem_filter.mp (h_loc_2810 m hx)).2
  have h_loc_14543 : ∀ j : ℕ, j ≤ s → ∀ f : π.W N → ℂ, linear_transform_condition A' j f ↔ linear_transform_condition A j f := by
    intro j hj f; unfold linear_transform_condition; simp only [h_arg_11193 j hj]
  refine ⟨S', hsub, h_arg_6799, π, A', fun j => if h : (j : ℕ) < s then P ⟨j, h⟩ else
    (parameterized_complex_function v0)^[(i : ℕ)] Φ, ?_⟩
  refine ⟨by omega, fun C => power_series_condition_restrict (h_loc_8193.2.1 C) hsub, fun j => ?_⟩
  by_cases hj : (j : ℕ) < s
  · dsimp only
    rw [dif_pos hj]
    obtain ⟨h1, h2, h3, h4⟩ := h_loc_8193.2.2 ⟨j, hj⟩
    refine ⟨h1, (h_loc_14543 j hj.le _).2 h2, ?_, ?_⟩
    · rw [h_arg_11091 j hj]; exact h3
    · rw [h_arg_11091 j hj]; exact power_series_condition_restrict h4 hsub
  · have hjs : (j : ℕ) = s := by omega
    dsimp only
    rw [dif_neg hj]
    refine ⟨analytic_at_iterated_derivative hΦ v0         i, ?_, ?_, ?_⟩
    · rw [hjs, h_loc_14543 s le_rfl]
      exact deriv_vanish_of_projection_fixed hΦ hD v0 h_loc_10308 i
    · rw [hjs, h_arg_1741]
      intro h0
      have h_loc_23187 : admissible_polynomial_family_estimate v0 Φ i =ᶠ[𝓝 0] fun _ => (0 : ℂ) := by rw [hgl]; exact h0
      have := (eventually_zero_add_order hΦ v0      i h_loc_23187 (d - i)).self_of_nhds
      have local_valuation_transfer_of_variable_family : (i : ℕ) + (d - i) = d := by omega
      rw [local_valuation_transfer_of_variable_family] at this
      exact hd this
    · rw [hjs, h_arg_1741]
      refine h_loc_3402.mono fun m hm x hx => ⟨(hm x hx).1, ?_⟩
      have := (hm x hx).2
      rw [Function.iterate_succ_apply'] at this
      exact this

end

end AnalyticFieldExtensions_1.F.bounded_monic_multiple

namespace AnalyticFieldExtensions_1.F.bounded_monic_multiple

noncomputable section

open Filter Topology AnalyticFieldExtensions_1.F

theorem eval_add_eq_mul (a b : ℂ) : eval_product_coeff_relation (a + b) = eval_product_coeff_relation a * eval_product_coeff_relation b := by
  unfold eval_product_coeff_relation; rw [← Complex.exp_add]; ring_nf

theorem exists_exponent_sub_ne_zero (a : ℂ) : eval_product_coeff_relation a ≠ 0 := Complex.exp_ne_zero _

theorem exp_sub_eq_div (a b : ℂ) : eval_product_coeff_relation (a - b) = eval_product_coeff_relation a / eval_product_coeff_relation b := by
  rw [eq_div_iff (exists_exponent_sub_ne_zero b), ← eval_add_eq_mul, sub_add_cancel]

theorem norm_q_param_1 (a : ℂ) : ‖eval_product_coeff_relation a‖ = Real.exp (-(2 * Real.pi * a.im)) := by
  unfold eval_product_coeff_relation; rw [Complex.norm_exp]; congr 1; simp [Complex.mul_re, Complex.mul_im]

theorem exponential_nat_mul (n : ℕ) (a : ℂ) : eval_product_coeff_relation ((n : ℂ) * a) = eval_product_coeff_relation a ^ n := by
  unfold eval_product_coeff_relation; rw [← Complex.exp_nat_mul]; ring_nf

theorem eval_product_linear_combination {ι : Type} (s : Finset ι) (f : ι → ℂ) : eval_product_coeff_relation (∑ i ∈ s, f i) = ∏ i ∈ s, eval_product_coeff_relation (f i) := by
  unfold eval_product_coeff_relation; rw [Finset.mul_sum, Complex.exp_sum]

theorem box_mono_of_eq {ι : Type} [Fintype ι] (v : ι → ℂ) (α : ι →₀ ℕ) : mono v α = ∏ i, v i ^ α i :=
  Finsupp.prod_fintype _ _ (fun _ => pow_zero _)

theorem mono_add {ι : Type} (v : ι → ℂ) (a b : ι →₀ ℕ) : mono v (a + b) = mono v a * mono v b :=
  Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)

theorem mono_ne_zero {ι : Type} [Fintype ι] {v : ι → ℂ} (wed_100 : ∀ i, v i ≠ 0) (α : ι →₀ ℕ) :
    mono v α ≠ 0 := by
  rw [box_mono_of_eq]; exact Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (wed_100 i)

theorem norm_mono_1 {ι : Type} [Fintype ι] (v : ι → ℂ) (α : ι →₀ ℕ) :
    ‖mono v α‖ = ∏ i, ‖v i‖ ^ α i := by
  rw [box_mono_of_eq, norm_prod]; simp [norm_pow]

theorem mul_mem_bounded_indices {ι : Type} [Fintype ι] (v w : ι → ℂ) (α : ι →₀ ℕ) :
    mono (fun i => v i * w i) α = mono v α * mono w α := by
  rw [box_mono_of_eq, box_mono_of_eq, box_mono_of_eq, ← Finset.prod_mul_distrib]; simp [mul_pow]

def finrank_adjoin_le_card_of_galois_labels {ι : Type} (α : ι →₀ ℕ) : ℕ := α.sum fun _ n => n

theorem map_ne_zero_and_degree_eq {ι : Type} [Fintype ι] (α : ι →₀ ℕ) : finrank_adjoin_le_card_of_galois_labels α = ∑ i, α i :=
  Finsupp.sum_fintype _ _ (fun _ => rfl)

theorem mono_smul {ι : Type} [Fintype ι] (u : ℂ) (v : ι → ℂ) (α : ι →₀ ℕ) :
    mono (u • v) α = u ^ finrank_adjoin_le_card_of_galois_labels α * mono v α := by
  rw [box_mono_of_eq, box_mono_of_eq, map_ne_zero_and_degree_eq, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  simp [mul_pow]

theorem product_coeff_relation_expansion {ℓ : ℕ} (π : HomogeneousEliminationData ℓ) (m : ℕ) (E : Fin ℓ → ℂ) (β : Fin π.p →₀ ℕ) :
    mono (π.exists_fixed_tripotent_of_idempotent m E) β = mono (π.c m) β * eval_product_coeff_relation (∑ i, ((exists_integral_lift_of_integer π.κ β i : ℚ) : ℂ) * E i) := by
  have h1 : π.exists_fixed_tripotent_of_idempotent m E = fun j => π.c m j * eval_product_coeff_relation (∑ i, ((π.κ j i : ℚ) : ℂ) * E i) := rfl
  rw [h1, mul_mem_bounded_indices]
  congr 1
  rw [box_mono_of_eq]
  simp only [← exponential_nat_mul, ← eval_product_linear_combination]
  congr 1
  unfold exists_integral_lift_of_integer
  rw [Finsupp.sum_fintype _ _ (fun _ => by simp)]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Rat.cast_sum, Rat.cast_mul,
    Rat.cast_natCast, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  ring

theorem tendsto_or_neg_tendsto {f : ℕ → ℝ} (h : Tendsto (fun m => |f m|) IrreducibleChartCriterion atTop) :
    Tendsto f IrreducibleChartCriterion atTop ∨ Tendsto (fun m => -f m) IrreducibleChartCriterion atTop := by
  have h0 : ∀ᶠ m in (Filter.hyperfilter ℕ : Ultrafilter ℕ), 0 ≤ f m ∨ f m < 0 :=
    Filter.Eventually.of_forall fun m => le_or_gt 0 (f m)
  rcases (Ultrafilter.eventually_or).mp h0 with h1 | h1
  · left
    exact h.congr' (h1.mono fun m hm => abs_of_nonneg hm)
  · right
    exact h.congr' (h1.mono fun m hm => abs_of_neg hm)

theorem eventually_nonempty_special_linear {α : Type} {T : ℕ → ℝ} (hT : Tendsto T IrreducibleChartCriterion atTop) {S : analytic_index_family α}
    (hB : ContainsSpecialLinear_1 T S) : ∀ᶠ m in IrreducibleChartCriterion, (S m).Nonempty := by
  obtain ⟨η, -, h⟩ := hB
  filter_upwards [h, hT.eventually_ge_atTop 1] with m hm h1
  have : 0 < T m ^ η := Real.rpow_pos_of_pos (by linarith) η
  have : 0 < (S m).card := by exact_mod_cast this.trans_le hm
  exact Finset.card_pos.mp this

theorem eventually_ne_zero_of_small_range (h_arg_11296 : eventual_power_series_evaluation_transfer) {N ℓ : ℕ} {T : ℕ → ℝ} (hT : Tendsto T IrreducibleChartCriterion atTop) {S : UltrafilterSpecialization N ℓ}
    {π : HomogeneousEliminationData ℓ} (hB : ContainsSpecialLinear_1 T S) (h_exists_155 : Base T S) (hA : SmallRangeSequence T π S) {Φ : π.W N → ℂ}
    (hΦ : ContinuousAt Φ 0) (h0 : Φ 0 ≠ 0) (hz : power_series_evaluation_condition S (fun m x => Φ (π.arg m x) = 0)) : False := by
  have exi_115 : ∀ᶠ y in 𝓝 (0 : π.W N), Φ y ≠ 0 := hΦ.eventually_ne h0
  have h_mem_1067 := h_arg_11296 N ℓ T hT S π _ h_exists_155 hA exi_115
  obtain ⟨m, ⟨h1, h2⟩, h3⟩ := ((h_mem_1067.and hz).and (eventually_nonempty_special_linear hT hB)).exists
  obtain ⟨x, hx⟩ := h3
  exact (h1 x hx).self_of_nhds (h2 x hx)

theorem tendsto_append_zero {a b : ℕ} (f : ℕ → Fin a → ℂ) (g : ℕ → Fin b → ℂ)
    (hf : Tendsto f IrreducibleChartCriterion (𝓝 0)) (hg : Tendsto g IrreducibleChartCriterion (𝓝 0)) :
    Tendsto (fun m => Fin.append (f m) (g m)) IrreducibleChartCriterion (𝓝 0) := by
  rw [tendsto_pi_nhds]
  intro i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · simp only [Fin.append_left, Pi.zero_apply]; exact tendsto_pi_nhds.mp hf i
  · simp only [Fin.append_right, Pi.zero_apply]; exact tendsto_pi_nhds.mp hg i

def elimination_data_of_tendsto_zero {ℓ : ℕ} (π : HomogeneousEliminationData ℓ) (k : ℕ) (μ : ℕ → Fin k → ℂ) (hμ : Tendsto μ IrreducibleChartCriterion (𝓝 0)) : HomogeneousEliminationData ℓ where
  r := π.r + k
  p := π.p
  lam := fun m => Fin.append (π.lam m) (μ m)
  c := π.c
  κ := π.κ
  map_c_four_cube_ne_c_six_sq := π.map_c_four_cube_ne_c_six_sq
  tendsto_lambda_at_top := tendsto_append_zero _ _ π.tendsto_lambda_at_top hμ

theorem fixed_tripotent_invariant {ℓ : ℕ} (π : HomogeneousEliminationData ℓ) (k : ℕ) (μ : ℕ → Fin k → ℂ) (hμ : Tendsto μ IrreducibleChartCriterion (𝓝 0)) :
    (elimination_data_of_tendsto_zero π k μ hμ).exists_fixed_tripotent_of_idempotent = π.exists_fixed_tripotent_of_idempotent := rfl

theorem small_range_reindex {N ℓ : ℕ} {T : ℕ → ℝ} {S : UltrafilterSpecialization N ℓ} {π : HomogeneousEliminationData ℓ} (k : ℕ) (μ : ℕ → Fin k → ℂ)
    (hμ : Tendsto μ IrreducibleChartCriterion (𝓝 0)) (h : SmallRangeSequence T π S) : SmallRangeSequence T (elimination_data_of_tendsto_zero π k μ hμ) S := h

def extend_elimination_data_1 {ℓ : ℕ} (π : HomogeneousEliminationData ℓ) (k : ℕ) (c' : ℕ → Fin k → ℂ) (κ' : Fin k → Fin ℓ → ℚ)
    (hc : ∀ m i, c' m i ≠ 0) : HomogeneousEliminationData ℓ where
  r := π.r
  p := π.p + k
  lam := π.lam
  c := fun m => Fin.append (π.c m) (c' m)
  κ := Fin.append π.κ κ'
  map_c_four_cube_ne_c_six_sq := by
    intro m j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simp only [Fin.append_left]; exact π.map_c_four_cube_ne_c_six_sq m i
    · simp only [Fin.append_right]; exact hc m i
  tendsto_lambda_at_top := π.tendsto_lambda_at_top

theorem coefficient_relation_sum_bound {ℓ : ℕ} (π : HomogeneousEliminationData ℓ) (k : ℕ) (c' : ℕ → Fin k → ℂ) (κ' : Fin k → Fin ℓ → ℚ)
    (hc : ∀ m i, c' m i ≠ 0) (m : ℕ) (E : Fin ℓ → ℂ) :
    (extend_elimination_data_1 π k c' κ' hc).exists_fixed_tripotent_of_idempotent m E =
      Fin.append (π.exists_fixed_tripotent_of_idempotent m E) (fun i => c' m i * eval_product_coeff_relation (∑ l, ((κ' i l : ℚ) : ℂ) * E l)) := by
  funext j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · simp [HomogeneousEliminationData.exists_fixed_tripotent_of_idempotent, extend_elimination_data_1, Fin.append_left]
  · simp [HomogeneousEliminationData.exists_fixed_tripotent_of_idempotent, extend_elimination_data_1, Fin.append_right]

theorem eventual_scaled_coeff_bound {N ℓ : ℕ} {T : ℕ → ℝ} {S : UltrafilterSpecialization N ℓ} {π : HomogeneousEliminationData ℓ} (k : ℕ) (c' : ℕ → Fin k → ℂ)
    (κ' : Fin k → Fin ℓ → ℚ) (hc : ∀ m i, c' m i ≠ 0) (h : SmallRangeSequence T π S)
    (hn : ∀ C : ℝ, power_series_evaluation_condition S (fun m x => ∀ i,
      ‖c' m i * eval_product_coeff_relation (∑ l, ((κ' i l : ℚ) : ℂ) * x.2 l)‖ ≤ T m ^ (-C))) :
    SmallRangeSequence T (extend_elimination_data_1 π k c' κ' hc) S := by
  intro C
  filter_upwards [h C, hn C] with m h1 h2 x hx
  rw [coefficient_relation_sum_bound]
  have h0 : 0 ≤ T m ^ (-C) := (norm_nonneg _).trans (h1 x hx)
  refine (pi_norm_le_iff_of_nonneg h0).2 fun j => ?_
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · rw [Fin.append_left]; exact (norm_le_pi_norm _ i).trans (h1 x hx)
  · rw [Fin.append_right]; exact h2 x hx i

def tendsto_coeff_sum_smul (s : ℕ) {N : ℕ} (u : Fin N → ℂ) : Fin (N - s) → ℂ := fun k => u ⟨s + k, by omega⟩

def generic_point_degree_comparison (s : ℕ) {N : ℕ} (c : Fin (N - s) → ℂ) : Fin N → ℂ :=
  fun i => if h : s ≤ (i : ℕ) then c ⟨i - s, by omega⟩ else 0

theorem tail_extend_zero (s : ℕ) {N : ℕ} (c : Fin (N - s) → ℂ) : tendsto_coeff_sum_smul s (generic_point_degree_comparison s c) = c := by
  funext k; simp [tendsto_coeff_sum_smul, generic_point_degree_comparison]

theorem extend_zero_tail (s : ℕ) {N : ℕ} (u : Fin N → ℂ) : generic_point_degree_comparison s (tendsto_coeff_sum_smul s u) = exists_zero_free_specialization_1 s u := by
  funext i; simp only [generic_point_degree_comparison, tendsto_coeff_sum_smul, exists_zero_free_specialization_1]
  by_cases h : s ≤ (i : ℕ)
  · rw [dif_pos h, if_neg (by omega)]; congr 1; ext; simp; omega
  · rw [dif_neg h, if_pos (by omega)]

theorem tail_projection_1 (s : ℕ) {N : ℕ} (u : Fin N → ℂ) : tendsto_coeff_sum_smul s (exists_zero_free_specialization_1 s u) = tendsto_coeff_sum_smul s u := by
  funext k; simp [tendsto_coeff_sum_smul, exists_zero_free_specialization_1]

theorem tail_smul (s : ℕ) {N : ℕ} (a : ℂ) (u : Fin N → ℂ) : tendsto_coeff_sum_smul s (a • u) = a • tendsto_coeff_sum_smul s u := rfl

theorem coeff_sum_smul_zero (s : ℕ) {N : ℕ} : tendsto_coeff_sum_smul s (0 : Fin N → ℂ) = 0 := rfl

def tail_projection (s : ℕ) {N : ℕ} : (Fin N → ℂ) →ₗ[ℂ] (Fin (N - s) → ℂ) where
  toFun := tendsto_coeff_sum_smul s
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl

def coordinate_extension_1 (s : ℕ) {N : ℕ} : (Fin (N - s) → ℂ) →ₗ[ℂ] (Fin N → ℂ) where
  toFun := generic_point_degree_comparison s
  map_add' := by intro a b; funext i; simp only [generic_point_degree_comparison, Pi.add_apply]; split_ifs <;> simp
  map_smul' := by
    intro a b; funext i; simp only [generic_point_degree_comparison, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> simp

theorem complex_linear_map_regularity {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (L : E →ₗ[ℂ] F) (x : E) : AnalyticAt ℂ L x := by
  have := (LinearMap.toContinuousLinearMap L).analyticAt x
  rwa [LinearMap.coe_toContinuousLinearMap'] at this

theorem analytic_at_mono {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {ι : Type} [Fintype ι]
    {f : E → ι → ℂ} {x : E} (hf : ∀ i, AnalyticAt ℂ (fun y => f y i) x) (α : ι →₀ ℕ) :
    AnalyticAt ℂ (fun y => mono (f y) α) x := by
  simp only [box_mono_of_eq]
  exact Finset.analyticAt_fun_prod _ fun i _ => (hf i).pow _

end

end AnalyticFieldExtensions_1.F.bounded_monic_multiple

namespace AnalyticFieldExtensions_1.F.bounded_monic_multiple

noncomputable section

open Filter Topology AnalyticFieldExtensions_1.F

theorem analytic_at_of_entries {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {ι : Type} [Fintype ι]
    {f : E → ι → ℂ} {x : E} (h : ∀ i, AnalyticAt ℂ (fun y => f y i) x) : AnalyticAt ℂ f x :=
  analyticAt_pi_iff.mpr h

def valuation_formula_definable {p : ℕ} (u : ℕ → Fin p → ℝ) (m : ℕ) (β : Fin p →₀ ℕ) : ℝ := ∑ j, (β j : ℝ) * u m j

def monomial_growth_relation {p : ℕ} (u : ℕ → Fin p → ℝ) (β β' : Fin p →₀ ℕ) : Prop :=
  Tendsto (fun m => valuation_formula_definable u m β' - valuation_formula_definable u m β) IrreducibleChartCriterion atTop

theorem coordinate_functional_add {p : ℕ} (u : ℕ → Fin p → ℝ) (m : ℕ) (a b : Fin p →₀ ℕ) :
    valuation_formula_definable u m (a + b) = valuation_formula_definable u m a + valuation_formula_definable u m b := by
  simp [valuation_formula_definable, add_mul, Finset.sum_add_distrib]

theorem weight_zero {p : ℕ} (u : ℕ → Fin p → ℝ) (m : ℕ) : valuation_formula_definable u m 0 = 0 := by simp [valuation_formula_definable]

theorem weight_strict_total_order {p : ℕ} {u : ℕ → Fin p → ℝ}
    (hu : ∀ γ : Fin p → ℤ, γ ≠ 0 → Tendsto (fun m => |∑ j, (γ j : ℝ) * u m j|) IrreducibleChartCriterion atTop) :
    IsStrictTotalOrder (Fin p →₀ ℕ) (monomial_growth_relation u) where
  trichotomous a b hab hba := by
    by_contra eva_108
    let γ : Fin p → ℤ := fun j => (b j : ℤ) - a j
    have hγ : γ ≠ 0 := by
      intro h; apply eva_108; ext j
      have := congrFun h j
      simp only [γ, Pi.zero_apply, sub_eq_zero] at this
      exact_mod_cast this.symm
    have key : (fun m => ∑ j, (γ j : ℝ) * u m j) = fun m => valuation_formula_definable u m b - valuation_formula_definable u m a := by
      funext m; simp [γ, valuation_formula_definable, sub_mul, Finset.sum_sub_distrib]
    rcases tendsto_or_neg_tendsto (hu γ hγ) with h | h
    · rw [key] at h; exact hab h
    · apply hba
      unfold monomial_growth_relation
      refine h.congr fun m => ?_
      have := congrFun key m
      rw [this]; ring
  irrefl a h := by
    unfold monomial_growth_relation at h
    simp only [sub_self] at h
    exact not_tendsto_const_atTop (0 : ℝ) IrreducibleChartCriterion h
  trans a b c h1 h2 := by
    unfold monomial_growth_relation at *
    rw [tendsto_atTop] at *
    intro x
    filter_upwards [h1 (x / 2), h2 (x / 2)] with m hm1 par_101
    linarith

theorem weight_lt_add_right {p : ℕ} {u : ℕ → Fin p → ℝ} {a b : Fin p →₀ ℕ} (c : Fin p →₀ ℕ)
    (h : monomial_growth_relation u a b) : monomial_growth_relation u (a + c) (b + c) := by
  unfold monomial_growth_relation at *
  refine h.congr fun m => ?_
  rw [coordinate_functional_add, coordinate_functional_add]; ring

theorem zero_weight_lt {p : ℕ} {u : ℕ → Fin p → ℝ} {T : ℕ → ℝ} (hT : Tendsto T IrreducibleChartCriterion atTop)
    (exh_100 : ∀ᶠ m in IrreducibleChartCriterion, ∀ j, Real.log (T m) ≤ u m j) {b : Fin p →₀ ℕ} (hb : b ≠ 0) :
    monomial_growth_relation u 0 b := by
  unfold monomial_growth_relation
  obtain ⟨eventually_eq_of_equal_invariants, hj0⟩ : ∃ j, b j ≠ 0 := by
    by_contra h; push Not at h; exact hb (Finsupp.ext h)
  refine tendsto_atTop_mono' IrreducibleChartCriterion ?_ (Real.tendsto_log_atTop.comp hT)
  filter_upwards [exh_100, hT.eventually_ge_atTop 1] with m hm pol_110
  have hlo_200 : 0 ≤ Real.log (T m) := Real.log_nonneg pol_110
  rw [weight_zero, sub_zero, Function.comp_apply]
  have hnn : ∀ j ∈ Finset.univ, 0 ≤ (b j : ℝ) * u m j := fun j _ =>
    mul_nonneg (Nat.cast_nonneg _) (hlo_200.trans (hm j))
  have h1 : (b eventually_eq_of_equal_invariants : ℝ) * u m eventually_eq_of_equal_invariants ≤ valuation_formula_definable u m b :=
    Finset.single_le_sum hnn (Finset.mem_univ eventually_eq_of_equal_invariants)
  have h2 : (1 : ℝ) ≤ b eventually_eq_of_equal_invariants := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hj0
  have h3 : u m eventually_eq_of_equal_invariants ≤ (b eventually_eq_of_equal_invariants : ℝ) * u m eventually_eq_of_equal_invariants := by nlinarith [hm eventually_eq_of_equal_invariants]
  linarith [hm eventually_eq_of_equal_invariants]

theorem elimination_factor_ne_zero {ℓ : ℕ} (ρ : HomogeneousEliminationData ℓ) (m : ℕ) (E : Fin ℓ → ℂ) (j : Fin ρ.p) : ρ.exists_fixed_tripotent_of_idempotent m E j ≠ 0 :=
  mul_ne_zero (ρ.map_c_four_cube_ne_c_six_sq m j) (exists_exponent_sub_ne_zero _)

end

end AnalyticFieldExtensions_1.F.bounded_monic_multiple

namespace AnalyticFieldExtensions_1.F.bounded_monic_multiple

noncomputable section

open Filter Topology AnalyticFieldExtensions_1.F

theorem append_elimination_norm {ℓ : ℕ} (π : HomogeneousEliminationData ℓ) (b : ℕ → Fin π.p → ℂ) (hb : ∀ m j, b m j ≠ 0)
    (homogeneous_pred : Tendsto (fun m => Fin.append (π.lam m) (b m)) IrreducibleChartCriterion (𝓝 0)) (m : ℕ) (E : Fin ℓ → ℂ)
    (j : Fin π.p) : ‖(π.append_elimination_data b hb homogeneous_pred).exists_fixed_tripotent_of_idempotent m E j‖ = ‖π.exists_fixed_tripotent_of_idempotent m E j‖ / ‖b m j‖ := by
  simp only [HomogeneousEliminationData.exists_fixed_tripotent_of_idempotent, HomogeneousEliminationData.append_elimination_data, norm_mul, norm_div]; ring

theorem append_elimination_lam {ℓ : ℕ} (π : HomogeneousEliminationData ℓ) (b : ℕ → Fin π.p → ℂ) (hb : ∀ m j, b m j ≠ 0)
    (homogeneous_pred : Tendsto (fun m => Fin.append (π.lam m) (b m)) IrreducibleChartCriterion (𝓝 0)) (m : ℕ) (E : Fin ℓ → ℂ)
    (j : Fin π.p) :
    (π.append_elimination_data b hb homogeneous_pred).lam m (Fin.natAdd π.r j) * (π.append_elimination_data b hb homogeneous_pred).exists_fixed_tripotent_of_idempotent m E j = π.exists_fixed_tripotent_of_idempotent m E j := by
  simp only [HomogeneousEliminationData.exists_fixed_tripotent_of_idempotent, HomogeneousEliminationData.append_elimination_data, Fin.append_right]
  field_simp [hb m j]

theorem append_elimination_lambda_left {ℓ : ℕ} (π : HomogeneousEliminationData ℓ) (b : ℕ → Fin π.p → ℂ) (hb : ∀ m j, b m j ≠ 0)
    (homogeneous_pred : Tendsto (fun m => Fin.append (π.lam m) (b m)) IrreducibleChartCriterion (𝓝 0)) (m : ℕ) (i : Fin π.r) :
    (π.append_elimination_data b hb homogeneous_pred).lam m (Fin.castAdd π.p i) = π.lam m i := by
  simp only [HomogeneousEliminationData.append_elimination_data, Fin.append_left]

theorem small_range_specialization (dimension_eq_1 : joint_observable_filtration) (h_arg_5876 : small_range_sequence_append_elimination) {N ℓ s : ℕ} {T : ℕ → ℝ}
    (hT : Tendsto T IrreducibleChartCriterion atTop) {S : UltrafilterSpecialization N ℓ} {π : HomogeneousEliminationData ℓ} {A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)}
    {Φ : π.W N → ℂ} (hB : ContainsSpecialLinear_1 T S) (hA : SmallRangeSequence T π S) (hΦ : AnalyticAt ℂ Φ 0) (hD : linear_transform_condition A s Φ) :
    ∃ (ρ : HomogeneousEliminationData ℓ) (h_mem_619 : ρ.W N → ℂ) (x0 : ℕ → X N ℓ), finite_matrix_family_condition ρ π ∧ SmallRangeSequence T ρ S ∧
      AnalyticAt ℂ h_mem_619 0 ∧ linear_transform_condition A s h_mem_619 ∧ (∀ m y, h_mem_619 (ρ.arg m y) = Φ (π.arg m y)) ∧
      (∀ᶠ m in IrreducibleChartCriterion, x0 m ∈ S m) ∧
      ∀ γ : Fin ρ.p → ℤ, γ ≠ 0 →
        Tendsto (fun m => |∑ j, (γ j : ℝ) * -Real.log ‖ρ.exists_fixed_tripotent_of_idempotent m (x0 m).2 j‖|) IrreducibleChartCriterion atTop := by
  classical
  have eva_108 := eventually_nonempty_special_linear hT hB
  let x0 : ℕ → X N ℓ := fun m => if h : (S m).Nonempty then h.choose else 0
  have hx0 : ∀ᶠ m in IrreducibleChartCriterion, x0 m ∈ S m := eva_108.mono fun m hm => by
    simp only [x0, dif_pos hm]; exact hm.choose_spec
  let v : ℕ → Fin π.p → ℝ := fun m j => -Real.log ‖π.exists_fixed_tripotent_of_idempotent m (x0 m).2 j‖
  obtain ⟨sh, h_loc_10928, h_le_3520, h_arg_5683⟩ := dimension_eq_1 T hT π.p v
  let b : ℕ → Fin π.p → ℂ := fun m j => ((Real.exp (-sh m j) : ℝ) : ℂ)
  have hb : ∀ m j, b m j ≠ 0 := fun m j => by
    simp only [b, ne_eq, Complex.ofReal_eq_zero]; exact Real.exp_ne_zero _
  have hnb : ∀ m j, ‖b m j‖ = Real.exp (-sh m j) := fun m j => by
    simp only [b, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have hbt : Tendsto b IrreducibleChartCriterion (𝓝 0) := by
    rw [tendsto_pi_nhds]; intro j
    have h1 := Real.tendsto_exp_neg_atTop_nhds_zero.comp (h_loc_10928 j)
    have h2 := (Complex.continuous_ofReal.tendsto 0).comp h1
    simpa [b, Function.comp_def] using h2
  have h_le_7192 : ∀ᶠ m in IrreducibleChartCriterion, ∀ j, ‖(b m j)⁻¹‖ ≤ T m := by
    filter_upwards [h_le_3520, hT.eventually_gt_atTop 0] with m hm hTm j
    rw [norm_inv, hnb, ← Real.exp_neg, neg_neg]
    calc Real.exp (sh m j) ≤ Real.exp (Real.log (T m)) := Real.exp_le_exp.mpr (hm j)
      _ = T m := Real.exp_log hTm
  obtain ⟨homogeneous_pred, h_arg_2165, h_arg_12352⟩ := h_arg_5876 N ℓ T hT S π b hb hbt h_le_7192
  have hu : ∀ m (j : Fin π.p),
      -Real.log ‖(π.append_elimination_data b hb homogeneous_pred).exists_fixed_tripotent_of_idempotent m (x0 m).2 j‖ = v m j - sh m j := by
    intro m j
    rw [append_elimination_norm, hnb, Real.log_div (norm_ne_zero_iff.mpr (elimination_factor_ne_zero π m _ j))
      (Real.exp_pos _).ne', Real.log_exp]
    simp only [v]; ring
  have h_loc_19828 : ((fun i => (0 : (π.append_elimination_data b hb homogeneous_pred).W N).1 (Fin.castAdd π.p i),
      fun j => (0 : (π.append_elimination_data b hb homogeneous_pred).W N).1 (Fin.natAdd π.r j) *
        (0 : (π.append_elimination_data b hb homogeneous_pred).W N).2.1 j, (0 : (π.append_elimination_data b hb homogeneous_pred).W N).2.2) : π.W N) = 0 := by
    refine Prod.ext (funext fun i => rfl) (Prod.ext (funext fun j => ?_) rfl)
    show (0 : ℂ) * 0 = 0
    exact mul_zero 0
  refine ⟨π.append_elimination_data b hb homogeneous_pred, fun w => Φ (fun i => w.1 (Fin.castAdd π.p i),
    fun j => w.1 (Fin.natAdd π.r j) * w.2.1 j, w.2.2), x0, h_arg_2165, h_arg_12352 hA, ?_, ?_, ?_, hx0, ?_⟩
  · let Z := (π.append_elimination_data b hb homogeneous_pred).W N
    refine AnalyticAt.comp_of_eq hΦ ?_ ?_
    · refine AnalyticAt.prod (analytic_at_of_entries fun i => ?_) (AnalyticAt.prod (analytic_at_of_entries fun j => ?_) ?_)
      · exact complex_linear_map_regularity (E := Z) (LinearMap.proj (Fin.castAdd π.p i) ∘ₗ LinearMap.fst ℂ _ _) 0
      · exact (complex_linear_map_regularity (E := Z) (LinearMap.proj (Fin.natAdd π.r j) ∘ₗ LinearMap.fst ℂ _ _) 0).mul
          (complex_linear_map_regularity (E := Z) (LinearMap.proj j ∘ₗ LinearMap.fst ℂ _ _ ∘ₗ LinearMap.snd ℂ _ _) 0)
      · exact complex_linear_map_regularity (E := Z) (LinearMap.snd ℂ _ _ ∘ₗ LinearMap.snd ℂ _ _) 0
    · exact h_loc_19828
  ·
    have hc : Tendsto (fun w : (π.append_elimination_data b hb homogeneous_pred).W N => ((fun i => w.1 (Fin.castAdd π.p i),
        fun j => w.1 (Fin.natAdd π.r j) * w.2.1 j, w.2.2) : π.W N)) (𝓝 0) (𝓝 0) := by
      have hcont : Continuous (fun w : (π.append_elimination_data b hb homogeneous_pred).W N => ((fun i => w.1 (Fin.castAdd π.p i),
          fun j => w.1 (Fin.natAdd π.r j) * w.2.1 j, w.2.2) : π.W N)) := by
        refine Continuous.prodMk (continuous_pi fun i => ?_) (Continuous.prodMk
          (continuous_pi fun j => ?_) ?_)
        · exact (continuous_apply _).comp continuous_fst
        · exact ((continuous_apply _).comp continuous_fst).mul
            ((continuous_apply _).comp (continuous_fst.comp continuous_snd))
        · exact continuous_snd.comp continuous_snd
      have := hcont.tendsto 0
      rwa [h_loc_19828] at this
    have := hc.eventually hD
    unfold linear_transform_condition
    filter_upwards [this] with w hw
    exact hw
  · intro m y
    simp only [HomogeneousEliminationData.arg]
    congr 1
    refine Prod.ext (funext fun i => append_elimination_lambda_left π b hb homogeneous_pred m i) (Prod.ext (funext fun j => ?_) rfl)
    exact append_elimination_lam π b hb homogeneous_pred m y.2 j
  · intro γ hγ
    show Tendsto (fun m => |∑ j : Fin π.p, (γ j : ℝ) *
      -Real.log ‖(π.append_elimination_data b hb homogeneous_pred).exists_fixed_tripotent_of_idempotent m (x0 m).2 j‖|) IrreducibleChartCriterion atTop
    simp only [hu]
    exact h_arg_5683 γ hγ

end

end AnalyticFieldExtensions_1.F.bounded_monic_multiple

namespace AnalyticFieldExtensions_1.F.bounded_monic_multiple

noncomputable section

open Filter Topology AnalyticFieldExtensions_1.F

theorem exists_quartic_duplication_matrix (h_arg_11296 : eventual_power_series_evaluation_transfer) (h_arg_10947 : finite_monomial_expansion) {N ℓ s : ℕ} {T : ℕ → ℝ} (hT : Tendsto T IrreducibleChartCriterion atTop)
    {S : UltrafilterSpecialization N ℓ} {ρ : HomogeneousEliminationData ℓ} {A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)} {h_mem_619 : ρ.W N → ℂ}
    (h_exists_155 : Base T S) (hA : SmallRangeSequence T ρ S) (hΦ : AnalyticAt ℂ h_mem_619 0) (hD : linear_transform_condition A s h_mem_619)
    (x0 : ℕ → X N ℓ) (hx0 : ∀ᶠ m in IrreducibleChartCriterion, x0 m ∈ S m)
    (hγ : ∀ γ : Fin ρ.p → ℤ, γ ≠ 0 →
      Tendsto (fun m => |∑ j, (γ j : ℝ) * -Real.log ‖ρ.exists_fixed_tripotent_of_idempotent m (x0 m).2 j‖|) IrreducibleChartCriterion atTop) :
    ∃ (r' : ℕ) (lp : ℕ → Fin r' → ℂ), Tendsto lp IrreducibleChartCriterion (𝓝 0) ∧
      ∃ (Af : Finset ((Fin (N - s) →₀ ℕ) × (Fin ρ.p →₀ ℕ)))
        (a : (Fin (N - s) →₀ ℕ) × (Fin ρ.p →₀ ℕ) → (Fin ρ.r → ℂ) × (Fin r' → ℂ) → ℂ)
        (U : (Fin (N - s) →₀ ℕ) × (Fin ρ.p →₀ ℕ) →
          (Fin ρ.r → ℂ) × (Fin r' → ℂ) × (Fin (N - s) → ℂ) × (Fin ρ.p → ℂ) → ℂ),
        Set.InjOn (exists_integral_lift_of_integer ρ.κ) (Prod.snd '' (Af : Set ((Fin (N - s) →₀ ℕ) × (Fin ρ.p →₀ ℕ)))) ∧
        (∀ q ∈ Af, AnalyticAt ℂ (U q) 0 ∧ U q 0 = 1) ∧
        power_series_evaluation_condition S (fun m x => ∀ᶠ y in 𝓝 x, h_mem_619 (ρ.arg m y) =
          ∑ q ∈ Af, a q (ρ.lam m, lp m) * mono (tendsto_coeff_sum_smul s (A y.1)) q.1 * mono (ρ.exists_fixed_tripotent_of_idempotent m y.2) q.2 *
            U q (ρ.lam m, lp m, tendsto_coeff_sum_smul s (A y.1), ρ.exists_fixed_tripotent_of_idempotent m y.2)) := by
  classical
  let u : ℕ → Fin ρ.p → ℝ := fun m j => -Real.log ‖ρ.exists_fixed_tripotent_of_idempotent m (x0 m).2 j‖
  have hlt : IsStrictTotalOrder (Fin ρ.p →₀ ℕ) (monomial_growth_relation u) := weight_strict_total_order (u := u) hγ
  have h_loc_5751 : ∀ᶠ m in IrreducibleChartCriterion, ∀ j, Real.log (T m) ≤ u m j := by
    filter_upwards [hA 1, hx0, hT.eventually_gt_atTop 0] with m h1 h2 hTm j
    have h3 : ‖ρ.exists_fixed_tripotent_of_idempotent m (x0 m).2 j‖ ≤ (T m)⁻¹ := by
      have := (norm_le_pi_norm _ j).trans (h1 _ h2); rwa [Real.rpow_neg_one] at this
    have h4 : 0 < ‖ρ.exists_fixed_tripotent_of_idempotent m (x0 m).2 j‖ := norm_pos_iff.mpr (elimination_factor_ne_zero ρ m _ j)
    have := Real.log_le_log h4 h3
    rw [Real.log_inv] at this
    simp only [u]; linarith
  have house_zero_2 : ∀ β : Fin ρ.p →₀ ℕ, β ≠ 0 → monomial_growth_relation u 0 β := fun β hβ => zero_weight_lt hT h_loc_5751 hβ
  have log_height_add_le_of_finrank_le : ∀ a b c : Fin ρ.p →₀ ℕ, monomial_growth_relation u a b → monomial_growth_relation u (a + c) (b + c) :=
    fun a b c h => weight_lt_add_right c h
  obtain ⟨r', β, β', h_lt_1081, hrep⟩ :=
    h_arg_10947 (Fin ρ.r) (Fin (N - s)) (Fin ρ.p) ℓ (monomial_growth_relation u) hlt log_height_add_le_of_finrank_le house_zero_2 ρ.κ
  let lp : ℕ → Fin r' → ℂ := fun m i =>
    mono (ρ.exists_fixed_tripotent_of_idempotent m (x0 m).2) (β i) / mono (ρ.exists_fixed_tripotent_of_idempotent m (x0 m).2) (β' i)
  have hnorm : ∀ m (γ : Fin ρ.p →₀ ℕ), ‖mono (ρ.exists_fixed_tripotent_of_idempotent m (x0 m).2) γ‖ = Real.exp (-valuation_formula_definable u m γ) := by
    intro m γ
    rw [norm_mono_1, valuation_formula_definable, ← Finset.sum_neg_distrib, Real.exp_sum]
    refine Finset.prod_congr rfl fun j _ => ?_
    have h4 : 0 < ‖ρ.exists_fixed_tripotent_of_idempotent m (x0 m).2 j‖ := norm_pos_iff.mpr (elimination_factor_ne_zero ρ m _ j)
    rw [show -((γ j : ℝ) * u m j) = ((γ j : ℕ) : ℝ) * Real.log ‖ρ.exists_fixed_tripotent_of_idempotent m (x0 m).2 j‖ by
      simp only [u]; ring]
    rw [← Real.log_pow, Real.exp_log (pow_pos h4 _)]
  have mul_map_div_of_fixed : Tendsto lp IrreducibleChartCriterion (𝓝 0) := by
    rw [tendsto_pi_nhds]; intro i
    rw [Pi.zero_apply, tendsto_zero_iff_norm_tendsto_zero]
    have : (fun m => ‖lp m i‖) = fun m => Real.exp (-(valuation_formula_definable u m (β i) - valuation_formula_definable u m (β' i))) := by
      funext m; simp only [lp, norm_div, hnorm]; rw [← Real.exp_sub]; congr 1; ring
    rw [this]
    exact Real.tendsto_exp_neg_atTop_nhds_zero.comp (h_lt_1081 i).1
  have hrel : ∀ m E i, mono (ρ.exists_fixed_tripotent_of_idempotent m E) (β i) = lp m i * mono (ρ.exists_fixed_tripotent_of_idempotent m E) (β' i) := by
    intro m E i
    simp only [lp]
    simp only [product_coeff_relation_expansion]
    rw [(h_lt_1081 i).2]
    have h1 := mono_ne_zero (ρ.map_c_four_cube_ne_c_six_sq m) (β' i)
    have h2 := exists_exponent_sub_ne_zero (∑ l, ((exists_integral_lift_of_integer ρ.κ (β' i) l : ℚ) : ℂ) * (x0 m).2 l)
    rw [div_mul_eq_mul_div, eq_div_iff (mul_ne_zero h1 h2)]
    ring
  let Z := (Fin ρ.r → ℂ) × (Fin (N - s) → ℂ) × (Fin ρ.p → ℂ)
  let Ψ : Z → ℂ := fun z => h_mem_619 (z.1, z.2.2, A.symm (generic_point_degree_comparison s z.2.1))
  have hp0 : generic_point_degree_comparison s (0 : Fin (N - s) → ℂ) = 0 := (coordinate_extension_1 s).map_zero
  have hΨ : AnalyticAt ℂ Ψ 0 := by
    refine AnalyticAt.comp_of_eq hΦ (complex_linear_map_regularity (E := Z) (LinearMap.prod (LinearMap.fst ℂ _ _)
      (LinearMap.prod (LinearMap.snd ℂ _ _ ∘ₗ LinearMap.snd ℂ _ _)
        (A.symm.toLinearMap ∘ₗ coordinate_extension_1 s ∘ₗ LinearMap.fst ℂ _ _ ∘ₗ LinearMap.snd ℂ _ _))) 0) ?_
    refine Prod.ext rfl (Prod.ext rfl ?_)
    show A.symm (generic_point_degree_comparison s (0 : Fin (N - s) → ℂ)) = 0
    rw [hp0, map_zero]
  obtain ⟨Af, a, U, hinj, hU, exi_115⟩ := hrep Ψ hΨ
  let h_loc_9111 := elimination_data_of_tendsto_zero ρ r' lp mul_map_div_of_fixed
  have hA2 : SmallRangeSequence T h_loc_9111 S := hA
  let polynomial_identity_property_1 := h_loc_9111.W N
  let to_laurent_series : polynomial_identity_property_1 → (Fin ρ.r → ℂ) × (Fin r' → ℂ) × (Fin (N - s) → ℂ) × (Fin ρ.p → ℂ) :=
    fun w => (fun i => w.1 (Fin.castAdd r' i), fun i => w.1 (Fin.natAdd ρ.r i),
      tendsto_coeff_sum_smul s (A w.2.2), w.2.1)
  have h_loc_23182 : Tendsto to_laurent_series (𝓝 0) (𝓝 0) := by
    have hcont : Continuous to_laurent_series := by
      refine Continuous.prodMk (continuous_pi fun i => ?_) (Continuous.prodMk
        (continuous_pi fun i => ?_) (Continuous.prodMk ?_ ?_))
      · exact (continuous_apply _).comp continuous_fst
      · exact (continuous_apply _).comp continuous_fst
      · exact (continuous_pi fun k => continuous_apply _).comp
          (A.toLinearMap.continuous_of_finiteDimensional.comp (continuous_snd.comp continuous_snd))
      · exact continuous_fst.comp continuous_snd
    have h0 : to_laurent_series 0 = 0 := by
      refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ rfl))
      show tendsto_coeff_sum_smul s (A 0) = 0
      rw [map_zero]; rfl
    have := hcont.tendsto 0
    rwa [h0] at this
  have h_loc_3705 := h_arg_11296 N ℓ T hT S ρ _ h_exists_155 hA hD
  have h_le_3344 := h_arg_11296 N ℓ T hT S h_loc_9111 _ h_exists_155 hA2 (h_loc_23182.eventually exi_115)
  refine ⟨r', lp, mul_map_div_of_fixed, Af, a, U, hinj, fun q hq => (hU q hq).2, ?_⟩
  filter_upwards [h_loc_3705, h_le_3344] with m h1 h2 x hx
  filter_upwards [h1 x hx, h2 x hx] with y hy1 hy2
  have hL : to_laurent_series (h_loc_9111.arg m y) = (ρ.lam m, lp m, tendsto_coeff_sum_smul s (A y.1), ρ.exists_fixed_tripotent_of_idempotent m y.2) := by
    refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_) rfl)
    · exact Fin.append_left (ρ.lam m) (lp m) i
    · exact Fin.append_right (ρ.lam m) (lp m) i
  rw [hL] at hy2
  have h_loc_18248 := hy2 (hrel m y.2)
  rw [hy1]
  change h_mem_619 (ρ.lam m, ρ.exists_fixed_tripotent_of_idempotent m y.2, A.symm (exists_zero_free_specialization_1 s (A y.1))) = _
  rw [← extend_zero_tail]
  exact h_loc_18248

end

end AnalyticFieldExtensions_1.F.bounded_monic_multiple

namespace AnalyticFieldExtensions_1.F.bounded_monic_multiple

noncomputable section

open Filter Topology AnalyticFieldExtensions_1.F

theorem exists_limit_of_eventually_bounded (f : ℕ → ℂ) (h : ∀ᶠ m in IrreducibleChartCriterion, ‖f m‖ ≤ 1) : ∃ c, Tendsto f IrreducibleChartCriterion (𝓝 c) := by
  have hK : IsCompact (Metric.closedBall (0 : ℂ) 1) := isCompact_closedBall 0 1
  have hle : ((Ultrafilter.map f (Filter.hyperfilter ℕ) : Ultrafilter ℂ) : Filter ℂ) ≤
      𝓟 (Metric.closedBall (0 : ℂ) 1) := by
    rw [Ultrafilter.coe_map, le_principal_iff]
    exact h.mono fun m hm => by simpa using hm
  obtain ⟨c, -, hc⟩ := hK.ultrafilter_le_nhds _ hle
  exact ⟨c, by rwa [Ultrafilter.coe_map] at hc⟩

theorem eventually_exp_neg_le_rpow {T : ℕ → ℝ} (hT : Tendsto T IrreducibleChartCriterion atTop) (C : ℝ) :
    ∀ᶠ m in IrreducibleChartCriterion, Real.exp (-RationalMatrixFamilyBounds T m) ≤ T m ^ (-C) := by
  filter_upwards [hT.eventually_gt_atTop 0,
    (Real.tendsto_log_atTop.comp hT).eventually_ge_atTop (max C 0)] with m hTm hl
  simp only [Function.comp_apply] at hl
  rw [Real.rpow_def_of_pos hTm, Real.exp_le_exp, RationalMatrixFamilyBounds]
  have h1 : C ≤ Real.log (T m) := le_trans (le_max_left _ _) hl
  have h2 : 0 ≤ Real.log (T m) := le_trans (le_max_right _ _) hl
  nlinarith

theorem sum_equiv_fin_symm {β : Type} (Af : Finset β) (f : β → ℂ) :
    ∑ i : Fin Af.card, f ((Af.equivFin.symm i).1) = ∑ q ∈ Af, f q := by
  rw [← Finset.sum_coe_sort Af f]
  exact Equiv.sum_comp Af.equivFin.symm (fun x => f x.1)

theorem sum_sub_expansion {ℓ : ℕ} (h_mem_1338 h_le_5430 : Fin ℓ → ℚ) (E : Fin ℓ → ℂ) :
    ∑ l, (((h_mem_1338 - h_le_5430) l : ℚ) : ℂ) * E l = ∑ l, ((h_mem_1338 l : ℚ) : ℂ) * E l - ∑ l, ((h_le_5430 l : ℚ) : ℂ) * E l := by
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [Pi.sub_apply, Rat.cast_sub]; ring

theorem integral_lift_difference_coeff {ℓ : ℕ} (ρ : HomogeneousEliminationData ℓ) (m : ℕ) (E : Fin ℓ → ℂ) (β h_ne_zero_720 : Fin ρ.p →₀ ℕ) (a a0 : ℂ)
    (ha0 : a0 ≠ 0) :
    (a / a0) * (mono (ρ.c m) β / mono (ρ.c m) h_ne_zero_720) *
        eval_product_coeff_relation (∑ l, (((exists_integral_lift_of_integer ρ.κ β - exists_integral_lift_of_integer ρ.κ h_ne_zero_720) l : ℚ) : ℂ) * E l) =
      a * mono (ρ.exists_fixed_tripotent_of_idempotent m E) β / (a0 * mono (ρ.exists_fixed_tripotent_of_idempotent m E) h_ne_zero_720) := by
  rw [sum_sub_expansion, exp_sub_eq_div, product_coeff_relation_expansion, product_coeff_relation_expansion]
  have h1 := mono_ne_zero (ρ.map_c_four_cube_ne_c_six_sq m) h_ne_zero_720
  have h2 := exists_exponent_sub_ne_zero (∑ i, ((exists_integral_lift_of_integer ρ.κ h_ne_zero_720 i : ℚ) : ℂ) * E i)
  field_simp

theorem elimination_eventual_bound {N ℓ : ℕ} {T : ℕ → ℝ} {S : UltrafilterSpecialization N ℓ} (ρ : HomogeneousEliminationData ℓ) (α α0 : ℕ → ℂ)
    (β h_ne_zero_720 : Fin ρ.p →₀ ℕ) (hk : exists_integral_lift_of_integer ρ.κ β ≠ exists_integral_lift_of_integer ρ.κ h_ne_zero_720) (hα : ∀ᶠ m in IrreducibleChartCriterion, α m ≠ 0)
    (hα0 : ∀ᶠ m in IrreducibleChartCriterion, α0 m ≠ 0)
    (h1 : power_series_evaluation_condition S (fun m x => ‖α m‖ * ‖mono (ρ.exists_fixed_tripotent_of_idempotent m x.2) β‖ ≤ ‖α0 m‖ * ‖mono (ρ.exists_fixed_tripotent_of_idempotent m x.2) h_ne_zero_720‖))
    (h2 : power_series_evaluation_condition S (fun m x => Real.exp (-RationalMatrixFamilyBounds T m) * (‖α0 m‖ * ‖mono (ρ.exists_fixed_tripotent_of_idempotent m x.2) h_ne_zero_720‖) ≤
      ‖α m‖ * ‖mono (ρ.exists_fixed_tripotent_of_idempotent m x.2) β‖)) : specialization_growth_condition T S := by
  refine ⟨exists_integral_lift_of_integer ρ.κ β - exists_integral_lift_of_integer ρ.κ h_ne_zero_720, sub_ne_zero.mpr hk, ?_⟩
  filter_upwards [hα, hα0, h1, h2] with m ha ha0 hm1 par_101
  set K1 := ‖α m‖ * ‖mono (ρ.c m) β‖ with hK1
  set K0 := ‖α0 m‖ * ‖mono (ρ.c m) h_ne_zero_720‖ with hK0
  have h_lt_1119 : 0 < K1 := mul_pos (norm_pos_iff.mpr ha) (norm_pos_iff.mpr (mono_ne_zero (ρ.map_c_four_cube_ne_c_six_sq m) β))
  have h_lt_87 : 0 < K0 := mul_pos (norm_pos_iff.mpr ha0) (norm_pos_iff.mpr (mono_ne_zero (ρ.map_c_four_cube_ne_c_six_sq m) h_ne_zero_720))
  refine ⟨(Real.log K1 - Real.log K0) / (2 * Real.pi), fun x hx => ?_⟩
  have e1 : ‖α m‖ * ‖mono (ρ.exists_fixed_tripotent_of_idempotent m x.2) β‖ =
      K1 * Real.exp (-(2 * Real.pi * (∑ i, ((exists_integral_lift_of_integer ρ.κ β i : ℚ) : ℂ) * x.2 i).im)) := by
    rw [product_coeff_relation_expansion, norm_mul, norm_q_param_1, hK1]; ring
  have e0 : ‖α0 m‖ * ‖mono (ρ.exists_fixed_tripotent_of_idempotent m x.2) h_ne_zero_720‖ =
      K0 * Real.exp (-(2 * Real.pi * (∑ i, ((exists_integral_lift_of_integer ρ.κ h_ne_zero_720 i : ℚ) : ℂ) * x.2 i).im)) := by
    rw [product_coeff_relation_expansion, norm_mul, norm_q_param_1, hK0]; ring
  have h_loc_23323 := hm1 x hx
  have h_loc_22124 := par_101 x hx
  rw [e1, e0] at h_loc_23323 h_loc_22124
  set D1 := (∑ i, ((exists_integral_lift_of_integer ρ.κ β i : ℚ) : ℂ) * x.2 i).im
  set padic_field_derivation := (∑ i, ((exists_integral_lift_of_integer ρ.κ h_ne_zero_720 i : ℚ) : ℂ) * x.2 i).im
  have hD : (∑ i, (((exists_integral_lift_of_integer ρ.κ β - exists_integral_lift_of_integer ρ.κ h_ne_zero_720) i : ℚ) : ℂ) * x.2 i).im = D1 - padic_field_derivation := by
    rw [sum_sub_expansion, Complex.sub_im]
  rw [hD]
  have l1 := Real.log_le_log (mul_pos h_lt_1119 (Real.exp_pos _)) h_loc_23323
  have exists_square_decomposition_of_quartic := Real.log_le_log (mul_pos (Real.exp_pos _) (mul_pos h_lt_87 (Real.exp_pos _))) h_loc_22124
  rw [Real.log_mul h_lt_1119.ne' (Real.exp_pos _).ne', Real.log_mul h_lt_87.ne' (Real.exp_pos _).ne',
    Real.log_exp, Real.log_exp] at l1
  rw [Real.log_mul (Real.exp_pos _).ne' (mul_pos h_lt_87 (Real.exp_pos _)).ne',
    Real.log_mul h_lt_87.ne' (Real.exp_pos _).ne', Real.log_mul h_lt_1119.ne' (Real.exp_pos _).ne',
    Real.log_exp, Real.log_exp, Real.log_exp] at exists_square_decomposition_of_quartic
  have hpi : 1 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  have h_loc_4825 : 0 < 2 * Real.pi := by linarith
  have h_loc_21703 : 0 ≤ RationalMatrixFamilyBounds T m := by unfold RationalMatrixFamilyBounds; positivity
  have hc : (Real.log K1 - Real.log K0) / (2 * Real.pi) * (2 * Real.pi) =
      Real.log K1 - Real.log K0 := div_mul_cancel₀ _ h_loc_4825.ne'
  set c := (Real.log K1 - Real.log K0) / (2 * Real.pi)
  have h3 : 0 ≤ D1 - padic_field_derivation - c := by nlinarith
  have h4 : (D1 - padic_field_derivation - c) * (2 * Real.pi) ≤ RationalMatrixFamilyBounds T m := by nlinarith
  rw [abs_le]
  constructor
  · linarith
  · nlinarith

end

end AnalyticFieldExtensions_1.F.bounded_monic_multiple

namespace AnalyticFieldExtensions_1.F.bounded_monic_multiple

noncomputable section

open Filter Topology AnalyticFieldExtensions_1.F

theorem special_linear_analytic_bound (h_arg_11296 : eventual_power_series_evaluation_transfer) (h_arg_11089 : analytic_polynomial_regularity_1) {N ℓ s : ℕ} {T : ℕ → ℝ} (hT : Tendsto T IrreducibleChartCriterion atTop)
    {S : UltrafilterSpecialization N ℓ} {π : HomogeneousEliminationData ℓ} {A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)} {P : Fin s → π.W N → ℂ}
    {Φ : π.W N → ℂ} (hB : ContainsSpecialLinear_1 T S) (h_exists_155 : Base T S) (h_loc_8193 : LaurentChainConditions T S s π A P)
    (hΦ : AnalyticAt ℂ Φ 0) (hD : linear_transform_condition A s Φ) (hz : power_series_evaluation_condition S (fun m x => Φ (π.arg m x) = 0))
    {Y : Type} (fixed_subfield : Finset ((Fin (N - s) →₀ ℕ) × Y)) (st : (Fin (N - s) →₀ ℕ) × Y → ℂ)
    (V : (Fin (N - s) →₀ ℕ) × Y → (Fin (N - s) → ℂ) → ℂ)
    (hV : ∀ q ∈ fixed_subfield, ContinuousAt (V q) 0 ∧ V q 0 = 1)
    (hinj : Set.InjOn Prod.fst (fixed_subfield : Set ((Fin (N - s) →₀ ℕ) × Y)))
    (hst : ∃ q ∈ fixed_subfield, st q ≠ 0)
    (h_loc_17868 : ∀ (c : Fin (N - s) → ℂ) (u : ℂ),
      Φ (0, 0, u • A.symm (generic_point_degree_comparison s c)) = ∑ q ∈ fixed_subfield, st q * mono (u • c) q.1 * V q (u • c)) :
    ∃ S' : UltrafilterSpecialization N ℓ, presentation_transform_compatible S' S ∧ ContainsSpecialLinear_1 T S' ∧ Tow_100 T S' (s + 1) := by
  classical
  let h_loc_24181 := fixed_subfield.filter (fun q => st q ≠ 0)
  have hAst : h_loc_24181.Nonempty := by
    obtain ⟨q, hq, h⟩ := hst; exact ⟨q, Finset.mem_filter.mpr ⟨hq, h⟩⟩
  let d := h_loc_24181.inf' hAst (fun q => finrank_adjoin_le_card_of_galois_labels q.1)
  have h_le_4336 : ∀ q ∈ fixed_subfield, st q ≠ 0 → d ≤ finrank_adjoin_le_card_of_galois_labels q.1 := fun q hq h =>
    Finset.inf'_le _ (Finset.mem_filter.mpr ⟨hq, h⟩)
  obtain ⟨qs, h_arg_8971, h_arg_14029⟩ := Finset.exists_mem_eq_inf' hAst (fun q => finrank_adjoin_le_card_of_galois_labels q.1)
  have h_mem_77 : qs ∈ fixed_subfield := (Finset.mem_filter.mp h_arg_8971).1
  have h_ne_zero_657 : st qs ≠ 0 := (Finset.mem_filter.mp h_arg_8971).2
  let LevelFieldConditions := fixed_subfield.filter (fun q => finrank_adjoin_le_card_of_galois_labels q.1 = d)
  have h_mem_975 : qs ∈ LevelFieldConditions := Finset.mem_filter.mpr ⟨h_mem_77, h_arg_14029.symm⟩
  let H : MvPolynomial (Fin (N - s)) ℂ := ∑ q ∈ LevelFieldConditions, MvPolynomial.monomial q.1 (st q)
  have hH : H ≠ 0 := by
    intro h
    have h1 := congrArg (fun q => q.coeff qs.1) h
    rw [MvPolynomial.coeff_zero] at h1
    simp only [H, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial] at h1
    rw [Finset.sum_eq_single_of_mem qs h_mem_975] at h1
    · rw [if_pos rfl] at h1; exact h_ne_zero_657 h1
    · intro q hq eva_108
      rw [if_neg]
      intro he
      exact eva_108 (hinj (Finset.mem_filter.mp hq).1 h_mem_77 he)
  have heval : ∀ c, MvPolynomial.eval c H = ∑ q ∈ LevelFieldConditions, st q * mono c q.1 := by
    intro c
    simp only [H, map_sum, MvPolynomial.eval_monomial]
    rfl
  let h : (Fin (N - s) → ℂ) → ℂ → ℂ := fun c u =>
    ∑ q ∈ fixed_subfield, st q * u ^ (finrank_adjoin_le_card_of_galois_labels q.1 - d) * mono c q.1 * V q (u • c)
  have hgh : ∀ c u, Φ (0, 0, u • A.symm (generic_point_degree_comparison s c)) = u ^ d * h c u := by
    intro c u
    rw [h_loc_17868, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [mono_smul]
    by_cases hs0 : st q = 0
    · simp [hs0]
    · have hle := h_le_4336 q hq hs0
      have : u ^ finrank_adjoin_le_card_of_galois_labels q.1 = u ^ d * u ^ (finrank_adjoin_le_card_of_galois_labels q.1 - d) := by
        rw [← pow_add, Nat.add_sub_cancel' hle]
      rw [this]; ring
  have log_height_linear_family : ∀ c, h c 0 = MvPolynomial.eval c H := by
    intro c
    rw [heval]
    simp only [h, zero_smul]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [(hV q hq).2, mul_one]
    by_cases tangent_size_one_of_height_axioms : finrank_adjoin_le_card_of_galois_labels q.1 = d
    · rw [if_pos tangent_size_one_of_height_axioms, tangent_size_one_of_height_axioms, Nat.sub_self, pow_zero, mul_one]
    · rw [if_neg tangent_size_one_of_height_axioms]
      by_cases hlt : finrank_adjoin_le_card_of_galois_labels q.1 < d
      · have : st q = 0 := by
          by_contra eva_108; exact absurd (h_le_4336 q hq eva_108) (by omega)
        simp [this]
      · have : finrank_adjoin_le_card_of_galois_labels q.1 - d ≠ 0 := by omega
        simp [zero_pow this]
  have hcont : ∀ c, ContinuousAt (h c) 0 := by
    intro c
    have : ∀ q ∈ fixed_subfield, ContinuousAt (fun u : ℂ => st q * u ^ (finrank_adjoin_le_card_of_galois_labels q.1 - d) * mono c q.1 *
        V q (u • c)) 0 := by
      intro q hq
      have eval2_smul_of_is_homogeneous : ContinuousAt (fun u : ℂ => u • c) 0 :=
        (continuous_id.smul continuous_const).continuousAt
      have hVc : ContinuousAt (fun u : ℂ => V q (u • c)) 0 :=
        ContinuousAt.comp_of_eq (hV q hq).1 eval2_smul_of_is_homogeneous (by simp)
      exact ((continuous_const.mul (continuous_pow _)).mul continuous_const).continuousAt.mul hVc
    exact tendsto_finsetSum fixed_subfield this
  have hnz : ∀ c, MvPolynomial.eval c H ≠ 0 →
      ¬ (fun u : ℂ => Φ (0, 0, u • A.symm (generic_point_degree_comparison s c))) =ᶠ[𝓝 0] fun _ => (0 : ℂ) := by
    intro c hc exi_115
    have h1 : ∀ᶠ u in 𝓝 (0 : ℂ), h c u ≠ 0 := (hcont c).eventually_ne (by rw [log_height_linear_family]; exact hc)
    have h2 : ∀ᶠ u in 𝓝[≠] (0 : ℂ), (Φ (0, 0, u • A.symm (generic_point_degree_comparison s c)) = 0 ∧ h c u ≠ 0) ∧
        u ∈ ({0}ᶜ : Set ℂ) :=
      ((exi_115.and h1).filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin
    obtain ⟨u, ⟨hu1, hu2⟩, hu3⟩ := h2.exists
    rw [hgh] at hu1
    rcases mul_eq_zero.mp hu1 with h3 | h3
    · have h4 := h3
      simp only [pow_eq_zero_iff', ne_eq] at h4
      exact (Set.mem_compl_singleton_iff.mp hu3) h4.1
    · exact hu2 h3
  have h_loc_16384 : ∀ G : MvPolynomial (Fin (N - s)) ℂ, G ≠ 0 → ∃ c, MvPolynomial.eval c G ≠ 0 := by
    intro G hG
    by_contra hcon
    push Not at hcon
    exact hG (MvPolynomial.funext fun x => by rw [hcon x, map_zero])
  rcases Nat.eq_zero_or_pos d with has_matrix_derivative_at_ratio | h_loc_9470
  · exfalso
    obtain ⟨c, hc⟩ := h_loc_16384 H hH
    have h0 : Φ 0 ≠ 0 := by
      have e : (0 : π.W N) = (0, 0, (0 : ℂ) • A.symm (generic_point_degree_comparison s c)) := by rw [zero_smul]; rfl
      rw [e, hgh, log_height_linear_family, has_matrix_derivative_at_ratio, pow_zero, one_mul]; exact hc
    exact eventually_ne_zero_of_small_range h_arg_11296 hT hB h_exists_155 h_loc_8193.2.1 hΦ.continuousAt h0 hz
  · have tangent_size_one_of_height_axioms : qs.1 ≠ 0 := by
      intro he
      have : finrank_adjoin_le_card_of_galois_labels qs.1 = 0 := by rw [he]; simp [finrank_adjoin_le_card_of_galois_labels]
      omega
    obtain ⟨k, -⟩ := Finsupp.ne_iff.mp tangent_size_one_of_height_axioms
    have hs : s < N := by have := k.isLt; omega
    let i0 : Fin (N - s) := ⟨0, by omega⟩
    have h_ne_zero_374 : MvPolynomial.X i0 * H ≠ 0 := mul_ne_zero (MvPolynomial.X_ne_zero i0) hH
    obtain ⟨c, hc⟩ := h_loc_16384 _ h_ne_zero_374
    rw [map_mul, MvPolynomial.eval_X] at hc
    have hc0 : c i0 ≠ 0 := left_ne_zero_of_mul hc
    have h_mem_1800 : MvPolynomial.eval c H ≠ 0 := right_ne_zero_of_mul hc
    have hw0 : A (A.symm (generic_point_degree_comparison s c)) ⟨s, hs⟩ ≠ 0 := by
      rw [LinearEquiv.apply_symm_apply]
      simp only [generic_point_degree_comparison, le_refl, dif_pos]
      convert hc0 using 2
      ext; simp [i0]
    have hw1 : ∀ i : Fin N, (i : ℕ) < s → A (A.symm (generic_point_degree_comparison s c)) i = 0 := by
      intro i hi
      rw [LinearEquiv.apply_symm_apply]
      simp only [generic_point_degree_comparison]
      rw [dif_neg (by omega)]
    exact finish h_arg_11296 h_arg_11089 hT hB h_exists_155 h_loc_8193 hΦ hD hz hs _ hw0 hw1 (hnz c h_mem_1800)

end

end AnalyticFieldExtensions_1.F.bounded_monic_multiple

namespace AnalyticFieldExtensions_1.F.bounded_monic_multiple

noncomputable section

open Filter Topology AnalyticFieldExtensions_1.F

theorem equivariant_addition_criterion (h_arg_11296 : eventual_power_series_evaluation_transfer) (h_arg_11089 : analytic_polynomial_regularity_1) (h_arg_8027 : eventual_integral_matrix_candidates_eq) {N ℓ s : ℕ} {T : ℕ → ℝ}
    (hT : Tendsto T IrreducibleChartCriterion atTop) {S : UltrafilterSpecialization N ℓ} {π : HomogeneousEliminationData ℓ} {A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)}
    {P : Fin s → π.W N → ℂ} {Φ : π.W N → ℂ} (hB : ContainsSpecialLinear_1 T S) (h_exists_155 : Base T S)
    (h_loc_8193 : LaurentChainConditions T S s π A P) (hz : power_series_evaluation_condition S (fun m x => Φ (π.arg m x) = 0))
    {ρ : HomogeneousEliminationData ℓ} (h_loc_15886 : finite_matrix_family_condition ρ π) (hA : SmallRangeSequence T ρ S) {r' : ℕ} {lp : ℕ → Fin r' → ℂ}
    (mul_map_div_of_fixed : Tendsto lp IrreducibleChartCriterion (𝓝 0)) {Af : Finset ((Fin (N - s) →₀ ℕ) × (Fin ρ.p →₀ ℕ))}
    {a : (Fin (N - s) →₀ ℕ) × (Fin ρ.p →₀ ℕ) → (Fin ρ.r → ℂ) × (Fin r' → ℂ) → ℂ}
    {U : (Fin (N - s) →₀ ℕ) × (Fin ρ.p →₀ ℕ) →
      (Fin ρ.r → ℂ) × (Fin r' → ℂ) × (Fin (N - s) → ℂ) × (Fin ρ.p → ℂ) → ℂ}
    (hU : ∀ q ∈ Af, AnalyticAt ℂ (U q) 0 ∧ U q 0 = 1)
    (hID : power_series_evaluation_condition S (fun m x => ∀ᶠ y in 𝓝 x, Φ (π.arg m y) =
      ∑ q ∈ Af, a q (ρ.lam m, lp m) * mono (tendsto_coeff_sum_smul s (A y.1)) q.1 * mono (ρ.exists_fixed_tripotent_of_idempotent m y.2) q.2 *
        U q (ρ.lam m, lp m, tendsto_coeff_sum_smul s (A y.1), ρ.exists_fixed_tripotent_of_idempotent m y.2)))
    (EventuallyRingHom : Finset ((Fin (N - s) →₀ ℕ) × (Fin ρ.p →₀ ℕ))) (h_arg_10109 : EventuallyRingHom ⊆ Af)
    (q0 : (Fin (N - s) →₀ ℕ) × (Fin ρ.p →₀ ℕ)) (tan_101 : q0 ∈ EventuallyRingHom)
    (h_loc_15843 : ∀ᶠ m in IrreducibleChartCriterion, ∀ q ∈ EventuallyRingHom, a q (ρ.lam m, lp m) ≠ 0)
    (hAn : ∀ᶠ m in IrreducibleChartCriterion, ∀ q ∈ Af, q ∉ EventuallyRingHom → a q (ρ.lam m, lp m) = 0)
    (hmax : power_series_evaluation_condition S (fun m x => ∀ q ∈ EventuallyRingHom, ‖a q (ρ.lam m, lp m)‖ * ‖mono (ρ.exists_fixed_tripotent_of_idempotent m x.2) q.2‖ ≤
      ‖a q0 (ρ.lam m, lp m)‖ * ‖mono (ρ.exists_fixed_tripotent_of_idempotent m x.2) q0.2‖))
    (h_loc_18716 : power_series_evaluation_condition S (fun m x => ∀ q ∈ EventuallyRingHom, q.2 ≠ q0.2 →
      ‖a q (ρ.lam m, lp m)‖ * ‖mono (ρ.exists_fixed_tripotent_of_idempotent m x.2) q.2‖ <
        Real.exp (-RationalMatrixFamilyBounds T m) * (‖a q0 (ρ.lam m, lp m)‖ * ‖mono (ρ.exists_fixed_tripotent_of_idempotent m x.2) q0.2‖))) :
    ∃ S' : UltrafilterSpecialization N ℓ, presentation_transform_compatible S' S ∧ ContainsSpecialLinear_1 T S' ∧ Tow_100 T S' (s + 1) := by
  classical
  let α : (Fin (N - s) →₀ ℕ) × (Fin ρ.p →₀ ℕ) → ℕ → ℂ := fun q m => a q (ρ.lam m, lp m)
  let h_loc_21761 := EventuallyRingHom.filter (fun q => q.2 = q0.2)
  let h_loc_1251 := EventuallyRingHom.filter (fun q => q.2 ≠ q0.2)
  have eva_108 := eventually_nonempty_special_linear hT hB
  let μ : (Fin (N - s) →₀ ℕ) × (Fin ρ.p →₀ ℕ) → ℕ → ℂ := fun q m =>
    if q ∈ h_loc_21761 then α q m / α q0 m else 0
  have noe_100 : ∀ q, ∀ᶠ m in IrreducibleChartCriterion, ‖μ q m‖ ≤ 1 := by
    intro q
    by_cases hq : q ∈ h_loc_21761
    · filter_upwards [hmax, eva_108, h_loc_15843] with m hm par_101 thr_100
      obtain ⟨x, hx⟩ := par_101
      have hlo_100 := (Finset.mem_filter.mp hq).1
      have rat_norm_inv_two_le_one := (Finset.mem_filter.mp hq).2
      have h1 := hm x hx q hlo_100
      rw [rat_norm_inv_two_le_one] at h1
      have hM : 0 < ‖mono (ρ.exists_fixed_tripotent_of_idempotent m x.2) q0.2‖ := norm_pos_iff.mpr (mono_ne_zero (elimination_factor_ne_zero ρ m _) _)
      have h2 : ‖α q m‖ ≤ ‖α q0 m‖ := le_of_mul_le_mul_right h1 hM
      simp only [μ, if_pos hq, norm_div]
      exact div_le_one_of_le₀ h2 (norm_nonneg _)
    · exact Filter.Eventually.of_forall fun m => by simp [μ, if_neg hq]
  let st : (Fin (N - s) →₀ ℕ) × (Fin ρ.p →₀ ℕ) → ℂ := fun q => (exists_limit_of_eventually_bounded (μ q) (noe_100 q)).choose
  have hst : ∀ q, Tendsto (μ q) IrreducibleChartCriterion (𝓝 (st q)) := fun q => (exists_limit_of_eventually_bounded (μ q) (noe_100 q)).choose_spec
  let K := Af.card
  let qq : Fin K → (Fin (N - s) →₀ ℕ) × (Fin ρ.p →₀ ℕ) := fun i => (Af.equivFin.symm i).1
  have hlo_172 : ∀ i, qq i ∈ Af := fun i => (Af.equivFin.symm i).2
  let opposite_eigenvalues_mul_eq_one : ℕ → Fin K → ℂ := fun m i => μ (qq i) m - st (qq i)
  have hll : Tendsto opposite_eigenvalues_mul_eq_one IrreducibleChartCriterion (𝓝 0) := by
    rw [tendsto_pi_nhds]; intro i
    have := (hst (qq i)).sub_const (st (qq i))
    rwa [sub_self] at this
  let ChainMatrixConditions : ℕ → (Fin (N - s) →₀ ℕ) × (Fin ρ.p →₀ ℕ) → ℂ := fun m q =>
    if q ∈ h_loc_1251 then (if α q m ≠ 0 ∧ α q0 m ≠ 0 then
      (α q m / α q0 m) * (mono (ρ.c m) q.2 / mono (ρ.c m) q0.2) else 1)
    else ((Real.exp (-RationalMatrixFamilyBounds T m) : ℝ) : ℂ)
  let CyclotomicBaseField : (Fin (N - s) →₀ ℕ) × (Fin ρ.p →₀ ℕ) → Fin ℓ → ℚ := fun q =>
    if q ∈ h_loc_1251 then exists_integral_lift_of_integer ρ.κ q.2 - exists_integral_lift_of_integer ρ.κ q0.2 else 0
  have hCf : ∀ m q, ChainMatrixConditions m q ≠ 0 := by
    intro m q
    simp only [ChainMatrixConditions]
    split_ifs with h1 h2
    · exact mul_ne_zero (div_ne_zero h2.1 h2.2)
        (div_ne_zero (mono_ne_zero (ρ.map_c_four_cube_ne_c_six_sq m) _) (mono_ne_zero (ρ.map_c_four_cube_ne_c_six_sq m) _))
    · exact one_ne_zero
    · exact Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)
  let rho_eq_of_mem_level_two := elimination_data_of_tendsto_zero ρ r' lp mul_map_div_of_fixed
  let h_loc_2488 := elimination_data_of_tendsto_zero rho_eq_of_mem_level_two K opposite_eigenvalues_mul_eq_one hll
  let rat_func_end := extend_elimination_data_1 h_loc_2488 K (fun m i => ChainMatrixConditions m (qq i)) (fun i => CyclotomicBaseField (qq i)) (fun m i => hCf m (qq i))
  have eval2_smul_of_is_homogeneous : ∀ C : ℝ, power_series_evaluation_condition S (fun m x => ∀ i : Fin K,
      ‖ChainMatrixConditions m (qq i) * eval_product_coeff_relation (∑ l, ((CyclotomicBaseField (qq i) l : ℚ) : ℂ) * x.2 l)‖ ≤ T m ^ (-C)) := by
    intro C
    filter_upwards [h_loc_18716, h_loc_15843, eventually_exp_neg_le_rpow hT C] with m hm par_101 thr_100 x hx i
    by_cases hi : qq i ∈ h_loc_1251
    · have hlo_100 := (Finset.mem_filter.mp hi).1
      have rat_norm_inv_two_le_one := (Finset.mem_filter.mp hi).2
      have ha := par_101 _ hlo_100
      have ha0 := par_101 _ tan_101
      have e : ChainMatrixConditions m (qq i) * eval_product_coeff_relation (∑ l, ((CyclotomicBaseField (qq i) l : ℚ) : ℂ) * x.2 l) =
          α (qq i) m * mono (ρ.exists_fixed_tripotent_of_idempotent m x.2) (qq i).2 / (α q0 m * mono (ρ.exists_fixed_tripotent_of_idempotent m x.2) q0.2) := by
        simp only [ChainMatrixConditions, CyclotomicBaseField, if_pos hi]
        rw [if_pos (And.intro ha ha0)]
        exact integral_lift_difference_coeff ρ m x.2 _ _ _ _ ha0
      rw [e, norm_div, norm_mul, norm_mul]
      have hden : 0 < ‖α q0 m‖ * ‖mono (ρ.exists_fixed_tripotent_of_idempotent m x.2) q0.2‖ :=
        mul_pos (norm_pos_iff.mpr ha0) (norm_pos_iff.mpr (mono_ne_zero (elimination_factor_ne_zero ρ m _) _))
      rw [div_le_iff₀ hden]
      exact (hm x hx _ hlo_100 rat_norm_inv_two_le_one).le.trans (mul_le_mul_of_nonneg_right thr_100 hden.le)
    · simp only [ChainMatrixConditions, CyclotomicBaseField, if_neg hi, Pi.zero_apply, Rat.cast_zero, zero_mul, Finset.sum_const_zero]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      have : ‖eval_product_coeff_relation 0‖ = 1 := by simp [eval_product_coeff_relation]
      rw [this, mul_one]; exact thr_100
  have hAF : SmallRangeSequence T rat_func_end S := eventual_scaled_coeff_bound K _ _ _ (small_range_reindex K opposite_eigenvalues_mul_eq_one hll (small_range_reindex r' lp mul_map_div_of_fixed hA)) eval2_smul_of_is_homogeneous
  have nat_matrix_to_real : ∀ m (y : X N ℓ) (k : Fin ρ.r), (rat_func_end.arg m y).1 (Fin.castAdd K (Fin.castAdd r' k)) = ρ.lam m k := by
    intro m y k
    show Fin.append (Fin.append (ρ.lam m) (lp m)) (opposite_eigenvalues_mul_eq_one m) (Fin.castAdd K (Fin.castAdd r' k)) = _
    rw [Fin.append_left, Fin.append_left]
  have extension_set_of_finset : ∀ m (y : X N ℓ) (k : Fin r'), (rat_func_end.arg m y).1 (Fin.castAdd K (Fin.natAdd ρ.r k)) = lp m k := by
    intro m y k
    show Fin.append (Fin.append (ρ.lam m) (lp m)) (opposite_eigenvalues_mul_eq_one m) (Fin.castAdd K (Fin.natAdd ρ.r k)) = _
    rw [Fin.append_left, Fin.append_right]
  have scaled_observable_family : ∀ m (y : X N ℓ) (i : Fin K), (rat_func_end.arg m y).1 (Fin.natAdd (ρ.r + r') i) = opposite_eigenvalues_mul_eq_one m i := by
    intro m y i
    show Fin.append (Fin.append (ρ.lam m) (lp m)) (opposite_eigenvalues_mul_eq_one m) (Fin.natAdd (ρ.r + r') i) = _
    rw [Fin.append_right]
  have cN : ∀ m (y : X N ℓ) (j : Fin ρ.p), (rat_func_end.arg m y).2.1 (Fin.castAdd K j) = ρ.exists_fixed_tripotent_of_idempotent m y.2 j := by
    intro m y j
    show (extend_elimination_data_1 h_loc_2488 K _ _ _).exists_fixed_tripotent_of_idempotent m y.2 (Fin.castAdd K j) = _
    rw [coefficient_relation_sum_bound]; exact Fin.append_left (h_loc_2488.exists_fixed_tripotent_of_idempotent m y.2) _ j
  have block_matrix_complexity_bound : ∀ m (y : X N ℓ) (i : Fin K), (rat_func_end.arg m y).2.1 (Fin.natAdd ρ.p i) =
      ChainMatrixConditions m (qq i) * eval_product_coeff_relation (∑ l, ((CyclotomicBaseField (qq i) l : ℚ) : ℂ) * y.2 l) := by
    intro m y i
    show (extend_elimination_data_1 h_loc_2488 K _ _ _).exists_fixed_tripotent_of_idempotent m y.2 (Fin.natAdd ρ.p i) = _
    rw [coefficient_relation_sum_bound]; exact Fin.append_right (h_loc_2488.exists_fixed_tripotent_of_idempotent m y.2) _ i
  have h_loc_11429 : finite_matrix_family_condition rat_func_end ρ := by
    refine ⟨fun z => (fun k => z.1 (Fin.castAdd K (Fin.castAdd r' k)),
      fun j => z.2 (Fin.castAdd K j)), ?_, rfl, ?_⟩
    · refine AnalyticAt.prod (analytic_at_of_entries fun k => ?_) (analytic_at_of_entries fun j => ?_)
      · exact complex_linear_map_regularity (E := (Fin rat_func_end.r → ℂ) × (Fin rat_func_end.p → ℂ))
          (LinearMap.proj (Fin.castAdd K (Fin.castAdd r' k)) ∘ₗ LinearMap.fst ℂ _ _) 0
      · exact complex_linear_map_regularity (E := (Fin rat_func_end.r → ℂ) × (Fin rat_func_end.p → ℂ))
          (LinearMap.proj (Fin.castAdd K j) ∘ₗ LinearMap.snd ℂ _ _) 0
    · refine Filter.Eventually.of_forall fun m E => ?_
      refine Prod.ext (funext fun k => (nat_matrix_to_real m (0, E) k).symm) (funext fun j => (cN m (0, E) j).symm)
  obtain ⟨P', h_arg_11882, -⟩ := h_arg_8027 N ℓ T hT S s rat_func_end π A P h_loc_8193 (analytic_polynomial_condition_holds_3 ℓ rat_func_end ρ π h_loc_11429 h_loc_15886) hAF
  let h_loc_1706 : Fin K → rat_func_end.W N → ℂ := fun i w =>
    if qq i ∈ h_loc_21761 then st (qq i) + w.1 (Fin.natAdd (ρ.r + r') i)
    else if qq i ∈ h_loc_1251 then w.2.1 (Fin.natAdd ρ.p i) else 0
  let MatrixDifferentiation_3 : rat_func_end.W N → (Fin ρ.r → ℂ) × (Fin r' → ℂ) × (Fin (N - s) → ℂ) × (Fin ρ.p → ℂ) :=
    fun w => (fun k => w.1 (Fin.castAdd K (Fin.castAdd r' k)),
      fun k => w.1 (Fin.castAdd K (Fin.natAdd ρ.r k)), tendsto_coeff_sum_smul s (A w.2.2),
      fun j => w.2.1 (Fin.castAdd K j))
  let Φ' : rat_func_end.W N → ℂ := fun w =>
    ∑ i : Fin K, h_loc_1706 i w * mono (tendsto_coeff_sum_smul s (A w.2.2)) (qq i).1 * U (qq i) (MatrixDifferentiation_3 w)
  have h_loc_19970 : ∀ f : (Fin (N - s) →₀ ℕ) × (Fin ρ.p →₀ ℕ) → ℂ,
      ∑ i : Fin K, f (qq i) = ∑ q ∈ Af, f q := fun f => sum_equiv_fin_symm Af f
  have coefficient_linear_map_3 : AnalyticAt ℂ MatrixDifferentiation_3 0 := by
    refine AnalyticAt.prod (analytic_at_of_entries fun k => ?_) (AnalyticAt.prod (analytic_at_of_entries fun k => ?_)
      (AnalyticAt.prod ?_ (analytic_at_of_entries fun j => ?_)))
    · exact complex_linear_map_regularity (E := rat_func_end.W N)
        (LinearMap.proj (Fin.castAdd K (Fin.castAdd r' k)) ∘ₗ LinearMap.fst ℂ _ _) 0
    · exact complex_linear_map_regularity (E := rat_func_end.W N)
        (LinearMap.proj (Fin.castAdd K (Fin.natAdd ρ.r k)) ∘ₗ LinearMap.fst ℂ _ _) 0
    · exact complex_linear_map_regularity (E := rat_func_end.W N)
        (tail_projection s ∘ₗ A.toLinearMap ∘ₗ LinearMap.snd ℂ _ _ ∘ₗ LinearMap.snd ℂ _ _) 0
    · exact complex_linear_map_regularity (E := rat_func_end.W N)
        (LinearMap.proj (Fin.castAdd K j) ∘ₗ LinearMap.fst ℂ _ _ ∘ₗ LinearMap.snd ℂ _ _) 0
  have h_loc_18153 : MatrixDifferentiation_3 0 = 0 := by
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ rfl))
    show tendsto_coeff_sum_smul s (A 0) = 0
    rw [map_zero]; rfl
  have h_mem_1629 : ∀ i : Fin K, AnalyticAt ℂ (fun w => U (qq i) (MatrixDifferentiation_3 w)) 0 := fun i =>
    AnalyticAt.comp_of_eq (hU (qq i) (hlo_172 i)).1 coefficient_linear_map_3 h_loc_18153
  have hmono : ∀ α' : Fin (N - s) →₀ ℕ,
      AnalyticAt ℂ (fun w : rat_func_end.W N => mono (tendsto_coeff_sum_smul s (A w.2.2)) α') 0 := fun α' =>
    analytic_at_mono (fun k => complex_linear_map_regularity (E := rat_func_end.W N) (LinearMap.proj k ∘ₗ tail_projection s ∘ₗ A.toLinearMap ∘ₗ
      LinearMap.snd ℂ _ _ ∘ₗ LinearMap.snd ℂ _ _) 0) α'
  have h_loc_16179 : ∀ i, AnalyticAt ℂ (h_loc_1706 i) 0 := by
    intro i
    by_cases h1 : qq i ∈ h_loc_21761
    · have : h_loc_1706 i = fun w => st (qq i) + w.1 (Fin.natAdd (ρ.r + r') i) := by
        funext w; simp only [h_loc_1706, if_pos h1]
      rw [this]
      exact analyticAt_const.add (complex_linear_map_regularity (E := rat_func_end.W N)
        (LinearMap.proj (Fin.natAdd (ρ.r + r') i) ∘ₗ LinearMap.fst ℂ _ _) 0)
    · by_cases h2 : qq i ∈ h_loc_1251
      · have : h_loc_1706 i = fun w => w.2.1 (Fin.natAdd ρ.p i) := by
          funext w; simp only [h_loc_1706, if_neg h1, if_pos h2]
        rw [this]
        exact complex_linear_map_regularity (E := rat_func_end.W N)
          (LinearMap.proj (Fin.natAdd ρ.p i) ∘ₗ LinearMap.fst ℂ _ _ ∘ₗ LinearMap.snd ℂ _ _) 0
      · have : h_loc_1706 i = fun _ => 0 := by
          funext w; simp only [h_loc_1706, if_neg h1, if_neg h2]
        rw [this]; exact analyticAt_const
  have h_analytic_63 : AnalyticAt ℂ Φ' 0 :=
    Finset.analyticAt_fun_sum _ fun i _ => ((h_loc_16179 i).mul (hmono _)).mul (h_mem_1629 i)
  have h_loc_22725 : linear_transform_condition A s Φ' := by
    refine Filter.Eventually.of_forall fun w => ?_
    show Φ' w = Φ' (w.1, w.2.1, A.symm (exists_zero_free_specialization_1 s (A w.2.2)))
    simp only [Φ', MatrixDifferentiation_3, h_loc_1706, LinearEquiv.apply_symm_apply, tail_projection_1]
  have h_loc_7954 : power_series_evaluation_condition S (fun m x => ∀ᶠ y in 𝓝 x,
      Φ (π.arg m y) = α q0 m * mono (ρ.exists_fixed_tripotent_of_idempotent m y.2) q0.2 * Φ' (rat_func_end.arg m y)) := by
    filter_upwards [hID, h_loc_15843, hAn] with m hm hm1 par_101 x hx
    filter_upwards [hm x hx] with y hy
    rw [hy]
    have h_loc_21120 : MatrixDifferentiation_3 (rat_func_end.arg m y) = (ρ.lam m, lp m, tendsto_coeff_sum_smul s (A y.1), ρ.exists_fixed_tripotent_of_idempotent m y.2) :=
      Prod.ext (funext fun k => nat_matrix_to_real m y k) (Prod.ext (funext fun k => extension_set_of_finset m y k)
        (Prod.ext rfl (funext fun j => cN m y j)))
    have h_loc_17172 : ∀ i, h_loc_1706 i (rat_func_end.arg m y) = (if qq i ∈ h_loc_21761 then μ (qq i) m else
        if qq i ∈ h_loc_1251 then ChainMatrixConditions m (qq i) * eval_product_coeff_relation (∑ l, ((CyclotomicBaseField (qq i) l : ℚ) : ℂ) * y.2 l) else 0) := by
      intro i
      simp only [h_loc_1706, scaled_observable_family, block_matrix_complexity_bound, opposite_eigenvalues_mul_eq_one]
      split_ifs <;> ring
    show _ = _ * ∑ i : Fin K, h_loc_1706 i (rat_func_end.arg m y) * mono (tendsto_coeff_sum_smul s (A y.1)) (qq i).1 *
      U (qq i) (MatrixDifferentiation_3 (rat_func_end.arg m y))
    simp only [h_loc_17172, h_loc_21120]
    rw [← h_loc_19970, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have ha0 := hm1 q0 tan_101
    have first_period_eq : mono (ρ.exists_fixed_tripotent_of_idempotent m y.2) q0.2 ≠ 0 := mono_ne_zero (elimination_factor_ne_zero ρ m _) _
    by_cases h1 : qq i ∈ h_loc_21761
    · have rat_norm_inv_two_le_one := (Finset.mem_filter.mp h1).2
      simp only [μ, α, if_pos h1]
      rw [rat_norm_inv_two_le_one]
      field_simp
    · by_cases h2 : qq i ∈ h_loc_1251
      · have hlo_100 := (Finset.mem_filter.mp h2).1
        have ha := hm1 _ hlo_100
        simp only [if_neg h1, if_pos h2]
        have e : ChainMatrixConditions m (qq i) * eval_product_coeff_relation (∑ l, ((CyclotomicBaseField (qq i) l : ℚ) : ℂ) * y.2 l) =
            α (qq i) m * mono (ρ.exists_fixed_tripotent_of_idempotent m y.2) (qq i).2 / (α q0 m * mono (ρ.exists_fixed_tripotent_of_idempotent m y.2) q0.2) := by
          simp only [ChainMatrixConditions, CyclotomicBaseField, if_pos h2]
          rw [if_pos (And.intro ha ha0)]
          exact integral_lift_difference_coeff ρ m y.2 _ _ _ _ ha0
        rw [e]
        simp only [α]
        field_simp
      · have hnA : qq i ∉ EventuallyRingHom := by
          intro hA'
          by_cases h3 : (qq i).2 = q0.2
          · exact h1 (Finset.mem_filter.mpr ⟨hA', h3⟩)
          · exact h2 (Finset.mem_filter.mpr ⟨hA', h3⟩)
        have h0 := par_101 _ (hlo_172 i) hnA
        simp only [if_neg h1, if_neg h2]
        show a (qq i) (ρ.lam m, lp m) * _ * _ * _ = _
        rw [h0]; ring
  have hzero' : power_series_evaluation_condition S (fun m x => Φ' (rat_func_end.arg m x) = 0) := by
    filter_upwards [h_loc_7954, hz, h_loc_15843] with m h1 h2 h3 x hx
    have e := (h1 x hx).self_of_nhds
    rw [h2 x hx] at e
    have h_ne_zero_207 : α q0 m * mono (ρ.exists_fixed_tripotent_of_idempotent m x.2) q0.2 ≠ 0 :=
      mul_ne_zero (h3 q0 tan_101) (mono_ne_zero (elimination_factor_ne_zero ρ m _) _)
    exact (mul_eq_zero.mp e.symm).resolve_left h_ne_zero_207
  have h_loc_20688 : Af.filter (fun q => q ∈ h_loc_21761) = h_loc_21761 := by
    rw [Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.mpr ((Finset.filter_subset _ _).trans h_arg_10109)]
  have h_loc_17868 : ∀ (c : Fin (N - s) → ℂ) (u : ℂ), Φ' (0, 0, u • A.symm (generic_point_degree_comparison s c)) =
      ∑ q ∈ h_loc_21761, st q * mono (u • c) q.1 * U q (0, 0, u • c, 0) := by
    intro c u
    have core_of_structural_hypotheses : tendsto_coeff_sum_smul s (A (u • A.symm (generic_point_degree_comparison s c))) = u • c := by
      rw [map_smul, LinearEquiv.apply_symm_apply, tail_smul, tail_extend_zero]
    have h_loc_20648 : MatrixDifferentiation_3 (0, 0, u • A.symm (generic_point_degree_comparison s c)) = (0, 0, u • c, 0) := by
      show ((fun k => (0 : Fin rat_func_end.r → ℂ) (Fin.castAdd K (Fin.castAdd r' k)),
        fun k => (0 : Fin rat_func_end.r → ℂ) (Fin.castAdd K (Fin.natAdd ρ.r k)),
        tendsto_coeff_sum_smul s (A (u • A.symm (generic_point_degree_comparison s c))), fun j => (0 : Fin rat_func_end.p → ℂ) (Fin.castAdd K j))) = _
      rw [core_of_structural_hypotheses]; rfl
    have coordinate_height_bound_one : ∀ j, ((0, 0, u • A.symm (generic_point_degree_comparison s c)) : rat_func_end.W N).1 j = 0 := fun j => rfl
    have hz2 : ∀ j, ((0, 0, u • A.symm (generic_point_degree_comparison s c)) : rat_func_end.W N).2.1 j = 0 := fun j => rfl
    rw [← h_loc_20688, Finset.sum_filter, ← h_loc_19970]
    show ∑ i : Fin K, h_loc_1706 i (0, 0, u • A.symm (generic_point_degree_comparison s c)) *
      mono (tendsto_coeff_sum_smul s (A (u • A.symm (generic_point_degree_comparison s c)))) (qq i).1 * U (qq i) (MatrixDifferentiation_3 (0, 0, u • A.symm (generic_point_degree_comparison s c))) = _
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [core_of_structural_hypotheses, h_loc_20648]
    by_cases h1 : qq i ∈ h_loc_21761
    · simp only [h_loc_1706, if_pos h1]
      change (st (qq i) + 0) * _ * _ = _
      rw [add_zero]
    · by_cases h2 : qq i ∈ h_loc_1251
      · simp only [h_loc_1706, if_neg h1, if_pos h2]
        change (0 : ℂ) * _ * _ = _
        rw [zero_mul, zero_mul]
      · simp only [h_loc_1706, if_neg h1, if_neg h2, zero_mul]
  have hV : ∀ q ∈ h_loc_21761, ContinuousAt (fun t : Fin (N - s) → ℂ => U q (0, 0, t, 0)) 0 ∧
      U q (0, 0, 0, 0) = 1 := by
    intro q hq
    have h_mem_1672 : q ∈ Af := h_arg_10109 (Finset.mem_filter.mp hq).1
    have hc : Continuous (fun t : Fin (N - s) → ℂ =>
        ((0 : Fin ρ.r → ℂ), (0 : Fin r' → ℂ), t, (0 : Fin ρ.p → ℂ))) :=
      continuous_const.prodMk (continuous_const.prodMk (continuous_id.prodMk continuous_const))
    exact ⟨ContinuousAt.comp_of_eq (hU q h_mem_1672).1.continuousAt hc.continuousAt rfl, (hU q h_mem_1672).2⟩
  have hinj : Set.InjOn Prod.fst (h_loc_21761 : Set ((Fin (N - s) →₀ ℕ) × (Fin ρ.p →₀ ℕ))) := by
    intro q hq q' hq' h
    exact Prod.ext h ((Finset.mem_filter.mp (Finset.mem_coe.mp hq)).2.trans
      (Finset.mem_filter.mp (Finset.mem_coe.mp hq')).2.symm)
  have h_mem_1274 : q0 ∈ h_loc_21761 := Finset.mem_filter.mpr ⟨tan_101, rfl⟩
  have h_loc_1410 : st q0 = 1 := by
    have h1 : μ q0 =ᶠ[IrreducibleChartCriterion] fun _ => (1 : ℂ) := by
      filter_upwards [h_loc_15843] with m hm
      simp only [μ, if_pos h_mem_1274]
      exact div_self (hm q0 tan_101)
    exact tendsto_nhds_unique (hst q0) (tendsto_const_nhds.congr' h1.symm)
  exact special_linear_analytic_bound h_arg_11296 h_arg_11089 hT hB h_exists_155 h_arg_11882 h_analytic_63 h_loc_22725 hzero' h_loc_21761 st
    (fun q t => U q (0, 0, t, 0)) hV hinj ⟨q0, h_mem_1274, by rw [h_loc_1410]; exact one_ne_zero⟩ h_loc_17868

end

end AnalyticFieldExtensions_1.F.bounded_monic_multiple

namespace AnalyticFieldExtensions_1.F

noncomputable section

open Filter Topology AnalyticFieldExtensions_1.F.bounded_monic_multiple

theorem polynomial_property_of_regularity (dimension_eq_1 : joint_observable_filtration) (h_arg_11296 : eventual_power_series_evaluation_transfer) (h_arg_8027 : eventual_integral_matrix_candidates_eq) (h_arg_5876 : small_range_sequence_append_elimination) (h_arg_11089 : analytic_polynomial_regularity_1) : uniform_polynomial_bound_2 := by
  intro h_arg_13570 N ℓ s T hT S π A P Φ hB h_exists_155 h_loc_8193 hΦ hD h_mem_1067
  classical
  obtain ⟨-, h_arg_10947, -, -⟩ := h_arg_13570
  obtain ⟨ρ, h_mem_619, x0, h_loc_15886, hA, h_le_1160, hD1, h_arg_2336, hx0, hγ⟩ :=
    small_range_specialization dimension_eq_1 h_arg_5876 hT hB h_loc_8193.2.1 hΦ hD
  obtain ⟨r', lp, mul_map_div_of_fixed, Af, a, U, hinj, hU, h_arg_3678⟩ := exists_quartic_duplication_matrix h_arg_11296 h_arg_10947 hT h_exists_155 hA h_le_1160 hD1 x0 hx0 hγ
  have hID : power_series_evaluation_condition S (fun m x => ∀ᶠ y in 𝓝 x, Φ (π.arg m y) =
      ∑ q ∈ Af, a q (ρ.lam m, lp m) * mono (tendsto_coeff_sum_smul s (A y.1)) q.1 * mono (ρ.exists_fixed_tripotent_of_idempotent m y.2) q.2 *
        U q (ρ.lam m, lp m, tendsto_coeff_sum_smul s (A y.1), ρ.exists_fixed_tripotent_of_idempotent m y.2)) := by
    filter_upwards [h_arg_3678] with m hm x hx
    filter_upwards [hm x hx] with y hy
    rw [← h_arg_2336]; exact hy
  let α : (Fin (N - s) →₀ ℕ) × (Fin ρ.p →₀ ℕ) → ℕ → ℂ := fun q m => a q (ρ.lam m, lp m)
  let EventuallyRingHom := Af.filter (fun q => ∀ᶠ m in IrreducibleChartCriterion, α q m ≠ 0)
  have h_loc_15843 : ∀ᶠ m in IrreducibleChartCriterion, ∀ q ∈ EventuallyRingHom, α q m ≠ 0 :=
    (Filter.eventually_all_finset EventuallyRingHom).mpr fun q hq => (Finset.mem_filter.mp hq).2
  have hAn : ∀ᶠ m in IrreducibleChartCriterion, ∀ q ∈ Af, q ∉ EventuallyRingHom → α q m = 0 := by
    refine (Filter.eventually_all_finset Af).mpr fun q hq => ?_
    by_cases h : q ∈ EventuallyRingHom
    · exact Filter.Eventually.of_forall fun m h' => absurd h h'
    · have h2 : ¬ ∀ᶠ m in IrreducibleChartCriterion, α q m ≠ 0 := fun h3 => h (Finset.mem_filter.mpr ⟨hq, h3⟩)
      have h4 : ∀ᶠ m in (Filter.hyperfilter ℕ : Ultrafilter ℕ), ¬ (α q m ≠ 0) :=
        Ultrafilter.eventually_not.mpr h2
      exact h4.mono fun m hm _ => not_not.mp hm
  have h_loc_22822 : EventuallyRingHom.Nonempty := by
    by_contra hE
    rw [Finset.not_nonempty_iff_eq_empty] at hE
    have szp_100 : ∀ᶠ m in IrreducibleChartCriterion, ∀ q ∈ Af, α q m = 0 :=
      hAn.mono fun m hm q hq => hm q hq (by rw [hE]; exact Finset.notMem_empty q)
    obtain ⟨m, ⟨⟨h1, h2⟩, h3⟩, h4⟩ := (((h_mem_1067.and hID).and szp_100).and (eventually_nonempty_special_linear hT hB)).exists
    obtain ⟨x, hx⟩ := h4
    obtain ⟨y, hy1, hy2⟩ := ((h1 x hx).2.and_eventually (h2 x hx)).exists
    apply hy1
    rw [hy2]
    refine Finset.sum_eq_zero fun q hq => ?_
    have := h3 q hq
    simp only [α] at this
    rw [this, zero_mul, zero_mul, zero_mul]
  let σ : ℕ → X N ℓ → (Fin (N - s) →₀ ℕ) × (Fin ρ.p →₀ ℕ) → ℝ := fun m x q =>
    ‖α q m‖ * ‖mono (ρ.exists_fixed_tripotent_of_idempotent m x.2) q.2‖
  let constraint_indicator_product : {q // q ∈ EventuallyRingHom} → UltrafilterSpecialization N ℓ := fun i m =>
    (S m).filter (fun x => ∀ q ∈ EventuallyRingHom, σ m x q ≤ σ m x i.1)
  have h_exists_208 : ∀ᶠ m in IrreducibleChartCriterion, ∀ x ∈ S m, ∃ i, x ∈ constraint_indicator_product i m := Filter.Eventually.of_forall fun m x hx => by
    obtain ⟨q0, tan_101, hmax⟩ := Finset.exists_max_image EventuallyRingHom (σ m x) h_loc_22822
    exact ⟨⟨q0, tan_101⟩, Finset.mem_filter.mpr ⟨hx, hmax⟩⟩
  obtain ⟨⟨q0, tan_101⟩, S1, hS1, hB1, h_arg_764⟩ := h_arg_11089 (X N ℓ) T hT S {q // q ∈ EventuallyRingHom} constraint_indicator_product hB h_exists_208
  have h_le_3456 : power_series_evaluation_condition S1 (fun m x => ∀ q ∈ EventuallyRingHom, σ m x q ≤ σ m x q0) :=
    Filter.Eventually.of_forall fun m x hx => (Finset.mem_filter.mp (h_arg_764 m hx)).2
  let h_mem_1450 : Option {q // q ∈ EventuallyRingHom} → UltrafilterSpecialization N ℓ := fun o m => match o with
    | none => (S1 m).filter (fun x => ∀ q ∈ EventuallyRingHom, q.2 ≠ q0.2 →
        σ m x q < Real.exp (-RationalMatrixFamilyBounds T m) * σ m x q0)
    | some i => (S1 m).filter (fun x => i.1.2 ≠ q0.2 ∧
        Real.exp (-RationalMatrixFamilyBounds T m) * σ m x q0 ≤ σ m x i.1)
  have h_exists_80 : ∀ᶠ m in IrreducibleChartCriterion, ∀ x ∈ S1 m, ∃ o, x ∈ h_mem_1450 o m :=
    Filter.Eventually.of_forall fun m x hx => by
      by_cases h : ∃ q ∈ EventuallyRingHom, q.2 ≠ q0.2 ∧ Real.exp (-RationalMatrixFamilyBounds T m) * σ m x q0 ≤ σ m x q
      · obtain ⟨q, hq, h1, h2⟩ := h
        exact ⟨some ⟨q, hq⟩, Finset.mem_filter.mpr ⟨hx, h1, h2⟩⟩
      · refine ⟨none, Finset.mem_filter.mpr ⟨hx, fun q hq h2 => ?_⟩⟩
        by_contra h3
        exact h ⟨q, hq, h2, not_lt.mp h3⟩
  obtain ⟨o, paired_coordinate_locus_1, hS2, submodule_independence, h_arg_10515⟩ := h_arg_11089 (X N ℓ) T hT S1 (Option {q // q ∈ EventuallyRingHom}) h_mem_1450 hB1 h_exists_80
  have hsub : presentation_transform_compatible paired_coordinate_locus_1 S := fun m => (hS2 m).trans (hS1 m)
  cases o with
  | some i =>
    refine ⟨paired_coordinate_locus_1, hsub, submodule_independence, Or.inl ?_⟩
    have hi : power_series_evaluation_condition paired_coordinate_locus_1 (fun m x => i.1.2 ≠ q0.2 ∧ Real.exp (-RationalMatrixFamilyBounds T m) * σ m x q0 ≤ σ m x i.1) :=
      Filter.Eventually.of_forall fun m x hx => (Finset.mem_filter.mp (h_arg_10515 m hx)).2
    have hne2 : i.1.2 ≠ q0.2 := by
      obtain ⟨m, hm⟩ := (eventually_nonempty_special_linear hT submodule_independence).exists
      obtain ⟨x, hx⟩ := hm
      exact (Finset.mem_filter.mp (h_arg_10515 m hx)).2.1
    have hk : exists_integral_lift_of_integer ρ.κ i.1.2 ≠ exists_integral_lift_of_integer ρ.κ q0.2 := fun heq =>
      hne2 (hinj ⟨i.1, (Finset.filter_subset _ Af) i.2, rfl⟩ ⟨q0, (Finset.filter_subset _ Af) tan_101, rfl⟩ heq)
    exact elimination_eventual_bound ρ (α i.1) (α q0) i.1.2 q0.2 hk (h_loc_15843.mono fun m hm => hm _ i.2)
      (h_loc_15843.mono fun m hm => hm _ tan_101)
      (power_series_evaluation_condition_mono (power_series_condition_restrict h_le_3456 hS2) fun m x h => h _ i.2)
      (power_series_evaluation_condition_mono hi fun m x h => h.2)
  | none =>
    have h_loc_18716 : power_series_evaluation_condition paired_coordinate_locus_1 (fun m x => ∀ q ∈ EventuallyRingHom, q.2 ≠ q0.2 →
        σ m x q < Real.exp (-RationalMatrixFamilyBounds T m) * σ m x q0) :=
      Filter.Eventually.of_forall fun m x hx => (Finset.mem_filter.mp (h_arg_10515 m hx)).2
    obtain ⟨η, hη, h_arg_3574⟩ := h_exists_155
    have h_loc_8781 : LaurentChainConditions T paired_coordinate_locus_1 s π A P := ⟨h_loc_8193.1, fun C => power_series_condition_restrict (h_loc_8193.2.1 C) hsub,
      fun j => ⟨(h_loc_8193.2.2 j).1, (h_loc_8193.2.2 j).2.1, (h_loc_8193.2.2 j).2.2.1,
        power_series_condition_restrict (h_loc_8193.2.2 j).2.2.2 hsub⟩⟩
    obtain ⟨TypeARootRelations, h3, finite_module_eq, combined_bound_eq⟩ := equivariant_addition_criterion h_arg_11296 h_arg_11089 h_arg_8027 hT submodule_independence ⟨η, hη, power_series_condition_restrict h_arg_3574 hsub⟩ h_loc_8781
      (power_series_evaluation_condition_mono (power_series_condition_restrict h_mem_1067 hsub) fun m x h => h.1) h_loc_15886 (fun C => power_series_condition_restrict (hA C) hsub) mul_map_div_of_fixed hU
      (power_series_condition_restrict hID hsub) EventuallyRingHom (Finset.filter_subset _ _) q0 tan_101 h_loc_15843 hAn (power_series_condition_restrict h_le_3456 hS2) h_loc_18716
    exact ⟨TypeARootRelations, fun m => (h3 m).trans (hsub m), finite_module_eq, Or.inr combined_bound_eq⟩

end

end AnalyticFieldExtensions_1.F
