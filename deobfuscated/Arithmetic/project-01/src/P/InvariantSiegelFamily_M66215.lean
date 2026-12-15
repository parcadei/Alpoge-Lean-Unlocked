import P.FgAdjoinAndIsTranscendenceBasis_M53587

set_option autoImplicit false

noncomputable section
namespace SiegelGeometry.ValuedEmbeddingAgreement
open Filter Topology MvPolynomial

variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] [Fintype ι]

structure Inv_100 (φ : E → ι → ℂ) : Prop where
  smooth : ContDiff ℂ 1 φ
  scalar_eq_zero_of_tangent_relation : ∀ (z : E) (s : ℂ) (v : E), s • φ z + fderiv ℂ φ z v = 0 → s = 0 ∧ v = 0
  exists_factorial_unit_bound : ∀ (w : E) (a b : ι), ∃ Q, IsForm_1 8 Q ∧ ∀ z, φ ((2 : ℂ) • z - w) a * φ ((2 : ℂ) • z + w) b = Q (φ z)

def point_set_condition {T : Type} (φ : E → ι → ℂ) (p : T → E) (K : ℕ) : Prop :=
  ∀ k ≤ K, ∀ G, IsForm_1 k G → (∀ a, G (φ (p a)) = 0) → ∀ z, G (φ z) = 0

def con_100 (φ : E → ι → ℂ) (q : ℂ × E) : ι → ℂ := q.1 • φ q.2

omit [FiniteDimensional ℂ E] in
theorem Inv_100.exists_affine_section_of_derivation_ne_zero {φ : E → ι → ℂ} (h : Inv_100 φ) (z : E) : ∃ a, φ z a ≠ 0 := by
  by_contra hc
  push Not at hc
  have : φ z = 0 := funext hc
  exact one_ne_zero (h.scalar_eq_zero_of_tangent_relation z 1 0 (by simp [this])).1

omit [FiniteDimensional ℂ E] in
theorem Inv_100.evaluation_of_pole_order_neg_one {φ : E → ι → ℂ} (h : Inv_100 φ) : Differentiable ℂ φ := h.smooth.differentiable one_ne_zero

omit [FiniteDimensional ℂ E] in
theorem Inv_100.cone_strict_derivative_injective {φ : E → ι → ℂ} (h : Inv_100 φ) (q : ℂ × E) (hq : q.1 ≠ 0) :
    ∃ D : (ℂ × E) →L[ℂ] ι → ℂ, HasStrictFDerivAt (con_100 φ) D q ∧ Function.Injective D := by
  have h1 : HasStrictFDerivAt φ (fderiv ℂ φ q.2) q.2 := h.smooth.contDiffAt.hasStrictFDerivAt one_ne_zero
  have h2 := h1.comp q (hasStrictFDerivAt_snd (𝕜 := ℂ) (p := q))
  have h3 := (hasStrictFDerivAt_fst (𝕜 := ℂ) (p := q)).smul h2
  refine ⟨_, h3, (injective_iff_map_eq_zero _).2 fun v wed_100 => ?_⟩
  have hv' : v.1 • φ q.2 + fderiv ℂ φ q.2 (q.1 • v.2) = 0 := by
    rw [map_smul, add_comm]
    simpa using wed_100
  obtain ⟨e1, e2⟩ := h.scalar_eq_zero_of_tangent_relation _ _ _ hv'
  exact Prod.ext e1 ((smul_eq_zero.1 e2).resolve_left hq)

theorem eq_smul_of_cross_mul {x y : ι → ℂ} {a : ι} (ha : y a ≠ 0) (h : ∀ b, y a * x b = y b * x a) :
    x = (x a / y a) • y := by
  ext b
  simp only [Pi.smul_apply, smul_eq_mul]
  field_simp
  linear_combination h b

theorem exists_chart_denominator_outside_prime {κ T : Type} [Fintype κ] {φ φ' : E → ι → ℂ} (h : Inv_100 φ) (h' : Inv_100 φ') {p p' : T → E}
    {k K : ℕ} (hdim : Module.finrank ℂ (ℂ × E) = Module.finrank ℂ (κ → ℂ))
    (hrel : ∀ W : (ι → ℂ) →ₗ[ℂ] Option κ → ℂ, ∃ F : MvPolynomial (Option κ) ℂ, F ≠ 0 ∧ F.IsHomogeneous k ∧
      ∀ z, eval (W (φ z)) F = 0)
    (hk : k ≤ K) (hK : Fintype.card ι * k ≤ K) (hd : point_set_condition φ p K) (hd' : point_set_condition φ' p' K)
    (to_homogeneous_elimination_data : ∀ a, ∃ s : ℂ, s ≠ 0 ∧ φ (p a) = s • φ' (p' a)) :
    ∃ (a : T) (s : ℂ) (ψ : E → ℂ × E), s ≠ 0 ∧ ψ (p a) = (s, p' a) ∧ DifferentiableAt ℂ ψ (p a) ∧
      ∀ᶠ z in 𝓝 (p a), con_100 φ' (ψ z) = φ z := by
  classical
  obtain ⟨D₁, h_le_6526, hi₁⟩ := h.cone_strict_derivative_injective (1, 0) one_ne_zero
  obtain ⟨L, hL⟩ := exists_specialized_breakpoints hi₁
  let e : (ℂ × E) ≃L[ℂ] κ → ℂ := ContinuousLinearEquiv.ofFinrankEq hdim
  let t : (ι → ℂ) →L[ℂ] κ → ℂ := (e : (ℂ × E) →L[ℂ] κ → ℂ).comp L
  let W : ι → (ι → ℂ) →L[ℂ] Option κ → ℂ := fun i =>
    ContinuousLinearMap.pi fun o => o.elim (ContinuousLinearMap.proj i) fun j =>
      (ContinuousLinearMap.proj j).comp t
  have h_mem_119 : ∀ i x, W i x none = x i := fun _ _ => rfl
  have hWs : ∀ i x j, W i x (some j) = t x j := fun _ _ _ => rfl
  obtain ⟨r₁, hr₁, -, -⟩ := exists_differentiable_local_inverse (t.hasStrictFDerivAt.comp (1, 0) h_le_6526)
    (fun u v huv => by
      have : e (L (D₁ u)) = e (L (D₁ v)) := huv
      rw [hL, hL] at this
      exact e.injective this) hdim
  have stable_subspace_of_commuting_span : ∀ i, ∃ (l : ℕ) (Q : MvPolynomial (Option κ) ℂ), l ≤ k ∧ Q.IsHomogeneous l ∧
      (∀ z, eval (W i (φ z)) Q = 0) ∧ ∃ z, eval (W i (φ z)) (pderiv none Q) ≠ 0 := by
    intro i
    obtain ⟨F, hF0, hF, h_loc_15202⟩ := hrel (W i)
    refine homogeneous_nonvanishing_criterion (fun z => W i (φ z)) (fun l P hP h0 wed_100 => ?_) k F hF0 hF h_loc_15202
    refine polynomial_zero_of_local_lifts h0 (hr₁.mono fun u hu => ⟨W i (con_100 φ (r₁ u)), hu, ?_⟩)
    rw [con_100, map_smul, aeval_rat_mul_of_int_homogeneous hP, wed_100, mul_zero]
  choose l Q hl hQ h_loc_18077 h_loc_10099 using stable_subspace_of_commuting_span
  have complex_function_pairing : IsForm_1 (∑ i, (l i - 1)) fun x => ∏ i, eval (W i x) (pderiv none (Q i)) :=
    IsForm_1.witt_filtration_finset_prod Finset.univ fun i => is_form_of_homogeneous_eval_comp (hQ i).pderiv (W i : (ι → ℂ) →ₗ[ℂ] Option κ → ℂ)
  have hsum : ∑ i, (l i - 1) ≤ K := by
    refine le_trans ?_ hK
    have := Finset.sum_le_card_nsmul Finset.univ (fun i => l i - 1) k fun i _ => (Nat.sub_le _ _).trans (hl i)
    simpa using this
  obtain ⟨z₁, hz₁⟩ := exists_product_ne_zero Finset.univ (fun i z => eval (W i (φ z)) (pderiv none (Q i)))
    (fun i => by
      have := (differentiable_mv_polynomial_eval (pderiv none (Q i))).comp ((W i).differentiable.comp h.evaluation_of_pole_order_neg_one)
      exact this) h_loc_10099
  obtain ⟨a, ha⟩ : ∃ a, ∏ i, eval (W i (φ (p a))) (pderiv none (Q i)) ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hz₁ (hd _ hsum _ complex_function_pairing hc z₁)
  have ha' : ∀ i, eval (W i (φ (p a))) (pderiv none (Q i)) ≠ 0 := fun i =>
    Finset.prod_ne_zero_iff.1 ha i (Finset.mem_univ i)
  have h_loc_6778 : ∀ i (q : ℂ × E), eval (W i (con_100 φ' q)) (Q i) = 0 := by
    intro i q
    have hf := is_form_of_homogeneous_eval_comp (hQ i) (W i : (ι → ℂ) →ₗ[ℂ] Option κ → ℂ)
    have := hd' _ ((hl i).trans hk) _ hf (fun c => by
      obtain ⟨s, hs, eval_sum_smul_basis⟩ := to_homogeneous_elimination_data c
      have h1 := h_loc_18077 i (p c)
      rw [eval_sum_smul_basis, map_smul, aeval_rat_mul_of_int_homogeneous (hQ i)] at h1
      exact (mul_eq_zero.1 h1).resolve_left (pow_ne_zero _ hs)) q.2
    rw [con_100, map_smul, aeval_rat_mul_of_int_homogeneous (hQ i)]
    exact mul_eq_zero_of_right _ this
  obtain ⟨s, hs, eval_sum_smul_basis⟩ := to_homogeneous_elimination_data a
  have hx : con_100 φ' (s, p' a) = φ (p a) := eval_sum_smul_basis.symm
  have hG : ∀ i, HasStrictFDerivAt (fun x => eval (W i x) (Q i))
      ((polynomial_differential (Q i) (W i (φ (p a)))).comp (W i)) (φ (p a)) := fun i =>
    (has_strict_fderiv_at_eval (Q i) _).comp _ (W i).hasStrictFDerivAt
  have exists_det_difference_representation : ∀ v, t v = 0 → (∀ i, polynomial_differential (Q i) (W i (φ (p a))) (W i v) = 0) → v = 0 := by
    intro v wed_100 hq
    ext i
    have := hq i
    rw [directional_derivative_eq_sum_2, Fintype.sum_option] at this
    simp only [hWs, wed_100, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero, h_mem_119] at this
    exact (mul_eq_zero.1 this).resolve_left (ha' i)
  have hΨ := (t.hasStrictFDerivAt (x := φ (p a))).prodMk (hasStrictFDerivAt_pi.2 hG)
  obtain ⟨U, hU, hinj⟩ := locally_injective_of_injective_strict_deriv hΨ ((injective_iff_map_eq_zero _).2 fun v wed_100 =>
    exists_det_difference_representation v (congrArg Prod.fst wed_100) fun i => congrFun (congrArg Prod.snd wed_100) i)
  obtain ⟨D', hD', hi'⟩ := h'.cone_strict_derivative_injective (s, p' a) hs
  have h_inj_67 : Function.Injective (t.comp D') := by
    refine (injective_iff_map_eq_zero _).2 fun v wed_100 => ?_
    refine (injective_iff_map_eq_zero _).1 hi' v (exists_det_difference_representation _ wed_100 fun i => ?_)
    have h1 : HasFDerivAt (fun x => eval (W i x) (Q i)) ((polynomial_differential (Q i) (W i (φ (p a)))).comp (W i))
        (con_100 φ' (s, p' a)) := by rw [hx]; exact (hG i).hasFDerivAt
    have h2 := h1.comp (s, p' a) hD'.hasFDerivAt
    have h3 : ((fun x => eval (W i x) (Q i)) ∘ con_100 φ') = fun _ => 0 := by
      funext q
      rw [Function.comp_apply]
      exact h_loc_6778 i q
    rw [h3] at h2
    exact (ContinuousLinearMap.ext_iff.1 (h2.unique (hasFDerivAt_const (0 : ℂ) _)) v)
  obtain ⟨r, hr, hr0, hrd⟩ := exists_differentiable_local_inverse (t.hasStrictFDerivAt.comp (s, p' a) hD') h_inj_67 hdim
  simp only [hx] at hr hr0 hrd
  have h_diff_30 : DifferentiableAt ℂ (fun z => t (φ z)) (p a) := t.differentiableAt.comp _ (h.evaluation_of_pole_order_neg_one _)
  have hψ : DifferentiableAt ℂ (fun z => r (t (φ z))) (p a) := hrd.comp (p a) h_diff_30
  refine ⟨a, s, fun z => r (t (φ z)), hs, hr0, hψ, ?_⟩
  have e1 : ∀ᶠ z in 𝓝 (p a), φ z ∈ U := (h.evaluation_of_pole_order_neg_one _).continuousAt.eventually hU
  have e2 : ∀ᶠ z in 𝓝 (p a), con_100 φ' (r (t (φ z))) ∈ U := by
    have c1 : Tendsto (fun z => r (t (φ z))) (𝓝 (p a)) (𝓝 (s, p' a)) := hr0 ▸ hψ.continuousAt
    have c2 : Tendsto (con_100 φ') (𝓝 (s, p' a)) (𝓝 (φ (p a))) := hx ▸ hD'.continuousAt
    exact (c2.comp c1).eventually hU
  filter_upwards [e1, e2, h_diff_30.continuousAt.eventually hr] with z h1 h2 h3
  refine hinj h2 h1 (Prod.ext h3 (funext fun i => ?_))
  exact (h_loc_6778 i _).trans (h_loc_18077 i z).symm

theorem lin_103 {κ T : Type} [Fintype κ] [AddCommGroup T] {φ φ' : E → ι → ℂ} (h : Inv_100 φ) (h' : Inv_100 φ')
    (p p' : T →+ E) {k K : ℕ} (hdim : Module.finrank ℂ (ℂ × E) = Module.finrank ℂ (κ → ℂ))
    (hrel : ∀ W : (ι → ℂ) →ₗ[ℂ] Option κ → ℂ, ∃ F : MvPolynomial (Option κ) ℂ, F ≠ 0 ∧ F.IsHomogeneous k ∧
      ∀ z, eval (W (φ z)) F = 0)
    (hk : k ≤ K) (hK : Fintype.card ι * k ≤ K) (h_lt_382 : 16 ≤ K) (hd : point_set_condition φ p K) (hd' : point_set_condition φ' p' K)
    (to_homogeneous_elimination_data : ∀ a, ∃ s : ℂ, s ≠ 0 ∧ φ (p a) = s • φ' (p' a)) :
    ∃ (R : E →L[ℂ] E) (b : E), ∀ z, ∃ s : ℂ, s ≠ 0 ∧ φ' (R z + b) = s • φ z := by
  obtain ⟨a, s, ψ, hs, h_ne_zero_999, h_diff_43, hψ⟩ := exists_chart_denominator_outside_prime h h' hdim hrel hk hK hd hd' to_homogeneous_elimination_data
  obtain ⟨b₀, hb₀⟩ := h.exists_affine_section_of_derivation_ne_zero ((2 : ℂ) • p a + p a)
  obtain ⟨b₁, hb₁⟩ := h'.exists_affine_section_of_derivation_ne_zero ((2 : ℂ) • p' a + p' a)
  obtain ⟨a₁, ha₁⟩ := h'.exists_affine_section_of_derivation_ne_zero (p' a)
  choose Q hQ complex_auxiliary_function_1 using fun i => h.exists_factorial_unit_bound (p a) i b₀
  choose Q' hQ' h_loc_6183 using fun i => h'.exists_factorial_unit_bound (p' a) i b₁
  have hG : ∀ i j z, Q' i (φ' z) * Q j (φ' z) - Q' j (φ' z) * Q i (φ' z) = 0 := by
    intro i j
    refine hd' 16 h_lt_382 _ (((hQ' i).mul (hQ j)).fg_adjoin_and_is_transcendence_basis ((hQ' j).mul (hQ i))) fun c => ?_
    obtain ⟨u, hu, map_partial_sum⟩ := to_homogeneous_elimination_data c
    obtain ⟨r, -, eval_append_rename_right⟩ := to_homogeneous_elimination_data (c + c - a)
    rw [map_sub, map_add, map_sub, map_add, ← two_smul ℂ, ← two_smul ℂ] at eval_append_rename_right
    have hi := complex_auxiliary_function_1 i (p c)
    have hj := complex_auxiliary_function_1 j (p c)
    rw [map_partial_sum, (hQ i).form_apply_smul, eval_append_rename_right] at hi
    rw [map_partial_sum, (hQ j).form_apply_smul, eval_append_rename_right] at hj
    simp only [Pi.smul_apply, smul_eq_mul] at hi hj
    refine mul_left_cancel₀ (pow_ne_zero 8 hu) ?_
    show u ^ 8 * (Q' i (φ' (p' c)) * Q j (φ' (p' c)) - Q' j (φ' (p' c)) * Q i (φ' (p' c))) = _
    rw [← h_loc_6183 i, ← h_loc_6183 j]
    linear_combination
      (φ' ((2 : ℂ) • p' c - p' a) j * φ' ((2 : ℂ) • p' c + p' a) b₁) * hi -
        (φ' ((2 : ℂ) • p' c - p' a) i * φ' ((2 : ℂ) • p' c + p' a) b₁) * hj
  have hc := h.evaluation_of_pole_order_neg_one.continuous
  have hc' := h'.evaluation_of_pole_order_neg_one.continuous
  have hx : s • φ' (p' a) = φ (p a) := by
    have := hψ.self_of_nhds
    rwa [h_ne_zero_999] at this
  have t0 : Tendsto ψ (𝓝 (p a)) (𝓝 (s, p' a)) := h_ne_zero_999 ▸ h_diff_43.continuousAt
  have t1 : Tendsto (fun z => (ψ z).2) (𝓝 (p a)) (𝓝 (p' a)) := (continuous_snd.tendsto _).comp t0
  have homogeneous_span_bound_of_nullstellensatz : ∀ w : E, (2 : ℂ) • w - w = w := fun w => by rw [two_smul, add_sub_cancel_right]
  have t2 : Tendsto (fun z => (2 : ℂ) • z - p a) (𝓝 (p a)) (𝓝 (p a)) := by
    have : Continuous fun z : E => (2 : ℂ) • z - p a := by fun_prop
    simpa only [homogeneous_span_bound_of_nullstellensatz] using this.tendsto (p a)
  have matrix_submodule_bound_combined : Tendsto (fun z => (2 : ℂ) • (ψ z).2 - p' a) (𝓝 (p a)) (𝓝 (p' a)) := by
    simpa only [homogeneous_span_bound_of_nullstellensatz] using (t1.const_smul (2 : ℂ)).sub_const (p' a)
  have integral_base_of_positive_level : Tendsto (fun z => φ' ((2 : ℂ) • (ψ z).2 - p' a) a₁) (𝓝 (p a)) (𝓝 (φ' (p' a) a₁)) :=
    (((continuous_apply a₁).comp hc').tendsto _).comp matrix_submodule_bound_combined
  have valuation_of_lie_reduction_1 : Tendsto (fun z => φ ((2 : ℂ) • z - p a) a₁ / φ' ((2 : ℂ) • (ψ z).2 - p' a) a₁) (𝓝 (p a)) (𝓝 s) := by
    have := ((((continuous_apply a₁).comp hc).tendsto _).comp t2).div integral_base_of_positive_level ha₁
    convert this using 2
    · rfl
    · simp only [Function.comp, ← hx, Pi.smul_apply, smul_eq_mul]
      field_simp
  have n0 : ∀ᶠ z in 𝓝 (p a), φ ((2 : ℂ) • z + p a) b₀ ≠ 0 := by
    have : Continuous fun z : E => φ ((2 : ℂ) • z + p a) b₀ := by fun_prop
    exact this.continuousAt.eventually_ne hb₀
  have n1 : ∀ᶠ z in 𝓝 (p a), φ' ((2 : ℂ) • (ψ z).2 + p' a) b₁ ≠ 0 := by
    have : Continuous fun z : E => φ' ((2 : ℂ) • z + p' a) b₁ := by fun_prop
    exact t1.eventually (this.continuousAt.eventually_ne hb₁)
  obtain ⟨D', hD', hi'⟩ := h'.cone_strict_derivative_injective (s, p' a) hs
  obtain ⟨U, hU, hinj⟩ := locally_injective_of_injective_strict_deriv hD' hi'
  have h_loc_1644 : ∀ᶠ z in 𝓝 (p a), (ψ ((2 : ℂ) • z - p a)).2 = (2 : ℂ) • (ψ z).2 - p' a := by
    filter_upwards [hψ, t2.eventually hψ, n0, n1, integral_base_of_positive_level.eventually_ne ha₁, (t0.comp t2).eventually hU,
      (valuation_of_lie_reduction_1.prodMk_nhds matrix_submodule_bound_combined).eventually hU] with z e1 e2 m0 m1 dot_product_singleton_words u1 mem_subfield_of_algebraic_sequence
    refine congrArg Prod.snd (hinj u1 mem_subfield_of_algebraic_sequence (e2.trans (eq_smul_of_cross_mul dot_product_singleton_words fun j => ?_)))
    have g := hG a₁ j (ψ z).2
    rw [← h_loc_6183 a₁, ← h_loc_6183 j] at g
    have hi := complex_auxiliary_function_1 a₁ z
    have hj := complex_auxiliary_function_1 j z
    rw [← e1, con_100, (hQ _).form_apply_smul] at hi hj
    refine mul_left_cancel₀ (mul_ne_zero m0 m1) ?_
    linear_combination (ψ z).1 ^ 8 * g +
      (φ' ((2 : ℂ) • (ψ z).2 - p' a) a₁ * φ' ((2 : ℂ) • (ψ z).2 + p' a) b₁) * hj -
      (φ' ((2 : ℂ) • (ψ z).2 - p' a) j * φ' ((2 : ℂ) • (ψ z).2 + p' a) b₁) * hi
  have tr : Tendsto (fun u : E => p a + u) (𝓝 0) (𝓝 (p a)) := by
    simpa using (continuous_const_add (p a)).tendsto (0 : E)
  have has_matrix_derivative_at_ratio : DifferentiableAt ℂ (fun u : E => (ψ (p a + u)).2 - p' a) 0 := by
    have h1 : DifferentiableAt ℂ ψ (p a + 0) := by rwa [add_zero]
    exact ((h1.comp (0 : E) (differentiableAt_id.const_add (p a))).snd).sub_const _
  have coefficient_linear_map_3 := eventually_linear_of_doubling has_matrix_derivative_at_ratio.hasFDerivAt (by simp [h_ne_zero_999]) ((tr.eventually h_loc_1644).mono fun u hu => by
    have e : (2 : ℂ) • (p a + u) - p a = p a + (2 : ℂ) • u := by rw [smul_add, two_smul]; abel
    rw [e] at hu
    show (ψ (p a + (2 : ℂ) • u)).2 - p' a = (2 : ℂ) • ((ψ (p a + u)).2 - p' a)
    rw [hu, smul_sub, two_smul ℂ (p' a)]; abel)
  set R := fderiv ℂ (fun u : E => (ψ (p a + u)).2 - p' a) 0
  have stable_subspace_of_commuting_span : ∀ i j u, φ (p a + u) i * φ' (R u + p' a) j - φ (p a + u) j * φ' (R u + p' a) i = 0 := by
    intro i j
    have d1 := h.evaluation_of_pole_order_neg_one
    have d2 := h'.evaluation_of_pole_order_neg_one
    refine eq_zero_of_eventually_zero (a := 0) (by fun_prop) ?_
    filter_upwards [coefficient_linear_map_3, tr.eventually hψ] with u e1 e2
    rw [← e1, sub_add_cancel, ← e2, con_100]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  refine ⟨R, p' a - R (p a), fun z => ?_⟩
  obtain ⟨i, hi⟩ := h.exists_affine_section_of_derivation_ne_zero z
  obtain ⟨j, hj⟩ := h'.exists_affine_section_of_derivation_ne_zero (R z + (p' a - R (p a)))
  have projection_intertwines_matrix : φ' (R z + (p' a - R (p a))) = (φ' (R z + (p' a - R (p a))) i / φ z i) • φ z := by
    refine eq_smul_of_cross_mul hi fun c => ?_
    have := stable_subspace_of_commuting_span i c (z - p a)
    rw [add_sub_cancel, map_sub, show R z - R (p a) + p' a = R z + (p' a - R (p a)) by abel] at this
    exact sub_eq_zero.1 this
  refine ⟨_, fun h0 => hj ?_, projection_intertwines_matrix⟩
  rw [projection_intertwines_matrix, h0, zero_smul, Pi.zero_apply]

end SiegelGeometry.ValuedEmbeddingAgreement
