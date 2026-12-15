import P.OrthogonalMatrixSplitting_M54230
import P.EtaleSolutionProductRatio_M66869
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.analytic_matrix_data.HolomorphicBallBounds
open Complex Filter Topology Metric Set
variable {E F ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
theorem prime_power_modulus_comparison {g : E → ℂ} {q v : E} {r l ε C : ℝ} (analytic_at_of_local_condition : l < 0) (d : DifferentiableOn ℂ g (ball q (Real.exp 1 * r)))
    (b : ∀ x ∈ ball q (Real.exp 1 * r), ‖g x‖ ≤ C) (a : ∀ x ∈ ball q (Real.exp l * r), ‖g x‖ ≤ ε) (m : ‖v‖ < r) :
    ‖g (q + v)‖ ≤ ε ^ (1 - (0 - l) / (1 - l)) * C ^ ((0 - l) / (1 - l)) := by
  have k : ∀ (z : ℂ) (t : ℝ), z.re ≤ t → q + exp z • v ∈ ball q (Real.exp t * r) := fun z t h => by
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, norm_exp]
    exact mul_lt_mul' (Real.exp_le_exp.2 h) m (norm_nonneg _) (Real.exp_pos _)
  have := HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip' (f := fun z => g (q + exp z • v)) (z := 0)
    (analytic_at_of_local_condition.trans one_pos) ⟨analytic_at_of_local_condition.le, zero_le_one⟩ (DifferentiableOn.diffContOnCl (d.comp (by fun_prop) fun z h =>
      k z 1 (closure_minimal (t := {z : ℂ | z.re ≤ 1}) (fun _ h => h.2.le) (isClosed_le continuous_re continuous_const) h)))
    ⟨C, forall_mem_image.2 fun z h => b _ (k z 1 h.2)⟩ (fun z h => a _ (k z l (le_of_eq h))) fun z h => b _ (k z 1 (le_of_eq h))
  rwa [exp_zero, one_smul] at this
theorem uniform_limit_local_bound : locally_uniform_convergence_of_uniform_on_nhd := by
  intro N ι 𝓕 S F f C o c a h p hp O hO t
  have k := c.subset_of_closure_inter_subset (u := {x | ∃ O ∈ 𝓝 x, TendstoUniformlyOn F f 𝓕 O})
    (isOpen_iff_mem_nhds.2 fun x ⟨O, m, t⟩ => (eventually_mem_nhds_iff.2 m).mono fun y m => ⟨O, m, t⟩) ⟨p, hp, O, hO, t⟩
    fun x ⟨m, hx⟩ => ?_
  · exact fun u hu x hx => (k hx).imp fun O m => ⟨nhdsWithin_le_nhds m.1, m.2 u hu⟩
  obtain ⟨R, local_pair_relation, s⟩ := Metric.mem_nhds_iff.1 (inter_mem (o.mem_nhds hx)
    ((a x hx).continuousAt.norm.eventually_lt_const (lt_add_one _)))
  obtain ⟨r, tendsto_inv_pow_at_top_zero, e⟩ : ∃ r, 0 < r ∧ Real.exp 1 * r + r = R := ⟨R / (Real.exp 1 + 1), by positivity, by field_simp⟩
  obtain ⟨q, ⟨O, m, t⟩, d⟩ := Metric.mem_closure_iff.1 m r tendsto_inv_pow_at_top_zero
  replace s := (ball_subset_ball' (x := q) (ε₁ := Real.exp 1 * r) (by rw [dist_comm]; linarith)).trans s
  obtain ⟨δ, δ0, s'⟩ := Metric.mem_nhds_iff.1 m
  obtain ⟨l, analytic_at_of_local_condition, l1⟩ := ((eventually_lt_atBot 0).and ((Real.tendsto_exp_atBot.mul_const r).eventually_lt_const
    (by rwa [zero_mul] : _ < δ))).exists
  refine ⟨ball q r, isOpen_ball.mem_nhds d, Metric.tendstoUniformlyOn_iff.2 fun ε ε0 => ?_⟩
  have p0 : 0 < 1 - (0 - l) / (1 - l) := sub_pos.2 ((div_lt_one (by linarith)).2 (by linarith))
  obtain ⟨η, h_le_2666, eta_pos⟩ := ((((Real.continuousAt_rpow_const 0 _ (Or.inr p0.le)).tendsto.mul_const
    ((‖f x‖ + 1 + C) ^ ((0 - l) / (1 - l)))).eventually_lt_const (by rwa [Real.zero_rpow p0.ne', zero_mul] : _ < ε)).filter_mono
      nhdsWithin_le_nhds |>.and (eventually_mem_nhdsWithin (s := Ioi 0))).exists
  filter_upwards [h, Metric.tendstoUniformlyOn_iff.1 t η eta_pos] with i h1 h2 y hy
  have := prime_power_modulus_comparison (g := f - F i) analytic_at_of_local_condition ((a.sub h1.1).differentiableOn.mono fun _ m => (s m).1)
    (fun z m => (norm_sub_le _ _).trans (add_le_add (s m).2.le (h1.2 z (s m).1)))
    (fun z m => ((dist_eq_norm (f z) _).symm.trans_lt (h2 z (s' (ball_subset_ball l1.le m)))).le) (mem_ball_iff_norm.1 hy)
  rw [add_sub_cancel] at this
  exact (dist_eq_norm _ _).trans_lt (this.trans_lt h_le_2666)

def EventuallyRingHom (f : E → E) (B : Set E) : Prop := ∀ x ∈ B, ∀ y ∈ B, ‖f x - f y - (x - y)‖ ≤ 2⁻¹ * ‖x - y‖
variable {f : E → E} {B : Set E} {q y : E} {η : ℝ} {𝓕 : Filter ι}
omit [NormedSpace ℂ E] in
theorem EventuallyRingHom.inj (h : EventuallyRingHom f B) : InjOn f B := fun x m y m' e => by
  have := h x m y m'
  rw [e, sub_self, zero_sub, norm_neg] at this
  exact sub_eq_zero.1 (norm_le_zero_iff.1 (by linarith))
theorem commuting_span_involution_bound {O : Set E} {Φ' : ι → E → F} {Φ : E → F} (h : IterateGrowthBounds 𝓕 O Φ' Φ) (m : O ∈ 𝓝 q) {g : ι × E → E}
    (t : Tendsto g (𝓕 ×ˢ 𝓝 q) (𝓝 q)) : Tendsto (fun a => Φ' a.1 (g a)) (𝓕 ×ˢ 𝓝 q) (𝓝 (Φ q)) :=
  TendstoUniformlyOn.tendsto_comp (F := fun a : ι × E => Φ' a.1) (fun u hu => tendsto_fst.eventually (h.2.2 u hu))
    (h.1 q (mem_of_mem_nhds m)).continuousAt.continuousWithinAt (by rwa [nhdsWithin_eq_nhds.2 m])
theorem exists_ball_eventually_regular {O : Set E} (m : O ∈ 𝓝 q) (d : HasStrictFDerivAt f (ContinuousLinearMap.id ℂ E) q) :
    ∃ ρ > 0, ball q ρ ⊆ O ∧ ∀ f', IterateGrowthBounds 𝓕 O f' f → ∀ᶠ i in 𝓕, EventuallyRingHom (f' i) (ball q ρ) := by
  obtain ⟨s, hs, a⟩ := d.approximates_deriv_on_nhds (c := 4⁻¹) (Or.inr (by norm_num))
  obtain ⟨R, local_pair_relation, b⟩ := Metric.mem_nhds_iff.1 (inter_mem m hs)
  obtain ⟨ρ, rfl⟩ : ∃ ρ, R = 3 * ρ := ⟨R / 3, by ring⟩
  have family_projection_1 : 0 < ρ := by linarith
  have evr_100 := (ball_subset_ball (x := q) (show ρ ≤ _ by linarith)).trans b
  refine ⟨ρ, family_projection_1, fun _ m => (evr_100 m).1, fun f' h => ?_⟩
  filter_upwards [h.2.1, Metric.tendstoUniformlyOn_iff.1 h.2.2 (ρ / 4) (by linarith)] with i h1 h2 x hx y hy
  have blm_100 := (ball_subset_ball' (x := y) (ε₁ := 2 * ρ) (by linarith [mem_ball.1 hy])).trans b
  have := dist_le_div_mul_dist_of_mapsTo_ball (f := f - f' i) (R₂ := ρ / 4 + ρ / 4) (z := x)
    ((h.1.sub h1).differentiableOn.mono fun _ m => (blm_100 m).1) (fun z m => mem_closedBall_iff_norm.2 ((norm_sub_le _ _).trans
      (add_le_add (dist_eq_norm (f z) _ ▸ h2 z (blm_100 m).1).le (dist_eq_norm (f y) _ ▸ h2 y (evr_100 hy).1).le)))
    (mem_ball.2 (by linarith [mem_ball.1 hx, mem_ball.1 hy, dist_triangle_right x y q]))
  rw [dist_eq_norm, dist_eq_norm, show (ρ / 4 + ρ / 4) / (2 * ρ) = 4⁻¹ by field_simp; ring] at this
  have h3 : ‖f x - f y - (x - y)‖ ≤ 4⁻¹ * ‖x - y‖ := a x (evr_100 hx).2 y (evr_100 hy).2
  rw [show f' i x - f' i y - (x - y) = f x - f y - (x - y) - ((f - f' i) x - (f - f' i) y) by simp only [Pi.sub_apply]; abel]
  linarith [norm_sub_le (f x - f y - (x - y)) ((f - f' i) x - (f - f' i) y)]
variable [FiniteDimensional ℂ E]
theorem EventuallyRingHom.exists_column_choice_for_det_product (h : EventuallyRingHom f B) (eta_pos : 0 ≤ η) (s : closedBall q η ⊆ B) (m : dist y (f q) ≤ 2⁻¹ * η) :
    Function.invFunOn f B y ∈ closedBall q η ∧ f (Function.invFunOn f B y) = y := by
  have := FiniteDimensional.complete ℂ E
  obtain ⟨z, hz, rfl⟩ := ApproximatesLinearOn.surjOn_closedBall_of_nonlinearRightInverse (f' := ContinuousLinearMap.id ℂ E)
    (c := 2⁻¹) h ⟨id, 1, fun _ => (one_mul _).ge, fun _ => rfl⟩ eta_pos s (show y ∈ _ from m.trans_eq (by norm_num))
  rw [h.inj.leftInvOn_invFunOn (s hz)]
  exact ⟨hz, rfl⟩
theorem EventuallyRingHom.abs_val_form_le (h : EventuallyRingHom f B) (m : B ∈ 𝓝 q) (d : DifferentiableAt ℂ f q) : DifferentiableAt ℂ (Function.invFunOn f B) (f q) := by
  have m0 := mem_of_mem_nhds m
  have e := h.inj.leftInvOn_invFunOn m0
  obtain ⟨η, eta_pos, s⟩ := nhds_basis_closedBall.mem_iff.1 m
  have k : ∀ ε > 0, ∀ᶠ y in 𝓝 (f q), Function.invFunOn f B y ∈ closedBall q (min ε η) ∧ f (Function.invFunOn f B y) = y :=
    fun ε ε0 => mem_of_superset (closedBall_mem_nhds _ (by positivity : 0 < 2⁻¹ * min ε η)) fun y hy =>
      h.exists_column_choice_for_det_product (by positivity) ((closedBall_subset_closedBall (min_le_right _ _)).trans s) hy
  have l := (d.hasFDerivAt.sub (hasFDerivAt_id q)).le_of_lip' (C := 2⁻¹) (by norm_num) (mem_of_superset m fun x hx =>
    (congrArg norm (sub_sub_sub_comm _ _ _ _)).trans_le (h x hx q m0))
  have i : Function.Injective (fderiv ℂ f q).toLinearMap := (injective_iff_map_eq_zero _).2 fun v (z : fderiv ℂ f q v = 0) => by
    have := ContinuousLinearMap.le_of_opNorm_le _ l v
    rw [ContinuousLinearMap.sub_apply, z, zero_sub, norm_neg, ContinuousLinearMap.id_apply] at this
    exact norm_le_zero_iff.1 (by linarith)
  exact (HasFDerivAt.of_local_left_inverse (f' := (LinearEquiv.ofInjectiveEndo _ i).toContinuousLinearEquiv)
    (nhds_basis_closedBall.tendsto_right_iff.2 fun ε ε0 => (k ε ε0).mono fun y hy =>
      e.symm ▸ closedBall_subset_closedBall (min_le_left _ _) hy.1) (e.symm ▸ d.hasFDerivAt)
    ((k 1 one_pos).mono fun _ => And.right)).differentiableAt
open MvPolynomial in
theorem exists_continuous_polynomial_divided_difference {n : ℕ} (P : MvPolynomial (Option (Fin n)) ℂ) : ∃ Δ : ℂ × ℂ × (Fin n → ℂ) → ℂ, Continuous Δ ∧ ∀ u w,
    Δ (u, u, w) = eval (fun b => b.elim u w) (pderiv none P) ∧
      ∀ v, (u - v) * Δ (u, v, w) = eval (fun b => b.elim u w) P - eval (fun b => b.elim v w) P := by
  induction P using MvPolynomial.induction_on with
  | C c => exact ⟨0, continuous_zero, fun u w => by simp⟩
  | add p q a b =>
    obtain ⟨⟨A, a, a'⟩, B, b, b'⟩ := And.intro a b
    exact ⟨A + B, a.add b, fun u w => ⟨by simp [(a' u w).1, (b' u w).1], fun v => by
      simp only [Pi.add_apply, map_add]
      linear_combination (a' u w).2 v + (b' u w).2 v⟩⟩
  | mul_X p b a =>
    obtain ⟨A, a, a'⟩ := a
    rcases b with _ | k
    · refine ⟨fun z => A z * z.1 + eval (fun b => b.elim z.2.1 z.2.2) p, (a.mul continuous_fst).add
        ((continuous_eval p).comp (continuous_pi ?_)), fun u w => ⟨by
          simp only [pderiv_mul, map_add, map_mul, eval_X, pderiv_X_self, (a' u w).1, Option.elim_none, mul_one], fun v => by
          simp only [map_mul, eval_X, Option.elim_none]
          linear_combination u * (a' u w).2 v⟩⟩
      rintro (_ | k)
      exacts [continuous_snd.fst, (continuous_apply k).comp continuous_snd.snd]
    · exact ⟨fun z => A z * z.2.2 k, by fun_prop, fun u w => ⟨by
        simp only [pderiv_mul, map_mul, eval_X, pderiv_X_of_ne (Option.some_ne_none k), (a' u w).1, Option.elim_some, mul_zero,
          add_zero], fun v => by
        simp only [map_mul, eval_X, Option.elim_some]
        linear_combination w k * (a' u w).2 v⟩⟩

theorem exists_invertible_matrix_of_embeddings : analytic_polynomial_extension_property_1 := by
  intro E ι _ _ _ n 𝓕 a O hO Φ Φ' hn inj h1
  have := FiniteDimensional.complete ℂ E
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : (Fin n → ℂ) ≃L[ℂ] E, ∀ v, Λ (fderiv ℂ Φ a v) = v :=
    ⟨(LinearMap.linearEquivOfInjective (fderiv ℂ Φ a).toLinearMap inj (by simpa using hn)).symm.toContinuousLinearEquiv,
      (LinearMap.linearEquivOfInjective (fderiv ℂ Φ a).toLinearMap inj (by simpa using hn)).symm_apply_apply⟩
  have c1 : ∀ {Φ'}, IterateGrowthBounds 𝓕 O Φ' Φ → IterateGrowthBounds 𝓕 O (fun i => Λ ∘ Φ' i) (Λ ∘ Φ) := fun h => ⟨Λ.toContinuousLinearMap.comp_analyticOnNhd h.1,
    h.2.1.mono fun _ => Λ.toContinuousLinearMap.comp_analyticOnNhd,
    Λ.toContinuousLinearMap.uniformContinuous.comp_tendstoUniformlyOn h.2.2⟩
  obtain ⟨ρ, family_projection_1, s, k⟩ := exists_ball_eventually_regular (𝓕 := 𝓕) (f := Λ ∘ Φ) hO ((Λ.toContinuousLinearMap.hasStrictFDerivAt.comp a
    (h1.1 a (mem_of_mem_nhds hO)).hasStrictFDerivAt).congr_fderiv (ContinuousLinearMap.ext hΛ))
  replace k := k _ (c1 h1)
  refine ⟨⟨_, ball_mem_nhds a family_projection_1, k.mono fun i h => h.inj.of_comp⟩, fun h_arg_899 h2 => ?_⟩
  obtain ⟨ψ, hψ⟩ : ∃ ψ : ι → E → E, ∀ i, ψ i = Function.invFunOn (Λ ∘ Φ' i) (ball a ρ) ∘ Λ ∘ h_arg_899 i := ⟨_, fun _ => rfl⟩
  have s1 := (ball_subset_ball (x := a) (half_le_self family_projection_1.le)).trans s
  have shifted_commutator_sandwich_eq_zero : ∀ ε > 0, ∀ᶠ i in 𝓕, ∀ p ∈ ball a (ρ / 2), ψ i p ∈ closedBall p ε ∧ ψ i p ∈ ball a ρ ∧ Φ' i (ψ i p) = h_arg_899 i p :=
    fun ε ε0 => by
      have eta_pos : 0 < min ε (ρ / 2) := by positivity
      filter_upwards [k, Metric.tendstoUniformlyOn_iff.1 (c1 h1).2.2 _ (half_pos (half_pos eta_pos)),
        Metric.tendstoUniformlyOn_iff.1 (c1 h2).2.2 _ (half_pos (half_pos eta_pos))] with i a1 a2 a3 p m
      have b := closedBall_subset_ball' (x := p) (y := a) (show _ < ρ by linarith [mem_ball.1 m, min_le_right ε (ρ / 2)])
      have := a1.exists_column_choice_for_det_product eta_pos.le b ((dist_triangle_left _ _ _).trans ((add_le_add (a3 p (s1 m)).le (a2 p (s1 m)).le).trans_eq (by ring)))
      rw [hψ]
      exact ⟨closedBall_subset_closedBall (min_le_left _ _) this.1, b this.1, Λ.injective this.2⟩
  have a0 := mem_ball_self (x := a) (half_pos family_projection_1)
  refine ⟨(ψ · a), nhds_basis_closedBall.tendsto_right_iff.2 fun ε ε0 => (shifted_commutator_sandwich_eq_zero ε ε0).mono fun i h => (h a a0).1,
    (shifted_commutator_sandwich_eq_zero 1 one_pos).mono fun i h => (h a a0).2.2, fun r r' r'' P P' r1 r2 exists_injective_matrix_extension co z fr => ?_⟩
  obtain ⟨p, p1, p2⟩ := (fr.and_eventually (ball_mem_nhds a (half_pos family_projection_1))).exists
  have projection_eq_of_bracket_eq_zero := isOpen_ball.mem_nhds p2
  have transpose_mul_form_eq_form_mul := mem_of_superset projection_eq_of_bracket_eq_zero s1
  have t1 : Tendsto (fun z : ι × E => ψ z.1 z.2) (𝓕 ×ˢ 𝓝 p) (𝓝 p) := tendsto_snd.congr_dist
    (nhds_basis_closedBall.tendsto_right_iff.2 fun ε ε0 => ((shifted_commutator_sandwich_eq_zero ε ε0).prod_mk projection_eq_of_bracket_eq_zero).mono fun z h => by
      rw [mem_closedBall, Real.dist_0_eq_abs, abs_dist, dist_comm]
      exact (h.1 _ h.2).1)
  choose Δ d1 d2 using fun m => exists_continuous_polynomial_divided_difference (n := n) (MvPolynomial.monomial m 1)
  have e1 : ∀ Q : MvPolynomial (Option (Fin n)) ℂ, Q.support ⊆ P.support →
      Q = ∑ m ∈ P.support, MvPolynomial.C (Q.coeff m) * MvPolynomial.monomial m 1 := fun Q h => by
    simp only [MvPolynomial.C_mul_monomial, mul_one]
    exact Q.as_sum.trans (Finset.sum_subset h fun m _ n => by rw [MvPolynomial.notMem_support_iff.1 n, map_zero])
  have t2 := (tendsto_finset_sum P.support fun m _ => ((co m).comp tendsto_fst).mul (((d1 m).tendsto _).comp
    ((commuting_span_involution_bound r1 transpose_mul_form_eq_form_mul t1).prodMk_nhds ((commuting_span_involution_bound r2 transpose_mul_form_eq_form_mul tendsto_snd).prodMk_nhds (commuting_span_involution_bound h2 transpose_mul_form_eq_form_mul tendsto_snd))))).eventually_ne (show _ ≠ 0 by
      rw [e1 P le_rfl] at p1
      simpa only [map_sum, MvPolynomial.pderiv_C_mul, map_mul, MvPolynomial.eval_C, fun m u w => (d2 m u w).1] using p1)
  filter_upwards [t2.curry, shifted_commutator_sandwich_eq_zero 1 one_pos, k, z, h1.2.1, h2.2.1, r1.2.1, r2.2.1] with i evr_100 blm_100 def_100 par_102 auxiliary_height_bound polynomial_matrix_data_1 ideal_polynomial_data hlo_149
  have d : ∀ x ∈ ball a (ρ / 2), DifferentiableAt ℂ (r' i ∘ ψ i) x := fun x m => by
    refine (ideal_polynomial_data _ (s (blm_100 x m).2.1)).differentiableAt.comp x ?_
    have := def_100.abs_val_form_le (isOpen_ball.mem_nhds (blm_100 x m).2.1) (Λ.differentiableAt.comp _ (auxiliary_height_bound _ (s (blm_100 x m).2.1)).differentiableAt)
    rw [Function.comp_apply, (blm_100 x m).2.2] at this
    rw [hψ]
    exact this.comp x (Λ.differentiableAt.comp x (polynomial_matrix_data_1 x (s1 m)).differentiableAt)
  refine (analytic_on_complex_ball.Y.cont_diff_at_transition (f := r' i ∘ ψ i) isOpen_ball (fun x m => (d x m).continuousAt.continuousWithinAt) fun x m v =>
    DifferentiableAt.comp (f := fun t : ℂ => x + t • v) (g := r' i ∘ ψ i) 0 (by
      simpa only [zero_smul, add_zero] using d x m) (by fun_prop)).eqOn_of_preconnected_of_eventuallyEq (hlo_149.mono s1)
    (convex_ball _ _).isPreconnected p2 ((evr_100.and projection_eq_of_bracket_eq_zero).mono fun x ⟨n, m⟩ => sub_eq_zero.1 ((mul_eq_zero.1 ?_).resolve_right n)) a0
  have := (par_102 _ (s (blm_100 x m).2.1)).1.trans (par_102 x (s1 m)).2.symm
  rw [(blm_100 x m).2.2, e1 _ (exists_injective_matrix_extension i), ← sub_eq_zero] at this
  refine Eq.trans ?_ this
  simp only [map_sum, map_mul, MvPolynomial.eval_C, ← Finset.sum_sub_distrib, Finset.mul_sum, Function.comp_apply]
  exact Finset.sum_congr rfl fun m _ => by rw [← mul_sub, ← (d2 m _ _).2, mul_left_comm]
end finite_scale_index.analytic_matrix_data.HolomorphicBallBounds
