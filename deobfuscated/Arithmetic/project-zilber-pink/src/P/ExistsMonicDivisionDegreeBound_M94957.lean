import P.ExistsMonicDivisionDegreeBound_M57049

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.analytic_matrix_data.AnalyticDerivatives_3
open Complex Filter Topology
variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {V : ι → E → E} {σ : ℂ ≃+* ℂ} {τ : ι → ι} {p p' : E}
  {F F' G G' : E → ℂ} {x : ι}

theorem diagonal_limit_division_identity (w : List ι) : tendsto_diagonal_of_uniform V (x :: w) F = exists_monic_division_degree_bound V x (tendsto_diagonal_of_uniform V w F) := rfl
theorem iterated_derivative_append (w : List ι) : tendsto_diagonal_of_uniform V (w ++ [x]) F = tendsto_diagonal_of_uniform V w (exists_monic_division_degree_bound V x F) := List.foldr_append
theorem germ_congr_of_eventually_eq (h : F =ᶠ[𝓝 p] G) : exists_monic_division_degree_bound V x F =ᶠ[𝓝 p] exists_monic_division_degree_bound V x G := (h.fderiv (𝕜 := ℂ)).mono fun q e => congrArg (· (V x q)) e
theorem diagonal_limit_congr (h : F =ᶠ[𝓝 p] G) (w : List ι) : tendsto_diagonal_of_uniform V w F =ᶠ[𝓝 p] tendsto_diagonal_of_uniform V w G := by
  induction w with
  | nil => exact h
  | cons x w ih => exact germ_congr_of_eventually_eq ih
theorem constant_division_term_eq_zero (a : ℂ) : exists_monic_division_degree_bound V x (fun _ => a) = 0 := funext fun q => by simp [exists_monic_division_degree_bound]
theorem exists_partial_specialization_lift (h : AnalyticAt ℂ F p) (k : AnalyticAt ℂ G p) : ∀ᶠ q in 𝓝 p, DifferentiableAt ℂ F q ∧ DifferentiableAt ℂ G q :=
  (h.eventually_analyticAt.and k.eventually_analyticAt).mono fun _ a => ⟨a.1.differentiableAt, a.2.differentiableAt⟩
theorem eventually_transform_add_1 (h : AnalyticAt ℂ F p) (k : AnalyticAt ℂ G p) : exists_monic_division_degree_bound V x (F + G) =ᶠ[𝓝 p] exists_monic_division_degree_bound V x F + exists_monic_division_degree_bound V x G :=
  (exists_partial_specialization_lift h k).mono fun q a => congrArg (· (V x q)) (fderiv_add a.1 a.2)
theorem relative_derivation_neg : exists_monic_division_degree_bound V x (-F) = -exists_monic_division_degree_bound V x F := funext fun q => congrArg (· (V x q)) (fderiv_neg (𝕜 := ℂ) (f := F) (x := q))
theorem deriv_mul_eventually (h : AnalyticAt ℂ F p) (k : AnalyticAt ℂ G p) : exists_monic_division_degree_bound V x (F * G) =ᶠ[𝓝 p] F * exists_monic_division_degree_bound V x G + G * exists_monic_division_degree_bound V x F :=
  (exists_partial_specialization_lift h k).mono fun q a => congrArg (· (V x q)) (fderiv_mul a.1 a.2)
theorem eventually_derivative_inv (h : AnalyticAt ℂ F p) (n : F p ≠ 0) : exists_monic_division_degree_bound V x F⁻¹ =ᶠ[𝓝 p] -(F⁻¹ * F⁻¹ * exists_monic_division_degree_bound V x F) := by
  have e := h.continuousAt.eventually_ne n
  have o : F * F⁻¹ =ᶠ[𝓝 p] fun _ => 1 := e.mono fun q a => mul_inv_cancel₀ a
  filter_upwards [e, (deriv_mul_eventually (V := V) (x := x) h (h.inv n)).symm.trans (germ_congr_of_eventually_eq o)] with q a b
  rw [constant_division_term_eq_zero] at b
  have b : F q * exists_monic_division_degree_bound V x F⁻¹ q + (F q)⁻¹ * exists_monic_division_degree_bound V x F q = 0 := b
  show _ = -((F q)⁻¹ * (F q)⁻¹ * exists_monic_division_degree_bound V x F q)
  linear_combination (F q)⁻¹ * b - exists_monic_division_degree_bound V x F⁻¹ q * mul_inv_cancel₀ a
theorem conjugate_function_germs.val (h : conjugate_function_germs V σ τ p p' F F') : σ (F p) = F' p' := h.2.2 []
theorem conjugate_function_germs.congr (h : conjugate_function_germs V σ τ p p' F F') (a : F =ᶠ[𝓝 p] G) (b : F' =ᶠ[𝓝 p'] G') : conjugate_function_germs V σ τ p p' G G' :=
  ⟨h.1.congr a, h.2.1.congr b, fun w => by rw [← (diagonal_limit_congr a w).eq_of_nhds, ← (diagonal_limit_congr b _).eq_of_nhds, h.2.2]⟩

variable [FiniteDimensional ℂ E] (ana_103 : ∀ x p, AnalyticAt ℂ (V x) p)
include ana_103
theorem analytic_at_directional_operator (h : AnalyticAt ℂ F p) : AnalyticAt ℂ (exists_monic_division_degree_bound V x F) p :=
  ((ContinuousLinearMap.id ℂ (E →L[ℂ] ℂ)).analyticAt_bilinear _).comp₂ h.fderiv (ana_103 x p)
theorem analytic_at_iterated_directional_derivative (h : AnalyticAt ℂ F p) (w : List ι) : AnalyticAt ℂ (tendsto_diagonal_of_uniform V w F) p := by
  induction w with
  | nil => exact h
  | cons x w ih => exact analytic_at_directional_operator ana_103 ih
theorem conjugate_function_germs.exists_monic_division_degree_bound (h : conjugate_function_germs V σ τ p p' F F') (x : ι) : conjugate_function_germs V σ τ p p' (exists_monic_division_degree_bound V x F) (exists_monic_division_degree_bound V (τ x) F') :=
  ⟨analytic_at_directional_operator ana_103 h.1, analytic_at_directional_operator ana_103 h.2.1, fun w => by rw [← iterated_derivative_append, ← iterated_derivative_append, h.2.2, List.map_append]; rfl⟩
omit ana_103 in
theorem analytic_germ_compatibility_closure (T : Set ((E → ℂ) × (E → ℂ))) (h : ∀ a ∈ T, AnalyticAt ℂ a.1 p ∧ AnalyticAt ℂ a.2 p' ∧ σ (a.1 p) = a.2 p' ∧
    ∀ x, ∃ b ∈ Subring.closure T, exists_monic_division_degree_bound V x a.1 =ᶠ[𝓝 p] b.1 ∧ exists_monic_division_degree_bound V (τ x) a.2 =ᶠ[𝓝 p'] b.2) :
    ∀ a ∈ Subring.closure T, conjugate_function_germs V σ τ p p' a.1 a.2 := by
  have k : ∀ a ∈ Subring.closure T, AnalyticAt ℂ a.1 p ∧ AnalyticAt ℂ a.2 p' ∧ σ (a.1 p) = a.2 p' ∧
      ∀ x, ∃ b ∈ Subring.closure T, exists_monic_division_degree_bound V x a.1 =ᶠ[𝓝 p] b.1 ∧ exists_monic_division_degree_bound V (τ x) a.2 =ᶠ[𝓝 p'] b.2 := fun a ha => by
    induction ha using Subring.closure_induction with
    | mem a ha => exact h a ha
    | zero => exact ⟨analyticAt_const, analyticAt_const, map_zero σ, fun x =>
        ⟨0, zero_mem _, .of_eq (constant_division_term_eq_zero 0), .of_eq (constant_division_term_eq_zero 0)⟩⟩
    | one => exact ⟨analyticAt_const, analyticAt_const, map_one σ, fun x =>
        ⟨0, zero_mem _, .of_eq (constant_division_term_eq_zero 1), .of_eq (constant_division_term_eq_zero 1)⟩⟩
    | add a b _ _ u v =>
      refine ⟨u.1.add v.1, u.2.1.add v.2.1, (map_add σ _ _).trans (congrArg₂ _ u.2.2.1 v.2.2.1), fun x => ?_⟩
      obtain ⟨c, c0, c1, c2⟩ := u.2.2.2 x
      obtain ⟨d, d0, d1, d2⟩ := v.2.2.2 x
      exact ⟨c + d, add_mem c0 d0, (eventually_transform_add_1 u.1 v.1).trans (c1.add d1), (eventually_transform_add_1 u.2.1 v.2.1).trans (c2.add d2)⟩
    | neg a _ u =>
      refine ⟨u.1.neg, u.2.1.neg, (map_neg σ _).trans (congrArg _ u.2.2.1), fun x => ?_⟩
      obtain ⟨c, c0, c1, c2⟩ := u.2.2.2 x
      exact ⟨-c, neg_mem c0, (EventuallyEq.of_eq relative_derivation_neg).trans c1.neg, (EventuallyEq.of_eq relative_derivation_neg).trans c2.neg⟩
    | mul a b a0 exi_122 u v =>
      refine ⟨u.1.mul v.1, u.2.1.mul v.2.1, (map_mul σ _ _).trans (congrArg₂ _ u.2.2.1 v.2.2.1), fun x => ?_⟩
      obtain ⟨c, c0, c1, c2⟩ := u.2.2.2 x
      obtain ⟨d, d0, d1, d2⟩ := v.2.2.2 x
      exact ⟨a * d + b * c, add_mem (mul_mem a0 d0) (mul_mem exi_122 c0),
        (deriv_mul_eventually u.1 v.1).trans ((EventuallyEq.rfl.mul d1).add (EventuallyEq.rfl.mul c1)),
        (deriv_mul_eventually u.2.1 v.2.1).trans ((EventuallyEq.rfl.mul d2).add (EventuallyEq.rfl.mul c2))⟩
  refine fun a ha => ⟨(k a ha).1, (k a ha).2.1, fun w => ?_⟩
  have : ∃ b ∈ Subring.closure T, tendsto_diagonal_of_uniform V w a.1 =ᶠ[𝓝 p] b.1 ∧ tendsto_diagonal_of_uniform V (w.map τ) a.2 =ᶠ[𝓝 p'] b.2 := by
    induction w with
    | nil => exact ⟨a, ha, .rfl, .rfl⟩
    | cons x w ih =>
      obtain ⟨b, exi_122, evr_100, blm_100⟩ := ih
      obtain ⟨c, c0, c1, c2⟩ := (k b exi_122).2.2.2 x
      exact ⟨c, c0, (germ_congr_of_eventually_eq evr_100).trans c1, (germ_congr_of_eventually_eq blm_100).trans c2⟩
  obtain ⟨b, exi_122, evr_100, blm_100⟩ := this
  rw [evr_100.eq_of_nhds, blm_100.eq_of_nhds, (k b exi_122).2.2.1]
theorem exists_spanning_families_of_power_bound (a : (E → ℂ) × (E → ℂ)) (h1 : AnalyticAt ℂ a.1 p) (h2 : AnalyticAt ℂ a.2 p') (h3 : σ (a.1 p) = a.2 p')
    (h : ∀ x, ∃ b ∈ Subring.closure (insert a {a | conjugate_function_germs V σ τ p p' a.1 a.2}),
      exists_monic_division_degree_bound V x a.1 =ᶠ[𝓝 p] b.1 ∧ exists_monic_division_degree_bound V (τ x) a.2 =ᶠ[𝓝 p'] b.2) :
    ∀ b ∈ Subring.closure (insert a {a | conjugate_function_germs V σ τ p p' a.1 a.2}), conjugate_function_germs V σ τ p p' b.1 b.2 :=
  analytic_germ_compatibility_closure _ (by
    rintro b (rfl | hb)
    · exact ⟨h1, h2, h3, h⟩
    · exact ⟨hb.1, hb.2.1, conjugate_function_germs.val hb, fun x => ⟨(_, _), Subring.subset_closure (Or.inr (conjugate_function_germs.exists_monic_division_degree_bound ana_103 hb x)), .rfl, .rfl⟩⟩)
theorem const (a : ℂ) : ∀ b ∈ Subring.closure (insert ((fun _ => a : E → ℂ), (fun _ => σ a : E → ℂ))
    {a | conjugate_function_germs V σ τ p p' a.1 a.2}), conjugate_function_germs V σ τ p p' b.1 b.2 :=
  exists_spanning_families_of_power_bound ana_103 _ analyticAt_const analyticAt_const rfl fun _ => ⟨0, zero_mem _, .of_eq (constant_division_term_eq_zero _), .of_eq (constant_division_term_eq_zero _)⟩
theorem conjugate_function_germs.exi_104 (h : conjugate_function_germs V σ τ p p' F F') (n : F p ≠ 0) : conjugate_function_germs V σ τ p p' F⁻¹ F'⁻¹ :=
  have n' : F' p' ≠ 0 := conjugate_function_germs.val h ▸ (map_ne_zero σ).2 n
  have m := Subring.subset_closure (Set.mem_insert (F⁻¹, F'⁻¹) {a : (E → ℂ) × (E → ℂ) | conjugate_function_germs V σ τ p p' a.1 a.2})
  exists_spanning_families_of_power_bound ana_103 (F⁻¹, F'⁻¹) (h.1.inv n) (h.2.1.inv n') ((map_inv₀ σ _).trans (congrArg _ (conjugate_function_germs.val h))) (fun x =>
    ⟨-((F⁻¹, F'⁻¹) * (F⁻¹, F'⁻¹) * (_, _)), neg_mem (mul_mem (mul_mem m m) (Subring.subset_closure (Or.inr (conjugate_function_germs.exists_monic_division_degree_bound ana_103 h x)))),
      eventually_derivative_inv h.1 n, eventually_derivative_inv h.2.1 n'⟩) _ m

omit ana_103 in
theorem exists_branched_fibers_and_pullback (h : AnalyticAt ℂ F p) (z : ∀ w : List E, tendsto_diagonal_of_uniform (fun v _ => v) w F p = 0) : F =ᶠ[𝓝 p] 0 := by
  obtain ⟨r, tendsto_inv_pow_at_top_zero, hr⟩ := Metric.eventually_nhds_iff_ball.1 h.eventually_analyticAt
  filter_upwards [Metric.ball_mem_nhds p tendsto_inv_pow_at_top_zero] with q hq
  have l : ∀ t : ℂ, HasDerivAt (fun t : ℂ => p + t • (q - p)) (q - p) t := fun t => by
    simpa using ((hasDerivAt_id t).smul_const (q - p)).const_add p
  have analytic_at_of_local_condition : Tendsto (fun t : ℂ => p + t • (q - p)) (𝓝 0) (𝓝 p) := by simpa using (l 0).continuousAt.tendsto
  have a : AnalyticOnNhd ℂ (fun t : ℂ => F (p + t • (q - p))) (Metric.closedBall 0 1) := fun t ht =>
    (hr _ (by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (mem_closedBall_zero_iff.1 ht)).trans_lt
        (mem_ball_iff_norm.1 hq))).comp_of_eq (analyticAt_const.add (analyticAt_id.smul analyticAt_const)) rfl
  have it : ∀ k, iteratedDeriv k (fun t : ℂ => F (p + t • (q - p))) =ᶠ[𝓝 0]
      fun t => tendsto_diagonal_of_uniform (fun v _ => v) (List.replicate k (q - p)) F (p + t • (q - p)) := fun k => by
    induction k with
    | zero => exact .rfl
    | succ k ih =>
      rw [iteratedDeriv_succ]
      exact ih.deriv.trans ((analytic_at_of_local_condition.eventually (analytic_at_iterated_directional_derivative (fun _ _ => analyticAt_const) h _).eventually_analyticAt).mono
        fun t ht => (ht.differentiableAt.hasFDerivAt.comp_hasDerivAt t (l t)).deriv)
  have a0 := a 0 (Metric.mem_closedBall_self zero_le_one)
  have := a.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_closedBall _ _).isPreconnected
    (Metric.mem_closedBall_self zero_le_one) (analyticOrderAt_eq_top.1 (ENat.eq_top_iff_forall_ge.2 fun m =>
      (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero a0).2 fun k _ => by
        rw [(it k).eq_of_nhds, zero_smul, add_zero, z])) (mem_closedBall_zero_iff.2 norm_one.le)
  simpa using this
theorem exists_computable_phase_bound (s : Function.Surjective fun x => V x p) (h : AnalyticAt ℂ F p) (z : ∀ w, tendsto_diagonal_of_uniform V w F p = 0) : F =ᶠ[𝓝 p] 0 := by
  have := FiniteDimensional.complete ℂ E
  let b := Module.finBasis ℂ E
  choose X hX using fun i => s (b i)
  let M : E → E →L[ℂ] E := fun q => ∑ i, (LinearMap.toContinuousLinearMap (b.coord i)).smulRight (V (X i) q)
  have orbit_approximation : ∀ q v, M q v = ∑ i, b.repr v i • V (X i) q := fun q v => by simp [M]
  have FreeGradedGenerators : M p = 1 := ContinuousLinearMap.ext fun v => by
    rw [orbit_approximation]
    exact (Finset.sum_congr rfl fun i _ => congrArg _ (hX i)).trans (b.sum_repr v)
  have fraction_generator_prime_residue_condition : AnalyticAt ℂ M p := Finset.analyticAt_fun_sum _ fun i _ =>
    ((ContinuousLinearMap.smulRightL ℂ E E (LinearMap.toContinuousLinearMap (b.coord i))).analyticAt _).comp (ana_103 _ p)
  have Mi : AnalyticAt ℂ (fun q => Ring.inverse (M q)) p := (analyticAt_inverse (1 : (E →L[ℂ] E)ˣ)).comp_of_eq fraction_generator_prime_residue_condition FreeGradedGenerators
  have filtered_power_submodule : ∀ᶠ q in 𝓝 p, IsUnit (M q) := fraction_generator_prime_residue_condition.continuousAt.eventually (Units.isOpen.mem_nhds (FreeGradedGenerators ▸ isUnit_one))
  have m := fun (u : E → ℂ) w (a : AnalyticAt ℂ u p) => Subring.subset_closure (s := {a : (E → ℂ) × (E → ℂ) |
    a.1 = 0 ∧ ∃ u w, AnalyticAt ℂ u p ∧ a.2 = u * tendsto_diagonal_of_uniform V w F}) (a := (0, u * tendsto_diagonal_of_uniform V w F)) ⟨rfl, u, w, a, rfl⟩
  have k := analytic_germ_compatibility_closure (V := fun (v : E) (_ : E) => v) (σ := .refl ℂ) (τ := id) (p := p) (p' := p) _ (by
    rintro ⟨_, _⟩ ⟨rfl, u, w, a, rfl⟩
    have j := analytic_at_iterated_directional_derivative ana_103 h w
    refine ⟨analyticAt_const, a.mul j, ((congrArg (u p * ·) (z w)).trans (mul_zero _)).symm, fun v => ⟨_, add_mem
      (sum_mem fun i (_ : i ∈ Finset.univ) => m (u * fun q => b.repr (Ring.inverse (M q) v) i) (X i :: w) (a.mul
        ((((LinearMap.toContinuousLinearMap (b.coord i)).comp (ContinuousLinearMap.apply ℂ E v)).analyticAt _).comp Mi)))
      (m _ w (analytic_at_directional_operator (V := fun (v : E) (_ : E) => v) (x := v) (fun _ _ => analyticAt_const) a)),
      .of_eq ((constant_division_term_eq_zero 0).trans (by simp [Prod.fst_sum])), (deriv_mul_eventually a j).trans (filtered_power_submodule.mono fun q hq => ?_)⟩⟩
    have e : v = ∑ i, b.repr (Ring.inverse (M q) v) i • V (X i) q :=
      (DFunLike.congr_fun (Ring.mul_inverse_cancel _ hq) v).symm.trans (orbit_approximation q _)
    have e' := congrArg (fderiv ℂ (tendsto_diagonal_of_uniform V w F) q) e
    simp only [map_sum, map_smul, smul_eq_mul] at e'
    simp only [Prod.snd_add, Prod.snd_sum, Pi.add_apply, Pi.mul_apply, Finset.sum_apply, diagonal_limit_division_identity, exists_monic_division_degree_bound, id, e',
      Finset.mul_sum, mul_assoc, mul_comm (tendsto_diagonal_of_uniform V w F q)]) _ (m 1 [] analyticAt_const)
  refine exists_branched_fibers_and_pullback h fun w => ?_
  have e := k.2.2 w
  rw [List.map_id, show (1 : E → ℂ) * tendsto_diagonal_of_uniform V [] F = F from one_mul F] at e
  rw [← e]
  have : tendsto_diagonal_of_uniform (fun (v : E) (_ : E) => v) w 0 = 0 := by
    clear e
    induction w with
    | nil => rfl
    | cons x w ih => rw [diagonal_limit_division_identity, ih]; exact constant_division_term_eq_zero 0
  exact congrFun this p
theorem conjugate_function_germs.exists_bounded_local_ideal_expansion (h : conjugate_function_germs V σ τ p p' F F') (s : Function.Surjective fun x => V (τ x) p') (z : F =ᶠ[𝓝 p] 0) : F' =ᶠ[𝓝 p'] 0 :=
  exists_computable_phase_bound (V := fun x => V (τ x)) (fun _ => ana_103 _) s h.2.1 fun w => by
    have : tendsto_diagonal_of_uniform V w 0 = 0 := by
      induction w with
      | nil => rfl
      | cons x w ih => rw [diagonal_limit_division_identity, ih]; exact constant_division_term_eq_zero 0
    have e := h.2.2 w
    rw [(diagonal_limit_congr z w).eq_of_nhds, this] at e
    exact (congrFun (List.foldr_map (f := τ) (g := analytic_matrix_data.exists_monic_division_degree_bound V) (l := w) (init := F')) p').symm.trans (e.symm.trans (map_zero σ))
theorem pull {Φ : E → E} (a : AnalyticAt ℂ Φ p) (e : Φ p = p') (h : ∀ x, ∀ᶠ q in 𝓝 p, fderiv ℂ Φ q (V x q) = V (τ x) (Φ q))
    (f : AnalyticAt ℂ F p') : conjugate_function_germs V (.refl ℂ) τ p p' (F ∘ Φ) F :=
  analytic_germ_compatibility_closure {a | AnalyticAt ℂ a.2 p' ∧ a.1 = a.2 ∘ Φ} (by
    rintro ⟨H, G⟩ ⟨g, r⟩
    obtain rfl : H = G ∘ Φ := r
    refine ⟨g.comp_of_eq a e, g, congrArg G e, fun x => ⟨(_, _), Subring.subset_closure ⟨analytic_at_directional_operator ana_103 g, rfl⟩, ?_, .rfl⟩⟩
    filter_upwards [h x, a.eventually_analyticAt, (e ▸ a.continuousAt.tendsto).eventually g.eventually_analyticAt] with q u v w
    exact (DFunLike.congr_fun (fderiv_comp q w.differentiableAt v.differentiableAt) _).trans (congrArg (fderiv ℂ G (Φ q)) u))
    (F ∘ Φ, F) (Subring.subset_closure ⟨f, rfl⟩)

omit ana_103 in
theorem analytic_period_condition_holds : conjugate_germs_of_intertwining_derivative := fun _ _ _ _ _ _ ana_103 _ _ _ _ =>
  ⟨⟨_, fun a => ⟨const ana_103 0 a, fun h => Subring.subset_closure (Or.inr h)⟩⟩,
    fun a => const ana_103 a _ (Subring.subset_closure (Or.inl rfl)),
    fun _ _ h => ⟨conjugate_function_germs.exists_monic_division_degree_bound ana_103 h, conjugate_function_germs.exi_104 ana_103 h, fun _ _ => conjugate_function_germs.congr h, conjugate_function_germs.exists_bounded_local_ideal_expansion ana_103 h⟩,
    fun T h a ha => analytic_germ_compatibility_closure T h a (Subring.subset_closure ha), fun _ a e h _ => pull ana_103 a e h⟩

end finite_scale_index.analytic_matrix_data.AnalyticDerivatives_3
