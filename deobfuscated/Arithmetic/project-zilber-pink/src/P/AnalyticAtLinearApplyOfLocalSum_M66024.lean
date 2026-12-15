import P.AuxiliaryPolynomialBounds_M62117
import P.WeightPairingOfTwistedConjugacy_M52665
import P.PrimeQuotientSubstitutionRelations_M82318

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.AdjointGeneratingTriple.LocalAnalyticFunctions
open finite_scale_index Matrix Complex Filter Topology Metric finite_scale_index.analytic_matrix_data.Ab
open MvPolynomial (eval)
open SiegelGeometry (HomogeneousEliminationData)
open SiegelGeometry.F (exists_intermediate_field_with_indep_generators)

theorem inj {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] {G : ℂ × E → F}
    {Λ : F → ℂ × E} {v : E} {k : ℕ} (com_109 : 0 < k) (g : DifferentiableAt ℂ G (1, v)) (l : DifferentiableAt ℂ Λ (G (1, v)))
    (e : ∀ᶠ p in 𝓝 (1, v), Λ (G p) = (p.1 ^ k, p.2)) : Function.Injective (fderiv ℂ G (1, v)) :=
  (injective_iff_map_eq_zero _).2 fun w z => by
    have := DFunLike.congr_fun ((l.hasFDerivAt.comp _ g.hasFDerivAt).unique
      (((hasFDerivAt_fst.pow k).prodMk hasFDerivAt_snd).congr_of_eventuallyEq e)) w
    rw [ContinuousLinearMap.comp_apply, z, map_zero] at this
    exact Prod.ext (by simpa [com_109.ne'] using congrArg Prod.fst this) (congrArg Prod.snd this).symm
theorem coordinate_derivative_of_simple_root {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {S : E → ℂ} {v : E} {k : ℕ} (com_109 : 0 < k) (a : AnalyticAt ℂ S v)
    (n : S v ≠ 0) : ∃ J : ℂ → ℂ, AnalyticAt ℂ (fun x => J (S x)) v ∧ ∀ s ≠ 0, J s ^ k = s := by
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq (S v) com_109
  refine ⟨fun s => b * exp (log (s / S v) / k), analyticAt_const.fun_mul (a.div_const.clog (by
    rw [div_self n]; exact one_mem_slitPlane)).div_const.cexp, fun s s0 => ?_⟩
  rw [mul_pow, hb, ← exp_nat_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 com_109.ne'), exp_log (div_ne_zero s0 n), mul_div_cancel₀ _ n]
theorem det_pow_mul_prod_det_eq {E κ : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [Fintype κ] {g : E → κ → ℂ} {v : E} (a : AnalyticAt ℂ g v) :
    ∀ᶠ x in 𝓝 v, ∀ P : MvPolynomial κ ℂ, (∀ᶠ x in 𝓝 v, eval (g x) P = 0) → eval (g x) P = 0 := by
  obtain ⟨r, tendsto_inv_pow_at_top_zero, h⟩ := eventually_nhds_iff_ball.1 a.eventually_analyticAt
  exact mem_of_superset (ball_mem_nhds v tendsto_inv_pow_at_top_zero) fun x m P e => AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (f := fun x => eval (g x) P) (fun y b => (AnalyticOnNhd.eval_mvPolynomial P _ trivial).comp (h y b))
    (convex_ball v r).isPreconnected (mem_ball_self tendsto_inv_pow_at_top_zero) e m
variable {D : IsHypersurfacePresentation} {M : ℕ} {κ : Type} [Fintype κ] {θ : complex_coordinate_condition D.n ℝ → κ → ℂ} {𝒯 : Finset (Finset κ)} {x : complex_coordinate_condition D.n ℝ}
theorem ana_103 (local_congruence_of_intertwining : holds_after_finite_extension.uniform_valuative_condition) (c : holds_after_finite_extension.HomogeneousConePresentation D) (b : D.Base M θ 𝒯) (m : x ∈ D.X) : AnalyticAt ℂ (fun v => θ (c.pt v)) (c.cd x) :=
  analyticAt_pi_iff.2 fun i => ((local_congruence_of_intertwining D c).choose_spec.2.2.2 _).1 (b.integral_of_derivation_valuation_bounds i).1 _ (c.bij.2 x m).1
theorem exi_104 (local_congruence_of_intertwining : holds_after_finite_extension.uniform_valuative_condition) (affine_lie_morphism_of_torsion_fixed : Z.algebraic_dependence_condition_2) (c : holds_after_finite_extension.HomogeneousConePresentation D) (M0 : 0 < M) (lie_word_functional_list : 3 ∣ M) (b : D.Base M θ 𝒯) (m : x ∈ D.X) :
    ∃ (S : (κ → ℂ) → ℂ) (Ψ : (κ → ℂ) → Fin c.N → ℂ), (∀ᶠ v in 𝓝 (c.cd x), ∀ s ≠ 0, S (s • θ (c.pt v)) = s ∧ Ψ (s • θ (c.pt v)) = v) ∧
      ∀ p₀, HomogeneousEliminationData (θ x) p₀ → AnalyticAt ℂ S p₀ ∧ AnalyticAt ℂ Ψ p₀ ∧ S p₀ ≠ 0 ∧ Ψ p₀ = c.cd x ∧ ∀ᶠ p in 𝓝 p₀,
        (∀ j (P : MvPolynomial κ ℂ), P.IsHomogeneous j → (∀ x ∈ D.X, eval (θ x) P = 0) → eval p P = 0) → p = S p • θ (c.pt (Ψ p)) := by
  obtain ⟨x1, deformed_anticommutator, -⟩ := c.bij.2 x m
  obtain ⟨i, n⟩ := Function.ne_iff.1 (b.model.ne x m)
  obtain ⟨T, t, n'⟩ := b.model.exists_bounded_eliminant_of_invariant_family x m
  have n0 : θ (c.pt (c.cd x)) i ≠ 0 := deformed_anticommutator.symm ▸ n
  obtain ⟨ψ, a1, a2, a3⟩ := affine_lie_morphism_of_torsion_fixed D M κ θ 𝒯 M0 lie_word_functional_list b c i _ x1 n0
  have r : ∀ (s : ℂ) y, s ≠ 0 → (fun j => (s • θ y) j / (s • θ y) i) = exists_intermediate_field_with_indep_generators θ i y := fun s y s0 =>
    funext fun j => mul_div_mul_left _ _ s0
  have a := analyticAt_pi_iff.1 (ana_103 local_congruence_of_intertwining c b m) i
  have e : ∀ᶠ v in 𝓝 (c.cd x), ∀ s : ℂ, s ≠ 0 → (s • θ (c.pt v)) i / θ (c.pt (ψ fun j => (s • θ (c.pt v)) j / (s • θ (c.pt v)) i)) i = s ∧
      (ψ fun j => (s • θ (c.pt v)) j / (s • θ (c.pt v)) i) = v := (a2.and (a.continuousAt.eventually_ne n0)).mono fun v h s s0 => by
    rw [r s _ s0, h.1]; exact ⟨mul_div_cancel_right₀ _ h.2, rfl⟩
  refine ⟨fun p => p i / θ (c.pt (ψ fun j => p j / p i)) i, fun p => ψ fun j => p j / p i, e, ?_⟩
  rintro _ ⟨s, s0, rfl⟩
  have e0 := e.self_of_nhds s s0
  rw [deformed_anticommutator] at e0 a1 a3
  have q := analyticAt_pi_iff.1 (analyticAt_id (𝕜 := ℂ) (z := s • θ x))
  have n1 : (s • θ x) i ≠ 0 := mul_ne_zero s0 n
  have ρ : AnalyticAt ℂ (fun (p : κ → ℂ) j => p j / p i) (s • θ x) := analyticAt_pi_iff.2 fun j => (q j).fun_div (q i) n1
  have Ψ := a1.comp_of_eq ρ (r s x s0)
  refine ⟨(q i).fun_div (a.comp_of_eq Ψ e0.2) (by exact (congrArg (fun v => θ (c.pt v) i) e0.2).trans_ne n0), Ψ, e0.1.trans_ne s0, e0.2, ?_⟩
  filter_upwards [(ρ.continuousAt.tendsto.mono_right (congrArg 𝓝 (r s x s0)).le).eventually a3, (q i).continuousAt.eventually_ne n1,
    (eventually_all_finset T).2 fun j u => (q j).continuousAt.eventually_ne (mul_ne_zero s0 (Finset.prod_ne_zero_iff.1 n' j u))]
    with p h1 h2 h3 z
  obtain ⟨y, mixed_anticommutator_eq_scaled_delta, u, u0, hp⟩ := b.model.image p (fun o => h2 (congrFun o i)) ⟨T, t, Finset.prod_ne_zero_iff.2 h3⟩ z
  have := h1 ⟨y, mixed_anticommutator_eq_scaled_delta, right_ne_zero_of_mul ((congrFun hp i).symm.trans_ne h2), hp ▸ (r u y u0).symm⟩
  exact funext fun j => (mul_div_cancel₀ _ h2).symm.trans ((congrArg (p i * ·) (congrFun this j).symm).trans
    ((mul_div_assoc _ _ _).symm.trans (mul_div_right_comm _ _ _)))

theorem exists_column_choice_for_det_product (matrix_reduction_of_auxiliary_bounds : holds_after_finite_extension.differential_continuity_condition_36) (local_congruence_of_intertwining : holds_after_finite_extension.uniform_valuative_condition) (affine_lie_morphism_of_torsion_fixed : Z.algebraic_dependence_condition_2) : signed_level_compact_cover_criterion := fun D M k r θ M0 lie_word_functional_list ⟨⟨𝒯, b, _⟩, _⟩ y m O o => by
  obtain ⟨c, -⟩ := matrix_reduction_of_auxiliary_bounds D
  obtain ⟨S, Ψ, -, h⟩ := exi_104 local_congruence_of_intertwining affine_lie_morphism_of_torsion_fixed c M0 lie_word_functional_list b m
  obtain ⟨a1, a2, a3, le_one_sub_inv_mul, iterate_two_pow_le_ack⟩ := h _ ⟨1, one_ne_zero, (one_smul _ _).symm⟩
  filter_upwards [iterate_two_pow_le_ack, a1.continuousAt.eventually_ne a3,
    ((tendsto_chart_point_within c m).comp (a2.continuousAt.tendsto.mono_right (congrArg 𝓝 le_one_sub_inv_mul).le)).eventually o] with p h1 h2 h3 z
  exact ⟨_, h3, _, h2, h1 z⟩

theorem exists_bounded_degree_map (local_congruence_of_intertwining : holds_after_finite_extension.uniform_valuative_condition) (affine_lie_morphism_of_torsion_fixed : Z.algebraic_dependence_condition_2) : sized_presentation_condition := fun D K M k r θ M0 lie_word_functional_list ⟨⟨𝒯, b, _⟩, com_109, _⟩ x m => by
  obtain ⟨S, Ψ, e, h⟩ := exi_104 local_congruence_of_intertwining affine_lie_morphism_of_torsion_fixed K.toHomogeneousConePresentation M0 lie_word_functional_list b m
  refine ⟨?_, ⟨_, ((K.ana_103.2 x m).tendsto.eventually e).and self_mem_nhdsWithin, fun y u y' u' ⟨s, s0, p⟩ => ?_⟩,
    fun x' m' θ' a p z => ?_⟩
  · obtain ⟨a1, a2, -⟩ := h ((1 : ℂ) ^ k • θ (K.pt (K.cd x))) ⟨_, pow_ne_zero k one_ne_zero, by rw [(K.bij.2 x m).2.1]⟩
    exact inj (G := fun p => p.1 ^ k • θ (K.pt p.2)) (Λ := fun u => (S u, Ψ u)) com_109 ((analyticAt_fst.pow k).smul
      ((ana_103 local_congruence_of_intertwining K.toHomogeneousConePresentation b m).comp_of_eq analyticAt_snd rfl)).differentiableAt (a1.prod a2).differentiableAt
      (((continuousAt_snd.eventually e).and (continuousAt_fst.eventually_ne one_ne_zero)).mono fun p u =>
        Prod.ext_iff.2 (u.1 _ (pow_ne_zero k u.2)))
  · have a1 := (u.1 s s0).2
    have a2 := (u'.1 1 one_ne_zero).2
    rw [(K.bij.2 y u.2).2.1] at a1
    rw [(K.bij.2 y' u'.2).2.1, one_smul, p, a1] at a2
    rw [← (K.bij.2 y u.2).2.1, a2, (K.bij.2 y' u'.2).2.1]
  obtain ⟨a1, a2, a3, le_one_sub_inv_mul, iterate_two_pow_le_ack⟩ := h _ p
  have g : AnalyticAt ℂ (fun v => θ' (K.pt v)) (K.cd x') := analyticAt_pi_iff.2 fun i => (analytic_iff_analytic_at_chart K.toHomogeneousConePresentation m').1 (a i)
  have symmetric_shear_conjugation : θ' (K.pt (K.cd x')) = θ' x' := congrArg θ' (K.bij.2 x' m').2.1
  have t := g.continuousAt.tendsto.mono_right (congrArg 𝓝 symmetric_shear_conjugation).le
  have o := t.eventually (a2.continuousAt.eventually (K.op.1.mem_nhds (le_one_sub_inv_mul ▸ (K.bij.2 x m).1)))
  obtain ⟨J, derivation_coordinate_eq_sum, deriv_eq_sub_base_value⟩ := coordinate_derivative_of_simple_root com_109 a1 a3
  refine ⟨fun y => K.pt (Ψ (θ' y)), fun y => J (S (θ' y)), (congrArg K.pt le_one_sub_inv_mul).trans (K.bij.2 x m).2.1,
    (analytic_iff_analytic_at_chart K.toHomogeneousConePresentation m').2 (derivation_coordinate_eq_sum.comp_of_eq g symmetric_shear_conjugation), fun i => (analytic_iff_analytic_at_chart K.toHomogeneousConePresentation m').2
      ((analyticAt_pi_iff.1 (a2.comp_of_eq g symmetric_shear_conjugation) i).congr (o.mono fun v u => (congrFun (K.bij.1 _ u).2 i).symm)),
    (mem_eval_image_iff K.toHomogeneousConePresentation m').2 ?_⟩
  filter_upwards [o, det_pow_mul_prod_det_eq g, t.eventually iterate_two_pow_le_ack, t.eventually (a1.continuousAt.eventually_ne a3)] with v h1 h2 h3 h4
  exact ⟨(K.bij.1 _ h1).1, (deriv_eq_sub_base_value _ h4).symm ▸ h3 fun j P q w => h2 P ((mem_eval_image_iff K.toHomogeneousConePresentation m').1 (z j P q w))⟩

end PolynomialMethods.AdjointGeneratingTriple.LocalAnalyticFunctions
