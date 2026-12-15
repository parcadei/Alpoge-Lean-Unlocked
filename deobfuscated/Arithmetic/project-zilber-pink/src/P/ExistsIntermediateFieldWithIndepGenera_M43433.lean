import P.RationalCoefficientBound_M17385
import P.TangentFinrankEqTrdegOfAdjoinEqTop_M71673

set_option autoImplicit false

noncomputable section
namespace is_admissible_matrix.holds_for_admissible_forms.P
open Matrix Complex Filter Topology Metric SiegelGeometry SiegelGeometry.holds_for_admissible_forms

theorem exists_intermediate_field_with_indep_generators : theta_valuation_of_analytic_differential := fun polynomial_condition_7 d _ h f h0 hf hg =>
  rational_function_valuation_criterion h f (polynomial_condition_7 d h h0) hf fun a ha => hg a ha.1 ha.2.1 ha.2.2

theorem exists_finite_expression_family : differential_of_continuity_and_extension := by
  intro analytic_criterion analytic_condition_after_extension G d e _ _ h S Γ hS f hf eva_108
  have hI : I ∈ matrix_point_compatibility := by simp [matrix_point_compatibility]
  have ho : IsOpen matrix_point_compatibility := isOpen_lt continuous_const continuous_im
  obtain ⟨r, hr, 𝓑, evr_100, blm_100, def_100⟩ := hS.loc (f I) (eva_108 I hI)
  have := fun σ (hσ : σ ∈ 𝓑) => analytic_condition_after_extension G d e h S Γ hS f hf eva_108 I hI _ ((blm_100 σ hσ).2 _ (mem_ball_self hr))
  choose! B vector_submodule_of_matrix differential_field_condition_11 block_matrix_data using this
  refine ⟨B '' 𝓑, evr_100.image _, ?_, fun u hu q hq => ?_⟩
  · rintro _ ⟨σ, hσ, rfl⟩
    exact ⟨vector_submodule_of_matrix σ hσ, block_matrix_data σ hσ⟩
  obtain ⟨β, c1, c2, curve_point_vanishing_of_fiber_hypotheses⟩ := analytic_condition_after_extension G d e h S Γ hS f hf eva_108 u hu q hq
  obtain ⟨γ, hγ, σ, hσ, e1⟩ := def_100 _ (curve_point_vanishing_of_fiber_hypotheses I hI) (mem_ball_self hr)
  refine ⟨γ, hγ, B σ, ⟨σ, hσ, rfl⟩, ?_⟩
  have ana_103 : AnalyticOnNhd ℂ (fun t => exists_rational_matrix_polynomials γ (B σ t)) matrix_point_compatibility := fun t ht =>
    (AnalyticAt.comp (g := act_on_analytic_coordinates γ) (f := fun t => (B σ t).1)
      ((analytic_criterion G _).2 γ ((hS.mem _ (block_matrix_data σ hσ t ht)).2 γ hγ)).1
      (analyticAt_fst.comp (vector_submodule_of_matrix σ hσ t ht))).prod (analyticAt_snd.comp (vector_submodule_of_matrix σ hσ t ht))
  have e2 : β I = exists_rational_matrix_polynomials γ (B σ I) := by rw [differential_field_condition_11 σ hσ]; exact e1
  obtain ⟨W, hW, hi⟩ := hS.inj _ (curve_point_vanishing_of_fiber_hypotheses I hI)
  have t1 : ∀ᶠ t in 𝓝 I, (f t, β t) ∈ W := ((hf I hI).prod (c1 I hI)).continuousAt.eventually hW
  have t2 : ∀ᶠ t in 𝓝 I, (f t, exists_rational_matrix_polynomials γ (B σ t)) ∈ W :=
    ((hf I hI).prod (ana_103 I hI)).continuousAt.eventually (by rw [e2] at hW; exact hW)
  rw [← c2]
  refine c1.eqOn_of_preconnected_of_eventuallyEq ana_103 (convex_halfSpace_im_gt 0).isPreconnected hI ?_ hu
  filter_upwards [t1, t2, ho.mem_nhds hI] with t a1 a2 a3
  exact congrArg Prod.snd (hi ⟨curve_point_vanishing_of_fiber_hypotheses t a3, a1⟩ ⟨hS.der_100 γ hγ _ (block_matrix_data σ hσ t a3), a2⟩ rfl)

section
variable {G : ℕ} {d e R : Type} [Fintype d] [Fintype e] {h : MvPolynomial d ℂ} {S : Set (conjugate_point_condition G d e)}
  {Γ : Subgroup (GermExpressionBound G)}

def derivation_bound_of_polynomial_system (S : Set (conjugate_point_condition G d e)) (F : conjugate_point_condition G d e → R) (w : d → ℂ) : Set R := {v | ∃ q, (w, q) ∈ S ∧ F (w, q) = v}

theorem exists_finite_analytic_family_2 (hS : InvariantPrincipalOpenData h S Γ) {F : conjugate_point_condition G d e → R} (hF : ∀ γ ∈ Γ, ∀ p ∈ S, F (p.1, exists_rational_matrix_polynomials γ p.2) = F p)
    {w : d → ℂ} (hw : MvPolynomial.eval w h ≠ 0) : ∃ r > 0, ∃ 𝓑 : Set ((d → ℂ) → EquivariantFiltrationFamily G e), 𝓑.Finite ∧
      (∀ σ ∈ 𝓑, AnalyticOnNhd ℂ σ (ball w r) ∧ ∀ x ∈ ball w r, (x, σ x) ∈ S) ∧
      ∀ x ∈ ball w r, derivation_bound_of_polynomial_system S F x = (fun φ => φ x) '' ((fun σ y => F (y, σ y)) '' 𝓑) := by
  obtain ⟨r, hr, 𝓑, evr_100, blm_100, def_100⟩ := hS.loc w hw
  refine ⟨r, hr, 𝓑, evr_100, blm_100, fun x hx => Set.ext fun v => ⟨?_, ?_⟩⟩
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨γ, hγ, σ, hσ, e1⟩ := def_100 _ hq hx
    have e2 : q = exists_rational_matrix_polynomials γ (σ x) := e1
    refine ⟨_, ⟨σ, hσ, rfl⟩, ?_⟩
    rw [e2]
    exact (hF γ hγ _ ((blm_100 σ hσ).2 x hx)).symm
  · rintro ⟨_, ⟨σ, hσ, rfl⟩, rfl⟩
    exact ⟨σ x, (blm_100 σ hσ).2 x hx, rfl⟩

theorem exists_finite_conjugate_family (fl : rational_coefficient_differential_condition) (hS : InvariantPrincipalOpenData h S Γ) {F : conjugate_point_condition G d e → R}
    (hF : ∀ γ ∈ Γ, ∀ p ∈ S, F (p.1, exists_rational_matrix_polynomials γ p.2) = F p) {a : ℂ → d → ℂ} (ha : SublatticeShiftAndTailConditions h a) :
    ∃ 𝓑 : Set (ℂ → conjugate_point_condition G d e), 𝓑.Finite ∧ (∀ β ∈ 𝓑, Lift h S β) ∧
      ∀ u : ℂ, 0 < u.im → ∀ v ∈ derivation_bound_of_polynomial_system S F (a u), ∃ β ∈ 𝓑, F (β u) = v := by
  obtain ⟨𝓑, evr_100, blm_100, def_100⟩ := fl G d e h S Γ hS a ha.1 ha.2.1
  refine ⟨(fun β u => (a u, β u)) '' 𝓑, evr_100.image _, ?_, ?_⟩
  · rintro _ ⟨β, hβ, rfl⟩
    exact ⟨fun u hu => (ha.1 u hu).prod ((blm_100 β hβ).1 u hu), (blm_100 β hβ).2, ha.2.2⟩
  · rintro u hu _ ⟨q, hq, rfl⟩
    obtain ⟨γ, hγ, β, hβ, rfl⟩ := def_100 u hu q hq
    exact ⟨_, ⟨β, hβ, rfl⟩, (hF γ hγ _ ((blm_100 β hβ).2 u hu)).symm⟩
end

theorem analytic_differential_estimate_3 : analytic_differentiation_of_theta_valuation := by
  intro _ polynomial_condition_7 fl _ G d e _ _ h S Γ hS F hA hF hE
  obtain ⟨P, P0, hP⟩ := exists_finite_analytic_family_1 h (derivation_bound_of_polynomial_system S F) (polynomial_condition_7 d h hS.ne) (fun w hw => by
    obtain ⟨r, hr, 𝓑, evr_100, blm_100, def_100⟩ := exists_finite_analytic_family_2 hS hF hw
    refine ⟨r, hr, _, evr_100.image _, ?_, def_100⟩
    rintro _ ⟨σ, hσ, rfl⟩ x hx
    exact AnalyticAt.comp (g := F) (f := fun y => (y, σ y)) (hA _ ((blm_100 σ hσ).2 x hx))
      (analyticAt_id.prod ((blm_100 σ hσ).1 x hx))) fun a ha => by
    obtain ⟨𝓑, evr_100, blm_100, def_100⟩ := exists_finite_conjugate_family fl hS hF ha
    choose! C hC using fun β (hβ : β ∈ 𝓑) => hE β (blm_100 β hβ)
    obtain ⟨M, hM⟩ := (evr_100.image C).bddAbove
    refine ⟨|M|, fun u u1 mem_subfield_of_algebraic_sequence v wed_100 => ?_⟩
    obtain ⟨β, hβ, rfl⟩ := def_100 u (by linarith) v wed_100
    have := (hM ⟨β, hβ, rfl⟩).trans (le_abs_self M)
    exact (hC β hβ u u1 mem_subfield_of_algebraic_sequence).trans (mul_le_mul this (Real.exp_le_exp.2
      (mul_le_mul_of_nonneg_right this (by linarith))) (Real.exp_pos _).le (abs_nonneg M))
  exact ⟨P, P0, fun p hp => hP p.1 (hS.mem p hp).1 _ ⟨p.2, hp, rfl⟩⟩

theorem analytic_derivative_bound_holds : derivative_hypothesis_of_differential_conditions := by
  intro differential_extension_condition_holds analytic_continuity_13 mul_106 fl G d e _ _ h S Γ hS hc φ hA hF hL hE p₀ hp₀
  have hw := (hS.mem p₀ hp₀).1
  obtain ⟨c, h_le_1258⟩ := exists_local_analytic_envelope etale_solution_det mul_106 h (derivation_bound_of_polynomial_system S φ) (fun w hw => by
    obtain ⟨r, hr, 𝓑, evr_100, blm_100, def_100⟩ := exists_finite_analytic_family_2 hS hF hw
    refine ⟨r, hr, _, evr_100.image _, ?_, ?_, def_100⟩
    · obtain ⟨q, hq⟩ := differential_extension_condition_holds G d e h S Γ hS ⟨p₀, hp₀⟩ w hw
      have : φ (w, q) ∈ derivation_bound_of_polynomial_system S φ w := ⟨q, hq, rfl⟩
      rw [def_100 w (mem_ball_self hr)] at this
      exact Set.Nonempty.of_image ⟨_, this⟩
    · rintro _ ⟨σ, hσ, rfl⟩ x z t ht
      have l1 : AnalyticAt ℂ (fun s : ℂ => x + s • z) t :=
        analyticAt_const.add (analyticAt_id.smul analyticAt_const)
      have exists_square_decomposition_of_quartic : AnalyticAt ℂ (fun s : ℂ => (x + s • z, σ (x + s • z))) t :=
        l1.prod (AnalyticAt.comp (g := σ) (f := fun s : ℂ => x + s • z) ((blm_100 σ hσ).1 _ ht) l1)
      exact ⟨AnalyticAt.comp (g := φ) (f := fun s : ℂ => (x + s • z, σ (x + s • z)))
        (hA _ ((blm_100 σ hσ).2 _ ht)) (exists_square_decomposition_of_quartic.restrictScalars (𝕜 := ℝ)), hL _ t exists_square_decomposition_of_quartic
        ((l1.continuousAt.eventually (isOpen_ball.mem_nhds ht)).mono fun s hs => (blm_100 σ hσ).2 _ hs)⟩)
    (fun a ha ε hε => by
      obtain ⟨𝓑, evr_100, blm_100, def_100⟩ := exists_finite_conjugate_family fl hS hF ha
      choose! Y hY using fun β (hβ : β ∈ 𝓑) => hE β (blm_100 β hβ) ε hε
      obtain ⟨M, hM⟩ := (evr_100.image Y).bddAbove
      refine ⟨max M 1, fun u u1 mem_subfield_of_algebraic_sequence v wed_100 => ?_⟩
      obtain ⟨β, hβ, rfl⟩ := def_100 u (lt_of_lt_of_le one_pos ((le_max_right _ _).trans mem_subfield_of_algebraic_sequence)) v wed_100
      exact hY β hβ u u1 ((hM ⟨β, hβ, rfl⟩).trans ((le_max_left _ _).trans mem_subfield_of_algebraic_sequence))) _ hw
  obtain ⟨r, hr, 𝓑, evr_100, blm_100, def_100⟩ := exists_finite_analytic_family_2 hS hF hw
  have ex : ∃ σ ∈ 𝓑, ∃ x ∈ ball p₀.1 r, ∀ᶠ y in 𝓝 x, φ (y, σ y) = c := by
    by_contra hn
    have hUo : IsOpen {w | MvPolynomial.eval w h ≠ 0} :=
      isOpen_ne_fun (MvPolynomial.continuous_eval h) continuous_const
    obtain ⟨y, a1, a2, a3⟩ := ((tangent_finrank_eq_trdeg_of_adjoin_eq_top isOpen_ball evr_100.toFinset (fun σ y => φ (y, σ y) ≠ c) (fun σ hσ x hx => by
      have hσ' := evr_100.mem_toFinset.1 hσ
      refine ⟨fun k => ContinuousAt.eventually_ne (ContinuousAt.comp (g := φ) (f := fun y => (y, σ y))
        (hA _ ((blm_100 σ hσ').2 x hx)).continuousAt
        (continuousAt_id.prodMk ((blm_100 σ hσ').1 x hx).continuousAt)) k, fun k => hn ⟨σ, hσ', x, hx, ?_⟩⟩
      simpa using k) _ (mem_ball_self hr)).and_eventually
        (Filter.Eventually.and (ball_mem_nhds _ hr) (hUo.mem_nhds hw))).exists
    have := h_le_1258 y a3
    rw [def_100 y a2] at this
    obtain ⟨_, ⟨σ, hσ, rfl⟩, k⟩ := this
    exact a1 σ (evr_100.mem_toFinset.2 hσ) k
  obtain ⟨σ, hσ, x, hx, ev⟩ := ex
  have all := analytic_continuity_13 G d e h S Γ hS hc (fun p => ((φ p - c : ℝ) : ℂ))
    (fun p hp => AnalyticAt.comp (g := ofRealCLM) (f := fun p => φ p - c) (ofRealCLM.analyticAt _)
      ((hA p hp).sub analyticAt_const))
    ⟨x, σ, ((blm_100 σ hσ).1 x hx).continuousAt, by
      filter_upwards [ev, isOpen_ball.mem_nhds hx] with y a1 a2
      exact ⟨(blm_100 σ hσ).2 y a2, by rw [a1, sub_self, ofReal_zero]⟩⟩
  intro q hq
  have e1 := ofReal_eq_zero.1 (all p₀ hp₀)
  have e2 := ofReal_eq_zero.1 (all q hq)
  linarith

end is_admissible_matrix.holds_for_admissible_forms.P
