import Mathlib
import P.ExistsSymplecticActionWithShift_M05346
import P.ConeConditionOfPrimeWindows_M71663
import P.LiftCompatibilityOfIntertwining_M13778

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace differential_continuity_condition_7.scale_growth_condition

open Filter Topology MvPolynomial EllipticFunctionArithmetic.P AnalyticFieldExtensions_1.Z.AnalyticExtensions
open EllipticFunctionArithmetic (Alg_100)
open AnalyticFieldExtensions_1.Z (analytic_on_complex_ball analytic_parameter_space)
open AnalyticFieldExtensions_1.F (eval_product_coeff_relation)
open differentiable_map_condition_3 (exi_136 vanishes_on_lifts)

noncomputable section

theorem algebraic_coordinates_of_basis {σ : Type} [Fintype σ] (P : σ → ℂ) (I : Finset σ) (hind : AlgebraicIndependent Alg_100 fun i : I => P i)
    (halg : ∀ i, IsAlgebraic (IntermediateField.adjoin Alg_100 (Set.range fun i : I => P i)) (P i))
    (Y : I → ℂ → ℂ) (hY : ∀ i, AnalyticAt ℂ (Y i) 0 ∧ Y i 0 = P i) :
    ∃ g : IntermediateField.adjoin Alg_100 (Set.range P) → ℂ → ℂ, (∀ f, AnalyticAt ℂ (g f) 0 ∧ g f 0 = f) ∧
      (∀ (i : I) (f : IntermediateField.adjoin Alg_100 (Set.range P)), (f : ℂ) = P i → g f =ᶠ[𝓝 0] Y i) ∧
      ∀ (κ : Type) (v : κ → IntermediateField.adjoin Alg_100 (Set.range P)) (F : MvPolynomial κ Alg_100),
        aeval (fun k => (v k : ℂ)) F = 0 → ∀ᶠ u in 𝓝 0, aeval (fun k => g (v k) u) F = 0 := by
  let e := (Fintype.equivFin I).symm
  obtain ⟨φ, h1, h2, h3⟩ := exists_base_change_morphism Alg_100 (fun j => P (e j)) Finset.univ
    (hind.comp (fun j : (Finset.univ : Finset (Fin (Fintype.card I))) => e j) (e.injective.comp Subtype.val_injective))
    (fun j => ComplexAnalyticFunctions.analytic_atlas (Y (e j)) (hY _).1) fun j => (hY _).2
  have hs : (fun j => P (e j)) '' (Finset.univ : Finset (Fin (Fintype.card I))) = Set.range fun i : I => P i := by
    rw [Finset.coe_univ, Set.image_univ]
    exact e.surjective.range_comp fun i : I => P i
  rw [← hs] at halg
  haveI := IntermediateField.finiteDimensional_adjoin (S := Set.range P) fun z ⟨i, hi⟩ => hi ▸ (halg i).isIntegral
  obtain ⟨η, shifted_commutator_sandwich_eq_zero, mul_106⟩ := exists_evaluation_section (IntermediateField.adjoin _ (Set.range P)) φ h1
  have hle : IntermediateField.adjoin Alg_100 (Set.range P) ≤ (IntermediateField.adjoin (IntermediateField.adjoin Alg_100
      ((fun j => P (e j)) '' (Finset.univ : Finset (Fin (Fintype.card I))))) (Set.range P)).restrictScalars Alg_100 :=
    IntermediateField.adjoin_le_iff.2 (IntermediateField.subset_adjoin _ _)
  let θ : IntermediateField.adjoin Alg_100 (Set.range P) →+* Pol_101 := η.comp (IntermediateField.inclusion hle).toRingHom
  choose g g1 g2 using fun f => (θ f).2
  refine ⟨g, fun f => ⟨g1 f, (congrArg Germ.value (g2 f)).trans (shifted_commutator_sandwich_eq_zero _)⟩, fun i f hf => ?_, fun κ v F hF => ?_⟩
  · obtain ⟨j, rfl⟩ := e.surjective i
    have h4 : θ f = _ := ((congrArg η (Subtype.ext hf)).trans (mul_106 _)).trans (h2 ⟨j, Finset.mem_univ j⟩)
    exact Germ.coe_eq.1 ((g2 f).trans (congrArg Subtype.val h4))
  · have h4 : eval₂ (algebraMap Alg_100 _) v F = 0 := Subtype.ext ((comp_aeval_apply v (IntermediateField.val _) F).trans hF)
    have h5 := eval₂_comp_left (Pol_101.subtype.comp θ) (algebraMap Alg_100 _) v F
    rw [h4, map_zero] at h5
    refine Germ.coe_eq.1 ((period_evaluation_eq _ F).trans (Eq.trans ?_ h5.symm))
    congr 1
    · exact RingHom.ext fun c => congrArg Subtype.val ((mul_106 _).trans (h3 c)).symm
    · exact funext fun k => g2 _

theorem value_direct_sum_ge_log_card {κ : Type} [Fintype κ] (H : κ → ℂ → ℂ) (H' : κ → ℂ) (h : ∀ k, HasDerivAt (H k) (H' k) 0)
    (F : MvPolynomial κ Alg_100) :
    HasDerivAt (fun u => aeval (fun k => H k u) F) (∑ k, aeval (fun k => H k 0) (pderiv k F) * H' k) 0 := by
  classical
  induction F using MvPolynomial.induction_on with
  | C c => simpa using hasDerivAt_const (0 : ℂ) (algebraMap Alg_100 ℂ c)
  | add p q hp hq => simpa [add_mul, Finset.sum_add_distrib] using hp.fun_add hq
  | mul_X p i hp =>
    simp only [map_mul, aeval_X]
    refine (hp.fun_mul (h i)).congr_deriv ?_
    simp only [pderiv_mul, map_add, map_mul, aeval_X, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
    congr 1
    · exact Finset.sum_congr rfl fun k _ => by ring
    · rw [Finset.sum_eq_single i (fun k _ hk => by simp [pderiv_X_of_ne hk.symm]) (by simp)]
      simp

theorem algebraic_independent_of_pderiv_closed {κ : Type} (v : Option κ → ℂ) (ht : Transcendental Alg_100 (v none))
    (hc : ∀ F : MvPolynomial (Option κ) Alg_100, aeval v F = 0 → ∀ i, aeval v (pderiv (some i) F) = 0) :
    AlgebraicIndependent Alg_100 v := by
  classical
  rw [algebraicIndependent_iff]
  intro F
  induction h : F.totalDegree using Nat.strong_induction_on generalizing F with
  | _ n ih =>
    intro hF
    have h1 : ∀ i, pderiv (some i) F = 0 := fun i => by
      by_contra h0
      refine h0 (ih _ ?_ _ rfl (hc F hF i))
      obtain ⟨m, hm, h2⟩ := Finset.exists_mem_eq_sup _ (support_nonempty.2 h0) fun s => s.sum fun _ e => e
      rw [mem_support_iff, coeff_pderiv] at hm
      have h3 := le_totalDegree (mem_support_iff.2 (left_ne_zero_of_mul hm))
      rw [Finsupp.sum_add_index' (fun _ => rfl) fun _ _ _ => rfl, Finsupp.sum_single_index rfl] at h3
      rw [totalDegree, h2]
      omega
    obtain ⟨G, rfl⟩ := exists_rename_eq_of_vars_subset_range F (fun _ : Unit => none) (fun _ _ _ => rfl) (by
      rintro (_ | i) hi
      · exact ⟨(), rfl⟩
      obtain ⟨m, hm, h2⟩ := (mem_vars _).1 hi
      have h3 := coeff_pderiv (i := some i) F (m - Finsupp.single (some i) 1)
      rw [h1, tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 h2)))]
        at h3
      exact absurd h3.symm (mul_ne_zero (mem_support_iff.1 hm) (Nat.cast_add_one_ne_zero _)))
    rw [aeval_rename] at hF
    rw [algebraicIndependent_iff.1 (algebraicIndependent_unique_type_iff.2 ht) G hF, map_zero]

theorem exists_linear_independent_over_adjoin {σ : Type} [Fintype σ] (P : σ → ℂ) (κ : Type) [Fintype κ] :
    ∃ μ : κ → ℂ, LinearIndependent (IntermediateField.adjoin Alg_100 (Set.range P)) μ := by
  have h1 : Countable Alg_100 := ((Algebraic.countable ℚ ℂ).mono fun z hz => mem_algebraicClosure_iff.1 hz).to_subtype
  have h2 : Countable (IntermediateField.adjoin Alg_100 (Set.range P)) := Cardinal.mk_le_aleph0_iff.1
    ((IntermediateField.cardinalMk_adjoin_le _ _).trans (by simp))
  obtain ⟨t, ht⟩ := AnalyticFieldExtensions_1.Z.IntermediateFieldPolynomials_2.analytic_field_extension_criterion_1 ((IntermediateField.adjoin Alg_100 (Set.range P)).restrictScalars ℚ) h2
    (Fintype.card κ)
  exact ⟨_, (ht.comp _ (Fintype.equivFin κ).injective).linearIndependent⟩

theorem lift (φ H : ℂ → ℂ) (p : ℂ) (h1 : AnalyticAt ℂ φ p) (h2 : deriv φ p ≠ 0) (h3 : AnalyticAt ℂ H 0)
    (h4 : H 0 = φ p) : ∃ Z : ℂ → ℂ, AnalyticAt ℂ Z 0 ∧ Z 0 = p ∧ ∀ᶠ u in 𝓝 0, φ (Z u) = H u :=
  ⟨_, (h1.analyticAt_localInverse h2).comp_of_eq h3 h4, by
    rw [Function.comp, h4]; exact HasStrictFDerivAt.localInverse_apply_image ..,
    (h4 ▸ h3.continuousAt.tendsto).eventually (h1.hasStrictDerivAt.eventually_right_inverse h2)⟩

theorem analytic_at_differential_factor {z : ℂ} (hz : 0 < z.im) : AnalyticAt ℂ AnalyticFieldExtensions_1.complex_differential_factor z := by
  simpa [Function.comp_def] using (analytic_at_shifted_differential_factor hz).comp_of_eq (f := fun w => w - z) (x := z)
    (analyticAt_id.sub analyticAt_const) (by simp)

theorem algebraic_differential_factor {z : ℂ} (hz : 0 < z.im) (h : deriv AnalyticFieldExtensions_1.complex_differential_factor z = 0) : IsAlgebraic ℚ (AnalyticFieldExtensions_1.complex_differential_factor z) := by
  obtain ⟨-, r2, add_le_mul_add_div⟩ := AnalyticFieldExtensions_1.Z.polynomial_index_condition_holds ⟨z, hz⟩
  have hπ : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp
  rw [Derivative.normalizedDerivOfComplex, inv_mul_eq_iff_eq_mul₀ hπ] at r2 add_le_mul_add_div
  have analytic_complexity_bound := (UpperHalfPlane.mdifferentiableAt_iff.1 (ModularFormClass.holo ModularForm.E₄ ⟨z, hz⟩)).hasDerivAt
  have derivation_six_eq_zero := (UpperHalfPlane.mdifferentiableAt_iff.1 (ModularFormClass.holo ModularForm.E₆ ⟨z, hz⟩)).hasDerivAt
  have eva_108 := AnalyticFieldExtensions_1.Z.ZetaAnalysis.eisenstein_discriminant_ne_zero_2 ⟨z, hz⟩
  have d := ((((analytic_complexity_bound.fun_pow 3).const_mul 1728).fun_div ((analytic_complexity_bound.fun_pow 3).fun_sub (derivation_six_eq_zero.fun_pow 2)) (by
    simpa [UpperHalfPlane.ofComplex_apply_of_im_pos hz] using eva_108)).congr_of_eventuallyEq (f₁ := AnalyticFieldExtensions_1.complex_differential_factor) (by
      filter_upwards [UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hz] with w (hw : 0 < w.im)
      simp [AnalyticFieldExtensions_1.complex_differential_factor, hw, AnalyticFieldExtensions_1.Z.ZetaAnalysis.modular_function_eq_eisenstein_ratio, UpperHalfPlane.ofComplex_apply_of_im_pos hw])).deriv
  rw [r2, add_le_mul_add_div] at d
  replace d := (div_eq_zero_iff.1 (d.symm.trans h)).resolve_right (by simpa [UpperHalfPlane.ofComplex_apply_of_im_pos hz] using eva_108)
  simp only [Function.comp, UpperHalfPlane.ofComplex_apply_of_im_pos hz] at d
  rw [AnalyticFieldExtensions_1.complex_differential_factor, dif_pos hz, AnalyticFieldExtensions_1.Z.ZetaAnalysis.modular_function_eq_eisenstein_ratio]
  generalize ModularForm.E₄ ⟨z, hz⟩ = Q at d eva_108 ⊢
  generalize ModularForm.E₆ ⟨z, hz⟩ = R at d eva_108 ⊢
  have h1 : 2 * Real.pi * Complex.I * (Q ^ 3 - R ^ 2) * (Q ^ 2 * R) = 0 := by
    push_cast at d
    linear_combination (-1 / 1728) * d
  rcases mul_eq_zero.1 ((mul_eq_zero.1 h1).resolve_left (mul_ne_zero hπ eva_108)) with h2 | h2
  · simpa [pow_eq_zero_iff two_ne_zero |>.1 h2] using isAlgebraic_zero
  · rw [h2, zero_pow two_ne_zero, sub_zero] at eva_108 ⊢
    rw [mul_div_cancel_right₀ _ eva_108]
    exact isAlgebraic_nat 1728

theorem mem_place_ideal_iff {δ t : ℝ} (hδ : 0 < δ) (ht : t ∈ Set.Ioo (0 : ℝ) 1) : ((δ * t : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) δ := by
  rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (mul_pos hδ ht.1).le]
  exact mul_lt_of_lt_one_right hδ ht.2

def analytic_at_orbit_coordinates {δ : ℝ} (hδ : 0 < δ) (f : ℂ → ℂ) (hf : AnalyticOnNhd ℂ f (Metric.ball 0 δ)) : analytic_on_complex_ball :=
  ⟨fun t => f ((δ * t : ℝ) : ℂ), fun t => f ((δ * t : ℝ) : ℂ), fun t ht =>
    AnalyticAt.comp (g := f) (f := fun t : ℝ => ((δ * t : ℝ) : ℂ)) (hf _ (mem_place_ideal_iff hδ ht)).restrictScalars
      ((Complex.ofRealCLM.analyticAt _).comp (analyticAt_const.mul analyticAt_id)), fun _ => rfl⟩

theorem constant_on_parameters_iff_eventually {δ : ℝ} (hδ : 0 < δ) (f : ℂ → ℂ) (hf : AnalyticOnNhd ℂ f (Metric.ball 0 δ)) (c : ℂ) :
    (∀ t : analytic_parameter_space, f ((δ * t : ℝ) : ℂ) = c) ↔ ∀ᶠ u in 𝓝 0, f u = c := by
  refine ⟨fun h => ((hf 0 (Metric.mem_ball_self hδ)).frequently_eq_iff_eventually_eq analyticAt_const).1 ?_,
    fun h t => hf.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const (convex_ball _ _).isPreconnected
      (Metric.mem_ball_self hδ) h (mem_place_ideal_iff hδ t.2)⟩
  have h1 : Tendsto (fun t : ℝ => ((δ * t : ℝ) : ℂ)) (𝓝[>] 0) (𝓝[≠] 0) := tendsto_nhdsWithin_iff.2
    ⟨(Continuous.tendsto' (by fun_prop) 0 0 (by simp)).mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun t ht => Complex.ofReal_ne_zero.2 (mul_pos hδ ht).ne'⟩
  refine h1.frequently (Eventually.frequently ?_)
  filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht using h ⟨t, ht⟩

theorem eval_product_linear_combination {ι : Type} [Fintype ι] (b : ι → ℤ) (w : ι → ℂ) : eval_product_coeff_relation (∑ j, b j * w j) = exi_136 b fun j => eval_product_coeff_relation (w j) := by
  simp only [eval_product_coeff_relation, exi_136, Finset.mul_sum, Complex.exp_sum, ← Complex.exp_int_mul, mul_left_comm]

theorem monomial_mul_negative_part {ι : Type} [Fintype ι] (b : ι → ℤ) (x : ι → ℂ) (hx : vanishes_on_lifts x) :
    exi_136 b x * ∏ j, x j ^ (-b j).toNat = ∏ j, x j ^ (b j).toNat := by
  rw [exi_136, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (hx j)]
  congr 1
  omega

theorem dedekind_arithmetic_criterion_4 : differential_continuity_condition_7.arithmetic_approximation_condition := by
  classical
  intro _ α ι _ _ ξ y I hy hind halg
  set P := Sum.elim ξ y with hP
  have hπ : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp
  set φ : α ⊕ ι → ℂ → ℂ := Sum.elim (fun _ => AnalyticFieldExtensions_1.complex_differential_factor) fun _ => eval_product_coeff_relation with hφ
  have hp : ∀ k, ∃ p, φ k p = P k ∧ AnalyticAt ℂ (φ k) p ∧ (deriv (φ k) p = 0 → IsAlgebraic ℚ (P k)) ∧
      ∀ i, k = .inl i → 0 < p.im := by
    rintro (i | j)
    · obtain ⟨τ, hτ⟩ := EllipticFunctionArithmetic.J.mutual_dependence_and_separation (ξ i)
      have h1 : AnalyticFieldExtensions_1.complex_differential_factor τ = ξ i := (dif_pos τ.im_pos).trans hτ
      exact ⟨τ, h1, analytic_at_differential_factor τ.im_pos, fun h => (congrArg _ h1).mp (algebraic_differential_factor τ.im_pos h), fun _ _ => τ.im_pos⟩
    · refine ⟨Complex.log (y j) / (2 * Real.pi * Complex.I), ?_, (analyticAt_const.mul analyticAt_id).cexp',
        fun h => absurd (((hasDerivAt_id' _).const_mul _).cexp.deriv.symm.trans h) (by simp), by simp⟩
      exact (congrArg Complex.exp (mul_div_cancel₀ _ hπ)).trans (Complex.exp_log (hy j))
  choose p p1 p2 projection_eq_of_bracket_eq_zero transpose_mul_form_eq_form_mul using hp
  obtain ⟨μ, hμ⟩ := exists_linear_independent_over_adjoin P I
  have trace_bound_of_entry_bounds : ∀ i : I, ¬ IsAlgebraic ℚ (P i) := fun i h => hind.transcendental i (h.tower_top Alg_100)
  have coefficient_linear_map_3 : ∀ (a b : ℂ), AnalyticAt ℂ (fun u => a + b * u) 0 := fun a b => by fun_prop
  obtain ⟨g, g1, g2, lift_compatibility_of_intertwining⟩ := algebraic_coordinates_of_basis P I hind halg (fun i u => φ i (p i + μ i / deriv (φ i) (p i) * u)) fun i =>
    ⟨(p2 i).comp_of_eq (coefficient_linear_map_3 _ _) (by simp), by simp [p1]⟩
  set Q : α ⊕ ι → IntermediateField.adjoin Alg_100 (Set.range P) :=
    fun k => ⟨P k, IntermediateField.subset_adjoin _ _ ⟨k, rfl⟩⟩ with hQ
  have hc : ∀ f, (∃ c, ∀ᶠ u in 𝓝 0, g f u = c) ↔ IsAlgebraic ℚ (f : ℂ) := fun f => by
    constructor
    · rintro ⟨c, hc⟩
      haveI : Algebra.IsAlgebraic ℚ Alg_100 := algebraicClosure.isAlgebraic ℚ ℂ
      refine IsAlgebraic.restrictScalars ℚ (S := Alg_100) (by_contra fun ht => ?_)
      have h1 := algebraic_independent_of_pderiv_closed (fun o : Option I => ((o.elim f fun i => Q i : _) : ℂ)) ht fun F hF i => by
        have h2 := (value_direct_sum_ge_log_card (fun o : Option I => g (o.elim f fun i => Q i)) (fun o => o.elim 0 μ) (by
          rintro (_ | i)
          · exact (hasDerivAt_const 0 c).congr_of_eventuallyEq hc
          · refine (((p2 i).differentiableAt.hasDerivAt.comp_of_eq 0 (((hasDerivAt_id' (0 : ℂ)).const_mul
              _).const_add _) (by simp)).congr_deriv ?_).congr_of_eventuallyEq (g2 i _ rfl)
            rw [mul_one, mul_div_cancel₀ _ (mt (projection_eq_of_bracket_eq_zero i) (trace_bound_of_entry_bounds i))]
            rfl) F).unique ((hasDerivAt_const 0 0).congr_of_eventuallyEq (lift_compatibility_of_intertwining _ _ F hF))
        have h3 := fun G => comp_aeval_apply (fun o : Option I => (o.elim f fun i => Q i : _))
          (IntermediateField.val _) G
        simp only [(g1 _).2, Fintype.sum_option, Option.elim_none, Option.elim_some, mul_zero, zero_add] at h2
        exact (h3 _).symm.trans (congrArg Subtype.val (Fintype.linearIndependent_iff.1 hμ _
          ((Finset.sum_congr rfl fun k _ => congrArg (· * μ k) (h3 (pderiv (some k) F))).trans h2) i))
      refine (hind.option_iff_transcendental f).1 (by convert h1 using 2 with o; cases o <;> rfl)
        (IntermediateField.isAlgebraic_adjoin_iff.1 (mem_algebraicClosure_iff.1 ?_))
      exact (IntermediateField.adjoin_le_iff (T := (algebraicClosure _ ℂ).restrictScalars Alg_100)).2
        (Set.range_subset_iff.2 fun k => (IntermediateField.mem_restrictScalars Alg_100).2
          (mem_algebraicClosure_iff.2 (halg k))) f.2
    · intro h
      refine ⟨f, (lift_compatibility_of_intertwining Unit (fun _ => f) (X () - C ⟨f, mem_algebraicClosure_iff.2 h⟩) (by simp)).mono fun u hu => ?_⟩
      simpa [sub_eq_zero] using hu
  have int_109 : ∀ k, ∃ Z : ℂ → ℂ, AnalyticAt ℂ Z 0 ∧ Z 0 = p k ∧ (∀ᶠ u in 𝓝 0, φ k (Z u) = g (Q k) u) ∧
      (k ∈ I → ∃ b, ∀ u, Z u = p k + b * u) ∧ (IsAlgebraic ℚ (P k) → ∀ u, Z u = p k) := fun k => by
    by_cases h1 : k ∈ I
    · exact ⟨_, coefficient_linear_map_3 _ _, by simp, (g2 ⟨k, h1⟩ _ rfl).symm, fun _ => ⟨_, fun _ => rfl⟩,
        fun h => absurd h (trace_bound_of_entry_bounds ⟨k, h1⟩)⟩
    by_cases h2 : IsAlgebraic ℚ (P k)
    · obtain ⟨c, h3⟩ := (hc (Q k)).2 h2
      exact ⟨fun _ => p k, analyticAt_const, rfl, h3.mono fun u hu => by
        rw [hu, ← h3.self_of_nhds, (g1 _).2, p1], fun h => absurd h h1, fun _ _ => rfl⟩
    · obtain ⟨Z, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype, unit_equation_ratio_height_le⟩ := lift (φ k) _ _ (p2 k) (mt (projection_eq_of_bracket_eq_zero k) h2) (g1 (Q k)).1 ((g1 _).2.trans (p1 k).symm)
      exact ⟨Z, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype, unit_equation_ratio_height_le, fun h => absurd h h1, fun h => absurd h h2⟩
  choose Z map_zeta_ratio_inv_action determinant_product_equations_of_fintype unit_equation_ratio_height_le four_tuple_coordinates h_loc_6351 using int_109
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff_ball.1 ((eventually_all.2 fun k => (unit_equation_ratio_height_le k).and
    ((map_zeta_ratio_inv_action k).eventually_analyticAt.and (g1 (Q k)).1.eventually_analyticAt)).and (eventually_all.2 fun i =>
      (map_zeta_ratio_inv_action (.inl i)).continuousAt.tendsto.eventually (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds
        (show 0 < (Z _ 0).im from determinant_product_equations_of_fintype _ ▸ transpose_mul_form_eq_form_mul _ i rfl))))
  have level_integer_value : ∀ k, AnalyticOnNhd ℂ (Z k) (Metric.ball 0 δ) := fun k u hu => ((hb u hu).1 k).2.1
  have integral_projection_criterion : ∀ k, AnalyticOnNhd ℂ (g (Q k)) (Metric.ball 0 δ) := fun k u hu => ((hb u hu).1 k).2.2
  refine ⟨fun i => analytic_at_orbit_coordinates hδ _ (level_integer_value (.inl i)), fun i => analytic_at_orbit_coordinates hδ _ (integral_projection_criterion (.inl i)), fun j => analytic_at_orbit_coordinates hδ _ (level_integer_value (.inr j)),
    fun j => analytic_at_orbit_coordinates hδ _ (integral_projection_criterion (.inr j)), ⟨fun i s => ⟨(hb _ (mem_place_ideal_iff hδ s.2)).2 i,
      ((hb _ (mem_place_ideal_iff hδ s.2)).1 (.inl i)).1.symm⟩, fun j s => ((hb _ (mem_place_ideal_iff hδ s.2)).1 (.inr j)).1.symm⟩,
    fun G => ?_, fun k hk => ?_, fun i => ?_, fun b => ?_⟩
  · refine Iff.trans (forall_congr' fun s => Eq.congr_left (congrArg (aeval · G) (funext fun k => by cases k <;> rfl)))
      ((constant_on_parameters_iff_eventually hδ (fun u => aeval (fun k => g (Q k) u) G)
        (fun u hu => analytic_at_aeval_1 _ u (fun k => integral_projection_criterion k u hu) G) 0).trans ⟨fun h => ?_, lift_compatibility_of_intertwining _ Q G⟩)
    simpa only [(g1 _).2] using h.self_of_nhds
  · obtain ⟨b, h⟩ := four_tuple_coordinates k hk
    exact ⟨p k, b * δ, fun s => by cases k <;> exact (h _).trans (by push_cast; ring)⟩
  · refine ⟨fun ⟨c, h⟩ => (hc (Q (.inl i))).1 ⟨AnalyticFieldExtensions_1.complex_differential_factor c, ?_⟩, fun h => ⟨_, fun s => h_loc_6351 (.inl i) h _⟩⟩
    filter_upwards [(constant_on_parameters_iff_eventually hδ _ (level_integer_value (.inl i)) c).1 h, unit_equation_ratio_height_le (.inl i)] with u h1 h2
    rw [← h2, h1]
    rfl
  · have hW : ∀ b : ι → ℤ, differential_continuity_condition_7.BoundedProjectionData (∑ j, b j • analytic_at_orbit_coordinates hδ _ (level_integer_value (.inr j))) ↔ IsAlgebraic ℚ (exi_136 b y) := fun b => by
      have scale_by_seven_fifths : AnalyticOnNhd ℂ (fun u => ∑ j, b j * Z (.inr j) u) (Metric.ball 0 δ) := fun u hu =>
        Finset.analyticAt_fun_sum _ fun j _ => analyticAt_const.mul (level_integer_value _ u hu)
      have hm : exi_136 b y ∈ IntermediateField.adjoin Alg_100 (Set.range P) := prod_mem fun j _ => zpow_mem (Q (.inr j)).2 _
      have h1 : ∀ᶠ u in 𝓝 0, g ⟨_, hm⟩ u = eval_product_coeff_relation (∑ j, b j * Z (.inr j) u) := by
        filter_upwards [lift_compatibility_of_intertwining (Option ι) (fun o => o.elim ⟨_, hm⟩ fun j => Q (.inr j)) (X none * ∏ j, X (some j) ^
          (-b j).toNat - ∏ j, X (some j) ^ (b j).toNat) (by simpa [sub_eq_zero, hQ, hP] using monomial_mul_negative_part b y hy),
          eventually_all.2 unit_equation_ratio_height_le] with u h2 h3
        have h4 : vanishes_on_lifts fun j => eval_product_coeff_relation (Z (.inr j) u) := fun j => Complex.exp_ne_zero _
        refine mul_right_cancel₀ (Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (h4 j))
          (Eq.trans ?_ ((congrArg (· * _) (eval_product_linear_combination _ _)).trans (monomial_mul_negative_part b _ h4)).symm)
        simpa [sub_eq_zero, ← h3, hφ] using h2
      refine Iff.trans (exists_congr fun c => Iff.trans (forall_congr' fun s => Eq.congr_left (by simp [analytic_at_orbit_coordinates]))
        (constant_on_parameters_iff_eventually hδ _ scale_by_seven_fifths c)) (Iff.trans ⟨fun ⟨c, h⟩ => ⟨eval_product_coeff_relation c, ?_⟩, fun ⟨c, h⟩ => ⟨∑ j, b j * Z (.inr j) 0, ?_⟩⟩
          (hc ⟨_, hm⟩))
      · filter_upwards [h, h1] with u h2 h3 using by rw [h3, h2]
      · filter_upwards [h, h1, (scale_by_seven_fifths 0 (Metric.mem_ball_self hδ)).continuousAt.tendsto.eventually
          (Metric.ball_mem_nhds _ one_pos)] with u h2 h3 h4
        obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1
          (h3.symm.trans (h2.trans (h.self_of_nhds.symm.trans h1.self_of_nhds)))
        rw [mul_comm (n : ℂ), ← mul_add, mul_right_inj' hπ] at hn
        rw [dist_eq_norm, hn, add_sub_cancel_left, Complex.norm_intCast] at h4
        rw [hn, Int.abs_lt_one_iff.1 (show |n| < 1 by exact_mod_cast h4), Int.cast_zero, add_zero]
    refine ⟨fun h => Submodule.subset_span ⟨⟨_, mem_algebraicClosure_iff.2 ((hW b).1 h)⟩, rfl⟩, fun h => ?_⟩
    induction h using Submodule.span_induction with
    | mem a ha => exact (hW a).2 (ha.choose_spec ▸ mem_algebraicClosure_iff.1 ha.choose.2)
    | zero => exact ⟨0, by simp⟩
    | add a a' _ _ h1 h2 =>
      obtain ⟨c, h1⟩ := h1
      obtain ⟨c', h2⟩ := h2
      exact ⟨c + c', fun s => by simp [← h1 s, ← h2 s, add_mul, Finset.sum_add_distrib]⟩
    | smul n a _ h1 =>
      obtain ⟨c, h1⟩ := h1
      exact ⟨n * c, fun s => by simp [← h1 s, Finset.mul_sum, mul_assoc]⟩

end

end differential_continuity_condition_7.scale_growth_condition
