import P.ImaginaryUnitSmulTwice_M98841
set_option autoImplicit false
noncomputable section
namespace SiegelGeometry.weighted_degree_sequence_condition
open Matrix Complex Filter Topology Metric
open SiegelGeometry.holds_for_admissible_forms (coordinate_linear_map_2 invariant_forms_submodule sym scalar_tower_polynomial_comparison weight_submonoid act_on_analytic_coordinates lift_paired_indices integral_matrix_over_ring period_relation_action EquivariantFiltrationFamily conjugate_point_condition exists_rational_matrix_polynomials InvariantPrincipalOpenData matrix_point_compatibility exists_integral_lift_of_integer RelatedMatrixImages)
open MvPolynomial (eval)

section
variable {X Y : Type} {r : X → X → Prop} {k m : ℕ} {a b c : X}
theorem arithmetic_zero_iff_eq : ArithmeticHypotheses r 0 a b ↔ a = b :=
  ⟨fun ⟨_, h0, h1, _⟩ => h0.symm.trans h1, fun h => ⟨fun _ => a, rfl, h, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩⟩
theorem chain_succ_iff : ArithmeticHypotheses r (k + 1) a c ↔ ∃ b, ArithmeticHypotheses r k a b ∧ r b c := by
  constructor
  · rintro ⟨x, h0, h1, h2⟩
    exact ⟨x k, ⟨x, h0, rfl, fun i hi => h2 i (by omega)⟩, h1 ▸ h2 k (by omega)⟩
  · rintro ⟨b, ⟨x, h0, h1, h2⟩, h3⟩
    refine ⟨fun i => if i ≤ k then x i else c, by simpa using h0, by simp, fun i hi => ?_⟩
    by_cases h : i < k
    · simpa [h.le, Nat.succ_le_of_lt h] using h2 i h
    · obtain rfl : i = k := by omega
      simpa [h1] using h3
theorem arithmetic_hypotheses_one_iff : ArithmeticHypotheses r 1 a b ↔ r a b := by simp [chain_succ_iff, arithmetic_zero_iff_eq]
theorem ArithmeticHypotheses.generic_point_degree_comparison (global_bound_of_local_estimates_1 : k ≤ m) (hb : r b b) (h : ArithmeticHypotheses r k a b) : ArithmeticHypotheses r m a b := by
  induction m, global_bound_of_local_estimates_1 using Nat.le_induction with
  | base => exact h
  | succ n _ ih => exact chain_succ_iff.2 ⟨b, ih, hb⟩
theorem ArithmeticHypotheses.trans (h : ArithmeticHypotheses r k a b) (h' : ArithmeticHypotheses r m b c) : ArithmeticHypotheses r (k + m) a c := by
  induction m generalizing c with
  | zero => exact arithmetic_zero_iff_eq.1 h' ▸ h
  | succ n ih =>
    obtain ⟨y, h1, h2⟩ := chain_succ_iff.1 h'
    exact chain_succ_iff.2 ⟨y, ih h1, h2⟩
theorem ArithmeticHypotheses.symm (hs : ∀ x y, r x y → r y x) (h : ArithmeticHypotheses r k a b) : ArithmeticHypotheses r k b a := by
  induction k generalizing b with
  | zero => exact arithmetic_zero_iff_eq.2 (arithmetic_zero_iff_eq.1 h).symm
  | succ n ih =>
    obtain ⟨y, h1, h2⟩ := chain_succ_iff.1 h
    rw [add_comm]
    exact (arithmetic_hypotheses_one_iff.2 (hs _ _ h2)).trans (ih h1)
theorem ArithmeticHypotheses.map {r' : Y → Y → Prop} (f : X → Y) (hf : ∀ x y, r x y → r' (f x) (f y)) (h : ArithmeticHypotheses r k a b) :
    ArithmeticHypotheses r' k (f a) (f b) := by
  obtain ⟨x, h0, h1, h2⟩ := h
  exact ⟨fun i => f (x i), congrArg f h0, congrArg f h1, fun i hi => hf _ _ (h2 i hi)⟩
theorem ArithmeticHypotheses.flat (h : ArithmeticHypotheses (ArithmeticHypotheses r k) m a b) : ArithmeticHypotheses r (m * k) a b := by
  induction m generalizing b with
  | zero => rw [zero_mul]; exact arithmetic_zero_iff_eq.2 (arithmetic_zero_iff_eq.1 h)
  | succ n ih =>
    obtain ⟨y, h1, h2⟩ := chain_succ_iff.1 h
    rw [Nat.succ_mul]
    exact (ih h1).trans h2
theorem arithmetic_hypotheses_refl (hb : r b b) : ArithmeticHypotheses r k b b := (arithmetic_zero_iff_eq.2 rfl).generic_point_degree_comparison (Nat.zero_le _) hb
end

theorem analytic_induction_bound : com_125 := fun _ _ _ _ _ _ _ _ _ =>
  ⟨ArithmeticHypotheses.generic_point_degree_comparison, ArithmeticHypotheses.trans, ArithmeticHypotheses.symm, arithmetic_hypotheses_one_iff.symm, ArithmeticHypotheses.map, ArithmeticHypotheses.flat⟩

theorem arithmetic_estimate_of_core_hypotheses : stabilizer_lift_compatibility_of_local_data := by
  classical
  intro _ G X _ _ r F EvenAutomorphicFunctionConditions T k f₀ hr hs hi hF h_loc_2794 hj hT h0
  set A := ArithmeticHypotheses r (2 * k + 1) with hA
  have ConjugateIntegralOrder : ∀ x, A x x := fun x => arithmetic_hypotheses_refl (hr x)
  have As : ∀ x y, A x y → A y x := fun x y h => h.symm hs
  have complex_neighborhood_condition : ∀ (γ : G) x y, A x y → A (γ • x) (γ • y) := fun γ x y h => h.map _ (hi γ)
  have ind : ∀ Q : X → Prop, Q f₀ → (∀ f ∈ F, ∀ f' ∈ F, Q f → A f f' → Q f') → ∀ f ∈ F, Q f := by
    intro Q q0 qs f hf
    have : ∀ x, Relation.ReflTransGen (fun x y => r x y ∧ x ∈ EvenAutomorphicFunctionConditions ∧ y ∈ EvenAutomorphicFunctionConditions) f₀ x →
        ∀ f ∈ F, ArithmeticHypotheses r k x f → Q f := by
      intro x hx
      induction hx with
      | refl => exact fun f hf h => qs _ h0 _ hf q0 (h.generic_point_degree_comparison (by omega) (hr _))
      | tail _ h2 ih =>
        intro f hf h
        obtain ⟨f1, hf1, h1⟩ := h_loc_2794 _ h2.2.1
        refine qs _ hf1 _ hf (ih _ hf1 h1) ?_
        have := ((h1.symm hs).trans (arithmetic_hypotheses_one_iff.2 h2.1)).trans h
        rwa [show k + 1 + k = 2 * k + 1 by ring] at this
    exact this f (hj _ h0 _ hf) f hf (arithmetic_hypotheses_refl (hr _))
  let B : ℕ → X → Prop := fun j f => ∃ γ : G, ArithmeticHypotheses A j f₀ (γ • f)
  have pair_indexed_matrix : ∀ j f, B j f → B (j + 1) f := fun j f ⟨γ, h⟩ => ⟨γ, h.generic_point_degree_comparison (by omega) (ConjugateIntegralOrder _)⟩
  have IsRationalIsomorphismWithDenominators : ∀ j (γ : G) f, B j (γ • f) ↔ B j f := fun j γ f =>
    ⟨fun ⟨δ, h⟩ => ⟨δ * γ, by rwa [mul_smul]⟩, fun ⟨δ, h⟩ => ⟨δ * γ⁻¹, by rwa [mul_smul, inv_smul_smul]⟩⟩
  have constantZero_1 : ∀ j, B j f₀ := fun j => ⟨1, by rw [one_smul]; exact arithmetic_hypotheses_refl (ConjugateIntegralOrder _)⟩
  have scaled_span_pow_mul_mem : ∀ j, (∀ f ∈ F, B j f) ∨ j + 1 ≤ (T.filter (B j)).card := by
    intro j
    induction j with
    | zero =>
      obtain ⟨γ, hγ⟩ := hT _ h0
      exact Or.inr (Finset.card_pos.2 ⟨_, Finset.mem_filter.2 ⟨hγ, (IsRationalIsomorphismWithDenominators _ _ _).2 (constantZero_1 _)⟩⟩)
    | succ j ih =>
      rcases ih with ih | ih
      · exact Or.inl fun f hf => pair_indexed_matrix _ _ (ih f hf)
      by_cases hc : ∀ f ∈ F, B (j + 1) f → B j f
      · refine Or.inl fun f hf => pair_indexed_matrix _ _ (ind (B j) (constantZero_1 _) ?_ f hf)
        rintro f _ f' hf' ⟨γ, h⟩ ha
        exact hc _ hf' ⟨γ, chain_succ_iff.2 ⟨_, h, complex_neighborhood_condition γ _ _ ha⟩⟩
      · push Not at hc
        obtain ⟨f, hf, h1, h2⟩ := hc
        obtain ⟨γ, hγ⟩ := hT _ hf
        refine Or.inr (lt_of_le_of_lt ih (Finset.card_lt_card ⟨fun t ht => ?_, fun hsub => ?_⟩))
        · exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 ht).1, pair_indexed_matrix _ _ (Finset.mem_filter.1 ht).2⟩
        · exact h2 ((IsRationalIsomorphismWithDenominators _ _ _).1 (Finset.mem_filter.1 (hsub (Finset.mem_filter.2 ⟨hγ, (IsRationalIsomorphismWithDenominators _ _ _).2 h1⟩))).2)
  have all : ∀ f ∈ F, B T.card f := (scaled_span_pow_mul_mem T.card).resolve_right fun h => by
    have := Finset.card_filter_le T (B T.card)
    omega
  refine ⟨?_, fun f hf => ?_⟩
  · rw [eq_top_iff]
    intro γ _
    have := ind (fun y => ∀ γ' : G, ArithmeticHypotheses A T.card f₀ (γ' • y) → γ'⁻¹ ∈ Submonoid.closure
      {γ : G | ArithmeticHypotheses r ((2 * T.card + 1) * (2 * k + 1)) f₀ (γ • f₀)}) ?_ ?_ (γ • f₀) (hF _ _ h0) γ⁻¹
      (by rw [inv_smul_smul]; exact arithmetic_hypotheses_refl (ConjugateIntegralOrder _))
    · simpa using this
    · intro γ' h
      refine Submonoid.subset_closure (ArithmeticHypotheses.flat ?_)
      have := (h.map _ (complex_neighborhood_condition γ'⁻¹)).symm As
      rw [inv_smul_smul] at this
      exact this.generic_point_degree_comparison (by omega) (ConjugateIntegralOrder _)
    · intro f hf f' _ ih ha γ' h
      obtain ⟨γ₁, h1⟩ := all f hf
      rw [show γ'⁻¹ = γ₁⁻¹ * (γ₁ * γ'⁻¹) by group]
      refine mul_mem (ih _ h1) (Submonoid.subset_closure (ArithmeticHypotheses.flat ?_))
      have h2 := (h.map _ (complex_neighborhood_condition (γ₁ * γ'⁻¹))).symm As
      rw [mul_smul γ₁ γ'⁻¹ (γ' • f'), inv_smul_smul] at h2
      have := (h1.trans (arithmetic_hypotheses_one_iff.2 (complex_neighborhood_condition γ₁ _ _ ha))).trans h2
      rwa [show T.card + 1 + T.card = 2 * T.card + 1 by ring] at this
  · obtain ⟨γ, h⟩ := all f hf
    exact ⟨γ, ArithmeticHypotheses.flat (h.generic_point_degree_comparison (by omega) (ConjugateIntegralOrder _))⟩

def restrict_to_line_1 {d : Type} (h : MvPolynomial d ℂ) (b o : d → ℂ) : Polynomial ℂ :=
  MvPolynomial.aeval (fun i => Polynomial.C (b i) + Polynomial.X * Polynomial.C (o i)) h
theorem eval_restrict_to_line_1 {d : Type} (h : MvPolynomial d ℂ) (b o : d → ℂ) (t : ℂ) :
    (restrict_to_line_1 h b o).eval t = eval (b + t • o) h := by
  unfold restrict_to_line_1
  rw [← Polynomial.coe_aeval_eq_eval, MvPolynomial.comp_aeval_apply]
  change MvPolynomial.eval (fun i => Polynomial.aeval t
    (Polynomial.C (b i) + Polynomial.X * Polynomial.C (o i))) h = _
  congr 2
  funext i
  simp only [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rfl
theorem restrict_to_line_ne_zero {d : Type} {h : MvPolynomial d ℂ} {b : d → ℂ} (hb : eval b h ≠ 0) (o : d → ℂ) :
    restrict_to_line_1 h b o ≠ 0 := fun h0 => hb (by
  have := eval_restrict_to_line_1 h b o 0
  rw [h0, Polynomial.eval_zero, zero_smul, add_zero] at this
  exact this.symm)
theorem line_vanishing_eq_roots {d : Type} {h : MvPolynomial d ℂ} {b : d → ℂ} (hb : eval b h ≠ 0) (o : d → ℂ) :
    homogeneous_pullback_vanishing h b o = ((restrict_to_line_1 h b o).roots.toFinset : Set ℂ) := by
  ext t
  rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots (restrict_to_line_ne_zero hb o), Polynomial.IsRoot, eval_restrict_to_line_1]
  rfl
theorem homogeneous_pullback_vanishing_finite {d : Type} {h : MvPolynomial d ℂ} {b : d → ℂ} (hb : eval b h ≠ 0) (o : d → ℂ) :
    (homogeneous_pullback_vanishing h b o).Finite := line_vanishing_eq_roots hb o ▸ Finset.finite_toSet _

theorem polynomial_continuity_condition_holds : polynomial_nonvanishing_locus_properties := by
  intro d _ D b w r hD
  constructor
  · refine isPreconnected_of_forall_pair fun x hx y hy => ?_
    have hfin := homogeneous_pullback_vanishing_finite hx.2 (y - x)
    let γ : ℝ → ℝ → d → ℂ := fun s t => x + ((t : ℂ) + (s * (t * (1 - t)) : ℝ) * I) • (y - x)
    have hγ : Continuous fun z : ℝ × ℝ => γ z.1 z.2 := by simp only [γ]; fun_prop
    have exi_115 : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ t ∈ Set.Icc (0 : ℝ) 1, γ s t ∈ ball w r := by
      refine isCompact_Icc.eventually_forall_of_forall_eventually fun t ht => ?_
      refine hγ.continuousAt.eventually_mem (isOpen_ball.mem_nhds ?_)
      have := (convex_ball w r).add_smul_sub_mem hx.1 hy.1 ht
      simpa [γ] using this
    obtain ⟨s, hs, hs'⟩ := ((infinite_of_mem_nhds (0 : ℝ) exi_115).sdiff
      (hfin.image fun p => p.im / (p.re * (1 - p.re)))).nonempty
    refine ⟨γ s '' Set.Icc 0 1, ?_, ⟨0, by simp, by simp [γ]⟩, ⟨1, by simp, by simp [γ]⟩,
      isPreconnected_Icc.image _ (hγ.comp (Continuous.prodMk_right s)).continuousOn⟩
    rintro _ ⟨t, ht, rfl⟩
    refine ⟨hs t ht, fun h0 => ?_⟩
    have t0 : t ≠ 0 := by rintro rfl; exact hx.2 (by simpa [γ] using h0)
    have t1 : 1 - t ≠ 0 := by
      intro h1
      obtain rfl : t = 1 := by linarith
      exact hy.2 (by simpa [γ] using h0)
    refine hs' ⟨(t : ℂ) + (s * (t * (1 - t)) : ℝ) * I, ?_, ?_⟩
    · show eval _ D = 0
      rw [← h0]; congr 2; simp only [γ]; abel
    · simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, I_re, add_re, mul_re, mul_zero, mul_one, add_zero,
        zero_add, sub_zero]
      exact mul_div_cancel_right₀ _ (mul_ne_zero t0 t1)
  · obtain ⟨x0, hx0⟩ : ∃ x0, eval x0 D ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hD (MvPolynomial.funext fun x => by simpa using hc x)
    intro z
    have hd := (homogeneous_pullback_vanishing_finite hx0 (z - b - x0)).countable.dense_compl ℝ 1
    have := map_mem_closure (f := fun t : ℂ => b + (x0 + t • (z - b - x0))) (t := {x | eval (x - b) D ≠ 0})
      (by fun_prop) hd (fun t ht => by simpa [homogeneous_pullback_vanishing] using ht)
    simpa using this

theorem analytic_at_weighted_composite (tensor_valuation_bound : holds_for_admissible_forms.continuous_derivative_bound_3) {g : ℕ} {e E : Type} [Fintype e] [NormedAddCommGroup E] [NormedSpace ℂ E] (γ : GermExpressionBound g)
    {σ : E → EquivariantFiltrationFamily g e} {x : E} (hσ : AnalyticAt ℂ σ x) (hx : (σ x).1 ∈ weight_submonoid g) :
    AnalyticAt ℂ (fun y => exists_rational_matrix_polynomials γ (σ y)) x :=
  ((((tensor_valuation_bound g).2.2 γ).1 _ hx).comp_of_eq (f := fun y => (σ y).1) (analyticAt_fst.comp hσ) rfl).prod
    (analyticAt_snd.comp hσ)

theorem principal_open_analytic_bound (tensor_valuation_bound : holds_for_admissible_forms.continuous_derivative_bound_3) {g : ℕ} {d e : Type} [Fintype d] [Fintype e] {h : MvPolynomial d ℂ}
    {S : Set (conjugate_point_condition g d e)} {Γ : Subgroup (GermExpressionBound g)} (hc : InvariantPrincipalOpenData h S Γ) (hH : conjugate_set_condition_1 S) {b : d → ℂ} (hb : eval b h ≠ 0) :
    ∃ r > 0, ∀ p ∈ S, p.1 ∈ ball b r → ∃ σ : (d → ℂ) → EquivariantFiltrationFamily g e, AnalyticOnNhd ℂ σ (ball b r) ∧
      (∀ x ∈ ball b r, (x, σ x) ∈ S) ∧ σ p.1 = p.2 := by
  obtain ⟨r, hr, 𝓑, -, h1, h2⟩ := hc.loc b hb
  refine ⟨r, hr, fun p hp hpb => ?_⟩
  obtain ⟨γ, hγ, σ, hσ, e1⟩ := h2 p hp hpb
  exact ⟨fun x => exists_rational_matrix_polynomials γ (σ x), fun x hx => analytic_at_weighted_composite tensor_valuation_bound γ ((h1 σ hσ).1 x hx) (hH _ ((h1 σ hσ).2 x hx)),
    fun x hx => hc.der_100 γ hγ _ ((h1 σ hσ).2 x hx), e1.symm⟩

end SiegelGeometry.weighted_degree_sequence_condition
