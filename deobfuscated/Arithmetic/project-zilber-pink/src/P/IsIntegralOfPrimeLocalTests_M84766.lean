import P.ExistsChartForParameterFiber_M73177

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.filtration_degree_additivity
open Matrix Complex Metric Filter Topology
open W (BoundedCentralizerWitness isi_100 SubspaceDivisorData ThetaLevelHypotheses rational_matrix_point_condition CentralizerChartConditions saturated_subfield_valuation_obstruction)
open polynomial_differentiation_condition_1 (quadratic_forms_eq_sum_embeddings deriv_div_sub_of_eigenvectors ad_intertwine_mul_vec monomial_parameter_count_condition zilber_pink_height_conjecture prime_power_residue_ring finite_fiber_closure scale_dominance_valuation_extension polynomial_coefficient_condition_5 integrability_condition Mie_100)
open analytic_on_complex_ball (differential_height_family_condition sum_100 smooth_continuity_condition_2)
variable {D : IsHypersurfacePresentation}

theorem selected_approximation_error_le {S : Set ℂ} {m w : ℂ} {δ : ℝ} (hn : S.Nonempty) (hm : m ≠ 0) (h : ∀ b ∈ S, ‖b‖ ≤ 2⁻¹ ∧ ‖b * m - w‖ ≤ δ) :
    ‖complexity_select_option S * m - w‖ ≤ 2 * δ := by
  have e : ∀ b, ‖b - w / m‖ * ‖m‖ = ‖b * m - w‖ := fun b => by rw [← norm_mul, sub_mul, div_mul_cancel₀ _ hm]
  have := norm_selector_sub_le_twice_radius (w := w / m) (δ := δ / ‖m‖) hn fun b hb =>
    ⟨(h b hb).1, (le_div_iff₀ (norm_pos_iff.2 hm)).2 (e b ▸ (h b hb).2)⟩
  rwa [← mul_div_assoc, le_div_iff₀ (norm_pos_iff.2 hm), e] at this

section
variable {G X : Type} [Group G] [TopologicalSpace G] [MulAction G X] {e : ℕ} {d : Fin 2 → ℕ} {S : GermExpressionBound G X e d}
  {j : G → X → ℂ} {w : X → ℝ} (J : S.WeightedAutomorphyFactor j w)
include J
theorem GermExpressionBound.WeightedAutomorphyFactor.tendsto_of_flat_valuation_transfer (x : X) : j 1 x = 1 := mul_left_cancel₀ (J.eval_ne_zero_iff_eventually 1 x) (by simpa using (J.mul 1 1 x).symm)
theorem GermExpressionBound.WeightedAutomorphyFactor.exi_104 (g : G) (x : X) : j g⁻¹ (g • x) = (j g x)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← J.mul, inv_mul_cancel, J.tendsto_of_flat_valuation_transfer])
theorem GermExpressionBound.WeightedAutomorphyFactor.isi_100 (g : G) (v : ℂ) (k : ℕ) : ‖v‖ * √(w (g • S.y) ^ k) = ‖v / j g S.y ^ k‖ := by
  have a : w S.y = 1 := le_antisymm (J.wei_121 _).2.1 (by simpa [S.eventually_bounded_family_relation_of_mem_adjoin] using (J.wei_121 S.y).2.2)
  rw [eq_inv_of_mul_eq_one_left ((J.galois_valuation_estimate g S.y).trans a), inv_pow, ← pow_mul, mul_comm 2, pow_mul, Real.sqrt_inv,
    Real.sqrt_sq (by positivity), norm_div, norm_pow, div_eq_mul_inv]
end

theorem exists_scaled_comparison_maps {gp : prime_power_residue_ring} {e : ℕ} {d : Fin 2 → ℕ} {S : GermExpressionBound (compatible_transform_monoid gp D) D.X e d} (hy : S.y = frame_residual D) (hq : ∀ x z, S.q x z = √(deriv_div_sub_of_eigenvectors D x z))
    (J : S.WeightedAutomorphyFactor (fun g x => ad_intertwine_mul_vec D g x) fun x => sum_100 D x) {ι : Type} (l : ι → transform_compatible D.n ℝ) (f : ι → complex_coordinate_condition D.n ℝ → ℂ) (k : ℕ) (r : ℝ)
    (B : ℂ) : ∃ Φ : Mie_100 D.n → ℂ, Measurable Φ ∧ (∀ g, ‖Φ g‖ ≤ 1) ∧ ∀ g : compatible_transform_monoid gp D, Φ g.1 = complexity_select_option {b | ∃ (a : ι) (x : D.X),
      (g • x).1 ∈ ThetaLevelHypotheses D (l a) ∧ S.q S.y x < r ∧ f a (g • x).1 / ad_intertwine_mul_vec D g x ^ k / B = b} := by
  let witt_lift_binary_variable_weight : Mie_100 D.n → Set ℂ := fun g => {b | ∃ p : {p : ι × D.X // p.2.1 ∈ ThetaLevelHypotheses D (l p.1)},
    g ∈ {g : Mie_100 D.n | √(deriv_div_sub_of_eigenvectors D D.y₀ (of g *ᵥ p.1.2.1)) < r} ∧ f p.1.1 p.1.2 * ad_intertwine_mul_vec D (of g) p.1.2 ^ k / B = b}
  have co : Continuous (of : Mie_100 D.n → transform_compatible D.n ℝ) := continuous_id
  refine ⟨fun g => complexity_select_option (witt_lift_binary_variable_weight fun i j => (of g)⁻¹ i j), (measurable_selector_of_continuous_family (fun p => by
      have := (co.matrix_mulVec (continuous_const (y := p.1.2.1))).sub (continuous_const (y := D.y₀))
      exact isOpen_lt (this.dotProduct (continuous_const.matrix_mulVec this)).sqrt continuous_const) fun p =>
      (continuous_const.mul (((((continuous_const.matrix_mul (co.matrix_map continuous_ofReal)).matrix_mul
        continuous_const).matrix_mul continuous_const).add continuous_const).matrix_det.pow k)).div_const B).comp inst_matrix_inverse_regularity,
    fun _ => norm_selector_le_one _, fun g => ?_⟩
  have contract_wedge : (fun i j => (of g.1)⁻¹ i j : Mie_100 D.n) = (g⁻¹).1 := rfl
  refine (congrArg (fun m => complexity_select_option (witt_lift_binary_variable_weight m)) contract_wedge).trans (congrArg complexity_select_option (Set.ext fun b => ?_))
  have e1 : ∀ x : D.X, √(deriv_div_sub_of_eigenvectors D D.y₀ (of (g⁻¹).1 *ᵥ (g • x).1)) = S.q S.y x := fun x => by
    rw [hq, hy]; exact congrArg (fun z : D.X => √(deriv_div_sub_of_eigenvectors D D.y₀ z)) (inv_smul_smul g x)
  have e2 : ∀ a (x : D.X), f a (g • x).1 * ad_intertwine_mul_vec D (of (g⁻¹).1) (g • x).1 ^ k = f a (g • x).1 / ad_intertwine_mul_vec D g x ^ k := fun a x => by
    rw [div_eq_mul_inv, ← inv_pow]; exact congrArg (_ * · ^ k) (J.exi_104 g x)
  refine ⟨fun ⟨⟨⟨a, x⟩, hx⟩, p, q⟩ => ?_, fun ⟨a, x, hx, p, q⟩ =>
    ⟨⟨(a, g • x), hx⟩, (e1 x).trans_lt p, (congrArg (· / B) (e2 a x)).trans q⟩⟩
  obtain ⟨x, rfl⟩ : ∃ z, x = g • z := ⟨g⁻¹ • x, by simp⟩
  exact ⟨a, x, hx, (e1 x).symm.trans_lt p, (congrArg (· / B) (e2 a x)).symm.trans q⟩

theorem con_101 (cn : smooth_continuity_condition_2) (tr : monomial_parameter_count_condition) (norm_lt_one_of_trace_bounds : zilber_pink_height_conjecture) (gp : prime_power_residue_ring) (nu : finite_fiber_closure) (cl : scale_dominance_valuation_extension) (ap : polynomial_coefficient_condition_5) (pr : integrability_condition) : saturated_subfield_valuation_obstruction :=
    fun D t η h1 h2 hη => by
  obtain ⟨e, d, S, μ, hy, hq, hN, hΛ, hA, hl, J, -⟩ :=
    map_aeval_eq_zero_of_ker_le tr norm_lt_one_of_trace_bounds gp nu cl (t := t) ⟨fun i => ⟨(h1 i).1, (h1 i).2.1, (h1 i).2.2, (frame_residual D).2⟩, h2⟩
  replace J := J cn
  obtain ⟨C, hC⟩ := pr D
  obtain ⟨B, hB⟩ : ∃ B : ℂ, ‖B‖ = 2 * Real.exp S.c := ⟨(2 * Real.exp S.c : ℝ), Complex.norm_of_nonneg (by positivity)⟩
  have differential_field_condition_11 : 2 ≤ ‖B‖ := by linarith [Real.one_le_exp S.annihilate_creation_prod_of_vanish.le]
  have constantZero_1 : 0 < ‖B‖ := by linarith
  have vector_submodule_of_matrix := norm_pos_iff.1 constantZero_1
  obtain ⟨R, c₁, hR⟩ := hC (1 / 8 / ‖B‖) (by positivity)
  obtain ⟨δ, δ0, hδ⟩ := J.fin ap hη (R := |R| + 1) (by positivity) (ε := 1 / 12) (by norm_num)
  obtain ⟨c₂, h₂⟩ := eventually_exists_inverse_sqrt_scale hδ
  refine ⟨max (max c₁ c₂) ⌈C * ‖B‖⌉₊, fun k hk Γ Ω ι _ s l K f W hΓ _ hγ hf hK => ?_⟩
  rw [max_le_iff, max_le_iff] at hk
  obtain ⟨τ, t0, hτ, shifted_commutator_sandwich_eq_zero, mul_106⟩ := h₂ k hk.1.2
  rw [mul_106] at W
  have analytic_jet_coordinates : ∀ g : compatible_transform_monoid gp D, (g • S.y).1 = g.1 *ᵥ D.y₀ := fun g => by rw [hy]; rfl
  have H := hτ k shifted_commutator_sandwich_eq_zero {x | x.1 ∈ Ω} ι s (fun a => {x | x.1 ∈ ThetaLevelHypotheses D (l a)}) (fun a g => l a * g.1 = g.1 * t (s a)) (fun a x => f a x)
    ⟨fun a g hg x => (projection_sum_smul_eq_self g hg x).trans (hΛ _ _).symm,
      fun a x hx => let ⟨h, m, e, c⟩ := W.cls a x hx; ⟨⟨h, m⟩, Subtype.ext ((analytic_jet_coordinates _).trans e), c⟩,
      fun h hh i => by
        obtain ⟨a, rfl, u, m, n, c⟩ := W.den h.1 h.2 (analytic_jet_coordinates h ▸ hh) i
        exact ⟨a, rfl, ⟨u, m⟩, (hN _ _).2 n, c⟩,
      fun h hh a b uniform_bound_self_adjoint_integral_matrix exists_subst_hom_preserving_constant u hu v wed_100 fa fb x hx q => by
        rw [hq, analytic_jet_coordinates] at q
        obtain ⟨z, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype, unit_equation_ratio_height_le⟩ := W.finite_condition_of_valuation h.1 h.2 (analytic_jet_coordinates h ▸ hh) a b uniform_bound_self_adjoint_integral_matrix exists_subst_hom_preserving_constant ⟨u, u.2, (hN _ _).1 hu, by rw [← uniform_bound_self_adjoint_integral_matrix]; exact fa⟩
          ⟨v, v.2, (hN _ _).1 wed_100, by rw [← exists_subst_hom_preserving_constant]; exact fb⟩ x.1 hx ⟨x.2, (Real.sqrt_le_iff.1 q).2⟩
        exact ⟨⟨z, determinant_product_equations_of_fintype⟩, W.sub a b map_zeta_ratio_inv_action, by rw [hq]; exact Real.sqrt_le_iff.2 ⟨sq_nonneg τ, unit_equation_ratio_height_le⟩, hK a b z map_zeta_ratio_inv_action⟩,
      fun a => hl _ (hf a).1⟩ fun a x hx => by
      have := pow_le_one₀ (n := 2) (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)) ((hf a).2 x hx)
      rwa [mul_pow, Real.sq_sqrt (pow_nonneg (J.wei_121 x).1.le k)] at this
  obtain ⟨Φ, m1, dot_product_singleton_words, abs_sum_le_of_forall_le⟩ := exists_scaled_comparison_maps hy hq J l f k (δ * τ) B
  obtain ⟨u, ⟨u0, u1, h_mem_471⟩, mem_subfield_of_algebraic_sequence⟩ := hR k hk.1.1 Φ m1 dot_product_singleton_words
  refine ⟨fun y => u y * B, ⟨_, u1.mul_const B, fun y m => congrArg (· * B) (h_mem_471 y m)⟩, fun y m => ⟨?_, fun γ n => ?_⟩,
    fun a y m h_mem_2487 => ?_⟩
  · obtain ⟨g, e⟩ := S.tr ⟨y, m⟩
    have := mul_le_mul_of_nonneg_right (mem_subfield_of_algebraic_sequence g.1 g.2).1 constantZero_1.le
    rw [← analytic_jet_coordinates, e] at this
    refine le_trans (le_of_eq ?_) (this.trans ((Nat.le_ceil _).trans (Nat.cast_le.2 (le_max_right _ _))))
    simp only [isi_100, norm_mul]; ring
  · let γ' : compatible_transform_monoid gp D := ⟨γ.1, (hΓ γ n).1⟩
    have key : ∀ a (g : compatible_transform_monoid gp D) (x : D.X), (((γ' * g) • x).1 ∈ ThetaLevelHypotheses D (l ((⟨γ, n⟩ : Γ) • a)) ↔ (g • x).1 ∈ ThetaLevelHypotheses D (l a)) ∧
        ((g • x).1 ∈ ThetaLevelHypotheses D (l a) → f ((⟨γ, n⟩ : Γ) • a) ((γ' * g) • x).1 / ad_intertwine_mul_vec D (γ' * g).1 x ^ k =
          f a (g • x).1 / ad_intertwine_mul_vec D g x ^ k) := fun a g x => by
      obtain ⟨-, p, q⟩ := hγ ⟨γ, n⟩ a
      rw [mul_smul, show ad_intertwine_mul_vec D (γ' * g).1 x = _ from J.mul γ' g x, mul_pow]
      exact ⟨projection_sum_smul_eq_self γ' p _, fun h => (congrArg (· / _) (q _ h)).trans (mul_div_mul_left _ _ (pow_ne_zero k (J.eval_ne_zero_iff_eventually γ' (g • x))))⟩
    have := (mem_subfield_of_algebraic_sequence γ.1 γ'.2).2.1 (fun g scaled_observable_preserves_invariant_tensors => (abs_sum_le_of_forall_le (γ' * ⟨g, scaled_observable_preserves_invariant_tensors⟩)).trans ((abs_sum_le_of_forall_le ⟨g, scaled_observable_preserves_invariant_tensors⟩).trans (congrArg complexity_select_option ?_)).symm) y m
    · exact (congrArg (· * B) this).trans (mul_assoc _ _ _)
    · refine Set.ext fun b => ⟨fun ⟨a, x, p, q, r⟩ => ⟨_, x, (key a _ x).1.2 p, q, by rw [(key a _ x).2 p, r]⟩,
        fun ⟨a, x, p, q, r⟩ => ?_⟩
      obtain ⟨a, rfl⟩ : ∃ a', a = (⟨γ, n⟩ : Γ) • a' := ⟨(⟨γ, n⟩ : Γ)⁻¹ • a, by simp⟩
      have p' := (key a _ x).1.1 p
      exact ⟨a, x, p', q, by rw [← (key a _ x).2 p', r]⟩
  · obtain ⟨g, e⟩ := S.tr ⟨y, m.1⟩
    obtain rfl : (g • S.y).1 = y := congrArg Subtype.val e
    obtain ⟨φ, p1, p2⟩ := H g fun x hx => h_mem_2487 x ⟨x.2, (Real.sqrt_le_iff.1 (hq _ _ ▸ hx)).2⟩
    have lt : ∀ x : D.X, k * deriv_div_sub_of_eigenvectors D D.y₀ x < R → S.q S.y x < (|R| + 1) * τ := fun x h => by
      rw [hq, hy]
      refine (Real.sqrt_lt' (by positivity)).2 (show deriv_div_sub_of_eigenvectors D D.y₀ x < _ from ?_)
      have a1 := mul_lt_mul_of_pos_right h (pow_pos t0 2)
      rw [mul_right_comm, shifted_commutator_sandwich_eq_zero, one_mul] at a1
      rw [mul_pow]
      exact a1.trans_le (mul_le_mul_of_nonneg_right (by nlinarith [le_abs_self R, abs_nonneg R]) (sq_nonneg τ))
    have evr_100 := (mem_subfield_of_algebraic_sequence g.1 g.2).2.2 (fun x => φ (μ (D.co D.y₀ x)) / B) (2 * (1 / 12 / ‖B‖)) ⟨fun ξ => φ (μ ξ) * B⁻¹,
      (p1.comp μ.differentiableOn (by
        rintro _ ⟨x, ⟨a1, a2⟩, rfl⟩; exact ⟨⟨x, a1⟩, lt _ a2, hA _⟩)).mul_const _, fun _ _ => div_eq_mul_inv _ _⟩ fun g' m' h' => by
      obtain ⟨⟨a, x, bracket_quadratic_form_le, definable_formula_exists_arrays⟩, eva_104⟩ := p2 ⟨g', m'⟩ (lt _ (by rwa [analytic_jet_coordinates]))
      rw [show Φ (g.1 * g' : transform_compatible D.n ℝ) = _ from abs_sum_le_of_forall_le (g * ⟨g', m'⟩)]
      refine selected_approximation_error_le ⟨_, a, x, bracket_quadratic_form_le, definable_formula_exists_arrays, rfl⟩ (pow_ne_zero k (J.eval_ne_zero_iff_eventually ⟨g', m'⟩ (frame_residual D))) ?_
      rintro _ ⟨a, x, bracket_quadratic_form_le, definable_formula_exists_arrays, rfl⟩
      obtain ⟨definable_exists_finite_coefficient_data, normal_level_polynomial_bound⟩ := eva_104 a x bracket_quadratic_form_le definable_formula_exists_arrays
      rw [hA, analytic_jet_coordinates, hy] at normal_level_polynomial_bound
      refine ⟨by rw [norm_div, div_le_iff₀ constantZero_1]; linarith, ?_⟩
      rw [div_mul_eq_mul_div, ← sub_div, norm_div]
      exact div_le_div_of_nonneg_right normal_level_polynomial_bound constantZero_1.le
    have blm_100 := ((p2 1 (by rw [one_smul, S.eventually_bounded_family_relation_of_mem_adjoin]; positivity)).2 a S.y (by rwa [mul_one]) (by rw [S.eventually_bounded_family_relation_of_mem_adjoin]; positivity)).2
    have def_100 := (J.isi_100 g (f a (g • S.y).1) k).symm.trans_le ((hf a).2 _ m)
    refine (J.isi_100 g _ k).trans_le ?_
    rw [show ad_intertwine_mul_vec D (1 : compatible_transform_monoid gp D).1 S.y = 1 from J.tendsto_of_flat_valuation_transfer _, one_pow, mul_one, mul_one, one_smul, hA] at blm_100
    rw [← analytic_jet_coordinates, show D.y₀ = S.y.1 from (congrArg Subtype.val hy).symm] at evr_100
    rw [show D.y₀ = S.y.1 from (congrArg Subtype.val hy).symm] at blm_100
    simp only [Pi.sub_apply]
    generalize φ _ = P, ad_intertwine_mul_vec D g.1 S.y.1 ^ k = m, f a _ = F, u _ = U at *
    have par_102 : ‖P / B‖ ≤ 1 := by
      rw [norm_div, div_le_one constantZero_1]
      linarith [norm_sub_norm_le P (F / m), norm_sub_rev P (F / m)]
    have auxiliary_height_bound : ‖U / m - P / B‖ ≤ 5 / 12 / ‖B‖ := evr_100.trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl par_102) (by positivity))).trans (le_of_eq (by ring)))
    rw [le_div_iff₀ constantZero_1, ← norm_mul, sub_mul, div_mul_cancel₀ _ vector_submodule_of_matrix, div_mul_eq_mul_div] at auxiliary_height_bound
    rw [sub_div]
    linarith [norm_sub_le_norm_sub_add_norm_sub (U * B / m) P (F / m), norm_sub_rev P (F / m)]
end finite_scale_index.filtration_degree_additivity
