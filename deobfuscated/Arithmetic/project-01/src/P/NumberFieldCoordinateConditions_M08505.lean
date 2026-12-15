import P.BoundedLatticePairsOfMem_M20449

set_option autoImplicit false
noncomputable section

open Filter Topology Complex
open scoped ContDiff

namespace ProjectiveVarieties_1.centralizes_rational_vector
namespace polynomial_differential_condition_11
variable {n : ℕ}

def smooth_transition_chain_rule (A : E n →L[ℝ] E n) : ℂ := (exists_section_derivative_matrix (A - dist_le_of_approximates_linear A)).det

theorem polynomial_expression_bound_map_of_monomials (X : E n →L[ℝ] E n) : is_admissible_operator (X - dist_le_of_approximates_linear X) := fun y => by
  have e : I • I • y = -y := by rw [smul_smul, I_mul_I, neg_one_smul]
  funext i
  simp only [dist_le_of_approximates_linear, coordinate_relation_set, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, e, map_neg, Pi.sub_apply, Pi.smul_apply, Pi.add_apply,
    Pi.neg_apply, smul_eq_mul, real_smul]
  push_cast
  linear_combination (1 / 2 * X (I • y) i) * I_mul_I

theorem section_derivative_matrix_id_1 : exists_section_derivative_matrix (.id ℝ (E n)) = 1 := by
  ext i j
  simp [exists_section_derivative_matrix, Pi.single_apply, Matrix.one_apply]

theorem continuous_at_gram_of_coordinates : Continuous (smooth_transition_chain_rule : (E n →L[ℝ] E n) → ℂ) := by
  refine Continuous.matrix_det (continuous_matrix fun i j => ?_)
  have h : ∀ v : E n, Continuous fun A : E n →L[ℝ] E n => A v := fun v => continuous_id.clm_apply continuous_const
  exact (continuous_apply i).comp ((h _).sub (((h _).add ((coordinate_relation_set n).continuous.comp (h _))).const_smul (1 / 2 : ℝ)))

section
variable (g : smooth_map_condition)
include g
theorem jacobian_comp_left {A : E n →L[ℝ] E n} (h : is_admissible_operator A) (X : E n →L[ℝ] E n) : smooth_transition_chain_rule (A ∘L X) = (exists_section_derivative_matrix A).det * smooth_transition_chain_rule X := by
  obtain ⟨-, -, a, b, -⟩ := (g n).1 A h
  rw [smooth_transition_chain_rule, (b X).1, ← ContinuousLinearMap.comp_sub, a, Matrix.det_mul, smooth_transition_chain_rule]
theorem jacobian_comp_right {A : E n →L[ℝ] E n} (h : is_admissible_operator A) (X : E n →L[ℝ] E n) : smooth_transition_chain_rule (X ∘L A) = smooth_transition_chain_rule X * (exists_section_derivative_matrix A).det := by
  rw [smooth_transition_chain_rule, (((g n).1 A h).2.2.2.1 X).2, ← ContinuousLinearMap.sub_comp, ((g n).1 _ (polynomial_expression_bound_map_of_monomials X)).2.2.1, Matrix.det_mul, smooth_transition_chain_rule]
theorem jacobian_id : smooth_transition_chain_rule (.id ℝ (E n)) = 1 := by
  rw [smooth_transition_chain_rule, ((g n).1 (.id ℝ _) fun _ => rfl).2.2.2.2.1, sub_zero, section_derivative_matrix_id_1, Matrix.det_one]
end

variable {Z₀ Z : CompactChartedSpace n}
def differential_anticommutes_with_action (Φ : Z₀.M ≃ₜ Z.M) (x : Z₀.M) : ℂ :=
  smooth_transition_chain_rule (fderiv ℝ (chartAt (E n) (Φ x) ∘ Φ ∘ (chartAt (E n) x).symm) (chartAt (E n) x x))

theorem transition_factor_refl (g : smooth_map_condition) (d : polynomial_bound_condition_3) (x : Z.M) : differential_anticommutes_with_action (Homeomorph.refl Z.M) x = 1 := by
  have := ((d n Z).2.1 x).1
  rw [toP, (chartAt (E n) x).left_inv (mem_chart_source _ x)] at this
  exact (congrArg smooth_transition_chain_rule this).trans (jacobian_id g)

theorem exists_column_choice_for_det_product (g : smooth_map_condition) (d : polynomial_bound_condition_3) (Φ : Z₀.M ≃ₜ Z.M) {c₀ : AnalyticLocalSection n Z₀.M} {c : AnalyticLocalSection n Z.M} (h₀ : differentiable_chart_transitions c₀) (h : differentiable_chart_transitions c)
    {x : Z₀.M} (m₀ : x ∈ c₀.source) {ψ : E n → E n} {A : E n →L[ℝ] E n} (hψ : HasFDerivAt ψ A (c₀ x))
    (e : ∀ᶠ y in 𝓝 (c₀ x), Φ (c₀.symm y) ∈ c.source ∧ c (Φ (c₀.symm y)) = ψ y) :
    differential_anticommutes_with_action Φ x * (exists_section_derivative_matrix (toP c₀ (c₀ x))).det = (exists_section_derivative_matrix (toP c (c (Φ x)))).det * smooth_transition_chain_rule A := by
  obtain ⟨m, e₀⟩ := e.self_of_nhds
  rw [c₀.left_inv m₀] at m e₀
  have p := mem_chart_source (E n) x
  have li := (chartAt (E n) x).left_inv p
  have d1 : HasFDerivAt (c₀ ∘ (chartAt (E n) x).symm) (section_linearization c₀ (c₀ x)) (chartAt (E n) x x) := by
    rw [section_linearization, c₀.left_inv m₀]
    exact ((h₀ x x ⟨m₀, p⟩).2.restrictScalars ℝ).hasFDerivAt
  have d2 : HasFDerivAt (chartAt (E n) (Φ x) ∘ c.symm) (toP c (c (Φ x))) (c (Φ x)) := by
    rw [toP, c.left_inv m]
    exact ((h (Φ x) (Φ x) ⟨m, mem_chart_source _ _⟩).1.restrictScalars ℝ).hasFDerivAt
  have d3 := HasFDerivAt.comp (g := ψ) (g' := A) _ (by rwa [Function.comp_apply, li]) d1
  have analytic_complexity_bound := HasFDerivAt.comp (g := chartAt (E n) (Φ x) ∘ c.symm) (g' := toP c (c (Φ x))) _
    (by rwa [Function.comp_apply, Function.comp_apply, li, ← e₀]) d3
  have t := (chartAt (E n) x).tendsto_symm p
  have q : chartAt (E n) (Φ x) ∘ Φ ∘ (chartAt (E n) x).symm =ᶠ[𝓝 (chartAt (E n) x x)]
      (chartAt (E n) (Φ x) ∘ c.symm) ∘ ψ ∘ c₀ ∘ (chartAt (E n) x).symm := by
    filter_upwards [t.eventually (c₀.open_source.mem_nhds m₀), t.eventually ((c₀.continuousAt m₀).eventually e)] with z a b
    rw [c₀.left_inv a] at b
    simp only [Function.comp_apply]
    rw [← b.2, c.left_inv b.1]
  obtain ⟨s₀, l₀⟩ := (d n Z₀).1 c₀ h₀
  have l := (l₀ _ (c₀.map_source m₀)).2
  rw [differential_anticommutes_with_action, q.fderiv_eq, analytic_complexity_bound.fderiv, jacobian_comp_left g (((d n Z).1 c h).2 _ (c.map_source m)).1, jacobian_comp_right g l, mul_assoc, mul_assoc,
    ← Matrix.det_mul, ← ((g n).1 _ l).2.2.1, ((d n Z₀).2.2.1 c₀ s₀ _ (c₀.map_source m₀)).2.1, section_derivative_matrix_id_1, Matrix.det_one, mul_one]

def Num_100 (a : ℕ) (Γ₀ : Z₀.M → ℂ) (Γ : Z.M → ℂ) (Φ : Z₀.M ≃ₜ Z.M) (x : Z₀.M) : Prop :=
  ∃ (c₀ : AnalyticLocalSection n Z₀.M) (c : AnalyticLocalSection n Z.M) (l r : Z₀.M → ℂ), differentiable_chart_transitions c₀ ∧ differentiable_chart_transitions c ∧ x ∈ c₀.source ∧ Φ x ∈ c.source ∧
    ContinuousAt l x ∧ ContinuousAt r x ∧ 0 < (r x).re ∧ ∀ᶠ x' in 𝓝 x, differential_anticommutes_with_action Φ x' * (exists_section_derivative_matrix (toP c₀ (c₀ x'))).det =
      (exists_section_derivative_matrix (toP c (c (Φ x')))).det * l x' ∧ (exists_section_derivative_matrix (toP c₀ (c₀ x'))).det ≠ 0 ∧ differential_anticommutes_with_action Φ x' ^ a * Γ (Φ x') / Γ₀ x' = r x'

theorem coordinate_derivative_of_simple_root {a : ℕ} {Γ₀ : Z₀.M → ℂ} {Γ : Z.M → ℂ} {Φ : Z₀.M ≃ₜ Z.M} (p : chart_polynomial_condition_1 a Z₀ Γ₀) (h : ∀ x, Num_100 a Γ₀ Γ Φ x) :
    chart_map_compatible a Γ₀ Γ Φ := by
  have d0 : ∀ x, differential_anticommutes_with_action Φ x ≠ 0 := fun x z => by
    obtain ⟨_, _, _, _, -, -, -, -, -, -, tendsto_inv_pow_at_top_zero, e⟩ := h x
    rw [← e.self_of_nhds.2.2, z, zero_pow p.1.ne', zero_mul, zero_div] at tendsto_inv_pow_at_top_zero
    exact lt_irrefl _ tendsto_inv_pow_at_top_zero
  refine ⟨fun x => (differential_anticommutes_with_action Φ x ^ a * Γ (Φ x) / Γ₀ x) ^ (a⁻¹ : ℂ) / differential_anticommutes_with_action Φ x, fun x => ⟨?_, ?_⟩⟩
  · have := (p.2 x).1
    have := d0 x
    rw [div_pow, cpow_nat_inv_pow _ p.1.ne']
    field_simp
  obtain ⟨c₀, c, l, r, h₀, h₁, m₀, m, cl, cr, tendsto_inv_pow_at_top_zero, e⟩ := h x
  have analytic_at_of_local_condition : ∀ᶠ x' in 𝓝 x, l x' ≠ 0 := e.mono fun x' q => right_ne_zero_of_mul (q.1 ▸ mul_ne_zero (d0 x') q.2.1)
  refine ⟨c₀, c, h₀, h₁, m₀, m,
    ((cr.cpow (continuousAt_const (y := (a⁻¹ : ℂ))) (Or.inl tendsto_inv_pow_at_top_zero)).div cl analytic_at_of_local_condition.self_of_nhds).congr ?_⟩
  filter_upwards [e, analytic_at_of_local_condition] with x' q z
  obtain ⟨bracket_quadratic_form_le, definable_formula_exists_arrays, eva_104⟩ := q
  have := d0 x'
  rw [eva_104, Pi.div_apply, mul_div_assoc', div_div, bracket_quadratic_form_le, mul_div_mul_left _ _ (left_ne_zero_of_mul (bracket_quadratic_form_le ▸ mul_ne_zero this definable_formula_exists_arrays))]

end polynomial_differential_condition_11
open polynomial_differential_condition_11

theorem continuity_of_differential_hypotheses_2 : DifferentialHypotheses → polynomial_continuity_condition_5 → eventually_chart_map_compatible := by
  intro K wei_121 n a B _ _ _ O Z s Φ Γ hs hp H
  have zero_free_polydisc_iff_ring_bifiltration := hp s s.2
  refine (isCompact_univ.eventually_forall_of_forall_eventually
    (P := fun t x => ∀ ht : t ∈ O, Num_100 a (Γ s) (Γ t) (Φ ⟨t, ht⟩) x) fun x _ => ?_).mono
      fun t h ht => coordinate_derivative_of_simple_root zero_free_polydisc_iff_ring_bifiltration fun x => h x trivial ht
  obtain ⟨D, c₀, c, φ, F, h_loc_16357, h_loc_14320, h₀, hc, h_mem_2181, cF, m, packing_count, e⟩ := H x
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : E n × B → ℂ, Λ = fun q => smooth_transition_chain_rule (fderiv ℝ φ q ∘L ContinuousLinearMap.inl ℝ (E n) B) := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R : E n × B → ℂ, R = fun q => F q * Λ q ^ a / local_section_value_2 a (Γ s) c₀ q.1 := ⟨_, rfl⟩
  have h_mem_1339 : ∀ q ∈ D, ContinuousAt Λ q := fun q h => hΛ ▸ (continuous_at_gram_of_coordinates.comp_continuousOn
    ((h_mem_2181.continuousOn_fderiv_of_isOpen h_loc_16357 (by simp)).clm_comp continuousOn_const)).continuousAt (h_loc_16357.mem_nhds h)
  have nat_matrix_to_real : ∀ x' ∈ c₀.source, ∀ t, (c₀ x', t) ∈ D → ContinuousAt R (c₀ x', t) := fun x' m t h => by
    obtain ⟨u, v, -⟩ := (wei_121 n a _ _ zero_free_polydisc_iff_ring_bifiltration).1 c₀ x' h₀ m
    rw [hR]
    exact ((cF.continuousAt (h_loc_16357.mem_nhds h)).mul ((h_mem_1339 _ h).pow a)).div
      (ContinuousAt.comp (g := local_section_value_2 a (Γ s) c₀) (f := Prod.fst) (x := (c₀ x', t)) u.self_of_nhds.continuousAt continuousAt_fst) v
  have key : ∀ (t : O), ∀ x' ∈ c₀.source, (c₀ x', t.1) ∈ D → differential_anticommutes_with_action (Φ t) x' * (exists_section_derivative_matrix (toP c₀ (c₀ x'))).det =
      (exists_section_derivative_matrix (toP (c t) (c t (Φ t x')))).det * Λ (c₀ x', t.1) ∧ (exists_section_derivative_matrix (toP c₀ (c₀ x'))).det ≠ 0 ∧
        differential_anticommutes_with_action (Φ t) x' ^ a * Γ t (Φ t x') / Γ s x' = R (c₀ x', t.1) := fun t x' m h => by
    have k := exists_column_choice_for_det_product K.period_function_space K.D1 (Φ t) h₀ (hc t) m (ψ := fun y => φ (y, t.1))
      (HasFDerivAt.comp (g := φ) (f := fun y => (y, t.1)) (c₀ x')
        ((h_mem_2181.contDiffAt (h_loc_16357.mem_nhds h)).differentiableAt (by simp)).hasFDerivAt (hasFDerivAt_prodMk_left _ _))
      (((Continuous.prodMk_left t.1).continuousAt.eventually (h_loc_16357.mem_nhds h)).mono fun y z => ⟨(e t y z).1, (e t y z).2.1⟩)
    replace k : differential_anticommutes_with_action (Φ t) x' * (exists_section_derivative_matrix (toP c₀ (c₀ x'))).det = (exists_section_derivative_matrix (toP (c t) (c t (Φ t x')))).det * Λ (c₀ x', t.1) := by
      rw [hΛ]
      exact k
    have v' : (exists_section_derivative_matrix (toP c₀ (c₀ x'))).det ^ a ≠ 0 := left_ne_zero_of_mul ((wei_121 n a _ _ zero_free_polydisc_iff_ring_bifiltration).1 c₀ x' h₀ m).2.1
    obtain ⟨e1, e2, spe_100⟩ := e t _ h
    rw [c₀.left_inv m] at e1 e2
    refine ⟨k, fun z => v' (by rw [z, zero_pow zero_free_polydisc_iff_ring_bifiltration.1.ne']), ?_⟩
    rw [hR]
    simp only
    rw [← spe_100, ← e2, local_section_value_2, local_section_value_2, c₀.left_inv m, (c t).left_inv e1, mul_right_comm, ← mul_pow, ← k, mul_pow, mul_comm (differential_anticommutes_with_action _ _ ^ a) (_ ^ a),
      mul_assoc, mul_div_mul_left _ _ v']
  have r1 : R (c₀ x, s.1) = 1 := by
    rw [← (key s x m packing_count).2.2, hs, transition_factor_refl K.period_function_space K.D1, one_pow, one_mul]
    exact div_self (zero_free_polydisc_iff_ring_bifiltration.2 x).1
  have T₀ : Tendsto (fun z : B × (Z s).M => z.2) (𝓝 (s.1, x)) (𝓝 x) := continuousAt_snd
  have T₁ : Tendsto (fun z : B × (Z s).M => z.1) (𝓝 (s.1, x)) (𝓝 s.1) := continuousAt_fst
  have T : Tendsto (fun z : B × (Z s).M => (c₀ z.2, z.1)) (𝓝 (s.1, x)) (𝓝 (c₀ x, s.1)) :=
    ((c₀.continuousAt m).tendsto.comp T₀).prodMk_nhds T₁
  have pos : ∀ᶠ q in 𝓝 (c₀ x, s.1), 0 < (R q).re :=
    (continuous_re.continuousAt.comp (nat_matrix_to_real x m _ packing_count)).tendsto.eventually_const_lt (by rw [Function.comp_apply, r1]; exact zero_lt_one)
  filter_upwards [T₀.eventually (c₀.open_source.mem_nhds m), T.eventually (h_loc_16357.mem_nhds packing_count), T.eventually pos]
    with z m' h tendsto_inv_pow_at_top_zero ht
  have T' : ContinuousAt (fun x' => (c₀ x', z.1)) z.2 := (c₀.continuousAt m').prodMk continuousAt_const
  refine ⟨c₀, c ⟨_, ht⟩, fun x' => Λ (c₀ x', z.1), fun x' => R (c₀ x', z.1), h₀, hc _, m', ?_,
    (h_mem_1339 _ h).tendsto.comp T', (nat_matrix_to_real _ m' _ h).tendsto.comp T', tendsto_inv_pow_at_top_zero, ?_⟩
  · have := (e ⟨_, ht⟩ _ h).1
    rwa [c₀.left_inv m'] at this
  · filter_upwards [c₀.open_source.mem_nhds m', T'.eventually (h_loc_16357.mem_nhds h)] with x' a b
    exact key ⟨_, ht⟩ x' a b

end ProjectiveVarieties_1.centralizes_rational_vector
