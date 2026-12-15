import P.HomogeneousEliminationData_M21129
import P.ContDiffAtComplexLinearApply_M96607
set_option autoImplicit false

noncomputable section
open MvPolynomial Filter Topology
open scoped ContDiff
open SmoothHypersurfaces_1 SmoothHypersurfaces_1.centralizes_rational_vector
namespace ProjectiveVarieties_1.centralizes_rational_vector
namespace AnalyticPolynomialBounds
variable {n N d : ℕ} {J : Type} {G ξ : J → GeneratedDegreeBound N}
theorem eval_ne_zero_iff_eventually {p : E n → E N} {y : E n} (h : parametrized_analytic_family_condition p y) : p y ≠ 0 := fun z => one_ne_zero (h.2 1 0 (by rw [z, smul_zero, map_zero, add_zero])).1
theorem exists_product_coeff_of_bounded_degree (fl : elimination_analytic_regularity) {p : E n → E N} {y : E n} (h : parametrized_analytic_family_condition p y) (Y Y' : E n → E N) (a b : ℂ) (u : E n) (e : Y' y = b • Y y + a • p y + fderiv ℂ p y u) :
    eval_and_directional_vanish_of_mem_span p Y' y = b • eval_and_directional_vanish_of_mem_span p Y y + u := by
  refine ((fl n N p Y' y h).2.2.2.2.1 _).2 fun v => ?_
  have k : Y' y - fderiv ℂ p y (b • eval_and_directional_vanish_of_mem_span p Y y + u) = b • (Y y - fderiv ℂ p y (eval_and_directional_vanish_of_mem_span p Y y)) + a • p y := by
    rw [e, map_add, map_smul, smul_sub]
    abel
  rw [k]
  exact (exists_rescaled_parameter_bounds (eval_ne_zero_iff_eventually h) _ _ a b).trans (mul_eq_zero_of_right _ (((fl n N p Y y h).2.2.2.2.1 _).1 rfl v))
theorem relation_complexity_smul (x u v : E N) (j : J) : bounded_relation_complexity_comp G x (u - v) j = bounded_relation_complexity_comp G x u j - bounded_relation_complexity_comp G x v j := by
  simp only [bounded_relation_complexity_comp, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
variable {Z : CompactChartedSpace n} {ε : Z.M → transform_compatible N} {w : Z.M → E n} {f : Z.M → ℂ} {c c' : AnalyticLocalSection n Z.M} {p p' : E n → E N} {m : Z.M} {v v' : E N}
variable (G ξ w f c p) in
def T (y : E n) (v : E N) : Prop := (∀ j, bounded_relation_complexity_comp G (p y) v j = eval (p y) (ξ j)) ∧ matrix_family_bilinear_form (p y) v = f (c.symm y) * matrix_family_bilinear_form (p y) (p y) ∧ eval_and_directional_vanish_of_mem_span p (fun _ => v) y = local_section_map w c y
theorem paired_splitting_comparison (fl : elimination_analytic_regularity) (h : HomogeneousEliminationData G ε c p m) (t : T G ξ w f c p (c m) v) (t' : T G ξ w f c p (c m) v') : v = v' := by
  obtain ⟨i, -, -, k⟩ := h.2.self_of_nhds
  obtain ⟨a, u, e⟩ := (k (v - v')).1 (_root_.funext fun j => (relation_complexity_smul _ _ _ j).trans (sub_eq_zero.2 ((t.1 j).trans (t'.1 j).symm)))
  have s := exists_product_coeff_of_bounded_degree fl i (fun _ => v') (fun _ => v) a 1 u (by rw [one_smul, add_assoc, ← e, add_sub_cancel])
  rw [t.2.2, t'.2.2, one_smul, left_eq_add] at s
  rw [s, map_zero, add_zero] at e
  have q : a * matrix_family_bilinear_form (p (c m)) (p (c m)) = 0 := (dotProduct_smul a _ _).symm.trans ((congrArg (matrix_family_bilinear_form (p (c m))) e.symm).trans
    ((dotProduct_sub _ _ _).trans (sub_eq_zero.2 (t.2.1.trans t'.2.1.symm))))
  rwa [(mul_eq_zero.1 q).resolve_right (nz (eval_ne_zero_iff_eventually i)), zero_smul, sub_eq_zero] at e
theorem eval_weighted_homogeneous_scale (hG : ∀ j, (G j).IsHomogeneous d) (hξ : ∀ j, (ξ j).IsHomogeneous d) {x : E N} (a : ℂ) (h : ∀ j, bounded_relation_complexity_comp G x v j = eval x (ξ j)) (j : J) :
    bounded_relation_complexity_comp G (a • x) (a • v) j = eval (a • x) (ξ j) := (homogeneous_directional_derivative_smul_1 (hG j) a x v).trans ((congrArg _ (h j)).trans (hom (hξ j) a x).symm)
theorem analytic_pullback_of_unit_mul (fl : elimination_analytic_regularity) (pt : analytic_regularity_condition_7) (hG : ∀ j, (G j).IsHomogeneous d) (hξ : ∀ j, (ξ j).IsHomogeneous d) (hc : differentiable_chart_transitions c) (h : HomogeneousEliminationData G ε c p m) (h' : HomogeneousEliminationData G ε c' p' m)
    (t : T G ξ w f c p (c m) v) : ∃ s : ℂ, p' (c' m) = s • p (c m) ∧ T G ξ w f c' p' (c' m) (s • v) := by
  obtain ⟨-, h_loc_17664, s, as, hs⟩ := (pt n N d J Z.M G ε c c' p p' m).2 ((pt n N d J Z.M G ε c c' p p' m).1 h).1 ((pt n N d J Z.M G ε c' c p' p m).1 h').1
  have e : (c' ∘ c.symm) (c m) = c' m := congrArg c' (c.left_inv h.1)
  have q : p' (c' m) = s (c m) • p (c m) := (congrArg p' e).symm.trans hs.self_of_nhds.2
  have k := ((fl n N p (fun _ => v) (c m) h.2.self_of_nhds.1).2.2.2.2.2.2.2 p' (fun _ => s (c m) • v) (c' ∘ c.symm) s 0
    ((congrArg (parametrized_analytic_family_condition p') e).mpr h'.2.self_of_nhds.1) h_loc_17664 as (hs.mono fun _ k => k.2)).2 (by rw [zero_smul, add_zero])
  refine ⟨s (c m), q, ?_, ?_, ?_⟩
  · rw [q]
    exact eval_weighted_homogeneous_scale hG hξ _ t.1
  · have := t.2.1
    rw [c.left_inv h.1] at this
    rw [q, c'.left_inv h'.1]
    exact (exists_polynomial_of_unit_derivative _ _ _).trans ((congrArg _ this).trans ((mul_left_comm _ _ _).trans (congrArg _ (exists_polynomial_of_unit_derivative _ _ _).symm)))
  · rw [e, t.2.2] at k
    rw [k]
    simp only [local_section_map, section_linearization, trdeg_of_independent_coordinate_polynomials, c.left_inv h.1, c'.left_inv h'.1]
    exact value_direct_sum_ge_log_card _ c c' (mem_chart_source _ m) h.1 (hc m m ⟨h.1, mem_chart_source _ m⟩).2 h_loc_17664.differentiableAt _
theorem exists_column_choice_for_det_product (ana_103 : analytic_differential_condition) (fl : elimination_analytic_regularity) {μ : Z.M → E n →L[ℝ] E n} (pr : HomogeneousMetricData d G Z ε) (exists_uniform_adjoint_residual_bound : bounded_algebraic_relation d G ξ ε μ) (hc : differentiable_chart_transitions c) (h : HomogeneousEliminationData G ε c p m)
    (hw : ∀ x ∈ c.source, ResidueBasisLifts μ c (local_section_map w c) x ∧ ContDiffAt ℝ ∞ (f ∘ c.symm) (c x) ∧ ∀ l, exists_simple_lie_algebra_realization l (f ∘ c.symm) (c x) = ∑ j, local_section_map w c (c x) j * local_section_transform_3 Z.g c (c x) j l) :
    ∃ V, AnalyticAt ℂ V (c m) ∧ ∀ᶠ y in 𝓝 (c m), T G ξ w f c p y (V y) := by
  obtain ⟨Y, L⟩ := exists_uniform_adjoint_residual_bound.2.1 c p m hc h
  obtain ⟨H, hH⟩ : ∃ H, H = -eval_and_directional_vanish_of_mem_span p Y - local_section_map w c := ⟨_, rfl⟩
  have aH : AnalyticAt ℂ H (c m) := ana_103 n _ H _ (((exists_uniform_adjoint_residual_bound.2.2 c p Y m L).2.2.and (hw m h.1).1.2.2).mono fun y k => hH ▸
    differentiable_sub_of_equal_dbar (k.1.1.differentiableAt (by simp)) (k.2.1.differentiableAt (by simp)) fun u =>
      smul_right_injective (E n) (by norm_num : (1 / 2 : ℝ) ≠ 0) (DFunLike.congr_fun (k.1.2.symm.trans k.2.2) u))
  have ap := h.2.self_of_nhds.1.1
  obtain ⟨W, hW⟩ : ∃ W : E n → E N, W = Y + fun z => fderiv ℂ p z (H z) := ⟨_, rfl⟩
  have scale_by_seven_fifths : AnalyticAt ℂ W (c m) := hW ▸ L.2.2.1.add (cont_diff_at_complex_linear_apply ap aH)
  have hlo_145 : ∀ y, W y = Y y + fderiv ℂ p y (H y) := congrFun hW
  have scaled_pairing_coeff_square_bound : ∀ y, H y = -eval_and_directional_vanish_of_mem_span p Y y - local_section_map w c y := congrFun hH
  have h_analytic_25 : AnalyticAt ℂ ((fun z => matrix_family_bilinear_form (p z) (W z) / matrix_family_bilinear_form (p z) (p z)) + f ∘ c.symm) (c m) := ana_103 n _ _ _ (by
    filter_upwards [h.2, scale_by_seven_fifths.eventually_analyticAt, c.open_target.mem_nhds (c.map_source h.1), pr.metric c p m hc h] with y i a o g
    obtain ⟨-, s, q⟩ := hw _ (c.map_target o)
    rw [c.right_inv o] at s q
    refine cauchy_riemann_add (valuation_eval_degree_bound i.1.1 a (eval_ne_zero_iff_eventually i.1)) (s.differentiableAt (by simp)) fun l => (smul_eq_zero_iff_right (by norm_num : (1 / 2 : ℂ) ≠ 0)).1 ((smul_add _ _ _).trans ?_)
    refine (congrArg₂ (· + ·) (((fl n N p W y i.1).2.2.2.2.2.2.1 a).1 l) (q l)).trans ?_
    rw [exists_product_coeff_of_bounded_degree fl i.1 Y W 0 1 (H y) (by rw [hlo_145, one_smul, zero_smul, add_zero]), g, scaled_pairing_coeff_square_bound, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun j _ => ?_
    simp only [one_smul, Pi.add_apply, Pi.sub_apply, Pi.neg_apply]
    ring)
  refine ⟨_, (h_analytic_25.smul ap).sub scale_by_seven_fifths, ?_⟩
  filter_upwards [h.2, L.2.2.2] with y i k
  obtain ⟨a, ha⟩ : ∃ a, a = matrix_family_bilinear_form (p y) (W y) / matrix_family_bilinear_form (p y) (p y) + f (c.symm y) := ⟨_, rfl⟩
  refine (congrArg (fun a : ℂ => T G ξ w f c p y (a • p y - W y)) ha).mp ⟨fun j => ?_, ?_, ?_⟩
  · rw [show a • p y - W y = a • p y + fderiv ℂ p y (-H y) - Y y by rw [hlo_145, map_neg]; abel, relation_complexity_smul, (i.2.2.2 _).2 ⟨_, _, rfl⟩, Pi.zero_apply]
    linear_combination -k j
  · have z : matrix_family_bilinear_form (p y) (p y) ≠ 0 := nz (eval_ne_zero_iff_eventually i.1)
    have : matrix_family_bilinear_form (p y) (a • p y - W y) = a * matrix_family_bilinear_form (p y) (p y) - matrix_family_bilinear_form (p y) (W y) := (dotProduct_sub _ _ _).trans (congrArg (· - _) (dotProduct_smul a _ _))
    rw [this, ha, add_mul, div_mul_cancel₀ _ z, add_sub_cancel_left]
  · rw [exists_product_coeff_of_bounded_degree fl i.1 Y _ a (-1) (-H y) (show a • p y - W y = _ by rw [hlo_145, map_neg, neg_one_smul]; abel), scaled_pairing_coeff_square_bound, neg_one_smul]
    abel
variable (G ξ ε w f) in
def S (x v : E N) : Prop := ∃ (c : AnalyticLocalSection n Z.M) (p : E n → E N) (m : Z.M) (a : ℂ) (u : E N), a ≠ 0 ∧ differentiable_chart_transitions c ∧ HomogeneousEliminationData G ε c p m ∧ x = a • p (c m) ∧ v = a • u ∧ T G ξ w f c p (c m) u
theorem S.paired_splitting_comparison (fl : elimination_analytic_regularity) (pt : analytic_regularity_condition_7) (pr : HomogeneousMetricData d G Z ε) (hξ : ∀ j, (ξ j).IsHomogeneous d) {x : E N} (s : S G ξ ε w f x v) (s' : S G ξ ε w f x v') : v = v' := by
  obtain ⟨c, p, m, a, u, a0, hc, h, e, rfl, t⟩ := s
  obtain ⟨c', p', m', a', u', h_ne_zero_369, -, h', e', rfl, t'⟩ := s'
  have k : ∀ {c : AnalyticLocalSection n Z.M} {p m} {a : ℂ}, a ≠ 0 → HomogeneousEliminationData G ε c p m → proj_comp_smul_add (a • p (c m)) = ε m := fun {c p m a} a0 h =>
    (Matrix.ext fun i j => exists_prime_support_log_norm_le _ a0 i j).trans (h.2.self_of_nhds.2.2.1.trans (congrArg ε (c.left_inv h.1)))
  obtain rfl : m = m' := pr.lines.1.injective ((k a0 h).symm.trans ((congrArg proj_comp_smul_add (e.symm.trans e')).trans (k h_ne_zero_369 h')))
  obtain ⟨s, q, r⟩ := analytic_pullback_of_unit_mul fl pt pr.form hξ hc h h' t
  rw [q, smul_smul, e] at e'
  rw [← AnalyticPolynomialBounds.paired_splitting_comparison fl h' r t', smul_smul, smul_left_injective ℂ (eval_ne_zero_iff_eventually h.2.self_of_nhds.1) e']
end AnalyticPolynomialBounds
open AnalyticPolynomialBounds in
theorem finite_ring_of_regularity : analytic_differential_condition → elimination_analytic_regularity → analytic_regularity_condition_7 → homogeneous_elimination_differential_condition → elimination_differentiation_condition → linear_independence_space := by
  intro ana_103 fl pt ge gc n N k d a b J _ U G Z ε pro_100 proj_comp_smul_add t ht ξ μ w f exists_uniform_adjoint_residual_bound hw
  have pr := proj_comp_smul_add t ht
  have cs : ∀ x ∈ con_100 (G t), ∀ a : ℂ, a ≠ 0 → a • x ∈ con_100 (G t) := fun x h a n => ⟨smul_ne_zero n h.1, fun j => (hom (pr.form j) a x).trans (mul_eq_zero_of_right _ (h.2 j))⟩
  have key : ∀ x ∈ con_100 (G t), ∃ F : E N → E N, (∀ i, AnalyticAt ℂ (F · i) x) ∧ ∀ᶠ z in 𝓝 x, z ∈ con_100 (G t) → S (G t) ξ (ε t) w f z (F z) := fun x hx => by
    obtain ⟨Ω, D, O, l, L, P, g, h_loc_24112, h_mem_716, -, lx⟩ := ge n N k d a b J U G pro_100 t ht x hx
    have witt_polynomial_substitution := (g.exists_theta_mem_mul_with_smul_identity t h_mem_716 x ⟨hx, h_loc_24112⟩ lx).1
    obtain ⟨A, -, φ, -, q⟩ := gc n N k d J G Ω D O l L P g ⟨_, witt_polynomial_substitution⟩
    obtain ⟨c, rfl, -, r⟩ := q t h_mem_716 pr.form _ _ pr.lines
    have hc : differentiable_chart_transitions c := (pr.integral_of_derivation_valuation_bounds c).2 fun m o => ⟨_, (r m o).2.2⟩
    obtain ⟨V, weighted_basis_element, hV⟩ := exists_column_choice_for_det_product ana_103 fl pr exists_uniform_adjoint_residual_bound hc (r _ (c.map_target witt_polynomial_substitution)).2.2 fun m o => hw c m hc o
    rw [c.right_inv witt_polynomial_substitution] at weighted_basis_element hV
    obtain ⟨e1, e2, spe_100⟩ := AnalyticPolynomialBounds.ext l x L lx weighted_basis_element
    refine ⟨_, e1, ?_⟩
    filter_upwards [spe_100, e2.eventually (g.domains_open.1.mem_nhds h_loc_24112), ((L.continuous.tendsto x).comp e2).eventually hV] with z z0 h_loc_23573 s hz
    obtain ⟨o, e⟩ := g.exists_theta_mem_mul_with_smul_identity t h_mem_716 _ ⟨cs z hz _ (inv_ne_zero z0), h_loc_23573⟩ ((dotProduct_smul _ _ _).trans (inv_mul_cancel₀ z0))
    refine ⟨c, _, _, _, _, z0, hc, (r _ (c.map_target o)).2.2, ?_, rfl, ?_⟩
    · rw [c.right_inv o, e, smul_inv_smul₀ z0]
    · rw [c.right_inv o]
      exact s
  choose! F estimate_of_bounded_index hF using key
  have sF := fun x hx => (hF x hx).self_of_nhds hx
  refine ⟨fun i x => F x x i, fun i x hx => ⟨_, estimate_of_bounded_index x hx i, ?_⟩, fun x hx => ⟨fun i s s0 => ?_, fun j => ?_⟩⟩
  · filter_upwards [self_mem_nhdsWithin, (hF x hx).filter_mono nhdsWithin_le_nhds] with z hz s
    exact congrFun ((sF z hz).paired_splitting_comparison fl pt pr exists_uniform_adjoint_residual_bound.1 (s hz)) i
  · obtain ⟨c, p, m, a, u, a0, hc, h, e, e', r⟩ := sF x hx
    exact congrFun ((sF _ (cs x hx s s0)).paired_splitting_comparison fl pt pr exists_uniform_adjoint_residual_bound.1 (v' := s • F x x)
      ⟨c, p, m, s * a, u, mul_ne_zero s0 a0, hc, h, (congrArg _ e).trans (smul_smul _ _ _), (congrArg _ e').trans (smul_smul _ _ _), r⟩) i
  · obtain ⟨c, p, m, a, u, -, -, -, e, e', r⟩ := sF x hx
    have := eval_weighted_homogeneous_scale pr.form exists_uniform_adjoint_residual_bound.1 a r.1 j
    rwa [← e, ← e'] at this
end ProjectiveVarieties_1.centralizes_rational_vector
