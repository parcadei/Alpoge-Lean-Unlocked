import P.PairingConditionOfAbsDetLe_M88636
import P.ExistsRescaledParameterBounds_M59902
import P.SiegelAnalyticHypotheses_M39151
import P.LieExtensionCompatibility_M74168
import P.GradedFractionGenerators_M28067

set_option autoImplicit false
noncomputable section
namespace ArithmeticMatrix.G
open Matrix MvPolynomial Filter Topology Metric finite_scale_index ArithmeticMatrix.A
open Function (Injective ne_iff)
open SiegelGeometry (WittCoordinateLift power_series_order_ideal stacked_period_matrix)
open SiegelGeometry.holds_for_admissible_forms (right_index_finset invariant_forms_submodule sym act_on_analytic_coordinates has_polynomial_relation_on residue_weighted_subobject matrix_directional_derivative siegel_uniformization_1 LocalSiegelChart)
open SiegelGeometry.F (exists_intermediate_field_with_indep_generators)
open Sym_100.AnalyticCoordinates_1 (analytic_on_complex_ball)
open finite_scale_index.G (flat_step_of_bounded_projectors eval_eval_rename)

def lo (G : ℕ) : Matrix (Fin G) (power_series_order_ideal G) ℂ := fromCols 0 1
theorem lo_mul_stacked_period_matrix {G : ℕ} (T : WittCoordinateLift G) : lo G * stacked_period_matrix T = 1 := by simp [lo, stacked_period_matrix, fromCols_mul_fromRows]
theorem lo_mul_stacked_mul {G : ℕ} {n : Type} (T : WittCoordinateLift G) (A : Matrix (Fin G) n ℂ) : lo G * (stacked_period_matrix T * A) = A := by
  rw [← Matrix.mul_assoc, lo_mul_stacked_period_matrix, Matrix.one_mul]

section
variable {G n : ℕ} (U : siegel_uniformization_1 G (Fin n)) (f : right_index_finset G → Fin n)
def weierstrass_invariants_and_torsion_mem : Subalgebra ℂ (invariant_forms_submodule G → ℂ) where
  carrier := {φ | AnalyticOnNhd ℂ φ U.Ω ∧ (∀ γ ∈ U.Γ, ∀ v ∈ U.Ω, φ (act_on_analytic_coordinates γ v) = φ v) ∧ has_polynomial_relation_on U.Ω (fun v p => U.x v (f p)) φ}
  mul_mem' a b := ⟨a.1.mul b.1, fun γ c v h => congrArg₂ (· * ·) (a.2.1 γ c v h) (b.2.1 γ c v h),
    ((holds_after_finite_extension.lie_extension_compatibility _ _ _ _).2.2.1 _ _ a.2.2 b.2.2).2⟩
  add_mem' a b := ⟨a.1.add b.1, fun γ c v h => congrArg₂ (· + ·) (a.2.1 γ c v h) (b.2.1 γ c v h),
    ((holds_after_finite_extension.lie_extension_compatibility _ _ _ _).2.2.1 _ _ a.2.2 b.2.2).1⟩
  algebraMap_mem' c := ⟨analyticOnNhd_const, fun _ _ _ _ => rfl, show has_polynomial_relation_on _ _ fun _ => c by simpa only [eval_C] using (holds_after_finite_extension.lie_extension_compatibility _ _ U.Ω _).2.1 (C c)⟩
variable {U f} (cn : IsPreconnected U.Ω) {v₁ : invariant_forms_submodule G} (m1 : v₁ ∈ U.Ω) (ch : ∀ v ∈ U.Ω, Injective (fderiv ℂ (fun y p => U.x y (f p)) v))
include cn m1 ch
theorem polynomial_closure_of_invariants (fl : SiegelGeometry.zilber_pink_height_bound_1) {κ : Type} [Fintype κ] {ψ : invariant_forms_submodule G → κ → ℂ} {i : Fin n → κ} (e : ∀ v k, ψ v (i k) = U.x v k)
    (h : ∀ k, (ψ · k) ∈ weierstrass_invariants_and_torsion_mem U f) (z : κ → ℂ) (r : ∀ p, (∀ v ∈ U.Ω, eval (ψ v) p = 0) → eval z p = 0) : ∃ v ∈ U.Ω, ψ v = z := by
  obtain ⟨P, -, hP⟩ := is_admissible_matrix.holds_for_admissible_forms.P.analytic_coordinates_of_injective_deriv fl holds_after_finite_extension.complex_matrix_differential_condition holds_after_finite_extension.joint_observable_filtration_holds G κ ⟨U.Γ, U.Ω, ψ, U.isOpen, U.valuation_compatibility_holds_2, fun γ c v m => ⟨(U.der_100 γ c v m).1,
    funext fun k => (h k).2.1 γ c v m⟩, fun v m => .pi fun k => (h k).1 v m, fun v m => ⟨i ∘ f, by simpa only [Function.comp, e] using ch v m⟩,
    fun K c => (U.proper _ (c.image (real_linear_combination i).continuous)).imp fun _ a => ⟨a.1, a.2.1, fun v m k => a.2.2 v m ⟨_, k, funext (e v)⟩⟩⟩
    (i ∘ f) cn ⟨v₁, m1, by simpa only [Function.comp, e] using ch _ m1⟩ fun k => by simpa only [Function.comp, e] using (h k).2.2
  exact hP.le fun p m => r p fun v a => hP.ge ⟨v, a, rfl⟩ p m
theorem exists_finite_bihomogeneous_relations (fl : SiegelGeometry.zilber_pink_height_bound_1) (sp : SiegelGeometry.F.special_locus_height_condition) (sep : is_admissible_matrix.holds_for_admissible_forms.FilteredValuationUnit U) (hx : ∀ k, (U.x · k) ∈ weierstrass_invariants_and_torsion_mem U f) : ∃ (k : ℕ) (ψ : invariant_forms_submodule G → Fin k → ℂ),
    (∀ i, (ψ · i) ∈ weierstrass_invariants_and_torsion_mem U f) ∧ ∀ φ ∈ weierstrass_invariants_and_torsion_mem U f, ∃ p, ∀ v ∈ U.Ω, φ v = eval (ψ v) p := by
  let res : (invariant_forms_submodule G → ℂ) →ₐ[ℂ] U.Ω → ℂ := Pi.algHom ℂ _ fun y => Pi.evalAlgHom ℂ _ y.1
  let R := (weierstrass_invariants_and_torsion_mem U f).map res
  let ev : U.Ω → R →ₐ[ℂ] ℂ := fun y => (Pi.evalAlgHom ℂ _ y).comp R.val
  have : Nonempty U.Ω := ⟨⟨_, m1⟩⟩
  have : NoZeroDivisors R := ⟨by
    rintro ⟨_, φ, a, rfl⟩ ⟨_, φ', b, rfl⟩ e
    refine or_iff_not_imp_left.2 fun n => Subtype.ext (funext fun y => ?_)
    obtain ⟨v, n⟩ := ne_iff.1 (mt Subtype.ext n)
    exact b.1.eqOn_zero_of_preconnected_of_eventuallyEq_zero cn v.2 ((((a.1 v v.2).continuousAt.eventually_ne n).and
      (U.isOpen.mem_nhds v.2)).mono fun w u => (mul_eq_zero.1 (congrFun (congrArg Subtype.val e) ⟨w, u.2⟩)).resolve_left u.1) y.2⟩
  have := NoZeroDivisors.to_isDomain R
  obtain ⟨k, F, s⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.1 (finite_type_of_special_locus (ev := ev) (x := fun k => ⟨_, _, hx k, rfl⟩) (by
    rintro ⟨_, φ, a, rfl⟩ z r
    obtain ⟨v, m, rfl⟩ := polynomial_closure_of_invariants cn m1 ch fl (ψ := fun v o => Option.elim o (φ v) (U.x v)) (i := some) (fun _ _ => rfl)
      (fun o => o.rec a hx) z fun p h => r p (Subtype.ext (funext fun y => (comp_aeval_apply _ (ev y) p).trans
        ((congrArg (eval · p) (funext fun o => o.rec rfl fun _ => rfl)).trans (h y y.2))))
    exact ⟨⟨v, m⟩, fun o => o.rec rfl fun _ => rfl⟩) (by
    rintro ⟨_, φ, a, rfl⟩ y y' e
    obtain ⟨γ, c, e⟩ := sep y y.2 y' y'.2 (funext e)
    exact (a.2.1 γ c y y.2).symm.trans (congrArg φ e.symm)) (by
    rintro ⟨_, φ, a, rfl⟩ ρ
    obtain ⟨K, evr_100, blm_100, def_100⟩ := U.proper _ (isCompact_univ_pi fun _ => isCompact_closedBall 0 ρ)
    refine (blm_100.exists_bound_of_continuousOn (a.1.mono evr_100).continuousOn).imp fun b h y u => ?_
    obtain ⟨γ, c, e⟩ := def_100 y y.2 fun i _ => mem_closedBall_zero_iff.2 (u i)
    exact (congrArg norm (a.2.1 γ c y y.2)).ge.trans (h _ e)) sp)
  choose ψ a b using fun i => (F (X i)).2
  refine ⟨k, fun v i => ψ i v, a, fun φ h => (s ⟨_, φ, h, rfl⟩).imp fun p e v m => (congrArg (ev ⟨v, m⟩) e).symm.trans ?_⟩
  exact AlgHom.congr_fun (algHom_ext (f := (ev ⟨v, m⟩).comp F) (g := aeval fun i => ψ i v) fun i =>
    (congrFun (b i) ⟨v, m⟩).symm.trans (aeval_X (fun i => ψ i v) i).symm) p
theorem exists_analytic_spanning_family (j : SiegelGeometry.holds_for_admissible_forms.analytic_coordinate_action_laws) : ∃ prepend_coordinate_pair : right_index_finset G → invariant_forms_submodule G → invariant_forms_submodule G, (∀ v ∈ U.Ω, (∀ z, ∃ r : right_index_finset G → ℂ, z = ∑ k, r k • prepend_coordinate_pair k v) ∧
    ∀ k, AnalyticAt ℂ (prepend_coordinate_pair k) v ∧ fderiv ℂ (fun y p => U.x y (f p)) v (prepend_coordinate_pair k v) = Pi.single k 1) ∧
    ∀ k, ∀ φ ∈ weierstrass_invariants_and_torsion_mem U f, (fun v => fderiv ℂ φ v (prepend_coordinate_pair k v)) ∈ weierstrass_invariants_and_torsion_mem U f := by
  set ξ := fun y p => U.x y (f p)
  have h_mem_1044 : AnalyticOnNhd ℂ ξ U.Ω := fun v m => .pi fun p => analyticAt_pi_iff.1 (U.ana_103 v m) _
  let J := fun v => LinearMap.toMatrix' (fderiv ℂ ξ v).toLinearMap
  have e : ∀ v w, J v *ᵥ w = fderiv ℂ ξ v w := fun v w => LinearMap.toMatrix'_mulVec _ _
  have d : ∀ v ∈ U.Ω, IsUnit (J v).det := fun v m => (isUnit_iff_isUnit_det _).1 (mulVec_injective_iff_isUnit.1
    (funext (e v) ▸ ch v m :))
  have a1 : ∀ v ∈ U.Ω, ∀ k, AnalyticAt ℂ (fun v => (J v)⁻¹ *ᵥ Pi.single k 1) v ∧ fderiv ℂ ξ v ((J v)⁻¹ *ᵥ Pi.single k 1) = Pi.single k 1 :=
    fun v m k => ⟨.pi fun p => by
      simp only [mulVec_single_one]
      exact analytic_on_complex_ball.exi_104 (f := J) (fun k p => analyticAt_pi_iff.1
        (((ContinuousLinearMap.apply ℂ (invariant_forms_submodule G) (Pi.single p 1 : invariant_forms_submodule G)).analyticAt _).comp (h_mem_1044 v m).fderiv) k) (d v m).ne_zero p k,
      by rw [← e, mulVec_mulVec, mul_nonsing_inv _ (d v m), one_mulVec]⟩
  refine ⟨fun k v => (J v)⁻¹ *ᵥ Pi.single k 1, fun v m => ⟨fun z => ⟨J v *ᵥ z, ?_⟩, a1 v m⟩, fun k φ h => ⟨fun v m =>
    ((ContinuousLinearMap.id ℂ (invariant_forms_submodule G →L[ℂ] ℂ)).analyticAt_bilinear _).comp ((h.1 v m).fderiv.prod (a1 v m k).1), fun γ c v m => ?_, ?_⟩⟩
  · simp only [← mulVec_smul, ← mulVec_sum, ← pi_eq_sum_univ', mulVec_mulVec, nonsing_inv_mul _ (d v m), one_mulVec]
  · have m' := (U.der_100 γ c v m).1
    have i : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {F : invariant_forms_submodule G → E}, AnalyticAt ℂ F (act_on_analytic_coordinates γ v) →
        (∀ y ∈ U.Ω, F (act_on_analytic_coordinates γ y) = F y) → ∀ w, fderiv ℂ F (act_on_analytic_coordinates γ v) (fderiv ℂ (act_on_analytic_coordinates γ) v w) = fderiv ℂ F v w := fun a b w => by
      rw [← EventuallyEq.fderiv_eq (mem_of_superset (U.isOpen.mem_nhds m) b), fderiv_fun_comp v a.differentiableAt
        ((j G v).2 γ (U.valuation_compatibility_holds_2 γ c v m)).1.differentiableAt]
      rfl
    beta_reduce
    rw [← i (h.1 _ m') (h.2.1 γ c), ch _ m' ((i (h_mem_1044 _ m') (fun y u => congrArg (· ∘ f) (U.der_100 γ c y u).2) _).trans
      ((a1 v m k).2.trans (a1 _ m' k).2.symm))]
  · obtain ⟨ψ, evr_100, blm_100, def_100⟩ := holds_after_finite_extension.complex_matrix_differential_condition _ ξ _ (h_mem_1044 _ m1) (ch _ m1)
    obtain ⟨r, tendsto_inv_pow_at_top_zero, par_102⟩ := Metric.eventually_nhds_iff_ball.1 ((evr_100.eventually_analyticAt.and def_100).and
      (evr_100.continuousAt.eventually (blm_100.self_of_nhds.symm ▸ U.isOpen.mem_nhds m1 :)))
    have auxiliary_height_bound : AnalyticOnNhd ℂ (φ ∘ ψ) (ball (ξ v₁) r) := fun z u => (h.1 _ (par_102 z u).2).comp (par_102 z u).1.1
    refine (holds_after_finite_extension.dedekind_model.1 _ _ _ (Pi.single k 1) isOpen_ball auxiliary_height_bound (h.2.2.imp fun P p => ⟨p.1, fun z u =>
      (congrArg (residue_weighted_subobject P · (φ (ψ z))) (par_102 z u).1.2.symm).trans (p.2 _ (par_102 z u).2)⟩)).imp fun P p => ⟨p.1,
      AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero (fun v m => is_admissible_matrix.holds_for_admissible_forms.P.analytic_at_polynomial_eval (h_mem_1044 v m)
        (((ContinuousLinearMap.id ℂ (invariant_forms_submodule G →L[ℂ] ℂ)).analyticAt_bilinear _).comp ((h.1 v m).fderiv.prod (a1 v m k).1)) P) cn m1 ?_⟩
    filter_upwards [blm_100.eventually_nhds, U.isOpen.mem_nhds m1, (h_mem_1044 _ m1).continuousAt.eventually (ball_mem_nhds _ tendsto_inv_pow_at_top_zero)] with y c1 c2 curve_point_vanishing_of_fiber_hypotheses
    refine (congrArg (residue_weighted_subobject P _) ?_).trans (p.2 _ curve_point_vanishing_of_fiber_hypotheses)
    rw [← EventuallyEq.fderiv_eq (f₁ := (φ ∘ ψ) ∘ ξ) (f := φ) (c1.mono fun _ u => congrArg φ u),
      fderiv_comp y (auxiliary_height_bound _ curve_point_vanishing_of_fiber_hypotheses).differentiableAt (h_mem_1044 y c2).differentiableAt]
    exact congrArg _ (a1 y c2 k).2
end

theorem differential_valuation_family_of_cone (a : EmbeddingWeightHypotheses) (j : SiegelAnalyticHypotheses) {g r M L c₀} (Y : is_admissible_matrix.holds_for_admissible_forms.HomogeneousConePresentation g r M L c₀) :
    ScaledLaurentMonomialData Y.U.Ω (fun v => exists_intermediate_field_with_indep_generators (is_admissible_matrix.co M) c₀ (sym v)) (fun v => stacked_period_matrix (sym v) * lo (g + r)) (stacked_period_matrix (0 : WittCoordinateLift (g + r)) * lo (g + r)) 1 := by
  obtain ⟨hlo_145, h_loc_9415⟩ := Y.full.all
  have m1 := Y.C.sub Y.C.mem
  have ch := hlo_145 ▸ Y.C.exists_chart_for_parameter_fiber
  have hx : ∀ k, (Y.U.x · k) ∈ weierstrass_invariants_and_torsion_mem Y.U Y.C.f := fun k => ⟨fun v m => analyticAt_pi_iff.1 (Y.U.ana_103 v m) k,
    fun γ c v m => congrFun (Y.U.der_100 γ c v m).2 k, hlo_145 ▸ Y.C.exists_polynomial_relation_of_etale k⟩
  obtain ⟨k, ψ, a1, a2⟩ := exists_finite_bihomogeneous_relations Y.mu.conn m1 ch a.G.f.siegel_differential_condition a.G.f.siegel_field_condition Y.mu.sep hx
  obtain ⟨prepend_coordinate_pair, evr_100, blm_100⟩ := exists_analytic_spanning_family Y.mu.conn m1 ch j.analytic_criterion
  have hψ : ∀ o, (fun v => Sum.elim (Y.U.x v) (ψ v) o) ∈ weierstrass_invariants_and_torsion_mem Y.U Y.C.f := fun o => o.rec hx a1
  choose p hp using fun k o => a2 _ (blm_100 k _ (hψ o))
  choose power_bounds_of_rank_le hB using Y.full.scalar_tower_polynomial_comparison
  refine ⟨Y.U.isOpen, _, inferInstance, .inl ∘ Y.ι, fun v => Sum.elim (Y.U.x v) (ψ v), fun v => (Y.C.extended_automorphy_subgroup v)⁻¹, prepend_coordinate_pair,
    fun k o => rename .inr (p k o), fun k => of fun i l => -X (.inl (power_bounds_of_rank_le k i l)),
    polynomial_closure_of_invariants Y.mu.conn m1 ch a.G.f.siegel_differential_condition (i := .inl) (fun _ _ => rfl) hψ, fun v m => ?_⟩
  have d := (Y.C.ne v (hlo_145.ge m)).2
  have e1 : Y.C.extended_automorphy_subgroup v * stacked_period_matrix (0 : WittCoordinateLift (g + r)) = stacked_period_matrix (sym v) * (Y.C.extended_automorphy_subgroup v).toBlocks₂₂ := by
    conv_lhs => rw [← fromBlocks_toBlocks (Y.C.extended_automorphy_subgroup v), Y.C.flag v m]
    simp [stacked_period_matrix, fromBlocks_mul_fromRows, fromRows_mul]
  have e2 : stacked_period_matrix (0 : WittCoordinateLift (g + r)) = (Y.C.extended_automorphy_subgroup v)⁻¹ * stacked_period_matrix (sym v) * (Y.C.extended_automorphy_subgroup v).toBlocks₂₂ := by
    rw [Matrix.mul_assoc, ← e1, nonsing_inv_mul_cancel_left _ _ d.isUnit]
  have spe_100 := mul_eq_one_comm.1 (((Matrix.mul_assoc _ _ _).trans (congrArg _ e2.symm)).trans (lo_mul_stacked_period_matrix 0))
  refine ⟨⟨funext (Y.rat v m).2, ?_, ?_, (one_mul _).trans (mul_one _).symm⟩, fun o => (hψ o).1 v m,
    (isUnit_nonsing_inv_det _ d.isUnit).ne_zero, analytic_on_complex_ball.exi_104 (fun i l => Y.C.analytic_domain i l v m) d, (evr_100 v m).1, fun k => ⟨((evr_100 v m).2 k).1,
      fun o => (hp k o v m).trans (eval_eval_rename _ _ _).symm, fun i l => congrFun (congrFun
        ((holds_after_finite_extension.analytic_differential_1 ℂ _ _ Y.C.extended_automorphy_subgroup v _ (fun i l _ u => u ▸ Y.C.analytic_domain i l v m) d).1.trans ?_) i) l⟩⟩
  · simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc _⁻¹, ← Matrix.mul_assoc (lo (g + r)), ← Matrix.mul_assoc (stacked_period_matrix (0 : WittCoordinateLift (g + r))), e2, Matrix.mul_assoc _ _ (lo (g + r) * _), spe_100, Matrix.mul_one]
  · rw [nonsing_inv_nonsing_inv _ d.isUnit, ← Matrix.mul_assoc (Y.C.extended_automorphy_subgroup v), e1, Matrix.mul_assoc _ (Y.C.extended_automorphy_subgroup v), ← Matrix.mul_assoc (Y.C.extended_automorphy_subgroup v), e1]
    simp only [Matrix.mul_assoc, lo_mul_stacked_mul]
  · have c := Y.C.conn v (hlo_145.ge m) (prepend_coordinate_pair k v)
    have c' := ((evr_100 v m).2 k).2
    rw [fderiv_pi fun p => ((hx _).1 v m).differentiableAt] at c'
    simp only [h_loc_9415, Pi.one_apply, _root_.inv_one, one_smul, show ∀ p, fderiv ℂ (fun y => Y.U.x y (Y.C.f p)) v (prepend_coordinate_pair k v) = _ from congrFun c',
      Pi.single_apply, ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true] at c
    rw [c, nonsing_inv_mul_cancel_left _ _ d.isUnit, ← neg_mul]
    exact congrArg (· * _) (Matrix.ext fun i l => by simp [hB k i l v m])

theorem ScaledLaurentMonomialData.witt_filtration_finset_prod {ι ι' κ κ' N N' : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ'] [Fintype N] [DecidableEq N] [Fintype N']
    [DecidableEq N'] {O O'} {y : (ι → ℂ) → κ → ℂ} {y' : (ι' → ℂ) → κ' → ℂ} {p p'} {π : Matrix N N ℂ} {π' : Matrix N' N' ℂ}
    (h : ScaledLaurentMonomialData O y p π 1) (h' : ScaledLaurentMonomialData O' y' p' π' 1) : ScaledLaurentMonomialData {v : ι ⊕ ι' → ℂ | v ∘ .inl ∈ O ∧ v ∘ .inr ∈ O'}
      (fun v (k : κ × κ') => y (v ∘ .inl) k.1 * y' (v ∘ .inr) k.2) (fun v => fromBlocks (p (v ∘ .inl)) 0 0 (p' (v ∘ .inr)))
      (fromBlocks π 0 0 π') (fromBlocks 1 0 0 0) := by
  obtain ⟨o, σ, _, e, x, H, prepend_coordinate_pair, a, B, s, h⟩ := h
  obtain ⟨o', σ', _, e', x', H', h_loc_7752, a', B', s', h'⟩ := h'
  let P := MvPolynomial ((σ ⊕ σ') ⊕ κ × κ') ℂ
  let b : ι ⊕ ι' → σ ⊕ σ' → P := Sum.elim (fun k => Sum.elim (fun o => rename (.inl ∘ .inl) (a k o)) 0)
    fun k => Sum.elim 0 fun o => rename (.inl ∘ .inr) (a' k o)
  let indexed_univariate_polynomial := fun v : ι ⊕ ι' → ℂ => Sum.elim (Sum.elim (x (v ∘ .inl)) (x' (v ∘ .inr))) fun k : κ × κ' =>
    x (v ∘ .inl) (e k.1) * x' (v ∘ .inr) (e' k.2)
  let vector_action_mul_apply : ι ⊕ ι' → (ι ⊕ ι' → ℂ) → _ := Sum.elim (fun k v => Sum.elim (prepend_coordinate_pair k (v ∘ .inl)) 0) fun k v => Sum.elim 0 (h_loc_7752 k (v ∘ .inr))
  refine ⟨(o.preimage (real_linear_combination Sum.inl).continuous).inter (o'.preimage (real_linear_combination Sum.inr).continuous), (σ ⊕ σ') ⊕ κ × κ', inferInstance, .inr,
    indexed_univariate_polynomial, fun v => fromBlocks (H (v ∘ .inl)) 0 0 (H' (v ∘ .inr)), vector_action_mul_apply,
    fun k => Sum.elim (b k) fun c => X (.inl (.inl (e c.1))) * b k (.inr (e' c.2)) + X (.inl (.inr (e' c.2))) * b k (.inl (e c.1)),
    Sum.elim (fun k => fromBlocks ((B k).map (rename (.inl ∘ .inl))) 0 0 0) fun k => fromBlocks 0 0 0 ((B' k).map (rename (.inl ∘ .inr))),
    fun z r => ?_, fun v m => ?_⟩
  · obtain ⟨v, m, c⟩ := s (z ∘ .inl ∘ .inl) fun f u => (eval_rename _ _ _).symm.trans (r _ fun v m => (eval_rename _ _ _).trans (u _ m.1))
    obtain ⟨v', m', c'⟩ := s' (z ∘ .inl ∘ .inr) fun f u => (eval_rename _ _ _).symm.trans (r _ fun v m => (eval_rename _ _ _).trans (u _ m.2))
    refine ⟨Sum.elim v v', ⟨m, m'⟩, funext ?_⟩
    rintro ((o | o) | k)
    exacts [congrFun c o, congrFun c' o, by
      have := r (X (.inl (.inl (e k.1))) * X (.inl (.inr (e' k.2))) - X (.inr k)) fun _ _ => by simp [indexed_univariate_polynomial]
      rw [map_sub, map_mul, eval_X, eval_X, eval_X, sub_eq_zero] at this
      exact (congrArg₂ (· * ·) (congrFun c _) (congrFun c' _)).trans this]
  obtain ⟨⟨c1, c2, curve_point_vanishing_of_fiber_hypotheses, -⟩, integer_ring_criterion_of_saturation, curve_point_bound_of_auxiliary_bounds, valuation_extension_of_approximation, polynomial_reduction_of_finite_count, polynomial_criterion_of_valuation_bounds⟩ := h _ m.1
  obtain ⟨⟨d1, d2, d3, -⟩, analytic_complexity_bound, valuation_bound_of_zero_free_polydisc, derivation_six_eq_zero, h_loc_23559, h_loc_15802⟩ := h' _ m.2
  have r1 : ∀ f, eval (x (v ∘ .inl)) f = eval (indexed_univariate_polynomial v) (rename (.inl ∘ .inl) f) := fun f => by rw [eval_rename]; rfl
  have r2 : ∀ f, eval (x' (v ∘ .inr)) f = eval (indexed_univariate_polynomial v) (rename (.inl ∘ .inr) f) := fun f => by rw [eval_rename]; rfl
  have dt := (det_fromBlocks_zero₂₁ _ 0 _).trans_ne (mul_ne_zero curve_point_bound_of_auxiliary_bounds valuation_bound_of_zero_free_polydisc)
  refine ⟨⟨funext fun k => congrArg₂ (· * ·) (congrFun c1 _) (congrFun d1 _), by simp only [block_diagonal_mul_2, c2, d2],
    by simp only [inverse_block_diagonal dt, block_diagonal_mul_2, curve_point_vanishing_of_fiber_hypotheses, d3], by simp only [block_diagonal_mul_2, mul_one, one_mul, mul_zero, zero_mul]⟩, ?_, dt, ?_, fun z => ?_,
    fun k => ⟨k.rec (fun k => analytic_at_sum_elim (analytic_at_comp_reindex _ (polynomial_criterion_of_valuation_bounds k).1) analyticAt_const) fun k => analytic_at_sum_elim analyticAt_const (analytic_at_comp_reindex _ (h_loc_15802 k).1), ?_, ?_⟩⟩
  · rintro ((o | o) | k)
    exacts [analytic_at_comp_reindex _ (integer_ring_criterion_of_saturation o), analytic_at_comp_reindex _ (analytic_complexity_bound o), (analytic_at_comp_reindex _ (integer_ring_criterion_of_saturation _)).mul (analytic_at_comp_reindex _ (analytic_complexity_bound _))]
  · rintro (i | i) (l | l)
    exacts [analytic_at_comp_reindex _ (valuation_extension_of_approximation i l), analyticAt_const, analyticAt_const, analytic_at_comp_reindex _ (derivation_six_eq_zero i l)]
  · obtain ⟨t, e1⟩ := polynomial_reduction_of_finite_count (z ∘ .inl)
    obtain ⟨t', e2⟩ := h_loc_23559 (z ∘ .inr)
    refine ⟨Sum.elim t t', funext ?_⟩
    rintro (i | i)
    exacts [by simpa [vector_action_mul_apply] using congrFun e1 i, by simpa [vector_action_mul_apply] using congrFun e2 i]
  · have f : ∀ o, fderiv ℂ (fun v => indexed_univariate_polynomial v (.inl o)) v (vector_action_mul_apply k v) = eval (indexed_univariate_polynomial v) (b k o) := by
      rcases k with k | k <;> rintro (o | o)
      exacts [(fderiv_precomp_apply _ (integer_ring_criterion_of_saturation o) _).trans (((polynomial_criterion_of_valuation_bounds k).2.1 o).trans (r1 _)), (fderiv_precomp_apply _ (analytic_complexity_bound o) _).trans ((map_zero _).trans (map_zero (eval _)).symm),
        (fderiv_precomp_apply _ (integer_ring_criterion_of_saturation o) _).trans ((map_zero _).trans (map_zero (eval _)).symm), (fderiv_precomp_apply _ (analytic_complexity_bound o) _).trans (((h_loc_15802 k).2.1 o).trans (r2 _))]
    rintro (o | c)
    · exact f o
    simp only [Sum.elim_inr, map_add, map_mul, eval_X, ← f]
    exact congrArg (· (vector_action_mul_apply k v)) (fderiv_fun_mul (analytic_at_comp_reindex Sum.inl (integer_ring_criterion_of_saturation (e c.1))).differentiableAt (analytic_at_comp_reindex Sum.inr (analytic_complexity_bound (e' c.2))).differentiableAt)
  · rcases k with k | k <;> simp only [Sum.elim_inl, Sum.elim_inr, fromBlocks_map, Matrix.map_zero _ (map_zero (eval _)), block_diagonal_mul_2,
      zero_mul, Matrix.map_map, Function.comp_def (eval _), ← r1, ← r2] <;> rintro (i | i) (l | l)
    exacts [(fderiv_precomp_apply _ (valuation_extension_of_approximation i l) _).trans ((polynomial_criterion_of_valuation_bounds k).2.2 i l), by simp, by simp, (fderiv_precomp_apply _ (derivation_six_eq_zero i l) _).trans (map_zero _),
      (fderiv_precomp_apply _ (valuation_extension_of_approximation i l) _).trans (map_zero _), by simp, by simp, (fderiv_precomp_apply _ (derivation_six_eq_zero i l) _).trans ((h_loc_15802 k).2.2 i l)]
end ArithmeticMatrix.G
