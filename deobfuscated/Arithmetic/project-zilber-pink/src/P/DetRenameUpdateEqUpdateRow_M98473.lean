import P.SiegelAnalyticHypotheses_M39151
import P.AnalyticActionPolynomialCriterion_M33527
import P.UltrametricThetaTorsionCriterion_M65389

set_option autoImplicit false
noncomputable section
namespace ArithmeticMatrix.A
open Matrix Complex finite_scale_index Filter Topology Metric MvPolynomial PeriodDomainRepresentation Function
open SiegelGeometry.holds_for_admissible_forms (right_index_finset sym scalar_tower_polynomial_comparison matrix_analytic_on matrix_directional_derivative has_polynomial_relation_on residue_weighted_subobject)

theorem root_weight_of_positive_form (j : SiegelAnalyticHypotheses) {G : ℕ} {m : Type} [Fintype m] {U : SiegelGeometry.holds_for_admissible_forms.siegel_uniformization_1 G m} {v1} {C : SiegelGeometry.holds_for_admissible_forms.LocalSiegelChart U v1} (h : is_admissible_matrix.holds_for_admissible_forms.Full_1 U C) {Γ}
    (e : U.Γ = Γ) : ∃ ε : Γ →* ℤˣ, ∀ γ : Γ, ∀ v ∈ U.Ω, C.extended_automorphy_subgroup (SiegelGeometry.holds_for_admissible_forms.act_on_analytic_coordinates γ.1 v) = ((ε γ : ℤ) : ℂ) • (SiegelGeometry.holds_for_admissible_forms.integral_matrix_over_ring ℂ γ.1 * C.extended_automorphy_subgroup v) := by
  subst e
  by_cases z : ∀ v ∈ U.Ω, C.extended_automorphy_subgroup v = 0
  · exact ⟨1, fun γ v wed_100 => by rw [z _ (U.der_100 γ γ.2 v wed_100).1, z v wed_100, mul_zero, smul_zero]⟩
  simp only [not_forall] at z
  obtain ⟨v, wed_100, n⟩ := z
  have : ∀ γ : U.Γ, ∃ ε : ℤˣ, ∀ v ∈ U.Ω, C.extended_automorphy_subgroup (SiegelGeometry.holds_for_admissible_forms.act_on_analytic_coordinates γ.1 v) = ((ε : ℤ) : ℂ) • (SiegelGeometry.holds_for_admissible_forms.integral_matrix_over_ring ℂ γ.1 * C.extended_automorphy_subgroup v) := fun γ => by
    obtain ⟨s, s1, s2⟩ := h.sign γ γ.2
    rcases mul_self_eq_one_iff.1 ((sq s).symm.trans s1) with rfl | rfl
    exacts [⟨1, by simpa using s2⟩, ⟨-1, by simpa using s2⟩]
  choose ε e using this
  have mu : ∀ γ δ : SiegelGeometry.GermExpressionBound G, SiegelGeometry.holds_for_admissible_forms.integral_matrix_over_ring ℂ (γ * δ) = SiegelGeometry.holds_for_admissible_forms.integral_matrix_over_ring ℂ γ * SiegelGeometry.holds_for_admissible_forms.integral_matrix_over_ring ℂ δ := fun _ _ =>
    Matrix.map_mul (f := Int.castRingHom ℂ)
  refine ⟨MonoidHom.mk' ε fun γ δ => ?_, e⟩
  have := e (γ * δ) v wed_100
  rw [Subgroup.coe_mul, (((j.analytic_criterion _ _).2 _ (U.valuation_compatibility_holds_2 δ δ.2 v wed_100)).2.2.2 _).2, e γ _ (U.der_100 δ δ.2 v wed_100).1, e δ v wed_100, mul_smul_comm,
    smul_smul, ← mul_assoc, ← mu] at this
  refine Units.ext (Int.cast_injective (α := ℂ) ((smul_left_injective ℂ (fun z => n ?_) this).symm.trans (Int.cast_mul _ _).symm))
  rw [← one_mul (C.extended_automorphy_subgroup v), ← Matrix.map_one _ Int.cast_zero Int.cast_one, ← mul_zero (SiegelGeometry.holds_for_admissible_forms.integral_matrix_over_ring ℂ (γ.1 * δ.1)⁻¹), ← z, ← mul_assoc, ← mu,
    inv_mul_cancel]
  rfl

section
variable {a b m m' : Type} [Fintype a] [Fintype b] [Fintype m] [Fintype m']
theorem injective_fderiv_sum_map {x : (a → ℂ) → m → ℂ} {x' : (b → ℂ) → m' → ℂ} {f : a → m} {f' : b → m'} {v : a ⊕ b → ℂ}
    (h : AnalyticAt ℂ x (v ∘ .inl)) (h' : AnalyticAt ℂ x' (v ∘ .inr)) (i : Injective (fderiv ℂ (fun y p => x y (f p)) (v ∘ .inl)))
    (i' : Injective (fderiv ℂ (fun y p => x' y (f' p)) (v ∘ .inr))) :
    Injective (fderiv ℂ (fun (y : a ⊕ b → ℂ) p => Sum.elim (x (y ∘ .inl)) (x' (y ∘ .inr)) (Sum.map f f' p)) v) := fun w w' e => by
  rw [fderiv_pi fun p => (analyticAt_pi_iff.1 (analytic_at_sum_elim (analytic_at_comp_reindex _ h) (analytic_at_comp_reindex _ h')) _).differentiableAt] at e
  replace h := analyticAt_pi_iff.1 h
  replace h' := analyticAt_pi_iff.1 h'
  rw [fderiv_pi fun p => (h _).differentiableAt] at i
  rw [fderiv_pi fun p => (h' _).differentiableAt] at i'
  rw [← Sum.elim_comp_inl_inr w, ← Sum.elim_comp_inl_inr w', i (_root_.funext fun p => (fderiv_precomp_apply _ (h _) w).symm.trans
    ((congrFun e (.inl p)).trans (fderiv_precomp_apply _ (h _) w'))), i' (_root_.funext fun p => (fderiv_precomp_apply _ (h' _) w).symm.trans
    ((congrFun e (.inr p)).trans (fderiv_precomp_apply _ (h' _) w')))]
end
theorem analytic_coordinate_restriction {d d' : Type} {W W'} {ξ : (d → ℂ) → d → ℂ} {coordinate_values : (d' → ℂ) → d' → ℂ} {φ : (d → ℂ) → ℂ} {ι : d → d'}
    (i : Injective ι) (h : has_polynomial_relation_on W ξ φ) (e : ∀ v ∈ W', v ∘ ι ∈ W ∧ coordinate_values v ∘ ι = ξ (v ∘ ι)) : has_polynomial_relation_on W' coordinate_values fun v => φ (v ∘ ι) :=
  h.elim fun P p => ⟨P.map (rename ι).toRingHom, (Polynomial.map_ne_zero_iff (rename_injective ι i)).2 p.1, fun v wed_100 => by
    rw [← p.2 _ (e v wed_100).1, residue_weighted_subobject, residue_weighted_subobject, Polynomial.map_map, ← (e v wed_100).2]
    exact congrArg (fun f => (P.map f).eval _) (RingHom.ext fun _ => eval_rename _ _ _)⟩
theorem analytic_coordinate_zero {E d : Type} {W : Set E} {ξ : E → d → ℂ} : has_polynomial_relation_on W ξ fun _ => 0 :=
  ⟨Polynomial.X, Polynomial.X_ne_zero, fun _ _ => by simp [residue_weighted_subobject]⟩

section
variable {g r L M M' : ℕ} {B : PeriodDomainRepresentation g} {G : SignedConeAction B r L M} {m₁ m : Type} [Fintype m₁] [Fintype m]
  {U₁ : SiegelGeometry.holds_for_admissible_forms.siegel_uniformization_1 (g + r) m₁} (mu : is_admissible_matrix.holds_for_admissible_forms.SiegelDomainConditions U₁) (recursive_weight_bound : U₁.Γ = is_admissible_matrix.iterated_ratio_analytic_criterion g r L)
  {a ρ LocalConjugateCompatibility IsTerm h₁ h₂} (compatible_lift_of_unit_eval : holds_after_finite_extension.cone_transform_condition G.c M a ρ LocalConjugateCompatibility IsTerm) {U : holds_after_finite_extension.siegel_uniformization_1 ⟨Fin G.c.N, Fin B.D.n, B.D.norm_kronecker_eq_mul M, G.c.Ω, a, ρ, LocalConjugateCompatibility, IsTerm, B.D.exi_101 B.D.y₀, G.c.op.1, h₁, h₂⟩ m}
  (hΓ : U.Γ = ⊤)
theorem conjugate_commutation_criterion {a b : Type} : Continuous fun p : (a → ℂ) × (b → ℂ) => Sum.elim p.1 p.2 :=
  continuous_pi fun i => i.rec (fun i => (continuous_apply i).comp continuous_fst) fun i => (continuous_apply i).comp continuous_snd
theorem frobenius_descent_of_stable {a b : Type} [Fintype a] [Fintype b] {s t} (h : IsOpen s) (h' : IsOpen t) :
    IsOpen {v : a ⊕ b → ℂ | v ∘ .inl ∈ s ∧ v ∘ .inr ∈ t} := (h.preimage (real_linear_combination Sum.inl).continuous).inter (h'.preimage (real_linear_combination Sum.inr).continuous)
include mu compatible_lift_of_unit_eval in
theorem ac (γ : holds_after_finite_extension.GermExpressionBound G.exists_iterate_stable_prime_subset) {v : holds_after_finite_extension.invariant_forms_submodule G.exists_iterate_stable_prime_subset} (h : v ∘ .inl ∈ U₁.Ω ∧ v ∘ .inr ∈ U.Ω) :
    holds_after_finite_extension.act_on_analytic_coordinates γ v = Sum.elim (SiegelGeometry.holds_for_admissible_forms.act_on_analytic_coordinates γ.1.1 (v ∘ .inl)) (holds_after_finite_extension.act_on_analytic_coordinates (g := ⟨_, _, _, _, a, ρ, LocalConjugateCompatibility, IsTerm, _, G.c.op.1, h₁, h₂⟩) γ.2 (v ∘ .inr)) :=
  have m := U.valuation_compatibility_holds_2 1 (one_mem _) _ h.2
  (arithmetic_action_block_formula G γ ⟨mu.mem _ h.1, m⟩).trans (congrArg (Sum.elim _) ((holds_after_finite_extension.act_on_analytic_coordinates_eq _ m).trans (compatible_lift_of_unit_eval.1 _ _).1).symm)
def det_rename_update_eq_update_row : holds_after_finite_extension.siegel_uniformization_1 G.exists_iterate_stable_prime_subset (m₁ ⊕ m) where
  Γ := ⊤
  Ω := {v | v ∘ .inl ∈ U₁.Ω ∧ v ∘ .inr ∈ U.Ω}
  x v := Sum.elim (U₁.x (v ∘ .inl)) (U.x (v ∘ .inr))
  isOpen := frobenius_descent_of_stable U₁.isOpen U.isOpen
  valuation_compatibility_holds_2 _ _ v h := ⟨mu.mem _ h.1, U.valuation_compatibility_holds_2 1 (one_mem _) _ h.2⟩
  der_100 γ _ v h := by
    rw [ac mu compatible_lift_of_unit_eval γ h]
    have evr_100 := U₁.der_100 _ (recursive_weight_bound.ge γ.1.2) _ h.1
    have blm_100 := U.der_100 γ.2 (hΓ.ge trivial) _ h.2
    exact ⟨⟨evr_100.1, blm_100.1⟩, congrArg₂ Sum.elim evr_100.2 blm_100.2⟩
  ana_103 v h := analytic_at_sum_elim (analytic_at_comp_reindex _ (U₁.ana_103 _ h.1)) (analytic_at_comp_reindex _ (U.ana_103 _ h.2))
  scalar_eq_zero_of_tangent_relation v h := (U₁.scalar_eq_zero_of_tangent_relation _ h.1).elim fun _ i₁ => (U.scalar_eq_zero_of_tangent_relation _ h.2).elim fun _ i₂ => ⟨_, injective_fderiv_sum_map (U₁.ana_103 _ h.1) (U.ana_103 _ h.2) i₁ i₂⟩
  proper K hK := by
    obtain ⟨K₁, evr_100, blm_100, def_100⟩ := U₁.proper _ (hK.image (real_linear_combination Sum.inl).continuous)
    obtain ⟨K₂, par_102, auxiliary_height_bound, polynomial_matrix_data_1⟩ := U.proper _ (hK.image (real_linear_combination Sum.inr).continuous)
    refine ⟨_, ?_, (blm_100.prod auxiliary_height_bound).image conjugate_commutation_criterion, fun v h k => ?_⟩
    · rintro _ ⟨p, hp, rfl⟩
      exact ⟨evr_100 hp.1, par_102 hp.2⟩
    · obtain ⟨γ, c1, c2⟩ := def_100 _ h.1 ⟨_, k, rfl⟩
      obtain ⟨δ, -, curve_point_vanishing_of_fiber_hypotheses⟩ := polynomial_matrix_data_1 _ h.2 ⟨_, k, rfl⟩
      exact ⟨(⟨γ, recursive_weight_bound.le c1⟩, δ), trivial, (_, _), ⟨c2, curve_point_vanishing_of_fiber_hypotheses⟩, (ac mu compatible_lift_of_unit_eval (⟨γ, recursive_weight_bound.le c1⟩, δ) h).symm⟩
theorem filtered_valuation_unit_transport (sep : holds_after_finite_extension.FilteredValuationUnit U) : holds_after_finite_extension.FilteredValuationUnit (det_rename_update_eq_update_row mu recursive_weight_bound compatible_lift_of_unit_eval hΓ) := fun v h v' h' e => by
  obtain ⟨γ, c1, c2⟩ := mu.sep _ h.1 _ h'.1 (congrArg (· ∘ Sum.inl) e)
  obtain ⟨δ, -, curve_point_vanishing_of_fiber_hypotheses⟩ := sep _ h.2 _ h'.2 (congrArg (· ∘ Sum.inr) e)
  exact ⟨(⟨γ, recursive_weight_bound.le c1⟩, δ), trivial, (Sum.elim_comp_inl_inr v').symm.trans ((congrArg₂ Sum.elim c2 curve_point_vanishing_of_fiber_hypotheses).trans
    (ac mu compatible_lift_of_unit_eval (⟨γ, recursive_weight_bound.le c1⟩, δ) h).symm)⟩
theorem exists_uniformization_ideal_of_preconnected {P₁ P} (hP₁ : is_admissible_matrix.holds_for_admissible_forms.uniformization_ideal_condition U₁ P₁) (hP : holds_after_finite_extension.uniformization_ideal_condition U P) (cn : IsPreconnected U.Ω) (ne : (det_rename_update_eq_update_row mu recursive_weight_bound compatible_lift_of_unit_eval hΓ).Ω.Nonempty) : ∃ P, holds_after_finite_extension.uniformization_ideal_condition (det_rename_update_eq_update_row mu recursive_weight_bound compatible_lift_of_unit_eval hΓ) P := by
  set V := det_rename_update_eq_update_row mu recursive_weight_bound compatible_lift_of_unit_eval hΓ
  refine ⟨vanishingIdeal ℂ (V.x '' V.Ω), ⟨(Ideal.ne_top_iff_one _).2 fun h => ne.elim fun v wed_100 =>
    one_ne_zero ((map_one _).symm.trans (h _ ⟨v, wed_100, rfl⟩)), fun {p q} h => or_iff_not_imp_left.2 fun n => ?_⟩,
    Set.ext fun y => ⟨fun h => ?_, fun h p hp => hp _ h⟩⟩
  · have pc : IsPreconnected V.Ω := by
      convert (mu.conn.prod cn).image _ conjugate_commutation_criterion.continuousOn
      exact Set.ext fun v => ⟨fun h => ⟨(_, _), h, Sum.elim_comp_inl_inr v⟩, by rintro ⟨p, hp, rfl⟩; exact hp⟩
    have ana_103 : ∀ p : MvPolynomial _ ℂ, AnalyticOnNhd ℂ (fun v => aeval (V.x v) p) V.Ω := fun p v wed_100 =>
      AnalyticAt.aeval_mvPolynomial (analyticAt_pi_iff.1 (V.ana_103 v wed_100)) p
    simp only [mem_vanishingIdeal_iff, Set.forall_mem_image, not_forall, map_mul] at n h ⊢
    obtain ⟨v, wed_100, n⟩ := n
    exact (ana_103 q).eqOn_zero_of_preconnected_of_eventuallyEq_zero pc wed_100 ((((ana_103 p v wed_100).continuousAt.eventually_ne n).and
      (V.isOpen.mem_nhds wed_100)).mono fun y hy => (mul_eq_zero.1 (h hy.2)).resolve_left hy.1)
  · obtain ⟨v₁, evr_100, blm_100⟩ := hP₁.2.le (show y ∘ .inl ∈ _ from fun p hp => (aeval_rename _ _ _).symm.trans (h _ (by
      rintro _ ⟨v, wed_100, rfl⟩
      exact (aeval_rename _ _ _).trans (hP₁.2.ge ⟨_, wed_100.1, rfl⟩ p hp))))
    obtain ⟨v₂, def_100, par_102⟩ := hP.2.le (show y ∘ .inr ∈ _ from fun p hp => (aeval_rename _ _ _).symm.trans (h _ (by
      rintro _ ⟨v, wed_100, rfl⟩
      exact (aeval_rename _ _ _).trans (hP.2.ge ⟨_, wed_100.2, rfl⟩ p hp))))
    exact ⟨Sum.elim v₁ v₂, ⟨evr_100, def_100⟩, (congrArg₂ Sum.elim blm_100 par_102).trans (Sum.elim_comp_inl_inr y)⟩
def exists_denominator_dual_derivation_basis {c₀} (X : is_admissible_matrix.holds_for_admissible_forms.HomogeneousConePresentation g r M' L c₀) {v₁ v₂} (m1 : v₁ ∈ X.U.Ω) (C : holds_after_finite_extension.LocalSiegelChart U v₂) (h_loc_9415 : C.μ = 1) (h_loc_16674 : ∀ γ, ∀ v ∈ U.Ω, C.extended_automorphy_subgroup (holds_after_finite_extension.act_on_analytic_coordinates γ v) = holds_after_finite_extension.integral_matrix_over_ring ℂ γ * C.extended_automorphy_subgroup v)
    (hε : ∀ γ : is_admissible_matrix.iterated_ratio_analytic_criterion g r L, ∀ v ∈ X.U.Ω, X.C.extended_automorphy_subgroup (SiegelGeometry.holds_for_admissible_forms.act_on_analytic_coordinates γ.1 v) = ((G.ε γ : ℤ) : ℂ) • (SiegelGeometry.holds_for_admissible_forms.integral_matrix_over_ring ℂ γ.1 * X.C.extended_automorphy_subgroup v)) :
    holds_after_finite_extension.LocalSiegelChart (det_rename_update_eq_update_row X.mu X.recursive_weight_bound compatible_lift_of_unit_eval hΓ) (Sum.elim v₁ v₂) where
  extended_automorphy_subgroup v := fromBlocks (X.C.extended_automorphy_subgroup (v ∘ .inl)) 0 0 (C.extended_automorphy_subgroup (v ∘ .inr))
  μ := 1
  f := Sum.map X.C.f C.f
  W := {v | v ∘ .inl ∈ X.C.W ∧ v ∘ .inr ∈ C.W}
  B := Sum.elim (fun k v => fromBlocks (X.C.B k (v ∘ .inl)) 0 0 0) fun k v => fromBlocks 0 0 0 (C.B k (v ∘ .inr))
  analytic_domain := matrix_analytic_on_block_diagonal (fun i k _ h => analytic_at_comp_reindex _ (X.C.analytic_domain i k _ h.1)) fun i k _ h => analytic_at_comp_reindex _ (C.analytic_domain i k _ h.2)
  modular_action_equivariance γ _ v h := ⟨1, one_ne_zero, by
    rw [one_smul, integral_block_matrix_formula, block_diagonal_mul_2, ac X.mu compatible_lift_of_unit_eval γ h, smul_mul_assoc, ← hε _ _ h.1, ← (compatible_lift_of_unit_eval.1 γ.2 0).2]
    exact congrArg _ (h_loc_16674 _ _ h.2)⟩
  flag v h := by
    have evr_100 := X.C.flag _ h.1
    have blm_100 : _ * IsTerm.map _ * _ * _ = _ := C.flag _ h.2
    rw [(compatible_lift_of_unit_eval.2 _).2] at blm_100
    change (1 - fromBlocks _ 0 0 _) * G.IsTerm.map _ * _ * fromBlocks _ 0 0 _ = 0
    rw [(G.hT v).2, one_sub_block_diagonal, one_sub_block_diagonal, block_diagonal_mul_2, block_diagonal_mul_2, block_diagonal_mul_2, blm_100, ← fromBlocks_toBlocks (X.C.extended_automorphy_subgroup _), evr_100]
    simp [fromBlocks_multiply]
  isOpen := frobenius_descent_of_stable X.C.isOpen C.isOpen
  mem := ⟨X.full.all.1.ge m1, C.mem⟩
  sub _ h := ⟨X.C.sub h.1, C.sub h.2⟩
  exists_chart_for_parameter_fiber _ h := injective_fderiv_sum_map (X.U.ana_103 _ (X.C.sub h.1)) (U.ana_103 _ (C.sub h.2)) (X.C.exists_chart_for_parameter_fiber _ h.1) (C.exists_chart_for_parameter_fiber _ h.2)
  analytic_on_nhd := analyticOnNhd_const
  ne _ h := ⟨one_ne_zero, (det_fromBlocks_zero₂₁ _ _ _).trans_ne (mul_ne_zero (X.C.ne _ h.1).2 (C.ne _ h.2).2)⟩
  analytic_matrix_family k := k.rec (fun k => matrix_analytic_on_block_diagonal (fun i l _ h => analytic_at_comp_reindex _ (X.C.analytic_matrix_family k i l _ h.1)) fun _ _ => analyticOnNhd_const)
    fun k => matrix_analytic_on_block_diagonal (fun _ _ => analyticOnNhd_const) fun i l _ h => analytic_at_comp_reindex _ (C.analytic_matrix_family k i l _ h.2)
  conn v h w := by
    have evr_100 := X.C.conn _ h.1 (w ∘ .inl)
    have blm_100 := C.conn _ h.2 (w ∘ .inr)
    simp only [h_loc_9415, X.full.all.2, Pi.one_apply, _root_.inv_one, one_smul] at evr_100 blm_100 ⊢
    rw [directional_derivative_block_diagonal, show matrix_directional_derivative ℂ (fun y => X.C.extended_automorphy_subgroup (y ∘ .inl)) v w = _ from
      (Matrix.ext fun i k => fderiv_precomp_apply _ (X.C.analytic_domain i k _ (X.C.sub h.1)) w).trans evr_100, show matrix_directional_derivative ℂ (fun y => C.extended_automorphy_subgroup (y ∘ .inr)) v w = _ from
      (Matrix.ext fun i k => fderiv_precomp_apply _ (C.analytic_domain i k _ (C.sub h.2)) w).trans blm_100, ← block_diagonal_mul_2, Fintype.sum_sum_type]
    simp only [← fderiv_precomp_apply _ (analyticAt_pi_iff.1 (X.U.ana_103 _ (X.C.sub h.1)) _), ← fderiv_precomp_apply _ (analyticAt_pi_iff.1 (U.ana_103 _ (C.sub h.2)) _)]
    congr 1
    ext (i | i) (k | k) <;> simp [Matrix.sum_apply, det_rename_update_eq_update_row]
  exists_polynomial_relation_of_etale := by
    rintro (l | l)
    exacts [analytic_coordinate_restriction Sum.inl_injective (X.C.exists_polynomial_relation_of_etale l) fun _ h => ⟨h.1, rfl⟩, analytic_coordinate_restriction Sum.inr_injective (C.exists_polynomial_relation_of_etale l) fun _ h => ⟨h.2, rfl⟩]
  entry_polynomial_condition := by
    rintro (k | k) (i | i) (l | l)
    exacts [analytic_coordinate_restriction Sum.inl_injective (X.C.entry_polynomial_condition k i l) fun _ h => ⟨h.1, rfl⟩, analytic_coordinate_zero, analytic_coordinate_zero, analytic_coordinate_zero, analytic_coordinate_zero, analytic_coordinate_zero, analytic_coordinate_zero,
      analytic_coordinate_restriction Sum.inr_injective (C.entry_polynomial_condition k i l) fun _ h => ⟨h.2, rfl⟩]
end

theorem finite_index_of_siegel_hypotheses (a : EmbeddingWeightHypotheses) (x : LieHeightHypotheses) (j : SiegelAnalyticHypotheses) : block_diagonal_representation_extension := by
  intro g r L M M' B c₀ X κ _ θ 𝒯 k₀ hM h3 hB z hz m1 n0
  obtain ⟨ε, hε⟩ := root_weight_of_positive_form j X.full X.recursive_weight_bound
  obtain ⟨G, rfl⟩ := valuation_condition_of_height_and_analytic a x j g r L M B ε
  obtain ⟨a₂, ρ₂, LocalConjugateCompatibility, IsTerm, compatible_lift_of_unit_eval, h₁, h₂⟩ := exists_cone_parameters G.c M
  obtain ⟨T, hT, 𝒰, s1, s2, mul_vec_eq_zero_of_det_ne_zero⟩ := holds_after_finite_extension.ultrametric_theta_torsion_criterion hB.model hz.2 n0
  obtain ⟨U, hΓ, h_mem_2487, hx, sep, cn, zc, im⟩ := x.ub B.D G.c M a₂ ρ₂ LocalConjugateCompatibility IsTerm h₁ h₂ compatible_lift_of_unit_eval κ θ 𝒯 hM hB T hT 𝒰 s1 k₀ s2
  have exists_uniform_bound_of_bounded_displacement := G.c.bij.2 _ hz.2
  have dot_product_singleton_words : G.c.cd z.2 ∈ U.Ω := h_mem_2487 ▸ ⟨exists_uniform_bound_of_bounded_displacement.1, by rwa [Set.mem_preimage, exists_uniform_bound_of_bounded_displacement.2.1]⟩
  obtain ⟨P, hP⟩ := zc ⟨_, dot_product_singleton_words⟩
  obtain ⟨f, hf⟩ := im _ dot_product_singleton_words
  have hU : ∀ v ∈ U.Ω, θ (G.c.pt v) k₀ ≠ 0 ∧ ∀ k, U.x v (some k) = SiegelGeometry.F.exists_intermediate_field_with_indep_generators θ k₀ (G.c.pt v) k := fun v wed_100 =>
    ⟨Finset.prod_ne_zero_iff.1 (h_mem_2487.subset wed_100).2.2 _ s2, fun k => by rw [hx]; rfl⟩
  obtain ⟨C, assemble_modular_levels, h_loc_9415, h_loc_16674⟩ := siegel_uniformization_height_bound x.ch x.aut j.coefficient_power_mem_range x.mod x.matrix_condition_of_graded_generators B.D G.c M a₂ ρ₂ LocalConjugateCompatibility IsTerm h₁ h₂ compatible_lift_of_unit_eval κ θ 𝒯 U P k₀ f hM h3 hB hP hU _ dot_product_singleton_words hf
  exact ⟨G, det_rename_update_eq_update_row X.mu X.recursive_weight_bound compatible_lift_of_unit_eval hΓ, _, exists_denominator_dual_derivation_basis compatible_lift_of_unit_eval hΓ X m1 C h_loc_9415 h_loc_16674 hε, Prod.ext (SiegelGeometry.holds_for_admissible_forms.sym_of_symmetric hz.1.1) exists_uniform_bound_of_bounded_displacement.2.1, rfl, filtered_valuation_unit_transport X.mu X.recursive_weight_bound compatible_lift_of_unit_eval hΓ sep,
    exists_uniformization_ideal_of_preconnected X.mu X.recursive_weight_bound compatible_lift_of_unit_eval hΓ X.analytic_coordinates_of_injective_deriv hP cn ⟨Sum.elim (scalar_tower_polynomial_comparison z.1) (G.c.cd z.2), m1, dot_product_singleton_words⟩, fun v h => ⟨h.1, rfl, hU _ h.2⟩,
    fun p => ⟨f p, congrArg Sum.inr (congrFun assemble_modular_levels p)⟩, fun p => rfl, fun v h => ⟨_, show (1 : ℂ)⁻¹ • _ = _ by rw [_root_.inv_one, one_smul]; rfl⟩⟩
end ArithmeticMatrix.A
