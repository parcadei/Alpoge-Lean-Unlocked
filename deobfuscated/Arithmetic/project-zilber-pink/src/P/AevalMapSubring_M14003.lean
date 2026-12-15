import Mathlib
import P.FinitelyGeneratedRelAlgClosedBase_M71941
import P.DirectionalDerivativeComp_M95539
set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.holds_for_admissible_forms.intermediate_field_property_2
open Matrix Complex Filter Topology Metric SiegelGeometry SiegelGeometry.holds_for_admissible_forms
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

open MvPolynomial (eval monomial rename)

section
variable {X ι n : Type} {𝒩 : Subring (X → ℂ)}
theorem function_sum_mem (s : Finset ι) {f : ι → X → ℂ} (h : ∀ i, f i ∈ 𝒩) : (fun w => ∑ i ∈ s, f i w) ∈ 𝒩 := by
  have h1 := 𝒩.sum_mem (t := s) fun i _ => h i
  rwa [Finset.sum_fn] at h1
theorem aeval_map_subring [Fintype ι] {K : Subfield ℂ} (hK : ∀ t ∈ K, (fun _ => t) ∈ 𝒩) {φ : X → ι → ℂ}
    (h : ∀ i, (fun w => φ w i) ∈ 𝒩) {R : MvPolynomial ι ℂ} (hR : Over K R) : (fun w => eval (φ w) R) ∈ 𝒩 := by
  simp only [MvPolynomial.eval_eq']
  refine function_sum_mem _ fun α => 𝒩.mul_mem (hK _ (hR α)) ?_
  have h1 := 𝒩.prod_mem (t := Finset.univ) fun i _ => 𝒩.pow_mem (h i) (α i)
  rwa [Finset.prod_fn] at h1
theorem det_adjugate_mem [Fintype n] [DecidableEq n] {N : X → Matrix n n ℂ} (h : ∀ i j, (fun x => N x i j) ∈ 𝒩) :
    (fun x => (N x).det) ∈ 𝒩 ∧ ∀ i j, (fun x => (N x).adjugate i j) ∈ 𝒩 := by
  let N' : Matrix n n 𝒩 := of fun i j => ⟨_, h i j⟩
  let φ : X → 𝒩 →+* ℂ := fun x => (Pi.evalRingHom _ x).comp 𝒩.subtype
  refine ⟨?_, fun i j => ?_⟩
  · convert N'.det.2 using 1
    exact funext fun x => ((φ x).map_det N').symm
  · convert (N'.adjugate i j).2 using 1
    exact funext fun x => (congrFun (congrFun ((φ x).map_adjugate N') i) j).symm
end

theorem eval_ne_zero_of_algebraic_independent {d : Type} {K : Subfield ℂ} {a : d → ℂ} (ha : AlgebraicIndependent K a) {h : MvPolynomial d ℂ}
    (hK : Over K h) (h0 : h ≠ 0) : eval a h ≠ 0 := fun e => by
  have e1 : MvPolynomial.map (algebraMap K ℂ) (∑ α ∈ h.support, monomial α (⟨_, hK α⟩ : K)) = h := by
    simp only [map_sum, MvPolynomial.map_monomial]
    exact h.as_sum.symm
  rw [← e1, MvPolynomial.eval_map] at e
  rw [algebraicIndependent_iff.1 ha _ e, map_zero] at e1
  exact h0 e1.symm

theorem analytic_condition_of_inl {d1 d2 : Type} {K : Subfield ℂ} {a : d1 ⊕ d2 → ℂ} {t : ℂ} (h : complex_dependence_condition K (a ∘ .inl) t) : complex_dependence_condition K a t := by
  obtain ⟨P, h0, h1, h2⟩ := h
  refine ⟨P.map (rename (R := ℂ) Sum.inl).toRingHom,
    (Polynomial.map_ne_zero_iff (MvPolynomial.rename_injective _ Sum.inl_injective)).2 h0, fun k α => ?_, ?_⟩
  · rw [Polynomial.coeff_map]
    change (rename Sum.inl (P.coeff k)).coeff α ∈ K
    by_cases e : (rename Sum.inl (P.coeff k)).coeff α = 0
    · rw [e]; exact K.zero_mem
    obtain ⟨u, rfl, -⟩ := MvPolynomial.coeff_rename_ne_zero _ _ _ e
    rw [MvPolynomial.coeff_rename_mapDomain _ Sum.inl_injective]
    exact h1 k u
  · rw [← h2, residue_weighted_subobject, residue_weighted_subobject, Polynomial.map_map]
    congr 2
    exact RingHom.ext fun R => MvPolynomial.eval_rename _ _ R

theorem analytic_condition_congr {d : Type} [Fintype d] {K : Subfield ℂ} {a : d → ℂ} {ψ ψ' : (d → ℂ) → ℂ} (h : defined_over_at K a ψ)
    (e : ∀ᶠ w in 𝓝 a, ψ w = ψ' w) : defined_over_at K a ψ' :=
  let ⟨h1, P, h2, h3, h4⟩ := h
  ⟨h1.congr e, P, h2, h3, (h4.and e).mono fun _ hw => hw.2 ▸ hw.1⟩

theorem exists_generic_extension (c0 : SiegelGeometry.holds_for_admissible_forms.uniformized_torsion_subgroup) (absolute_value_condition_of_chordal : absolute_value_condition_2) {d ι : Type} [Fintype d] [Fintype ι] {K : Subfield ℂ} {a : d → ℂ}
    (ha : AlgebraicIndependent K a) (t : ι → ℂ) (ht : ∀ j, complex_dependence_condition K a (t j)) :
    ∃ (Q : BlockNormalFormConditions d ι) (φ : (d → ℂ) → ι → ℂ), eval a Q.h ≠ 0 ∧ φ a = t ∧ ∀ j, polynomial_subfield_condition K (Q.P j) ∧
      defined_over_at K a (fun w => φ w j) ∧ ∀ᶠ w in 𝓝 a, residue_weighted_subobject (Q.P j) w (φ w j) = 0 := by
  choose P h0 h1 h2 using ht
  obtain ⟨Q, bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := absolute_value_condition_of_chordal d ι K P fun j => ⟨h0 j, h1 j⟩
  have eva_104 := eval_ne_zero_of_algebraic_independent ha bracket_quadratic_form_le Q.ne
  have r1 : ∀ j, residue_weighted_subobject (Q.P j) a (t j) = 0 := fun j => by
    obtain ⟨n, -, R, e⟩ := (definable_formula_exists_arrays j).2.1
    have e1 := congrArg (fun S => residue_weighted_subobject S a (t j)) e
    have e2 : (Polynomial.map (eval a) (P j)).eval (t j) = 0 := h2 j
    simp only [residue_weighted_subobject, Polynomial.map_pow, Polynomial.map_mul, Polynomial.eval_pow, Polynomial.eval_mul, e2,
      zero_mul] at e1
    exact pow_eq_zero_iff'.1 e1 |>.1
  have r2 : ∀ j, residue_weighted_subobject (Polynomial.derivative (Q.P j)) a (t j) ≠ 0 := fun j e => by
    obtain ⟨u, v, e0⟩ := Q.sep j
    have e1 := congrArg (fun S => residue_weighted_subobject S a (t j)) e0
    have e2 := r1 j
    unfold residue_weighted_subobject at e e1 e2
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.eval_add, Polynomial.eval_mul, e, e2, mul_zero,
      add_zero, Polynomial.map_C, Polynomial.eval_C] at e1
    exact eva_104 e1.symm
  choose φ p1 p2 projection_eq_of_bracket_eq_zero _ using fun j => c0 d _ a _ (r1 j) (r2 j)
  exact ⟨Q, fun w j => φ j w, eva_104, funext p2, fun j => ⟨(definable_formula_exists_arrays j).1, ⟨p1 j, _, fun e => r2 j (by simp [e, residue_weighted_subobject]), (definable_formula_exists_arrays j).1,
    projection_eq_of_bracket_eq_zero j⟩, projection_eq_of_bracket_eq_zero j⟩⟩

theorem analytic_continuity_9 : local_analytic_condition_2 := by
  intro u1 mem_subfield_of_algebraic_sequence c0 eight_mul_sq_le_add_three_cube continuity_condition_5 absolute_value_condition_of_chordal local_test_mul_left division_lift_of_ne_zero G m d1 d2 _ _ _ _ _ U v1 C K 𝒢 a σ y v wed_100 sep full fin exists_invariant_of_bounded_degree analytic_coordinates_of_injective_deriv ha hσ hx hy dif_105 flag
  obtain ⟨𝒩, hN, hK, hX, h⟩ := local_test_mul_left _ K a ha
  have ana_103 : ∀ φ ∈ 𝒩, AnalyticAt ℂ φ a := fun φ hφ => ((hN φ).1 hφ).1
  have flat : ∀ ψ ∈ 𝒩, complex_dependence_condition K (a ∘ .inl) (ψ a) → ∀ z : d1 ⊕ d2 → ℂ, (∀ i, z (.inl i) = 0) → fderiv ℂ ψ a z = 0 := by
    intro ψ hψ ⟨P, p0, p1, p2⟩
    have h1 : (fun w : d1 ⊕ d2 → ℂ => residue_weighted_subobject P (fun i => w (.inl i)) (ψ w)) ∈ 𝒩 := by
      simp only [residue_weighted_subobject, Polynomial.eval_map, Polynomial.eval₂_eq_sum_range]
      exact function_sum_mem _ fun k => 𝒩.mul_mem (aeval_map_subring hK (fun i => hX _) (p1 k)) (𝒩.pow_mem hψ k)
    obtain ⟨D, d1, d2, d3⟩ := _root_.eventually_nhds_iff.1
      (((h _ h1).2.2.1 p2).and (ana_103 ψ hψ).eventually_analyticAt)
    exact eight_mul_sq_le_add_three_cube.2 _ _ D ψ d2 (fun w hw => (d1 w hw).2) ⟨P, p0, fun w hw => (d1 w hw).1⟩ a d3
  obtain ⟨Q, φ, bracket_quadratic_form_le, definable_formula_exists_arrays, eva_104⟩ := exists_generic_extension c0 absolute_value_condition_of_chordal ha (Sum.elim (U.x v) fun x : coordinate_linear_map_2 G × coordinate_linear_map_2 G => y x.1 x.2)
    (by rintro (j | j); exacts [analytic_condition_of_inl (hx j), hy _ _])
  obtain ⟨Q', τ, -, t2, matrix_submodule_bound_combined⟩ := exists_generic_extension c0 absolute_value_condition_of_chordal ha σ fun p => analytic_condition_of_inl (hσ p)
  have h_loc_14747 : ∀ p, (fun w => τ w p) ∈ 𝒩 := fun p => (hN _).2 (matrix_submodule_bound_combined p).2.1
  obtain ⟨ξ, hξ⟩ : ∃ ξ : (d1 ⊕ d2 → ℂ) → m → ℂ, ∀ w j, ξ w j = φ w (.inl j) := ⟨_, fun _ _ => rfl⟩
  obtain ⟨exists_congruent_lift_of_small_coordinates, hgm⟩ : ∃ exists_congruent_lift_of_small_coordinates : (d1 ⊕ d2 → ℂ) → upper_half_plane_relation G ℂ, ∀ w i j, exists_congruent_lift_of_small_coordinates w i j = φ w (.inr (i, j)) :=
    ⟨fun w => of fun i j => φ w (.inr (i, j)), fun _ _ _ => rfl⟩
  have h_loc_21314 : ∀ j, (fun w => ξ w j) ∈ 𝒩 := fun j => by simp only [hξ]; exact (hN _).2 (eva_104 _).2.1
  have polynomial_family_relation_of_det_bound : ∀ i j, (fun w => exists_congruent_lift_of_small_coordinates w i j) ∈ 𝒩 := fun i j => by simp only [hgm]; exact (hN _).2 (eva_104 _).2.1
  have h_loc_11921 : ξ a = U.x v := funext fun j => by rw [hξ, definable_formula_exists_arrays]; rfl
  have ga : exists_congruent_lift_of_small_coordinates a = y := Matrix.ext fun i j => by rw [hgm, definable_formula_exists_arrays]; rfl
  obtain ⟨hW, hμ⟩ := full.all
  obtain ⟨ψ, l1, exists_square_decomposition_of_quartic, exi_119⟩ := division_lift_of_ne_zero G m U C.f sep v wed_100 (C.exists_chart_for_parameter_fiber v (hW ▸ wed_100))
  rw [← h_loc_11921] at l1 exists_square_decomposition_of_quartic exi_119
  have h_mem_1044 : AnalyticAt ℂ ξ a := analyticAt_pi_iff.2 fun j => ana_103 _ (h_loc_21314 j)
  have h_analytic_36 : AnalyticAt ℂ (fun w => ξ w ∘ C.f) a := analyticAt_pi_iff.2 fun p => ana_103 _ (h_loc_21314 (C.f p))
  obtain ⟨s, hs⟩ : ∃ s : (d1 ⊕ d2 → ℂ) → invariant_forms_submodule G, s = ψ ∘ fun w => ξ w ∘ C.f := ⟨_, rfl⟩
  have as : AnalyticAt ℂ s a := hs ▸ l1.comp (f := fun w => ξ w ∘ C.f) h_analytic_36
  have uniform_bound_self_adjoint_integral_matrix : s a = v := by rw [hs]; exact exists_square_decomposition_of_quartic
  have int_109 : ∀ z, z ∈ U.x '' U.Ω ↔ ∀ P ∈ 𝒢, eval z P = 0 := fun z => by
    rw [← analytic_coordinates_of_injective_deriv.2, MvPolynomial.zeroLocus_span]; rfl
  have e1 : ∀ᶠ w in 𝓝 a, U.x (s w) = ξ w := by
    filter_upwards [h_mem_1044.continuousAt.eventually exi_119, fin.eventually_all.2 fun P hP =>
      (h _ (aeval_map_subring hK h_loc_21314 (exists_invariant_of_bounded_degree P hP))).2.2.1 ((int_109 _).1 ⟨v, wed_100, h_loc_11921.symm⟩ P hP)] with w shifted_commutator_sandwich_eq_zero mul_106
    rw [hs]
    exact shifted_commutator_sandwich_eq_zero ((int_109 _).2 mul_106)
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff_ball.1 (show ∀ᶠ w in 𝓝 a, U.x (s w) = ξ w ∧ s w ∈ U.Ω ∧
      AnalyticAt ℂ s w ∧ (∀ x : coordinate_linear_map_2 G × coordinate_linear_map_2 G, AnalyticAt ℂ (fun w => exists_congruent_lift_of_small_coordinates w x.1 x.2) w) ∧ eval w Q.h ≠ 0 ∧
      (exists_congruent_lift_of_small_coordinates w).det ≠ 0 ∧ ∀ j, residue_weighted_subobject (Q.P j) w (φ w j) = 0 from
    e1.and ((as.continuousAt.eventually (U.isOpen.mem_nhds (uniform_bound_self_adjoint_integral_matrix ▸ wed_100))).and (as.eventually_analyticAt.and
      ((eventually_all.2 fun x : coordinate_linear_map_2 G × coordinate_linear_map_2 G => (ana_103 _ (polynomial_family_relation_of_det_bound x.1 x.2)).eventually_analyticAt).and
        (((MvPolynomial.continuous_eval Q.h).continuousAt.eventually_ne bracket_quadratic_form_le).and
          (((ana_103 _ (det_adjugate_mem polynomial_family_relation_of_det_bound).1).continuousAt.eventually_ne (ga ▸ dif_105)).and (eventually_all.2 fun j => (eva_104 j).2.2)))))))
  choose n hn using full.scalar_tower_polynomial_comparison
  obtain ⟨E, hE⟩ : ∃ E : (d1 ⊕ d2 → ℂ) → (d1 ⊕ d2 → ℂ) → upper_half_plane_relation G ℂ, ∀ w z, E w z = matrix_directional_derivative ℂ exists_congruent_lift_of_small_coordinates w z -
    exists_congruent_lift_of_small_coordinates w * ∑ k, fderiv ℂ (fun w => ξ w (C.f k)) w z • (of fun i j => ξ w (n k i j) : upper_half_plane_relation G ℂ) := ⟨_, fun _ _ => rfl⟩
  have key : ∀ w ∈ ball a ε, (∀ z, matrix_directional_derivative ℂ (fun w => exists_congruent_lift_of_small_coordinates w * (C.extended_automorphy_subgroup (s w))⁻¹) w z = E w z * (C.extended_automorphy_subgroup (s w))⁻¹) ∧
      ∀ i, exists_integral_adjoint_separator (fun w => exists_congruent_lift_of_small_coordinates w * (C.extended_automorphy_subgroup (s w))⁻¹) i w = E w (Pi.single i 1) * (exists_congruent_lift_of_small_coordinates w)⁻¹ := by
    intro w hw
    obtain ⟨shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, scaled_product_le_scaled_sq, -⟩ := hb w hw
    have symmetric_shear_conjugation := (C.ne _ (hW ▸ mul_106)).2
    have u := isUnit_iff_ne_zero.2 symmetric_shear_conjugation
    have g1 : matrix_analytic_on ℂ (fun w => C.extended_automorphy_subgroup (s w)) {w} := fun i j x hx => by
      rw [hx]
      exact AnalyticAt.comp (g := fun v => C.extended_automorphy_subgroup v i j) (f := s) (C.analytic_domain i j _ mul_106) ad_mul_vec_eq_inclusion_mul_ad_mul_projection
    have g2 : matrix_analytic_on ℂ exists_congruent_lift_of_small_coordinates {w} := fun i j x hx => by rw [hx]; exact scaled_product_le_scaled_sq (i, j)
    have lift_compatibility_of_intertwining : ∀ z, matrix_directional_derivative ℂ (fun w => exists_congruent_lift_of_small_coordinates w * (C.extended_automorphy_subgroup (s w))⁻¹) w z = E w z * (C.extended_automorphy_subgroup (s w))⁻¹ := fun z => by
      have c1 := C.conn _ (hW ▸ mul_106) (fderiv ℂ s w z)
      simp only [hμ, Pi.one_apply, inv_one, one_smul] at c1
      have c2 : ∀ k, fderiv ℂ (fun y => U.x y (C.f k)) (s w) (fderiv ℂ s w z) • C.B k (s w) =
          fderiv ℂ (fun w => ξ w (C.f k)) w z • (of fun i j => ξ w (n k i j) : upper_half_plane_relation G ℂ) := fun k => by
        have curve_point_vanishing_of_fiber_hypotheses : (fun w => ξ w (C.f k)) =ᶠ[𝓝 w] (fun y => U.x y (C.f k)) ∘ s :=
          (isOpen_ball.eventually_mem hw).mono fun x hx => (congrFun (hb x hx).1 _).symm
        rw [curve_point_vanishing_of_fiber_hypotheses.fderiv_eq, fderiv_comp w (analyticAt_pi_iff.1 (U.ana_103 _ mul_106) _).differentiableAt ad_mul_vec_eq_inclusion_mul_ad_mul_projection.differentiableAt]
        congr 1
        exact Matrix.ext fun i j => by rw [hn k i j _ mul_106, shifted_commutator_sandwich_eq_zero]; rfl
      rw [((u1 ℂ _ {w}).1 _ _ _ _ _ g2 (((u1 ℂ _ {w}).2.2 _ _ g1).2.2 fun x hx => by rw [hx]; exact symmetric_shear_conjugation)).2 w rfl,
        (mem_subfield_of_algebraic_sequence ℂ _ _ _ w z g1 symmetric_shear_conjugation).1, directional_derivative_comp_1 (f := C.extended_automorphy_subgroup) (fun i j => (C.analytic_domain i j _ mul_106).differentiableAt)
          ad_mul_vec_eq_inclusion_mul_ad_mul_projection.differentiableAt, c1, Matrix.nonsing_inv_mul_cancel_left _ _ u, hE, Matrix.sub_mul, Matrix.mul_neg,
        ← sub_eq_add_neg, Matrix.mul_assoc]
      simp only [c2]
    exact ⟨lift_compatibility_of_intertwining, fun i => by
      rw [exists_integral_adjoint_separator, lift_compatibility_of_intertwining, Matrix.mul_inv_rev, Matrix.nonsing_inv_nonsing_inv _ u, Matrix.mul_assoc,
        Matrix.nonsing_inv_mul_cancel_left _ _ u]⟩
  have h_loc_20147 : ∀ z : d1 ⊕ d2 → ℂ, (∀ i, z (.inl i) = 0) → ∀ j, fderiv ℂ (fun w => ξ w j) a z = 0 :=
    fun z hz j => flat _ (h_loc_21314 j) (by simpa only [h_loc_11921] using hx j) z hz
  have mem_level_three_of_related := key a (mem_ball_self hε)
  refine ⟨Q, ball a ε, s, exists_congruent_lift_of_small_coordinates, ⟨⟨isOpen_ball, convex_ball a ε, mem_ball_self hε⟩,
    ⟨fun w hw => (hb w hw).2.2.1, fun i j w hw => (hb w hw).2.2.2.1 (i, j)⟩, fun w hw => ?_, ?_⟩, uniform_bound_self_adjoint_integral_matrix, ga,
    fun j => (eva_104 j).1, fun j => analytic_condition_congr ((hN _).1 (h_loc_21314 j)) (e1.mono fun w hw => (congrFun hw j).symm),
    fun z hz => ?_, fun i p q => ?_, fun i => ?_, fun δ hδ e => ?_⟩
  · obtain ⟨shifted_commutator_sandwich_eq_zero, mul_106, -, -, connected_invariant_open_comparison, card_orthogonal_set_le, differential_generating_system_seven⟩ := hb w hw
    refine ⟨⟨connected_invariant_open_comparison, mul_106, ?_⟩, card_orthogonal_set_le⟩
    rintro (j | j)
    · rw [← differential_generating_system_seven (.inl j), ← hξ, ← shifted_commutator_sandwich_eq_zero]; rfl
    · rw [← differential_generating_system_seven (.inr j), ← hgm]; rfl
  · rw [ga, uniform_bound_self_adjoint_integral_matrix, Matrix.nonsing_inv_mul_cancel_right _ _ (isUnit_iff_ne_zero.2 dif_105)]
  · have h1 : fderiv ℂ (fun w => ξ w ∘ C.f) a z = 0 := by
      rw [show (fun w => ξ w ∘ C.f) = fun w p => ξ w (C.f p) from rfl,
        fderiv_pi fun p => (ana_103 _ (h_loc_21314 (C.f p))).differentiableAt]
      exact funext fun p => h_loc_20147 z hz _
    rw [hs, fderiv_comp a l1.differentiableAt h_analytic_36.differentiableAt, ContinuousLinearMap.comp_apply, h1, map_zero]
  · refine analytic_condition_congr (ψ := fun w => (E w (Pi.single i 1) * (exists_congruent_lift_of_small_coordinates w)⁻¹) p q) ((hN _).1 ?_)
      (Filter.mem_of_superset (ball_mem_nhds a hε) fun w hw => congrFun (congrFun ((key w hw).2 i).symm p) q)
    simp only [hE, Matrix.mul_apply, Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.inv_def,
      Ring.inverse_eq_inv, smul_eq_mul, of_apply, matrix_directional_derivative]
    exact function_sum_mem _ fun l => 𝒩.mul_mem (𝒩.sub_mem ((h _ (polynomial_family_relation_of_det_bound p l)).1 i) (function_sum_mem _ fun l' => 𝒩.mul_mem (polynomial_family_relation_of_det_bound p l')
      (function_sum_mem _ fun k => 𝒩.mul_mem ((h _ (h_loc_21314 _)).1 i) (h_loc_21314 _))))
      (𝒩.mul_mem ((h _ (det_adjugate_mem polynomial_family_relation_of_det_bound).1).2.1 (ga ▸ dif_105)) ((det_adjugate_mem polynomial_family_relation_of_det_bound).2 l q))
  · have hz : ∀ j, (Pi.single (.inr i) 1 : d1 ⊕ d2 → ℂ) (.inl j) = 0 := fun j => Pi.single_eq_of_ne Sum.inl_ne_inr 1
    have exists_bezout_on_zero_locus : ∀ p q, (fun w => sym (τ w) p q) ∈ 𝒩 := fun p q => by
      by_cases e : p ≤ q
      · simp only [sym, of_apply, dif_pos e]; exact h_loc_14747 _
      · simp only [sym, of_apply, dif_neg e]; exact h_loc_14747 _
    rw [mem_level_three_of_related.2, hE, ← t2]
    simp only [h_loc_20147 _ hz, zero_smul, Finset.sum_const_zero, Matrix.mul_zero, sub_zero]
    refine continuity_condition_5 G _ exists_congruent_lift_of_small_coordinates τ a _ (fun p q x hx => by rw [hx]; exact ana_103 _ (polynomial_family_relation_of_det_bound p q))
      (analyticAt_pi_iff.2 fun p => ana_103 _ (h_loc_14747 p)) ?_ (ga ▸ dif_105) ?_
    · refine (eventually_all.2 fun x : Fin G × Fin G => (h _ (𝒩.sub_mem (polynomial_family_relation_of_det_bound (.inl x.1) (.inr x.2))
        (function_sum_mem Finset.univ fun l => 𝒩.mul_mem (exists_bezout_on_zero_locus x.1 l) (polynomial_family_relation_of_det_bound (.inr l) (.inr x.2))))).2.2.1 ?_).mono fun w hw =>
          Matrix.ext fun p q => sub_eq_zero.1 (hw (p, q))
      rw [← ga, ← t2] at flag
      exact sub_eq_zero.2 (congrFun (congrFun flag x.1) x.2)
    · rw [fderiv_pi fun p => (ana_103 _ (h_loc_14747 p)).differentiableAt]
      exact funext fun p => flat _ (h_loc_14747 p) (by simpa only [t2] using hσ p) _ hz
  · have h1 : matrix_directional_derivative ℂ exists_congruent_lift_of_small_coordinates a (fun i => δ (a i)) = y.map δ :=
      Matrix.ext fun i j => ((h _ (polynomial_family_relation_of_det_bound i j)).2.2.2 δ hδ).symm.trans (by rw [← ga]; rfl)
    have h2 : ∀ k, fderiv ℂ (fun w => ξ w (C.f k)) a (fun i => δ (a i)) • (of fun i j => ξ a (n k i j) : upper_half_plane_relation G ℂ) =
        δ (U.x v (C.f k)) • C.B k v := fun k => by
      rw [← (h _ (h_loc_21314 (C.f k))).2.2.2 δ hδ, h_loc_11921]
      congr 1
      exact Matrix.ext fun i j => (hn k i j v wed_100).symm
    rw [mem_level_three_of_related.1, hE, h1, ga]
    simp only [h2]
    rw [← e, sub_self, Matrix.zero_mul]

end is_admissible_matrix.holds_for_admissible_forms.intermediate_field_property_2
