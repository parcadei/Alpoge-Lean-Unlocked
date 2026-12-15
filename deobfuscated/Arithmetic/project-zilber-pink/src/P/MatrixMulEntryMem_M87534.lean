import Mathlib
import P.FinitelyGeneratedRelAlgClosedBase_M71941
import P.TrdegOfIndependentCoordinatePolynomial_M92900
import P.CardLeOfLocalFamilyGrowth_M82588
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace is_admissible_matrix.holds_for_admissible_forms
open Matrix Complex Filter Topology Metric SiegelGeometry SiegelGeometry.holds_for_admissible_forms
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem entire_finset_sum {κ : Type} [Fintype κ] (t : κ → ℂ) (F : κ → ℂ → ℂ) (h : ∀ k, entire_function_condition (F k)) :
    entire_function_condition fun u => ∑ k, t k * F k u := by
  choose C hC using h
  refine ⟨∑ k, (‖t k‖ + 1) * |C k|, fun u h1 h2 => (norm_sum_le _ _).trans ?_⟩
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun k _ => ?_
  have h3 : |C k| ≤ ∑ k, (‖t k‖ + 1) * |C k| :=
    (le_mul_of_one_le_left (abs_nonneg _) (by simp)).trans
      (Finset.single_le_sum (f := fun k => (‖t k‖ + 1) * |C k|) (fun k _ => by positivity) (Finset.mem_univ k))
  rw [norm_mul, mul_assoc]
  refine mul_le_mul (by simp) ((hC k u h1 h2).trans ?_) (norm_nonneg _) (by positivity)
  exact mul_le_mul (le_abs_self _) (Real.exp_le_exp.2
    (mul_le_mul_of_nonneg_right ((le_abs_self _).trans h3) (by linarith))) (Real.exp_pos _).le (abs_nonneg _)

theorem SiegelDomainConditions.lift {g r : ℕ} {m : Type} [Fintype m] {U : siegel_uniformization_1 (g + r) m} (hU : SiegelDomainConditions U) {β : ℂ → invariant_forms_submodule (g + r)}
    (hβ : differential_terms U β) : ∃ C : ℝ, ∀ u ∈ matrix_point_compatibility, ∀ i j, |(is_semisimple_ad_of_commuting (sym (β u)) i j).im| ≤ C * (1 + u.im) := by
  obtain ⟨C, hC⟩ := hU.scaled_span_pow_mul_mem
  obtain ⟨-, hm, C', hC'⟩ := hβ
  refine ⟨|C| * (2 + |C'|), fun u hu i j => (hC _ (hm hu) i j).trans ?_⟩
  have hy : 0 < u.im := hu
  have h0 := norm_nonneg (U.x (β u))
  have ha := abs_nonneg C'
  have he : 1 ≤ Real.exp (|C'| * u.im) := Real.one_le_exp (by positivity)
  have h1 : 2 + ‖U.x (β u)‖ ≤ (2 + |C'|) * Real.exp (|C'| * u.im) := by
    have : C' * Real.exp (C' * u.im) ≤ |C'| * Real.exp (|C'| * u.im) :=
      mul_le_mul (le_abs_self _) (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_abs_self _) hy.le))
        (Real.exp_pos _).le ha
    nlinarith [hC' u hu]
  have h2 := Real.log_le_log (by positivity) h1
  rw [Real.log_mul (by positivity) (by positivity), Real.log_exp] at h2
  have h3 := Real.log_le_self (show 0 ≤ 2 + |C'| by positivity)
  rw [mul_assoc]
  exact mul_le_mul (le_abs_self _) (by nlinarith) (Real.log_nonneg (by linarith)) (abs_nonneg _)

def matrix_mul_entry_mem_2 {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) (hA : IsUnit A.det) :
    (n × n → ℂ) ≃L[ℂ] (n × n → ℂ) := LinearEquiv.toContinuousLinearEquiv
  { toFun := fun y x => (A * of fun i j => y (i, j)) x.1 x.2
    map_add' := fun y y' => by
      funext x
      simp only [Matrix.mul_apply, of_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    map_smul' := fun c y => by
      funext x
      simp only [Matrix.mul_apply, of_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum,
        mul_left_comm]
    invFun := fun y x => (A⁻¹ * of fun i j => y (i, j)) x.1 x.2
    left_inv := fun y => by
      funext x
      exact congrFun (congrFun (nonsing_inv_mul_cancel_left A (of fun i j => y (i, j)) hA) x.1) x.2
    right_inv := fun y => by
      funext x
      exact congrFun (congrFun (mul_nonsing_inv_cancel_left A (of fun i j => y (i, j)) hA) x.1) x.2 }

theorem polynomial_relation_condition_holds_4 : polynomial_height_from_coefficient_norm := by
  intro _ c1 analytic_map_continuity_4 blm_100 t1 h_arg_1143 root h_arg_14445 fix exists_exp_decay valuation_sum_mul_le_1 matrix_subspace_growth_bound top g r m d _ _ _ U v1 C Q D a s exists_congruent_lift_of_small_coordinates A hU hF hS c H hdn h_linIndep_16 hom
  obtain ⟨⟨h_loc_19411, h_loc_1476, ha⟩, ⟨hs, hg⟩, hme_100, bounded_field_representation_one⟩ := hS
  have hD : ∀ᶠ w in 𝓝 a, w ∈ D := h_loc_19411.mem_nhds ha
  have hW : ∀ w ∈ D, s w ∈ C.W := fun w hw => hF.all.1 ▸ (hme_100 w hw).1.2.1
  have h_loc_19712 : ∀ w ∈ D, (C.extended_automorphy_subgroup (s w)).det ≠ 0 := fun w hw => (C.ne _ (hW w hw)).2
  have hA : A.det ≠ 0 := fun h0 => h_loc_19712 a ha (by rw [← bounded_field_representation_one, det_mul, h0, zero_mul])
  have hG : C.G = C.extended_automorphy_subgroup := funext fun v => by simp [LocalSiegelChart.G, hF.all.2]
  have h_loc_20630 : matrix_analytic_on ℂ (fun w => A * exists_congruent_lift_of_small_coordinates w) D := fun i j w hw =>
    analytic_at_entry_mul (f := fun _ => A) (fun _ _ => analyticAt_const) (fun i j => hg i j w hw) i j
  have hc : matrix_analytic_on ℂ c D := fun i j w hw => analytic_at_entry_mul (fun i j => h_loc_20630 i j w hw)
    (analytic_at_inv_entry (fun i j => AnalyticAt.comp (g := fun v => C.extended_automorphy_subgroup v i j) (C.analytic_domain i j _ (C.sub (hW w hw))) (hs w hw))
      (h_loc_19712 w hw)) i j
  have hcd : ∀ w ∈ D, (c w).det ≠ 0 := fun w hw => by
    simp only [c, det_mul, det_nonsing_inv, Ring.inverse_eq_inv]
    exact mul_ne_zero (mul_ne_zero hA (hme_100 w hw).2) (inv_ne_zero (h_loc_19712 w hw))
  have hc1 : c a = 1 := by
    simp only [c, bounded_field_representation_one]
    exact mul_nonsing_inv _ (h_loc_19712 a ha).isUnit
  have h_loc_19150 := blm_100 d _ c D H h_loc_19411 h_loc_1476 hc hcd hom ⟨a, ha, hc1⟩
  let σ : (d → ℂ) → EquivariantFiltrationFamily (g + r) (coordinate_linear_map_2 (g + r) × coordinate_linear_map_2 (g + r)) := fun w => (s w, fun e => exists_congruent_lift_of_small_coordinates w e.1 e.2)
  have hσ : ∀ w ∈ D, AnalyticAt ℂ σ w := fun w hw => (hs w hw).prod (analyticAt_pi_iff.2 fun e => hg e.1 e.2 w hw)
  have h_loc_20222 : ∀ w ∈ D, (w, σ w) ∈ local_trivialization_of_constant_fibers U Q := fun w hw =>
    ⟨σ, hσ w hw, rfl, Filter.mem_of_superset (h_loc_19411.mem_nhds hw) fun y hy => (hme_100 y hy).1⟩
  obtain ⟨Γ, hΓ, h_loc_23891⟩ := analytic_map_continuity_4 _ _ _ Q.h _ U.Γ (c1 _ m _ _ U Q) (a, σ a) (h_loc_20222 _ ha)
  set S0 := connectedComponentIn (local_trivialization_of_constant_fibers U Q) (a, σ a) with hS0
  have hgr : ∀ w ∈ D, (w, σ w) ∈ S0 := by
    have hc : IsPreconnected ((fun w => (w, σ w)) '' D) := h_loc_1476.isPreconnected.image _
      (fun w hw => (continuousAt_id.prodMk (hσ w hw).continuousAt).continuousWithinAt)
    have := hc.subset_connectedComponentIn (x := (a, σ a)) ⟨_, ha, rfl⟩
      (by rintro _ ⟨w, hw, rfl⟩; exact h_loc_20222 w hw)
    exact fun w hw => this ⟨w, hw, rfl⟩
  have h_loc_22023 : ∀ p ∈ S0, Com_101 U Q p.1 p.2 := fun p hp => by
    obtain ⟨s, -, h2, h3⟩ := connectedComponentIn_subset _ _ hp
    exact h2 ▸ h3.self_of_nhds
  set L := matrix_mul_entry_mem_2 A hA.isUnit with hL
  have hcov := h_arg_1143 _ _ _ Q.h S0 Γ L h_loc_23891
  set S := (fun p : conjugate_point_condition (g + r) d (coordinate_linear_map_2 (g + r) × coordinate_linear_map_2 (g + r)) => (p.1, p.2.1, L p.2.2)) '' S0 with hSd
  have hconn : IsConnected S := (isConnected_connectedComponentIn_iff.2 (h_loc_20222 _ ha)).image _ (by fun_prop)
  have h_mem_2487 : ∀ p ∈ S, p.2.1 ∈ U.Ω := by
    rintro _ ⟨p, hp, rfl⟩
    exact (h_loc_22023 p hp).2.1
  have h_loc_2874 : ∀ w ∈ D, (w, s w, fun x : coordinate_linear_map_2 (g + r) × coordinate_linear_map_2 (g + r) => (A * exists_congruent_lift_of_small_coordinates w) x.1 x.2) ∈ S := fun w hw =>
    ⟨_, hgr w hw, rfl⟩
  have hlift : ∀ β, Lift Q.h S β → differential_terms U (fun u => (β u).2.1) ∧ ∀ x, entire_function_condition fun u => (β u).2.2 x := fun β hβ => by
    have h0 := root _ m d _ U Q S0 (fun u => ((β u).1, (β u).2.1, L.symm (β u).2.2)) h_loc_22023
      ⟨fun u hu => (analyticAt_fst.comp (hβ.ana_103 u hu)).prod
        ((analyticAt_fst.comp (analyticAt_snd.comp (hβ.ana_103 u hu))).prod
          ((L.symm.analyticAt _).comp (analyticAt_snd.comp (analyticAt_snd.comp (hβ.ana_103 u hu))))), fun u hu => by
        obtain ⟨p, hp, h⟩ := hβ.mem u hu
        simpa only [← h, ContinuousLinearEquiv.symm_apply_apply] using hp, hβ.inertia_action_of_finite_order⟩
    refine ⟨h0.1, fun x => ?_⟩
    have := entire_finset_sum (fun k => A x.1 k) _ fun k => h0.2 (k, x.2)
    convert this using 2 with u
    exact congrFun (L.apply_symm_apply (β u).2.2).symm x
  have hM : ConnectedInvariantPrincipalOpen Q.h S Γ := ⟨hcov, hconn, fun γ hγ => (hU.admissible_on_group γ (hΓ hγ)).1, fun p hp => hU.mem _ (h_mem_2487 p hp),
    fun β hβ => hU.lift (hlift β hβ).1⟩
  obtain ⟨𝔩, 𝔫, hn⟩ := h_arg_14445 g r d _ Q.h S Γ hM
  have hT : sym (s a) ∈ (fun p : conjugate_point_condition (g + r) d (coordinate_linear_map_2 (g + r) × coordinate_linear_map_2 (g + r)) => sym p.2.1) '' S := ⟨_, h_loc_2874 a ha, rfl⟩
  have h_loc_13305 : ∀ {F : (d → ℂ) → upper_half_plane_relation (g + r) ℂ}, matrix_analytic_on ℂ F D → matrix_analytic_on ℂ F {a} := fun h i j w hw => by
    rw [Set.mem_singleton_iff.1 hw]; exact h i j a ha
  have h_loc_6271 := t1 _ m d U v1 C Q.h S Γ H s (fun w => A * exists_congruent_lift_of_small_coordinates w) a hcov hconn.isPreconnected hΓ h_mem_2487
    (hs a ha).continuousAt (h_loc_13305 h_loc_20630) (by rw [hG]; exact bounded_field_representation_one)
    (hD.mono fun w hw => ⟨h_loc_2874 w hw, hW w hw, by rw [hG]; exact h_loc_19150 w hw⟩)
  have hcst := exists_exp_decay _ d Q.h S Γ C.extended_automorphy_subgroup s (fun w => A * exists_congruent_lift_of_small_coordinates w) a hcov hconn.isPreconnected
    (fun p hp => ⟨fun i j w hw => by rw [Set.mem_singleton_iff.1 hw]; exact C.analytic_domain i j _ (h_mem_2487 p hp), fun γ hγ =>
      (hF.sign γ (hΓ hγ)).imp fun ε h => ⟨h.1, h.2 _ (h_mem_2487 p hp)⟩⟩)
    (fun β hβ i j => ⟨hF.inertia_action_of_finite_order i j _ (hlift β hβ).1, (hlift β hβ).2 _⟩) (hs a ha) (h_loc_13305 h_loc_20630) bounded_field_representation_one
    (by rw [bounded_field_representation_one]; exact h_loc_19712 a ha) (hD.mono h_loc_2874) hdn
  have height_linear_forms_le := matrix_subspace_growth_bound g r d 𝔫 c a (h_loc_13305 hc) hc1 (hD.mono fun w hw => by
    have := valuation_sum_mul_le_1 g r Γ _ 𝔫 _ hcst (hn.exists_spanning_field_generators _ hT).2.2.1.1
      (fun γ hγ => ⟨hM.admissible_on_group γ hγ, fix g r _ Γ 𝔩 𝔫 hn ⟨_, hT⟩ γ hγ (hU.admissible_on_group γ (hΓ hγ)).2⟩) _ ⟨_, h_loc_2874 w hw, rfl⟩ (h_loc_19712 w hw)
    convert this using 1
    simp only [c, Matrix.inv_def, Ring.inverse_eq_inv, Matrix.mul_smul]
    rfl)
  refine ⟨S, Γ, 𝔩, 𝔫, hM, hn, h_loc_2874, fun E hE => Submodule.finrank_mono (Submodule.span_le.2 ?_)⟩
  rintro _ ⟨B, hB, rfl⟩
  obtain ⟨x, hx, h⟩ := top g r _ Γ 𝔩 𝔫 H hn h_linIndep_16 h_loc_6271 height_linear_forms_le _ hT B hB
  exact (show ev _ (is_admissible_matrix.toC B) ∈ E from h ▸ hE x hx)

end is_admissible_matrix.holds_for_admissible_forms
