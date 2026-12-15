import P.CompatibleLevelOperators_M65533
import P.FinrankLeSumLocalContributions_M40600

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.analytic_matrix_data.AnalyticFieldExtensions_3
open Matrix Filter Topology finite_scale_index.L MatrixTopology
open NormedSpace (exp)

section
variable {E F κ : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype κ]
  [DecidableEq κ] {f : E → Matrix κ κ ℝ} {u : E → κ → ℝ} {x : E}
theorem exists_local_implicit_solution [CompleteSpace E] [FiniteDimensional ℝ F] {f : E × F → F} (ana_103 : AnalyticAt ℝ f (x, 0)) (l : F →ₗ[ℝ] F)
    (i : Function.Injective l) (e : ∀ᶠ v in 𝓝 0, f (x, v) = l v) :
    ∃ ψ : E → F, Tendsto ψ (𝓝 x) (𝓝 0) ∧ ∀ᶠ p in 𝓝 (x, 0), f p = 0 ↔ ψ p.1 = p.2 := by
  have := FiniteDimensional.complete ℝ F
  have d := ana_103.hasStrictFDerivAt
  have exists_uniform_adjoint_residual_bound : (fderiv ℝ f (x, 0) ∘L .inr ℝ E F).IsInvertible := ⟨(LinearEquiv.ofInjectiveEndo l i).toContinuousLinearEquiv,
    ContinuousLinearMap.ext fun v => (DFunLike.congr_fun ((d.hasFDerivAt.comp 0 (hasFDerivAt_prodMk_right x 0)).unique
      (l.toContinuousLinearMap.hasFDerivAt.congr_of_eventuallyEq e)) v).symm⟩
  exact ⟨_, d.tendsto_implicitFunctionOfProdDomain exists_uniform_adjoint_residual_bound, (d.eventually_apply_eq_iff_implicitFunctionOfProdDomain exists_uniform_adjoint_residual_bound).mono
    fun p k => by rwa [e.self_of_nhds, map_zero] at k⟩
def fin_100 (f : E → Matrix κ κ ℝ) (x : E) : Prop := ∀ i j, AnalyticAt ℝ (fun y => f y i j) x
theorem fin_100.det (h : fin_100 f x) : AnalyticAt ℝ (fun y => (f y).det) x := by
  simp only [det_apply']
  exact Finset.analyticAt_fun_sum _ fun σ _ => analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun i _ => h _ _)
theorem fin_100.exi_104 (h : fin_100 f x) (d : (f x).det ≠ 0) : fin_100 (fun y => (f y)⁻¹) x := fun i j => by
  have e : ∀ A : Matrix κ κ ℝ, A.det⁻¹ * (A.updateRow j (Pi.single i 1)).det = A⁻¹ i j := fun A => by
    rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, adjugate_apply]; rfl
  refine ((h.det.inv d).mul (fin_100.det (f := fun u => (f u).updateRow j (Pi.single i 1)) fun a b => ?_)).congr
    (.of_forall fun u => e _)
  by_cases u : a = j
  · exact (analyticAt_const (v := (Pi.single i 1 : κ → ℝ) b)).congr (.of_forall fun _ => (updateRow_apply.trans (if_pos u)).symm)
  · exact (h a b).congr (.of_forall fun _ => (updateRow_apply.trans (if_neg u)).symm)
omit [DecidableEq κ] in
theorem fin_100.aeval_preserves_congruence (h : fin_100 f x) (k : AnalyticAt ℝ u x) : AnalyticAt ℝ (fun y => f y *ᵥ u y) x :=
  analyticAt_pi_iff.2 fun i => Finset.analyticAt_fun_sum _ fun j _ => (h i j).mul (analyticAt_pi_iff.1 k j)
omit [DecidableEq κ] [Fintype κ] in
theorem fin_100.polynomial_expression_bound_map_of_monomials [FiniteDimensional ℝ E] (A : Matrix κ κ ℝ) (l : E →ₗ[ℝ] Matrix κ κ ℝ) : fin_100 (fun y => A + l y) x := fun i j =>
  analyticAt_const.add ((LinearMap.toContinuousLinearMap (entryLinearMap ℝ ℝ i j ∘ₗ l)).analyticAt x)
end

variable {D : IsHypersurfacePresentation} {c : complex_coordinate_condition D.n ℝ}
theorem mab_100 (h : c ∈ D.X) : ∀ᶠ y in 𝓝 c, y ∈ homogeneous_system_of_integral_extension D.L → y ∈ D.X := by
  have h0 := mem_homogeneous_system_1 h
  have cp : Continuous (generated_degree_bound_one D.L c) := by unfold generated_degree_bound_one affine_map_intertwines; fun_prop
  have ce := (N.ContinuousMatrix.exp_ad_mul_vec.2 D).1
  have K : IsCompact {Y | Y ⬝ᵥ finite_type_of_open_fiber_point D.L c *ᵥ Y ≤ 1} := exists_finite_valuation_cover_2 (fiber_matrix_pos_def h0) 1 (isClosed_le (by fun_prop) continuous_const) fun _ => id
  have def_101 : IsOpen {p : complex_coordinate_condition D.n ℝ × complex_coordinate_condition D.n ℝ | generated_degree_bound_one D.L c p.1 < D.n + p.2 ⬝ᵥ finite_type_of_open_fiber_point D.L c *ᵥ p.2} :=
    isOpen_lt (cp.comp continuous_fst) (by fun_prop)
  have c2 : Continuous fun p : complex_coordinate_condition D.n ℝ × complex_coordinate_condition D.n ℝ => exp (ad D.L ℝ (-p.2)) *ᵥ p.1 :=
    (ce.comp' continuous_snd.neg).matrix_mulVec continuous_fst
  have ist_100 := IsOpen.preimage c2 (isOpen_ne_fun (f := fun z => (4 + (ad D.L ℝ c - ad D.L ℝ z) ^ 2).det) (by fun_prop)
    (continuous_const (y := 0)))
  have o := def_101.union ist_100
  generalize hO : (_ ∪ _ : Set (complex_coordinate_condition D.n ℝ × complex_coordinate_condition D.n ℝ)) = O at o
  filter_upwards [(cp.tendsto c).eventually_le_const ((bilinear_form_self_eq_dimension h0).trans_lt (lt_add_one _)),
    K.eventually_forall_of_forall_eventually (x₀ := c) (P := fun y Y => (y, Y) ∈ O) fun Y _ => o.mem_nhds (hO.le <| by
      by_cases z : Y = 0
      · exact .inr (by simpa [z, ad_zero_2] using (PosDef.ofNat 4).det_pos.ne')
      · exact .inl ((bilinear_form_self_eq_dimension h0).trans_lt (lt_add_of_pos_right _ ((fiber_matrix_pos_def h0).dotProduct_mulVec_pos z))))] with y a b m
  obtain ⟨Y, p, z, k, t, rfl⟩ := operator_relations_of_anticommutation h0 m
  have := low h0 p
  rw [generated_degree_bound_one, finrank_le_sum_local_contributions, p.sq_le_sum_norm_pow_sq h0 rfl, ← p.sq_le_sum_norm_pow_sq h0 t] at this
  have d := (hO.ge (b Y (le_of_add_le_add_left (this.trans a)))).resolve_left this.not_gt
  rw [Set.mem_preimage, mulVec_mulVec, ad_neg_2, mul_eq_one_comm.1 (exp_mul_exp_neg _), one_mulVec] at d
  rw [sta_101 h0 k t d]
  exact exp_ad_mem Y h

theorem eventually_exists_algebraic_model {n : ℕ} {A : transform_compatible n ℝ} {v : complex_coordinate_condition n ℝ} {t : ℝ} (p : A *ᵥ A *ᵥ v = -v) (e : exp (t • A) *ᵥ v = v)
    (e' : exp (t • A) *ᵥ A *ᵥ v = A *ᵥ v) (z : Complex.exp (t * Complex.I) ≠ 1) : v = 0 := by
  have k : Real.cos t • v - Real.sin t • A *ᵥ v = v := dotProduct_eq _ _ fun u => by
    have d := fun t => (((Real.hasDerivAt_cos t).fun_mul (analytic_on_complex_ball.G.has_deriv_at_matrix_exp_pairing A u v t)).fun_sub ((Real.hasDerivAt_sin t).fun_mul
      (analytic_on_complex_ball.G.has_deriv_at_matrix_exp_pairing A u (A *ᵥ v) t))).congr_deriv (g' := 0) (by rw [p, mulVec_neg, dotProduct_neg]; ring)
    simpa [e, e', dotProduct_comm _ u, -mulVec_mulVec] using
      is_const_of_deriv_eq_zero (fun t => (d t).differentiableAt) (fun t => (d t).deriv) t 0
  have k' := congrArg (A *ᵥ ·) k
  simp only [mulVec_sub, mulVec_smul, p] at k'
  have s := Real.sin_sq_add_cos_sq t
  refine (smul_eq_zero.1 (show ((Real.cos t - 1) ^ 2 + Real.sin t ^ 2) • v = 0 by
    linear_combination (norm := module) (Real.cos t - 1) • k + Real.sin t • k')).resolve_left fun q => z ?_
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, show Real.cos t = 1 by nlinarith,
    show Real.sin t = 0 by nlinarith]
  simp

variable (c) in
def intertwining_condition (y : complex_coordinate_condition D.n ℝ) : transform_compatible D.n ℝ := (1 + ad D.L ℝ c ^ 2 - ad D.L ℝ c) + ad D.L ℝ y * ad D.L ℝ c ^ 2
variable (c) in
def loc_100 (y : complex_coordinate_condition D.n ℝ) : complex_coordinate_condition D.n ℝ := (intertwining_condition c y)⁻¹ *ᵥ (y - c)
theorem local_evaluation_eq_of_invertible {b y : complex_coordinate_condition D.n ℝ} (p : subset_polynomial D.L c b) (e : (1 - ad D.L ℝ b) *ᵥ y = (1 + ad D.L ℝ b) *ᵥ c) (d : (intertwining_condition c y).det ≠ 0) :
    loc_100 c y = b := by
  rw [loc_100, show y - c = intertwining_condition c y *ᵥ b from ?_, mulVec_mulVec, nonsing_inv_mul _ d.isUnit, one_mulVec]
  simp only [intertwining_condition, add_mulVec, sub_mulVec, one_mulVec, pow_two, ← mulVec_mulVec, adjoint_condition_iff.1 p, mulVec_neg, ad_mul_vec_eq_neg_swap b] at e ⊢
  linear_combination (norm := module) e

theorem exists_base_coordinates_of_galois_stable_line : valuation_extension_hypothesis_5 := fun D c h t z => by
  have h0 := mem_homogeneous_system_1 h
  have am : fin_100 (intertwining_condition c) c := fin_100.polynomial_expression_bound_map_of_monomials _ (LinearMap.mulRight ℝ _ ∘ₗ matrix_to_derivation_polynomial D.L ℝ)
  have d0 : (intertwining_condition c c).det ≠ 0 := by
    rw [show intertwining_condition c c = (1 - ad D.L ℝ c) * (1 - ad D.L ℝ c) by
      rw [intertwining_condition]; linear_combination (norm := noncomm_ring) h0.1, det_mul]
    exact mul_self_ne_zero.2 (left_ne_zero_of_mul ((det_mul _ (1 + 1 + ad D.L ℝ c + ad D.L ℝ c ^ 2)).symm.trans_ne (by
      rw [show (1 - ad D.L ℝ c) * (1 + 1 + ad D.L ℝ c + ad D.L ℝ c ^ 2) = 1 + 1 by
        linear_combination (norm := noncomm_ring) -h0.1]
      exact (PosDef.one.add PosDef.one).det_pos.ne')))
  have d1 := am.det.continuousAt.eventually_ne d0
  have norm_bound_operator_action : AnalyticAt ℝ (loc_100 c) c := (am.exi_104 d0).aeval_preserves_congruence (analyticAt_id.sub analyticAt_const)
  have ap : AnalyticAt ℝ (normalized_coordinate_ratio D.L c) 0 := (((fin_100.polynomial_expression_bound_map_of_monomials 1 (-matrix_to_derivation_polynomial D.L ℝ)).exi_104 (by simp)).aeval_preserves_congruence ((fin_100.polynomial_expression_bound_map_of_monomials 1 (matrix_to_derivation_polynomial D.L ℝ)).aeval_preserves_congruence
    (analyticAt_const (v := c)))).congr (.of_forall fun b => by simp only [normalized_coordinate_ratio, mulVec_mulVec, sub_eq_add_neg]; rfl)
  have hm := map_exp_ad_eq_conj (L := D.L) (t • c)
  have g1 : exp (ad D.L ℝ (t • c)) *ᵥ c = c := ((N.ContinuousMatrix.exp_ad_mul_vec.1 _ _).1 0 c (by
    rw [ad_smul_of_comm_ring, smul_mulVec, ad_mul_vec_self_1, smul_zero, zero_smul])).trans (by simp)
  have g2 := hm.exists_integral_commutator_expansion c
  have definable_coordinate_bounds := fun v p e e' => eventually_exists_algebraic_model (A := ad D.L ℝ c) (v := v) p e e' z
  rw [g1] at g2
  rw [← ad_smul_of_comm_ring] at definable_coordinate_bounds
  generalize exp (ad D.L ℝ (t • c)) = g₀ at hm g1 g2 definable_coordinate_bounds
  obtain ⟨π, p1, p2⟩ : ∃ π : complex_coordinate_condition D.n ℝ →L[ℝ] complex_coordinate_condition D.n ℝ, (∀ v, subset_polynomial D.L c (π v)) ∧ ∀ v, subset_polynomial D.L c v → π v = v :=
    ⟨LinearMap.toContinuousLinearMap ((ad D.L ℝ c).mulVecLin ∘ₗ (-(ad D.L ℝ c).mulVecLin)), fun v => adjoint_mul_vec_condition h0 _,
      fun v p => (mulVec_neg _ _).trans (neg_eq_iff_eq_neg.2 (adjoint_condition_iff.1 p))⟩
  have projection_eq_of_bracket_eq_zero : ∀ v, subset_polynomial D.L c (g₀ *ᵥ π v) := fun v => adjoint_condition_iff.2 (by rw [← g2, ← g2, adjoint_condition_iff.1 (p1 v), mulVec_neg])
  have a1 : AnalyticAt ℝ (fun v => normalized_coordinate_ratio D.L c (π v)) 0 := ap.comp_of_eq (π.analyticAt 0) (map_zero π)
  have e1 : normalized_coordinate_ratio D.L c (π 0) = c := by rw [map_zero]; exact (block_diagonal_adjoint_zero h0).2.symm
  have a2 : AnalyticAt ℝ (fun p : (Fin D.n → Fin D.n → ℝ) × complex_coordinate_condition D.n ℝ => of p.1 *ᵥ normalized_coordinate_ratio D.L c (π p.2)) (g₀, 0) :=
    fin_100.aeval_preserves_congruence (fun i j => show AnalyticAt ℝ (fun y : (Fin D.n → Fin D.n → ℝ) × complex_coordinate_condition D.n ℝ => y.1 i j) _ from
      analyticAt_pi_iff.1 (show AnalyticAt ℝ (fun y : (Fin D.n → Fin D.n → ℝ) × complex_coordinate_condition D.n ℝ => y.1 i) _ from
        analyticAt_pi_iff.1 analyticAt_fst i) j) (a1.comp_of_eq analyticAt_snd rfl)
  have e2 : g₀ *ᵥ normalized_coordinate_ratio D.L c (π 0) = c := by rw [e1, g1]
  have d2 := (a2.continuousAt.tendsto.mono_right (congrArg 𝓝 e2).le).eventually (d1.and (mab_100 h))
  have evr_100 : ∀ᶠ v in 𝓝 0, π v ∈ L.block_diagonal_adjoint D.L c := ((π.continuous.tendsto' 0 0 (map_zero π)).eventually
    (eventually_mem_block_adjoint h0 (block_diagonal_adjoint_zero h0).1)).mono fun v k => k (p1 v)
  obtain ⟨ψ, s1, s2⟩ := exists_local_implicit_solution (E := Fin D.n → Fin D.n → ℝ) (f := fun p : (Fin D.n → Fin D.n → ℝ) × complex_coordinate_condition D.n ℝ => loc_100 c (of p.1 *ᵥ normalized_coordinate_ratio D.L c (π p.2)) - p.2) (x := g₀)
    ((norm_bound_operator_action.comp_of_eq a2 e2).sub analyticAt_snd) (g₀.mulVecLin ∘ₗ π.toLinearMap - LinearMap.id)
    ((injective_iff_map_eq_zero _).2 fun v k => by
      have k : g₀ *ᵥ π v = v := sub_eq_zero.1 k
      have p := k ▸ projection_eq_of_bracket_eq_zero v
      rw [p2 v p] at k
      exact definable_coordinate_bounds v (adjoint_condition_iff.1 p) k (by rw [g2, k]))
    ((evr_100.and ((Continuous.prodMk_right g₀).continuousAt.eventually d2)).mono fun v k => congrArg (· - v) (local_evaluation_eq_of_invertible (projection_eq_of_bracket_eq_zero v) (by
      have := congrArg (g₀ *ᵥ ·) ((cayley_transform_eq_iff (z := c) k.1).1 rfl)
      simp only [add_mulVec, sub_mulVec, one_mulVec, mulVec_add, mulVec_sub, hm.exists_integral_commutator_expansion, g1] at this ⊢
      exact this) k.2.1))
  obtain ⟨A, u1, B, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero⟩ := eventually_prod_iff.1 ((nhds_prod_eq (x := g₀) (y := (0 : complex_coordinate_condition D.n ℝ))).ge (s2.and d2))
  have variable_degree_and_coeff_sum_le : ∀ y ∈ D.X, (intertwining_condition c y).det ≠ 0 → normalized_coordinate_ratio D.L c (π (loc_100 c y)) = y := fun y m d => by
    obtain ⟨b, q, rfl⟩ := (map_mem_valuation_subring_iff h0).1.le ((orbit_eq_of_mem h).ge m)
    rw [local_evaluation_eq_of_invertible q.1 ((cayley_transform_eq_iff q).1 rfl) d, p2 b q.1]
  refine ⟨_, inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (d1.and ((norm_bound_operator_action.continuousAt.tendsto.mono_right (congrArg 𝓝
    (show loc_100 c c = 0 by rw [loc_100, sub_self, mulVec_zero])).le).eventually mem_subfield_of_algebraic_sequence))), fun O o => ?_⟩
  have mem_span_variables_of_constant_coeff_zero : ∀ v, π v ∈ L.block_diagonal_adjoint D.L c → normalized_coordinate_ratio D.L c (π v) ∈ D.X := fun v k => (orbit_eq_of_mem h).le ((map_mem_valuation_subring_iff h0).1.ge ⟨_, k, rfl⟩)
  filter_upwards [u1, s1.eventually (mem_subfield_of_algebraic_sequence.and (evr_100.and ((tendsto_nhdsWithin_iff.2
    ⟨a1.continuousAt.tendsto.mono_right (congrArg 𝓝 e1).le, evr_100.mono mem_span_variables_of_constant_coeff_zero⟩).eventually o)))] with g shifted_commutator_sandwich_eq_zero mul_106 a
  obtain ⟨v1, v2, v3⟩ := triple_sub_one_mul_eq_zero shifted_commutator_sandwich_eq_zero mul_106.1
  refine ⟨_, mul_106.2.2, (variable_degree_and_coeff_sum_le _ (v3 (SurjectiveParabolicLieEndomorphism.homogeneous_system_of_integral_extension a.2 (mul_nonsing_inv g a.1) (mem_homogeneous_system_1 (mem_span_variables_of_constant_coeff_zero _ mul_106.2.1)))) v2).symm.trans
    (congrArg (fun v => normalized_coordinate_ratio D.L c (π v)) (sub_eq_zero.1 (v1.2 rfl))), fun q m e => (variable_degree_and_coeff_sum_le q m.1 m.2.1).symm.trans
    (congrArg (fun v => normalized_coordinate_ratio D.L c (π v)) ((triple_sub_one_mul_eq_zero shifted_commutator_sandwich_eq_zero m.2.2).1.1 (sub_eq_zero.2 ?_)).symm)⟩
  exact congrArg (loc_100 c) ((congrArg (g *ᵥ ·) (variable_degree_and_coeff_sum_le q m.1 m.2.1)).trans e)

end finite_scale_index.analytic_matrix_data.AnalyticFieldExtensions_3
