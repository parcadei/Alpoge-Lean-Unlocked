import P.EvalProductCoeffRelation_M71851

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.AdjointGeneratingTriple.Pol_101
open finite_scale_index finite_scale_index.IsHypersurfacePresentation finite_scale_index.analytic_matrix_data finite_scale_index.analytic_matrix_data.AnalyticContinuity_5 Matrix Complex Filter Topology
open SiegelGeometry (HomogeneousEliminationData)
open analytic_on_complex_ball (local_parameter differential_height_family_condition)
open analytic_on_complex_ball.P (exists_bounded_polynomial_coefficients)
open holds_after_finite_extension.NaturalScalarFamilyCondition (admissible_of_mem_level)

section
variable {D : IsHypersurfacePresentation} {K : ScaledLaurentMonomialData D} (H : IrreducibleChartCriterion) {k w r M : ℕ} {θ θ' θ₂ : complex_coordinate_condition D.n ℝ → Fin r → ℂ} {ψ ψ₂ : complex_coordinate_condition D.n ℝ → complex_coordinate_condition D.n ℝ} {J J₂ f f' : differential_generation_condition D}
  {x y : complex_coordinate_condition D.n ℝ} {z z' : ℂ × complex_coordinate_condition D.n ℂ} {ξ : complex_coordinate_condition D.n ℂ} {d d₂ : RationalAndLocalMatrixData D} {g e : transform_compatible D.n ℝ} {σ : ℂ ≃+* ℂ} {γ : matrix_transformation_group D.n}
section
variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] {V : ι → E → E} {Ψ : E → E} {q : E} {a b : ι} {F : E → ℂ}
theorem directional_derivative_comp (ana_103 : AnalyticAt ℂ Ψ q) (h : AnalyticAt ℂ F (Ψ q)) :
    ∀ᶠ p in 𝓝 q, exists_monic_division_degree_bound V a (F ∘ Ψ) p = fderiv ℂ F (Ψ p) (fderiv ℂ Ψ p (V a p)) :=
  (ana_103.eventually_analyticAt.and (ana_103.continuousAt.eventually h.eventually_analyticAt)).mono fun p m =>
    congrArg (· (V a p)) (fderiv_comp p m.2.differentiableAt m.1.differentiableAt)
theorem directional_derivative_comp_eventually_eq (ana_103 : AnalyticAt ℂ Ψ q) (r : ∀ᶠ p in 𝓝 q, fderiv ℂ Ψ p (V a p) = V b (Ψ p)) (h : AnalyticAt ℂ F (Ψ q)) :
    exists_monic_division_degree_bound V a (F ∘ Ψ) =ᶠ[𝓝 q] exists_monic_division_degree_bound V b F ∘ Ψ := ((directional_derivative_comp ana_103 h).and r).mono fun _ m => m.1.trans (congrArg _ m.2)
end
include H
theorem projection_mul_vec_eq_zero_of_vertical (d : RationalAndLocalMatrixData D) (hy : y ∈ D.X) {s : ℂ} (h : (K.V z (s, K.cd y)).2 = 0) : D.pm y *ᵥ z.2 = 0 := by
  obtain ⟨t, t', -⟩ := ((H.ch D).1 _ exists_bounded_polynomial_coefficients).2 y hy
  obtain ⟨a, a1, a2, rfl, le_one_sub_inv_mul, -⟩ := (H.jacobian_matrix_identity D K d).2.2.2.2.2.2.2.2.2 _ ((H.weighted_projectors_mul_inverse D).1 _ (aeval_zero_of_universal_vanishing H.weighted_projectors_mul_inverse t)) _ exists_bounded_polynomial_coefficients _ t'
  have := ((H.jacobian_matrix_identity D K a).2.2.1 _).1.1 (a2 ▸ (mul_vec_projective_scaling K _).symm.trans ((congrArg _ h).trans (mulVec_zero _)))
  rwa [RationalAndLocalMatrixData.τ, a1, le_one_sub_inv_mul, (K.bij.2 _ hy).2.2, show ∀ v : complex_coordinate_condition D.n ℂ, RingEquiv.refl ℂ ∘ v = v from fun _ => rfl, mulVec_mulVec _ (D.e2 _),
    mul_eq_one_comm.1 (holds_after_finite_extension.NaturalScalarFamilyCondition.e_neg_mul_of_eigenvector D.mem (t ▸ holds_after_finite_extension.NaturalScalarFamilyCondition.complex_structure_negative_projection D.mem _)), one_mulVec] at this
theorem components_eq_zero_of_eventually_vanish (d : RationalAndLocalMatrixData D) (contract_wedge : admissible_transform D e) (hy : y ∈ D.X) {s : ℂ} (n : s ≠ 0) (h : ∀ᶠ x in 𝓝[D.X] y, K.V z (s, K.cd x) = 0) :
    z.1 = 0 ∧ e.map ofReal *ᵥ z.2 = 0 := by
  have a := MatrixNorms.eval_eq_zero_of_mapped_theta_vanishing contract_wedge hy (neg_ne_zero.2 I_ne_zero) (MatrixNorms.ad_preserves_vector_locus (y := y)) (fun w m => by exact Eventually.self_of_nhdsWithin (x := y) m hy) z.2
    ((h.and self_mem_nhdsWithin).mono fun x m => by
      have := projection_mul_vec_eq_zero_of_vertical H d m.2 (congrArg Prod.snd m.1)
      rw [holds_after_finite_extension.NaturalScalarFamilyCondition.pm_mul_vec_apply, smul_eq_zero_iff_right (by simp), sub_eq_zero] at this
      rw [neg_smul, neg_add_eq_zero]; exact this)
  have b := (NormalizedMultiplicativeWeight H (s, K.cd y)).map_add (z.1, K.B *ᵥ 0) (0, z.2)
  rw [show (z.1, K.B *ᵥ 0) + (0, z.2) = z by simp] at b
  have := ((h.self_of_nhdsWithin hy).symm.trans b).trans (congrArg₂ (· + ·) (pairing_apply_matrix_vector K _ _ _) (vanish_of_mul_vec_eq_zero contract_wedge a _))
  exact ⟨by simpa [n, Prod.ext_iff] using this, a⟩
theorem exists_rational_local_data (d : RationalAndLocalMatrixData D) (contract_wedge : admissible_transform D e) (B : AnalyticParametrization 3 k θ) (l : CompatibleTorsionAction K k θ θ' ψ J x) (i : associated_submodule K k θ' x 1) (h : ∀ ξ, ∃ z, MapComplexityBound K k θ θ' ψ J x z ξ) :
    ∃ c : RationalAndLocalMatrixData D, c.σ = .refl ℂ ∧ c.y = x ∧ c.y' = ψ x ∧ ∀ w f, analytic_at_point D f (ψ x) → K.J c w (det_rename_update_eq_update_row w ψ J f) f := by
  have ana_103 := l.ana_103 1
  have ho := analytic_at_theta_coordinate H B l.pow_mul_mem_of_span_mul_le
  have ha := fun i => l.val 1 ▸ analytic_at_hat K (k := k) l.pow_mul_mem_of_span_mul_le (ho i) (1 * J x)
  have weighted_polynomial_degree := l.inj ho i
  let R : Submodule ℂ ((ℂ × complex_coordinate_condition D.n ℂ) × ℂ × complex_coordinate_condition D.n ℂ) := .ofLinearComb
    {a | ∀ᶠ p in 𝓝 (1, K.cd x), fderiv ℂ (ZeroFreePolydisc K ψ J) p (NormalizedMultiplicativeWeight H p a.1) = NormalizedMultiplicativeWeight H (ZeroFreePolydisc K ψ J p) a.2} ⟨0, by simp⟩
    fun _ u _ v a b => (Eventually.and u v).mono fun p m => by simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, map_add, map_smul, m]
  have tendsto_inv_pow_at_top_zero : ∀ z z', (∀ i, exists_monic_division_degree_bound K.V z (K.hat k (θ · i) ∘ ZeroFreePolydisc K ψ J) =ᶠ[𝓝 (1, K.cd x)] exists_monic_division_degree_bound K.V z' (K.hat k (θ · i)) ∘ ZeroFreePolydisc K ψ J) → (z, z') ∈ R :=
    fun z z' u => by
      filter_upwards [eventually_all.2 u, eventually_all.2 fun i => directional_derivative_comp (V := K.V) (a := z) ana_103 (ha i), (countable_field_growth_estimate l.m 1).eventually (l.mab_100 H),
        (continuous_fst.tendsto (1, K.cd x)).eventually_ne one_ne_zero] with p a b c n
      exact sub_eq_zero.1 ((period_matrix_dot_product H three_pos dvd_rfl B c.pow_mul_mem_of_span_mul_le).scaled_from_cols_weight_le H c.pow_mul_mem_of_span_mul_le (analytic_at_theta_coordinate H B c.pow_mul_mem_of_span_mul_le) one_ne_zero (mul_ne_zero n c.n) _ fun i =>
        (map_sub _ _ _).trans (sub_eq_zero.2 ((b i).symm.trans (a i))))
  have r1 : ∀ z z', (∀ i, bidegree_component_1 K k (θ' · i) z =ᶠ[𝓝[D.X] x] det_rename_update_eq_update_row k ψ J (bidegree_component_1 K k (θ · i) z')) → (z, z') ∈ R := fun z z' u => tendsto_inv_pow_at_top_zero _ _ fun i =>
    ((AnalyticDerivatives_3.germ_congr_of_eventually_eq (l.hat 1).symm).trans (hat_component_eventually_eq H l.m (l.integral_of_derivation_valuation_bounds (ho i)) 1)).trans ((hat_eventually_eq K l.m ((component_eventually_eq (l.exists_rational_intertwiner_of_weight_vanishing i).symm).trans (u i)) 1).trans
      ((l.hat 1).trans ((l.val 1 ▸ (hat_component_eventually_eq H l.pow_mul_mem_of_span_mul_le (ho i) _).symm :).comp_tendsto ana_103.continuousAt)))
  have map_partial_sum : ∀ a : ℂ, ((a, 0), (a, 0)) ∈ R := fun a => ana_103.eventually_analyticAt.mono fun p m => by
    have v := fun p => (congrArg (K.V · p) (congrArg (a, ·) (mulVec_zero K.B))).symm.trans (pairing_apply_matrix_vector K a 0 p)
    refine (congrArg _ (v p)).trans (.trans ?_ (v _).symm)
    refine (m.differentiableAt.hasFDerivAt.hasLineDerivAt _).unique ?_
    simp only [HasLineDerivAt, ZeroFreePolydisc, Prod.smul_mk, Prod.fst_add, Prod.snd_add, smul_zero, add_zero, smul_eq_mul]
    exact (mul_right_comm p.1 a _ ▸ ((hasDerivAt_mul_const _).const_add _).mul_const _).prodMk (hasDerivAt_const _ _)
  have exists_integral_commutator_expansion : ∀ a ∈ R, ∀ b ∈ R, ((0, ad D.L ℂ a.1.2 *ᵥ b.1.2), (0, ad D.L ℂ a.2.2 *ᵥ b.2.2)) ∈ R := fun a u b v => tendsto_inv_pow_at_top_zero _ _ fun i => by
    have t := fun a (u : a ∈ R) b (v : b ∈ R) => (AnalyticDerivatives_3.germ_congr_of_eventually_eq (V := K.V) (x := a.1) (directional_derivative_comp_eventually_eq (V := K.V) (a := b.1) (b := b.2) ana_103 v (ha i))).trans
      (directional_derivative_comp_eventually_eq (b := a.2) ana_103 u (AnalyticDerivatives_3.analytic_at_directional_operator (analytic_at_potential K) (ha i)))
    filter_upwards [t a u b v, t b v a u, ((ha i).comp ana_103).eventually_analyticAt, ana_103.continuousAt.eventually (ha i).eventually_analyticAt]
      with p p1 p2 projection_eq_of_bracket_eq_zero transpose_mul_form_eq_form_mul
    exact neg_injective ((((H.complex_differentiable_iff_antilinear_zero D K).2.2.1 _ _ _ _ projection_eq_of_bracket_eq_zero).symm.trans (congrArg₂ (· - ·) p1 p2)).trans ((H.complex_differentiable_iff_antilinear_zero D K).2.2.1 _ _ _ _ transpose_mul_form_eq_form_mul))
  have z0 : ∀ a b, e.map ofReal *ᵥ a = 0 → e.map ofReal *ᵥ b = 0 → ((0, a), (0, b)) ∈ R := fun a b u v => .of_forall fun p =>
    (congrArg _ (vanish_of_mul_vec_eq_zero contract_wedge u p)).trans ((map_zero _).trans (vanish_of_mul_vec_eq_zero contract_wedge v _).symm)
  have shifted_commutator_sandwich_eq_zero : ∀ z, (z, 0) ∈ R → z.1 = 0 ∧ e.map ofReal *ᵥ z.2 = 0 := fun z u => components_eq_zero_of_eventually_vanish H d contract_wedge l.m one_ne_zero
    ((tendsto_const_nhds.prodMk_nhds (K.ana_103.2 _ l.m)).eventually ((Eventually.and u (ana_103.fderiv.continuousAt.eventually
      (ContinuousLinearMap.isOpen_injective.mem_nhds weighted_polynomial_degree))).mono fun p m => m.2 (m.1.trans ((map_zero _).trans (map_zero _).symm))))
  have mul_106 : ∀ z, (0, z) ∈ R → e.map ofReal *ᵥ z.2 = 0 := fun z u => (components_eq_zero_of_eventually_vanish H d contract_wedge l.pow_mul_mem_of_span_mul_le l.n (l.exists_finite_valuation_neighborhood weighted_polynomial_degree (P := fun p => K.V z p = 0)
    (Eventually.mono u fun p m => m.symm.trans ((congrArg _ (map_zero _)).trans (map_zero _))))).2
  obtain ⟨T, hT⟩ := (LinearMap.snd ℂ _ _ ∘ₗ R.subtype).exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 fun a =>
    (h a.2).elim fun z p => ⟨⟨_, add_mem (r1 _ _ p) (map_partial_sum a.1)⟩, by simp⟩)
  let S := LinearMap.fst ℂ _ _ ∘ₗ R.subtype ∘ₗ T ∘ₗ LinearMap.inr ℂ _ _
  obtain ⟨u, hu⟩ : ∃ u : transform_compatible D.n ℂ, ∀ v, u *ᵥ v = e.map ofReal *ᵥ (S v).2 + (v - e.map ofReal *ᵥ v) := ⟨LinearMap.toMatrix'
    ((e.map ofReal).mulVecLin ∘ₗ LinearMap.snd ℂ _ _ ∘ₗ S + (.id - (e.map ofReal).mulVecLin)), LinearMap.toMatrix'_mulVec _⟩
  have s1 : ∀ v, (((S v).1, u *ᵥ v), (0, v)) ∈ R := fun v => by
    convert add_mem (sub_mem (T (0, v)).2 (z0 _ 0 (eval_product_coeff_relation contract_wedge (S v).2) (mulVec_zero _))) (z0 _ 0 (eval_product_coeff_relation contract_wedge v) (mulVec_zero _)) using 1
    have := LinearMap.congr_fun hT (0, v)
    simp only [LinearMap.comp_apply, LinearMap.snd_apply, Submodule.subtype_apply, LinearMap.id_apply] at this
    ext : 2 <;> simp [hu, S, this]
  have c := MatrixNorms.block_matrix_complexity_bound contract_wedge
  have s2 : ∀ v, u *ᵥ v - e.map ofReal *ᵥ u *ᵥ v = v - e.map ofReal *ᵥ v := fun v => by
    rw [hu, mulVec_add, eval_product_coeff_relation contract_wedge, add_zero, ← sub_eq_zero.1 ((mulVec_sub _ _ _).symm.trans (eval_product_coeff_relation contract_wedge _)), add_sub_cancel_left]
  have mul_vec_eq_zero_of_det_ne_zero : ∀ a b, ad D.L ℂ a *ᵥ b - e.map ofReal *ᵥ ad D.L ℂ a *ᵥ b = ad D.L ℂ (a - e.map ofReal *ᵥ a) *ᵥ (b - e.map ofReal *ᵥ b) := fun a b => by
    rw [L.ad_sub_1, c.ad, sub_mulVec, ← c, ← mulVec_mulVec, eval_product_coeff_relation contract_wedge, mulVec_zero, sub_zero, mulVec_sub, mulVec_mulVec, mulVec_mulVec, c]
  have determinant_product_equations_of_pos := fun a b => shifted_commutator_sandwich_eq_zero _ (by simpa [-mulVec_mulVec] using sub_mem (s1 (ad D.L ℂ a *ᵥ b)) (exists_integral_commutator_expansion _ (s1 a) _ (s1 b)))
  have hm : L.SurjectiveParabolicLieEndomorphism D.L u := fun a => mulVec_injective (funext fun b => by
    have := (determinant_product_equations_of_pos a b).2
    rw [mulVec_sub, sub_eq_zero] at this
    rw [← mulVec_mulVec, ← mulVec_mulVec, ← sub_left_inj, s2, this, mul_vec_eq_zero_of_det_ne_zero, mul_vec_eq_zero_of_det_ne_zero, s2, s2])
  replace s1 : ∀ v, ((0, u *ᵥ v), (0, v)) ∈ R := fun v => eq_zero_of_orthogonal_brackets (LinearMap.fst ℂ _ _ ∘ₗ S) (fun a b => (determinant_product_equations_of_pos a b).1) v ▸ s1 v
  have un : IsUnit u.det := (isUnit_iff_isUnit_det _).1 (mulVec_injective_iff_isUnit.1 ((injective_iff_map_eq_zero u.mulVecLin).2
    fun v (o : u *ᵥ v = 0) => by
      have := s2 v
      rwa [mul_106 (0, v) (o ▸ s1 v :), o, mulVec_zero, sub_zero, sub_zero, eq_comm] at this))
  have ist_101 := mul_nonsing_inv u un
  have ite_101 := nonsing_inv_mul u un
  have hi := hm.exi_104 ist_101
  let c : RationalAndLocalMatrixData D := ⟨.refl ℂ, x, ψ x, u⁻¹, 1 * J x, l.m, l.pow_mul_mem_of_span_mul_le, ⟨isUnit_nonsing_inv_det u un, hi⟩, mul_ne_zero one_ne_zero l.n,
    (mul_assoc _ _ _).trans ((exists_dual_coordinate_expansion (L.killing_det_ne_zero D.mem) (transpose_pairing_intertwines x) (transpose_pairing_intertwines _) (g' := u) (by
      rw [← congrArg (· * u) (hi.scaled_mul_mem_filtration ite_101), mul_assoc, ite_101, mul_one])).2 (mulVec_injective (funext fun v => ?_)))⟩
  · refine ⟨c, rfl, rfl, rfl, fun w f o => AnalyticDerivatives_3.conjugate_function_germs.congr ((AnalyticDerivatives_3.analytic_period_condition_holds _ _ K.V (analytic_at_potential K) (.refl ℂ) c.τ _ _).2.2.2.2 _ ana_103 (l.val 1) (fun a => ?_) _
      (analytic_at_hat K l.pow_mul_mem_of_span_mul_le o _)) (l.hat 1).symm .rfl⟩
    have := add_mem (map_partial_sum a.1) (s1 (u⁻¹ *ᵥ a.2))
    rw [mulVec_mulVec, ist_101, one_mulVec, Prod.mk_add_mk, Prod.mk_add_mk, Prod.mk_add_mk, add_zero, zero_add, zero_add] at this
    exact this
  have p : D.pm (ψ x) *ᵥ (D.pm (ψ x) *ᵥ v - v) = 0 := by rw [mulVec_sub, mulVec_mulVec, L.projection_idempotent_1 (analytic_on_complex_ball.P.field_range_le_of_ratios_generate l.pow_mul_mem_of_span_mul_le), sub_self]
  have q := (((H.complex_differentiable_iff_antilinear_zero D K).2.2.2.2 _ l.pow_mul_mem_of_span_mul_le).2 (1 * J x)).1 _ p
  rw [← l.val] at q
  have := projection_mul_vec_eq_zero_of_vertical H d l.m ((congrArg Prod.snd (weighted_polynomial_degree (((s1 _).self_of_nhds.trans q).trans (map_partial_sum _).self_of_nhds.symm))).trans (by simp [NormalizedMultiplicativeWeight, analytic_transform_apply]))
  rwa [mulVec_mulVec, mulVec_sub, mulVec_mulVec, sub_eq_zero] at this
end

end PolynomialMethods.AdjointGeneratingTriple.Pol_101
