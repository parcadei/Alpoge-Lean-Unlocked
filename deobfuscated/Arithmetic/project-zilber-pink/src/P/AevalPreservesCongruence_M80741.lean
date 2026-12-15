import P.ComponentsEqZeroOfEventuallyVanish_M33790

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
theorem analytic_of_eigenspace_span (li : intermediate_field_elimination_condition_1) (Λ : transform_compatible r ℂ) {O : ValuationSubring ℂ} {π : ℂ} (p0 : π ≠ 0) (p1 : O.valuation π < 1)
    (s : ⊤ ≤ Submodule.span ℂ {v | ∃ l, O.valuation l = O.valuation π ∧ Λ *ᵥ v = l • v}) :
    (∀ (f : _ → ℂ) a, AnalyticAt ℂ f 0 → f 0 ≠ 0 → (∀ᶠ v in 𝓝 0, f (Λ *ᵥ v) = a * f v) → ∀ᶠ v in 𝓝 0, f v = f 0) ∧
      ∀ Φ, AnalyticAt ℂ Φ 0 → (∀ᶠ v in 𝓝 0, Φ (Λ *ᵥ v) = Λ *ᵥ Φ v) → ∃ L : complex_coordinate_condition r ℂ →L[ℂ] complex_coordinate_condition r ℂ, Φ =ᶠ[𝓝 0] L := by
  obtain ⟨t, t1, t2, matrix_submodule_bound_combined⟩ := exists_linearIndependent ℂ {v | ∃ l, O.valuation l = O.valuation π ∧ Λ *ᵥ v = l • v}
  let b₀ := Module.Basis.mk matrix_submodule_bound_combined (by rwa [Subtype.range_coe, t2])
  obtain ⟨b, hb⟩ : ∃ b : Module.Basis (Fin r) ℂ (complex_coordinate_condition r ℂ), ∀ i, b i ∈ t := ⟨b₀.reindex (b₀.indexEquiv (Pi.basisFun ℂ _)), by simp [b₀]⟩
  choose l l1 exists_square_decomposition_of_quartic using fun i => t1 (hb i)
  let T := b.equivFunL
  have e : ∀ v, T.symm (l * v) = Λ *ᵥ T.symm v := fun v => by
    refine (b.equivFun_symm_apply _).trans (.trans ?_ (congrArg _ (b.equivFun_symm_apply v).symm))
    simp [mulVec_sum, mulVec_smul, exists_square_decomposition_of_quartic, smul_smul, mul_comm]
  have z : Tendsto T (𝓝 0) (𝓝 0) := T.continuous.tendsto' _ _ (map_zero _)
  have k := fun (f : _ → ℂ) a (u : AnalyticAt ℂ f 0) (v : ∀ᶠ v in 𝓝 0, f (Λ *ᵥ v) = a * f v) => li r l (f ∘ T.symm) O π a p0 p1 l1
    (u.comp_of_eq (T.symm.analyticAt 0) (map_zero _)) (((T.symm.continuous.tendsto' _ _ (map_zero _)).eventually v).mono fun v m =>
      (congrArg f (e v)).trans m)
  refine ⟨fun f a u n v => (z.eventually ((k f a u v).1 ?_)).mono fun v m => by simpa using m, fun Φ u v => ⟨T.symm.toContinuousLinearMap ∘L
    .pi (fun i => fderiv ℂ ((fun v => T (Φ v) i) ∘ T.symm) 0) ∘L T.toContinuousLinearMap, (z.eventually (eventually_all.2 fun i =>
      (k (fun v => T (Φ v) i) (l i) (analyticAt_pi_iff.1 ((T.analyticAt _).comp u) i) (v.mono fun v m => ?_)).2 (l1 i))).mono fun v m =>
        T.eq_symm_apply.2 (funext fun i => by simpa using m i)⟩⟩
  · simpa [n] using v.self_of_nhds.symm
  · rw [m, ← T.symm_apply_apply (Φ v), ← e, T.apply_symm_apply, T.apply_symm_apply]; rfl
theorem exists_bounded_integer_scaling (a : differential_height_family_condition D g) : g.map ofReal * g⁻¹.map ofReal = 1 := by rw [← smooth_mollifier_commutator_deriv_bound, mul_nonsing_inv g a.1.1]; simp
theorem homogeneous_elimination_transfer_1 {κ : Type} {j a : ℕ} {u : _ → κ → ℂ} (a0 : 0 < a) (p : complex_coordinate_families_condition D (fun z => σ z = z) j θ (exists_veronese_factorization D a u)) (hx : x ∈ D.X) (hy : y ∈ D.X)
    (n : u x ≠ 0) : HomogeneousEliminationData (σ ∘ θ y) (θ x) → HomogeneousEliminationData (σ ∘ u y) (u x) := fun ⟨s, _, e⟩ => by
  obtain ⟨t, P, t0, p⟩ := p
  refine homogeneous_elimination_of_proportional_products (t := t * s ^ j / σ t) a0 n fun I => ((p I).2.2 x hx).trans ?_
  have := (map_prod σ _ _).symm.trans ((congrArg σ ((p I).2.2 y hy)).trans ((map_mul _ _ _).trans
    (congrArg _ (MvPolynomial.map_eval (σ : ℂ →+* ℂ) _ _))))
  rw [show MvPolynomial.map _ (P I) = P I from MvPolynomial.ext _ _ fun m => (MvPolynomial.coeff_map _ _ m).trans ((p I).2.1 m)] at this
  erw [this, e, ← hom (p I).1, ← mul_assoc, ← mul_assoc, div_mul_cancel₀ _ ((map_ne_zero σ).2 t0)]
  rfl
theorem veronese_factorization_comparison {κ : Type} {a : ℕ} {u u' : _ → κ → ℂ} (j : K.theta_pair_condition d k u u') : K.theta_pair_condition d (k * a) (exists_veronese_factorization D a u) (exists_veronese_factorization D a u') := fun I => by
  simpa [exists_veronese_factorization] using galois_compatibility_homogeneous_eval K d j (MvPolynomial.IsHomogeneous.prod Finset.univ _ (fun _ => 1) fun l _ => MvPolynomial.isHomogeneous_X ℂ (I l))
include H
theorem exists_scalar_transform_of_homogeneous {κ : Type} {j : ℕ} {u : _ → κ → ℂ} (h : K.theta_pair_condition d k θ θ') (e : ∀ᶠ y in 𝓝[D.X] d.y', ψ y ∈ D.X ∧ θ' y = J y • θ (ψ y))
    (p : complex_coordinate_families_condition D (fun z => d.σ z = z) j θ u) : ∃ t : ℂ, t ≠ 0 ∧ K.theta_pair_condition d (k * j) u fun y i => t * J y ^ j * u (ψ y) i := by
  obtain ⟨t, P, t0, p⟩ := p
  refine ⟨d.σ t / t, div_ne_zero ((map_ne_zero _).2 t0) t0, fun i => ((transform_germ_unique H (PolynomialExpansion_8.relation_congr_on H.jacobian_matrix_identity (PolynomialExpansion_8.semilinear_relation_smul H.jacobian_matrix_identity (galois_compatibility_homogeneous_eval K d h (p i).1) t)
    (fun x m => ((p i).2.2 x m).symm) fun _ _ => rfl)).2.2 _).2 (e.mono fun y m => ?_)⟩
  rw [show MvPolynomial.map _ (P i) = P i from MvPolynomial.ext _ _ fun m => (MvPolynomial.coeff_map _ _ m).trans ((p i).2.1 m)]
  simp only [Pi.smul_apply, smul_eq_mul, m.2, (p i).2.2 _ m.1]
  erw [← hom (p i).1]
  field_simp
theorem sta_101 (a : d₂.σ = d.σ) (b : d₂.y = d.y) (c : d₂.y' = d.y') (e : d₂.h = d.h) (j : K.J d₂ k f f') : K.J d k f ((d₂.s / d.s) ^ k • f') := by
  obtain ⟨u, u1, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero, u4, h_loc_20248, h_loc_7277⟩ := (H.jacobian_matrix_identity D K d).2.2.2.2.2.1 _ (div_ne_zero d₂.ok.2.2.2.1 d.ok.2.2.2.1)
  rw [mul_div_cancel₀ _ d.ok.2.2.2.1] at h_loc_20248
  obtain rfl : d₂ = u := by cases d₂; cases u; simp_all
  exact (h_loc_7277 _ _ _).1 j
theorem exists_nonzero_analytic_scale {a : ℕ} {t : ℂ} (a0 : 0 < a) (t0 : t ≠ 0) (j : K.theta_pair_condition d k θ θ') (u : K.theta_pair_condition d (k * a) (exists_veronese_factorization D a θ) fun y I => t * exists_veronese_factorization D a θ y I)
    (h : ∀ i, analytic_at_point D (θ · i) d.y') (n : θ d.y' ≠ 0) : ∃ s : ℂ, s ≠ 0 ∧ K.theta_pair_condition d k θ fun y => s • θ y := by
  obtain ⟨i, n⟩ := Function.ne_iff.1 n
  have c := fun f o => ((H.it D f).2.1 _ d.ok.2.1 o).1.tendsto
  have v := ((eventually_all.2 fun I => ((transform_germ_unique H (veronese_factorization_comparison j I)).2.2 _).1 (u I)).and ((c _ (h i)).eventually_ne n)).mono fun y m =>
    And.intro m (show (θ' y i / θ y i) ^ a = t by simpa [exists_veronese_factorization, div_pow, div_eq_iff (pow_ne_zero a m.2)] using m.1 fun _ => i)
  have z : ∀ {y}, (θ' y i / θ y i) ^ a = t → θ' y i / θ y i ≠ 0 := fun e o => t0 (by rw [← e, o, zero_pow a0.ne'])
  refine ⟨_, z (v.self_of_nhdsWithin d.ok.2.1).2, fun l => ((transform_germ_unique H (j l)).2.2 _).2 ((v.and (coordinate_derivative_of_simple_root a0 ((c _ (transform_germ_unique H (j i)).2.1).div (c _ (h i)) n)
    (v.mono fun _ m => m.2))).mono fun y m => ?_)⟩
  obtain ⟨s, -, e⟩ := homogeneous_elimination_of_proportional_products a0 (fun o => z m.1.2 (by rw [o]; simp)) m.1.1.1
  simp only [← m.2, Pi.div_apply, e, Pi.smul_apply, smul_eq_mul, mul_div_cancel_right₀ _ m.1.1.2]
theorem analytic_at_transform (d : RationalAndLocalMatrixData D) (K : ScaledLaurentMonomialData D) (a : differential_height_family_condition D g) (hy : y ∈ D.X) (h : analytic_at_point D f (g *ᵥ y)) : analytic_at_point D (height_estimate_of_quartic_duplication D g k f) y :=
  let ⟨_, _, e, _, _, j⟩ := automorphy_of_analytic_transform (K := K) H d a hy; e ▸ (transform_germ_unique H (j k f h)).1
theorem CompatibleTorsionAction.aeval_preserves_congruence (l : CompatibleTorsionAction K k θ θ' ψ J x) (d : RationalAndLocalMatrixData D) (a : differential_height_family_condition D g) : ∃ J', CompatibleTorsionAction K k (fun y i => height_estimate_of_quartic_duplication D g k (θ · i) y) θ' (g⁻¹ *ᵥ ψ ·) J' x ∧
    ∀ᶠ y in 𝓝[D.X] x, ∀ w f, det_rename_update_eq_update_row w ψ J f y = det_rename_update_eq_update_row w (g⁻¹ *ᵥ ψ ·) J' (height_estimate_of_quartic_duplication D g w f) y := by
  have b := ((H.cn D).2.1 g a).1
  have m := b.2 _ l.pow_mul_mem_of_span_mul_le
  have e : ∀ᶠ y in 𝓝[D.X] x, ∀ w f, det_rename_update_eq_update_row w ψ J f y = det_rename_update_eq_update_row w (g⁻¹ *ᵥ ψ ·) (det_rename_update_eq_update_row 1 ψ J (height_estimate_of_quartic_duplication D g⁻¹ 1 1)) (height_estimate_of_quartic_duplication D g w f) y := l.e.mono fun y u w f => by
    rw [det_rename_update_eq_update_row, ← analytic_matrix_data.K.variable_sub_one_mem H.cn (k := w) (f := f) u.1, ← mul_nonsing_inv g a.1.1, ← analytic_matrix_data.K.weight_action_mul H.cn g b u.1]
    simp only [det_rename_update_eq_update_row, height_estimate_of_quartic_duplication, Pi.one_apply]
    ring
  refine ⟨_, ⟨l.m, l.integral_of_derivation_valuation_bounds (analytic_at_transform H d K b l.pow_mul_mem_of_span_mul_le ⟨1, analyticAt_const, .of_forall fun _ => rfl⟩), fun i => ?_, (l.e.and e).mono fun y u =>
    ⟨b.2 _ u.1.1, funext fun i => (congrFun u.1.2 i).trans (u.2 k (θ · i))⟩, mul_ne_zero (pow_ne_zero _ l.n)
      (one_div_ne_zero (pow_ne_zero _ (analytic_matrix_data.K.automorphy_factor_action H.cn b l.pow_mul_mem_of_span_mul_le).1))⟩, e⟩
  convert l.integral_of_derivation_valuation_bounds (w := 0) (analytic_at_transform (k := 0) (f := (K.cd · i)) H d K b l.pow_mul_mem_of_span_mul_le ((analytic_at_iff_chart K m).2 ((analyticAt_pi_iff.1 analyticAt_id i).congr
    (mem_of_superset (K.op.1.mem_nhds (K.bij.2 _ m).1) fun v o => (congrFun (K.bij.1 v o).2 i).symm)))) using 2
  simp [det_rename_update_eq_update_row, height_estimate_of_quartic_duplication]
theorem exists_conjugate_stabilizer (K : ScaledLaurentMonomialData D) {α} (hx : x ∈ D.X) (n : rational_matrix_point_condition D x α) : ∃ g β, differential_height_family_condition D g ∧ differential_height_family_condition D β ∧ g *ᵥ D.y₀ = x ∧ β *ᵥ D.y₀ = D.y₀ ∧ exists_positive_trace_ratio α * g = g * β ∧
    (∀ u a, analytic_at_point D u D.y₀ → u D.y₀ ≠ 0 → (∀ᶠ y in 𝓝[D.X] D.y₀, u (β *ᵥ y) = a * u y) → ∀ᶠ y in 𝓝[D.X] D.y₀, u y = u D.y₀) ∧
    ∀ φ : _ → complex_coordinate_condition D.n ℝ, (∀ i, analytic_at_point D (fun y => K.cd (φ y) i) D.y₀) → (∀ᶠ y in 𝓝[D.X] D.y₀, φ y ∈ D.X ∧ φ (β *ᵥ y) = β *ᵥ φ y) →
      ∃ L : complex_coordinate_condition K.N ℂ →L[ℂ] complex_coordinate_condition K.N ℂ, ∀ᶠ y in 𝓝[D.X] D.y₀, K.cd (φ y) = L (K.cd y) := by
  obtain ⟨v, -, e, -⟩ := ((H.gp D).2.2.2.2 _ exists_bounded_polynomial_coefficients).2.2.1 x hx
  obtain ⟨g, a, rfl⟩ : ∃ g, differential_height_family_condition D g ∧ x = g *ᵥ D.y₀ := ⟨_, L.exp_ad_preserves_locus D v, e⟩
  obtain ⟨q, -, f, O, π, p0, p1, s⟩ := n
  have m : ∀ {g h}, differential_height_family_condition D g → differential_height_family_condition D h → differential_height_family_condition D (g * h) := fun u v =>
    ⟨⟨by rw [det_mul]; exact u.1.1.mul v.1.1, L.SurjectiveParabolicLieEndomorphism.mul u.1.2 v.1.2⟩, fun y o => by rw [← mulVec_mulVec]; exact u.2 _ (v.2 y o)⟩
  have b := m ((H.cn D).2.1 g a).1 (m (analytic_matrix_data.K.finite_family_of_ordered_iso q.1) a)
  have evr_100 : (g⁻¹ * (exists_positive_trace_ratio α * g)) *ᵥ D.y₀ = D.y₀ := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, show exists_positive_trace_ratio α *ᵥ _ = _ from f, mulVec_mulVec, nonsing_inv_mul g a.1.1, one_mulVec]
  have blm_100 : g⁻¹ * (exists_positive_trace_ratio α * g) * g⁻¹ = g⁻¹ * exists_positive_trace_ratio α := by rw [← mul_assoc, mul_nonsing_inv_cancel_right _ _ a.1.1]
  refine ⟨g, _, a, b, rfl, evr_100, (mul_nonsing_inv_cancel_left _ _ a.1.1).symm, ?_⟩
  generalize g⁻¹ * (exists_positive_trace_ratio α * g) = β at *
  have def_100 := (L.complexify_mul_vec_1 β _).symm.trans (congrArg block_mem_lie_algebra_iff evr_100)
  have c : ∀ y ∈ D.X, K.cd (β *ᵥ y) = (K.A * β.map ofReal * K.B) *ᵥ K.cd y := fun y o => by
    rw [← left_inverse_mul_vec K (K.cd _), (K.bij.2 _ (b.2 y o)).2.2, IntegralValuations.MatrixDifferentiation_3.parabolic_automorphism_fixed_vector (product_automorphism_complexify b.1).2 (exists_bounded_integer_scaling b) def_100 (L.complexify_mul_vec_1 β y).symm, ← mulVec_mulVec,
      ← mulVec_mulVec, (K.bij.2 y o).2.2]; rfl
  have z : K.cd D.y₀ = 0 := K.op.2.2.2.1 (((K.bij.2 _ exists_bounded_polynomial_coefficients).2.2.trans eq_zero_of_recursive_divisibility).trans (mulVec_zero _).symm)
  have z' : K.pt 0 = D.y₀ := z ▸ (K.bij.2 _ exists_bounded_polynomial_coefficients).2.1
  have o : ∀ᶠ v in 𝓝 0, K.cd (K.pt v) = v ∧ K.pt ((K.A * β.map ofReal * K.B) *ᵥ v) = β *ᵥ K.pt v :=
    mem_of_superset (K.op.1.mem_nhds (z ▸ (K.bij.2 _ exists_bounded_polynomial_coefficients).1)) fun v o => let ⟨p, q⟩ := K.bij.1 v o
      ⟨q, (congrArg K.pt ((c _ p).trans (congrArg _ q)).symm).trans (K.bij.2 _ (b.2 _ p)).2.1⟩
  obtain ⟨l1, exists_square_decomposition_of_quartic⟩ := analytic_of_eigenspace_span H.li (K.A * β.map ofReal * K.B) p0 p1 fun w _ => by
    have := (s.trans (iSup₂_le fun l u v o => (Submodule.mem_comap (f := (K.A * g⁻¹.map ofReal).mulVecLin)).2 (Submodule.subset_span
      (s := {v | ∃ l, O.valuation l = O.valuation π ∧ (K.A * β.map ofReal * K.B) *ᵥ v = l • v}) ⟨l, u, by
        rw [mulVecLin_apply, ← mulVec_smul, ← show intermediate_field_of_polynomial_hypotheses D α *ᵥ v = _ from Module.End.mem_eigenspace_iff.1 o, mulVec_mulVec, mulVec_mulVec,
          Matrix.mul_assoc _ K.B, ← Matrix.mul_assoc K.B, K.norm_bound_operator_action.2, Matrix.mul_assoc, ← mul_assoc, (IntegralValuations.MatrixDifferentiation_3.intertwine_domain_operator (product_automorphism_complexify b.1).2 def_100).1, ← K.norm_bound_operator_action.2,
          mul_assoc, ← smooth_mollifier_commutator_deriv_bound, blm_100, smooth_mollifier_commutator_deriv_bound, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, K.norm_bound_operator_action.1, Matrix.one_mul, intermediate_field_of_polynomial_hypotheses]⟩)))
      ⟨g.map ofReal *ᵥ K.B *ᵥ w, rfl⟩
    rwa [Submodule.mem_comap, mulVecLin_apply, mulVecLin_apply, mulVec_mulVec _ (D.pm _), ← (IntegralValuations.MatrixDifferentiation_3.intertwine_domain_operator (product_automorphism_complexify a.1).2 (L.complexify_mul_vec_1 g _).symm).1,
      ← mulVec_mulVec _ _ (D.pm _), projection_fixes_basis_image, mulVec_mulVec, Matrix.mul_assoc _ _ (g.map ofReal), mul_eq_one_comm.1 (exists_bounded_integer_scaling a), Matrix.mul_one, mulVec_mulVec, K.norm_bound_operator_action.1,
      one_mulVec] at this
  simp only [Ab.mem_eval_image_iff K.toHomogeneousConePresentation exists_bounded_polynomial_coefficients, analytic_at_iff_chart K exists_bounded_polynomial_coefficients, z]
  refine ⟨fun u t p n q => z' ▸ l1 _ t p (z'.symm ▸ n :) ((q.and o).mono fun v m => (congrArg u m.2.2).trans m.1), fun φ p q =>
    (exists_square_decomposition_of_quartic _ (analyticAt_pi_iff.2 p) ((q.and o).mono fun v m => ?_)).imp fun L u => (u.and o).mono fun v m => m.2.1.symm ▸ m.1⟩
  rw [m.2.2, m.1.2, c _ m.1.1]
theorem polynomial_condition_of_analytic_continuity (c2 : monic_division_continuity_condition) : eventually_constant_of_local_scaling := fun D α u a c hc n h n0 e => by
  obtain ⟨K⟩ := c2 D
  obtain ⟨g, β, p, q, rfl, -, s, l, -⟩ := exists_conjugate_stabilizer H K hc n
  have b := ((H.cn D).2.1 g p).1
  have i : ∀ v, g *ᵥ g⁻¹ *ᵥ v = v := fun v => by rw [mulVec_mulVec, mul_nonsing_inv g p.1.1, one_mulVec]
  have t := action_tendsto_within b hc
  rw [mulVec_mulVec, nonsing_inv_mul g p.1.1, one_mulVec] at t
  simpa [height_estimate_of_quartic_duplication, i] using t.eventually (l (height_estimate_of_quartic_duplication D g 0 u) a (analytic_at_transform H ⟨.refl ℂ, _, _, 1, 1, hc, hc, ⟨by simp, by simp⟩, one_ne_zero, by
    simpa using holds_after_finite_extension.NaturalScalarFamilyCondition.annihilator_idempotent (analytic_on_complex_ball.P.field_range_le_of_ratios_generate hc)⟩ K p exists_bounded_polynomial_coefficients h) (by simpa [height_estimate_of_quartic_duplication] using n0) (((action_tendsto_within p exists_bounded_polynomial_coefficients).eventually e).mono fun y m => by
      simpa [height_estimate_of_quartic_duplication, ← s] using (congrArg u (mulVec_mulVec y (exists_positive_trace_ratio α) g)).symm.trans m))
end

end PolynomialMethods.AdjointGeneratingTriple.Pol_101
