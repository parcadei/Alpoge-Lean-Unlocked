import P.BoundedAlgebraicIntegerOfMatrixBounds_M70892

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.valuation_matrix_subring.P
open Matrix Finset Complex Filter Topology finite_scale_index.L
open analytic_matrix_data (ScaledLaurentMonomialData)
open integral_matrix_polynomial_bound (intermediate_field_of_polynomial_hypotheses ValuativeRankOneBounds)
open valuation_polynomial_data_1 (Alg_100 CompatibleLevelOperators ProjectiveRealization)
open holds_after_finite_extension.NaturalScalarFamilyCondition (mem_homogeneous_system_of_mem_domain)
variable {D : IsHypersurfacePresentation} {K : ScaledLaurentMonomialData D} {μ : HolomorphicCoordinatePair K} {n N : ℕ} {c : WeightedAutomorphyFactor μ n} {y : complex_coordinate_condition D.n ℝ}
local notation "scaled_different_family" => algebraMap ℂ (HolomorphicCoordinatePair.M μ)

theorem exists_independent_subfamily_span_eq (tendsto_diagonal_of_uniform : dedekind_ideal_property) (r : c.EquivariantDomainMap y) {E₀ : Matrix (Fin N) (Fin D.n) ℂ} (rk : E₀.rank = N) (k : ∀ x, E₀ *ᵥ x = 0 ↔ is_admissible_complex_vector D x) :
    ∃ (w : Fin N → List (Fin n)) (b : Fin N → Fin n), (of fun i => μ.val y ∘ c.row (w i) (b i)).rank = N ∧
      ∀ x, (∀ i, (w i).length ≤ 1 → (μ.val y ∘ c.row (w i) (b i)) ⬝ᵥ x = 0) → c.complex_coordinate_relation_1 y 1 x := by
  let v := fun p : List (Fin n) × Fin n => μ.val y ∘ c.row p.1 p.2
  obtain ⟨s₁, a1, -, a2, a3⟩ := exists_linearIndepOn_extension (linearIndepOn_empty ℂ v) (Set.empty_subset {p | p.1.length ≤ 1})
  obtain ⟨s, evr_100, blm_100, def_100, par_102⟩ := exists_linearIndepOn_extension a3 (t := {p | p.1.length ≤ 2}) fun p h => le_trans (a1 h) one_le_two
  have sp : ∀ (s : Set _) x, (∀ p ∈ s, v p ⬝ᵥ x = 0) → ∀ u ∈ Submodule.span ℂ (v '' s), u ⬝ᵥ x = 0 := fun s x h u m =>
    Submodule.span_induction (by rintro _ ⟨p, a, rfl⟩; exact h p a) (zero_dotProduct x)
      (fun _ _ _ _ a b => by rw [add_dotProduct, a, b, add_zero]) (fun _ _ _ a => by rw [smul_dotProduct, a, smul_zero]) m
  have := LinearIndependent.finite par_102
  have := Fintype.ofFinite s
  have transfer_of_algebraic_independent_images := fun x => (((tendsto_diagonal_of_uniform D K μ n c).2 y r).1 x).2.2
  have e : Fintype.card s = N := by
    have a := (of fun p : s => v p).mulVecLin.finrank_range_add_finrank_ker
    rw [show LinearMap.ker (of fun p : s => v p).mulVecLin = LinearMap.ker E₀.mulVecLin from Submodule.ext fun x =>
      ⟨fun h => (k x).2 ((transfer_of_algebraic_independent_images x).1 fun w b l => sp s x (fun p m => congrFun h ⟨p, m⟩) _ (def_100 ⟨(w, b), l, rfl⟩)),
        fun h => funext fun p => (transfer_of_algebraic_independent_images x).2 ((k x).1 h) _ _ (evr_100 p.2)⟩, ← E₀.mulVecLin.finrank_range_add_finrank_ker] at a
    exact (LinearIndependent.rank_matrix (M := of fun p : s => v p) par_102).symm.trans ((add_right_cancel a).trans rk)
  let q := (Fintype.equivFinOfCardEq e).symm
  exact ⟨fun i => (q i).1.1, fun i => (q i).1.2, (LinearIndependent.rank_matrix (M := of fun i => v (q i))
    (LinearIndependent.comp par_102 q q.injective)).trans (Fintype.card_fin N), fun x h w b l => sp s₁ x (fun p m => by
      simpa using h (q.symm ⟨p, blm_100 m⟩) (by simpa using a1 m)) _ (a2 ⟨(w, b), l, rfl⟩)⟩

theorem lie_of_surjective_intertwiner {F : Type} [Field F] {s : Fin N → transform_compatible N F} {E : Matrix (Fin N) (Fin D.n) F} {Y : Matrix (Fin D.n) (Fin N) F}
    (e : E * Y = 1)
    (h : ∀ x, E * ad D.L F x = matrix_relation_combine s (E *ᵥ x) * E) : Lie s := by
  have a : ∀ j, E * ad D.L F (Y *ᵥ Pi.single j 1) = s j * E := fun j => by rw [h, mulVec_mulVec, e, one_mulVec, matrix_combination_single]
  have b : ∀ i j, E *ᵥ ad D.L F (Y *ᵥ Pi.single i 1) *ᵥ Y *ᵥ Pi.single j 1 = (s i)ᵀ j := fun i j => by
    rw [mulVec_mulVec, a, mulVec_mulVec, Matrix.mul_assoc, e, mul_one, mulVec_single_one]; rfl
  refine ⟨fun i j k => congrFun ((b i j).symm.trans (show _ = -(s j)ᵀ i by rw [ad_mul_vec_eq_neg_swap, mulVec_neg, b])) k, fun i j => ?_⟩
  have := congrArg (· * Y) (h (ad D.L F (Y *ᵥ Pi.single i 1) *ᵥ Y *ᵥ Pi.single j 1))
  simp only [b, ad_mul_vec_eq_commutator, Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc E, a, Matrix.mul_assoc (s _), Matrix.mul_assoc (matrix_relation_combine _ _),
    e, mul_one] at this
  exact this

theorem gen (ch : finite_scale_index.N.analytic_matrix_condition_17) (weighted_projectors_mul_inverse : finite_scale_index.N.zilber_pink_height_bound_13) (va : prime_field_principle) (tendsto_diagonal_of_uniform : dedekind_ideal_property) (bounded_relation_complexity_of_section_coordinate : theta_valuation_condition) : product_locus_dimension_bound_1 :=
    fun T D o m K μ ψ n a c x L transcendence_basis_specialization_step hc weierstrass_invariants_and_torsion_mem affine_relation_system_and hL s E₀ ⟨_, ⟨rk, _, k, _⟩, _⟩ => by
  have r := weierstrass_invariants_and_torsion_mem x affine_relation_system_and
  have hy := r.1
  have eventually_eq_of_equal_invariants := (tendsto_diagonal_of_uniform D K μ n c).1
  have jacobian_matrix_identity := fun y r => ((tendsto_diagonal_of_uniform D K μ n c).2 y r).1
  obtain ⟨w, b, v1, v2⟩ := exists_independent_subfamily_span_eq tendsto_diagonal_of_uniform r rk k
  obtain ⟨X, hX⟩ := exists_right_inverse_of_full_rank rk
  obtain ⟨𝓔, h_arg_9053⟩ : ∃ 𝓔, 𝓔 = of fun i => c.row (w i) (b i) := ⟨_, rfl⟩
  have ev : ∀ y, c.EquivariantDomainMap y → is_complex_matrix_lift μ y 𝓔 (of fun i => μ.val y ∘ c.row (w i) (b i)) := fun y r i j => h_arg_9053 ▸ ⟨matrix_action_apply_mem r _ _ j, rfl⟩
  have admissible_of_bounded_matrix_tests : ∀ j, is_admissible_complex_vector D ((1 - X * E₀ : transform_compatible D.n ℂ)ᵀ j) := fun j => (k _).1 (funext fun i => congrFun (congrFun
    (show E₀ * (1 - X * E₀ : transform_compatible D.n ℂ) = 0 by
      rw [Matrix.mul_sub, ← Matrix.mul_assoc, hX, Matrix.one_mul, Matrix.mul_one, sub_self]) i) j)
  have reindex_sum_matrix : ∀ u e, c.row u e ᵥ* (X.map (algebraMap ℂ μ.M) * E₀.map (algebraMap ℂ μ.M)) = c.row u e := fun u e => by
    have : c.row u e ᵥ* (algebraMap ℂ μ.M).mapMatrix (1 - X * E₀) = 0 := funext fun j => eventually_eq_of_equal_invariants _ (admissible_of_bounded_matrix_tests j) u e
    rwa [map_sub, map_one, vecMul_sub, vecMul_one, sub_eq_zero, eq_comm, RingHom.mapMatrix_apply, Matrix.map_mul] at this
  have ex : 𝓔 * (X.map (algebraMap ℂ μ.M) * E₀.map (algebraMap ℂ μ.M)) = 𝓔 := h_arg_9053 ▸ Matrix.ext fun i => congrFun (reindex_sum_matrix _ _)
  have e0 := ev _ r
  generalize hV : (of fun i => μ.val (o.pr x) ∘ c.row (w i) (b i)) = V at v1 e0
  have d : (V * X).det ≠ 0 := by
    obtain ⟨X', e⟩ := exists_right_inverse_of_full_rank v1
    have := e0.mul hy ((is_complex_matrix_lift.const hy X).mul hy (is_complex_matrix_lift.const hy E₀))
    rw [ex] at this
    rw [Matrix.ext fun i j => (e0 i j).2.symm.trans (this i j).2, ← Matrix.mul_assoc, Matrix.mul_assoc] at e
    exact (isUnit_det_of_right_inverse e).ne_zero
  obtain ⟨u, gi⟩ := (e0.mul hy (is_complex_matrix_lift.const hy X)).exi_104 hy d
  have split_variable_equiv := (is_complex_matrix_lift.const hy X).mul hy gi
  have mixed_anticommutator_eq_scaled_delta := (Matrix.mul_assoc _ _ _).symm.trans (mul_nonsing_inv _ u)
  have frame_residual := (Matrix.mul_assoc _ _ _).symm.trans (mul_nonsing_inv _ d.isUnit)
  have y2 : ∀ u e, (c.row u e ᵥ* (X.map (algebraMap ℂ μ.M) * (𝓔 * X.map (algebraMap ℂ μ.M))⁻¹)) ᵥ* 𝓔 = c.row u e := fun _ e => by
    rw [vecMul_vecMul, Matrix.mul_assoc, show (𝓔 * X.map (algebraMap ℂ μ.M))⁻¹ * 𝓔 = E₀.map (algebraMap ℂ μ.M) from
      (congrArg ((𝓔 * X.map (algebraMap ℂ μ.M))⁻¹ * ·) ex.symm).trans (by
      rw [← Matrix.mul_assoc 𝓔, Matrix.nonsing_inv_mul_cancel_left _ _ u]), reindex_sum_matrix]
  generalize X.map (algebraMap ℂ μ.M) * (𝓔 * X.map (algebraMap ℂ μ.M))⁻¹ = Y at split_variable_equiv mixed_anticommutator_eq_scaled_delta y2
  generalize X * (V * X)⁻¹ = Y₀ at split_variable_equiv frame_residual
  have un : ∀ {p q : complex_coordinate_condition s.N μ.M}, p ᵥ* 𝓔 = q ᵥ* 𝓔 → p = q := fun h => by
    simpa only [vecMul_vecMul, mixed_anticommutator_eq_scaled_delta, vecMul_one] using congrArg (· ᵥ* Y) h
  have exists_period_isogeny_data : ∀ {ι : Type} {p q : Matrix ι (Fin s.N) μ.M}, p * 𝓔 = q * 𝓔 → p = q := fun h => Matrix.ext fun i => congrFun (un (congrFun h i))
  obtain ⟨φ, hφ⟩ : ∃ φ, φ = ψ.comp L.subtype := ⟨_, rfl⟩
  have generated_algebra_1 : ∀ u e, ∃ ρ : complex_coordinate_condition s.N L, (φ ∘ ρ) ᵥ* 𝓔 = c.row u e := fun u e => by
    obtain ⟨l, z, g, f, li, ⟨i, symmetric_shear_conjugation⟩, h⟩ := exists_dual_tangent_expansion transcendence_basis_specialization_step hL (c.row u e ᵥ* Y) fun j =>
      ⟨(IntegralMatrixHypotheses.dot_singleton_coordinate hy (fun k => ⟨matrix_action_apply_mem r u e k, rfl⟩) fun k => split_variable_equiv k j).1, fun γ p π q => congrFun (un (p := π ∘ _) (by
        have fx := row_vec_mul_eq (c := c) (is_unit_det_action γ) q fun b => (hc b).1 ▸ lift_fixes_value transcendence_basis_specialization_step va p q (exists_coordinate_value a affine_relation_system_and b).choose_spec
        have h_loc_9037 : 𝓔.map π * (intermediate_field_of_polynomial_hypotheses (o.mat γ)).map (algebraMap ℂ μ.M) = 𝓔 := h_arg_9053 ▸ Matrix.ext fun i => congrFun (fx _ _)
        rw [y2]
        refine ((congrArg _ h_loc_9037.symm).trans (vecMul_vecMul _ _ _).symm).trans (Eq.trans (congrArg (· ᵥ* _) ?_) (fx u e))
        exact funext fun k => ((π : μ.M →+* μ.M).map_vecMul _ _ k).symm.trans (congrArg π (congrFun (y2 u e) k)))) j⟩
    have := bounded_relation_complexity_of_section_coordinate T D o m K μ ψ n a c x L transcendence_basis_specialization_step hc weierstrass_invariants_and_torsion_mem affine_relation_system_and hL _ (Option (Fin s.N)) z (fun i j => j.elim (-g i) (f i))
      (fun j => j.elim u w) (fun j => j.elim e b) li (by
        simp only [Fintype.sum_option, Option.elim, smul_add, sum_add_distrib, smul_sum, ← smul_assoc, Subring.coe_neg, map_neg,
          smul_neg, neg_smul, sum_neg_distrib, ← sum_smul]
        rw [sum_comm, neg_add_eq_zero]
        simp only [← sum_smul, ← h, mul_comm _ (∑ _, _), mul_smul, ← smul_sum]
        exact congrArg _ ((y2 u e).symm.trans (h_arg_9053 ▸ vecMul_eq_sum _ _))) i
    simp only [Fintype.sum_option, Option.elim, Subring.coe_neg, map_neg, neg_smul, neg_add_eq_zero] at this
    refine ⟨fun j => ⟨_, paired_eigenvalues_mul_eq_one transcendence_basis_specialization_step hL va _ symmetric_shear_conjugation⟩ * f i j, ?_⟩
    rw [vecMul_eq_sum, ← inv_smul_smul₀ (fun z => symmetric_shear_conjugation (z ▸ (IntegralMatrixHypotheses.exists_bounded_local_ideal_expansion hy).2) : ψ (g i) ≠ 0) (c.row u e), this, smul_sum, h_arg_9053, hφ]
    exact sum_congr rfl fun j _ => by simp [mul_smul]; rfl
  choose ρ hρ using generated_algebra_1
  obtain ⟨S, hS⟩ := e721402 (μ := μ) hy
  have nb := eventually_equivariant_domain_map_1 r
  have valuation_specialization_of_integral_generator : ∀ y, c.EquivariantDomainMap y → ∀ x, D.exi_101 y *ᵥ x = x → c.complex_coordinate_relation_1 y 1 x := fun y r x e =>
    (jacobian_matrix_identity y r x).2.1.2 fun _ _ => by rw [e, sub_self, mulVec_zero]
  have h_loc_2993 : ∀ u e i, u.length ≤ 1 → ¬(w i).length ≤ 1 → φ (ρ u e i) = 0 := fun u e i l l' => by
    classical
    have analytic_condition_on_extension := analytic_on_complex_ball.P.annihilator_estimate_of_mem ch weighted_projectors_mul_inverse hy
    have trace_projected_ad_mul_ad : ∀ u e i, u.length ≤ 1 → c.row u e ⬝ᵥ (S * ((analytic_on_complex_ball.P.E D (o.pr x))⁻¹ * D.exi_101 (o.pr x) * Y₀).map (algebraMap ℂ μ.M))ᵀ i = 0 :=
      fun u e i l => eq_of_common_integral_witnesses hy (nb.mono fun y r => ⟨_, IntegralMatrixHypotheses.dot_singleton_coordinate r.1 (fun k => ⟨matrix_action_apply_mem r u e k, rfl⟩) fun k =>
        (hS y r.1).mul r.1 (.const r.1 _) k i, (congrArg (IntegralMatrixHypotheses μ y 0) (valuation_specialization_of_integral_generator y r _ (funext fun k => congrFun (congrFun (show D.exi_101 y *
          (analytic_on_complex_ball.P.E D y * ((analytic_on_complex_ball.P.E D (o.pr x))⁻¹ * D.exi_101 (o.pr x) * Y₀)) = analytic_on_complex_ball.P.E D y * ((analytic_on_complex_ball.P.E D (o.pr x))⁻¹ * D.exi_101 (o.pr x) * Y₀) by
            rw [← analytic_condition_on_extension.b, Matrix.mul_assoc (D.exi_101 D.y₀), ← Matrix.mul_assoc (analytic_on_complex_ball.P.E D y), ← Matrix.mul_assoc (D.exi_101 y),
              (analytic_on_complex_ball.P.annihilator_estimate_of_mem ch weighted_projectors_mul_inverse r.1).a]) k) i) u e l)).mpr (IntegralMatrixHypotheses.exists_bounded_local_ideal_expansion r.1)⟩)
    have h_mem_2425 := e0.mul hy ((hS _ hy).mul hy (.const hy ((analytic_on_complex_ball.P.E D (o.pr x))⁻¹ * D.exi_101 (o.pr x) * Y₀)))
    rw [Matrix.mul_assoc _⁻¹, Matrix.mul_nonsing_inv_cancel_left _ _ analytic_condition_on_extension.u, ← Matrix.mul_assoc _⁻¹] at h_mem_2425
    generalize S * ((analytic_on_complex_ball.P.E D (o.pr x))⁻¹ * D.exi_101 (o.pr x) * Y₀).map (algebraMap ℂ μ.M) = H at trace_projected_ad_mul_ad h_mem_2425
    have q : is_complex_matrix_lift μ (o.pr x) (of fun j i => if (w i).length ≤ 1 then (1 : transform_compatible s.N μ.M) j i else (𝓔 * H) j i) 1 := fun j i => by
      rw [of_apply]
      split_ifs with t
      · exact is_complex_matrix_lift.tendsto_of_flat_valuation_transfer hy j i
      have := (jacobian_matrix_identity _ r (Y₀ᵀ i)).2.1.1 (v2 _ fun j p => (congrFun (congrFun (hV ▸ frame_residual :) j) i).trans (one_apply_ne fun e => t (e ▸ p)))
      have := (integral_matrix_fold r (w j) (b j) _).2.symm.trans ((congrArg _ ((coefficient_linear_combination c _ _ _).symm.trans (eventually_eq_of_equal_invariants _ this _ _))).trans (IntegralMatrixHypotheses.exists_bounded_local_ideal_expansion hy).2)
      rw [dotProduct_sub, sub_eq_zero] at this
      rw [← frame_residual]
      subst hV
      exact (congrArg (IntegralMatrixHypotheses μ _ _) this).mpr (h_mem_2425 j i)
    have := congrFun (eq_zero_of_vecMul_eq_zero (q.exi_104 hy (by simp)).1.ne_zero
      (v := fun j => if (w j).length ≤ 1 then 0 else φ (ρ u e j)) (funext fun i => by
        by_cases t : (w i).length ≤ 1
        · simp [vecMul, dotProduct, t, one_apply]
        · refine Eq.trans ?_ ((congrFun (vecMul_vecMul (φ ∘ ρ u e) 𝓔 H) i).symm.trans
            (hρ u e ▸ trace_projected_ad_mul_ad u e i l))
          simp only [vecMul, dotProduct, of_apply, if_neg t]
          refine sum_congr rfl fun j _ => ?_
          split_ifs with t'
          · rw [zero_mul, show (𝓔 * H) j i = 0 from h_arg_9053 ▸ trace_projected_ad_mul_ad _ _ i t', mul_zero]
          · rfl)) i
    rwa [if_neg l'] at this
  have η : ∀ u e, u.length ≤ 1 → c.row u e ⬝ᵥ S *ᵥ (algebraMap ℂ μ.M ∘ (-I • block_mem_lie_algebra_iff D.y₀)) = if u = [e] then -1 else 0 := fun u e l =>
    eq_of_common_integral_witnesses hy (nb.mono fun y r => ⟨_, IntegralMatrixHypotheses.dot_singleton_coordinate r.1 (fun k => ⟨matrix_action_apply_mem r u e k, rfl⟩) fun k =>
      IntegralMatrixHypotheses.dot_singleton_coordinate r.1 (hS y r.1 k) fun j => IntegralMatrixHypotheses.const r.1 _, by
        have t := valuation_specialization_of_integral_generator y r _ (analytic_on_complex_ball.P.exists_chart_for_parameter_fiber ch weighted_projectors_mul_inverse r.1).2.1.2 u e l
        rw [dotProduct_sub, sub_eq_zero] at t
        change IntegralMatrixHypotheses μ y _ ((μ.val y ∘ c.row u e) ⬝ᵥ analytic_on_complex_ball.P.E D y *ᵥ (-I • block_mem_lie_algebra_iff D.y₀))
        rw [mulVec_smul, dotProduct_smul, ← t]
        match u, l with
        | [], _ =>
          rw [(jacobian_matrix_identity y r _).1.2 (by simp [holds_after_finite_extension.NaturalScalarFamilyCondition.pm_mul_vec_apply, show D.complex_structure_intertwine y *ᵥ block_mem_lie_algebra_iff y = 0 from funext fun k =>
            CharZero.eq_neg_self_iff.1 (congrFun (ad_mul_vec_eq_neg_swap (block_mem_lie_algebra_iff y) (block_mem_lie_algebra_iff y)) k)]) [] e le_rfl]
          simpa using IntegralMatrixHypotheses.exists_bounded_local_ideal_expansion r.1
        | [i], _ =>
          rw [((tendsto_diagonal_of_uniform D K μ n c).2 y r).2]
          by_cases t : i = e
          · simpa [t] using (IntegralMatrixHypotheses.tendsto_of_flat_valuation_transfer r.1).exi_106 r.1
          · simpa [t] using IntegralMatrixHypotheses.exists_bounded_local_ideal_expansion r.1⟩)
  obtain ⟨h, hh⟩ : ∃ h : complex_coordinate_condition s.N L, ∀ u e, u.length ≤ 1 → (φ ∘ ρ u e) ⬝ᵥ (φ ∘ h) = if u = [e] then -1 else 0 :=
    ⟨fun i => if w i = [b i] then -1 else 0, fun u e l => by
      rw [← η u e l, ← hρ, ← dotProduct_mulVec]
      refine sum_congr rfl fun i _ => ?_
      by_cases t : (w i).length ≤ 1
      · exact congrArg _ ((apply_ite φ _ _ _).trans (by rw [map_neg, map_one, map_zero, ← η _ _ t, h_arg_9053]; rfl))
      · simp [h_loc_2993 u e i l t]⟩
  have st : ∀ i (f : L), a.d i f ∈ L := fun i f => (hL _).2 ((((va T).2.2 m n).2 a).2 x affine_relation_system_and i _ _ ((hL _).1 f.2).choose_spec)
  let inst_normalized_inverse_data_linear : Fin n → Derivation ℤ L L := fun i => .mk' (AddMonoidHom.mk' (fun f : L => (⟨_, st i f⟩ : L)) fun f g =>
    Subtype.ext (map_add (a.d i) f.1 g.1)).toIntLinearMap fun f g => by ext; exact (a.d i).leibniz f.1 g.1
  have h_diff_13 : ∀ i f, φ (inst_normalized_inverse_data_linear i f) = c.δ i (φ f) := fun i f => hφ ▸ (hc i).2 f
  let δ := fun i => (c.δ i).restrictScalars ℤ
  let Γ := fun i => of fun j => ρ (i :: w j) (b j)
  have deriv_adjoint_exponential : ∀ i, 𝓔.map (δ i) = (Γ i).map φ * 𝓔 := fun i => Matrix.ext fun j k =>
    (congrArg (fun M => c.δ i (M j k)) h_arg_9053).trans (congrFun (hρ (i :: w j) (b j)) k).symm
  have exists_integral_commutator_expansion : ∀ u e, ∃ t : transform_compatible s.N L, (of fun p q => c.row u e ⬝ᵥ (algebraMap ℂ μ.M ∘ (ad D.L ℂ (Pi.single p 1) *ᵥ Pi.single q 1))) =
      𝓔ᵀ * (t.map φ * 𝓔) := fun u e => by
    induction u with
    | nil =>
      refine ⟨(of fun i => ρ [i] e)ᵀ * of (ρ []) - (of (ρ []))ᵀ * of fun i => ρ [i] e, ?_⟩
      have a1 : (of fun i => ρ [i] e).map φ * 𝓔 = of fun i => c.row [i] e := Matrix.ext fun i => congrFun (hρ _ _)
      have a0 : (of (ρ [])).map φ * 𝓔 = of (c.row []) := Matrix.ext fun i => congrFun (hρ _ _)
      simp only [Matrix.map_sub _ (map_sub φ), Matrix.map_mul, transpose_map, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc,
        a0, a1, ← Matrix.mul_assoc 𝓔ᵀ, ← transpose_mul]
      ext p q
      have := μ.exists_integral_commutator_expansion (Pi.single p 1) (Pi.single q 1) (c.t e)
      rw [c.ch, c.ch (Pi.single q 1) (μ.ξ _ _)] at this
      simp only [of_apply, coefficient_linear_combination, Matrix.sub_apply, mul_apply, transpose_apply, WeightedAutomorphyFactor.row, List.foldr, mul_comm (c.δ _ _)]
      linear_combination this
    | cons i u ih =>
      obtain ⟨t, ht⟩ := ih
      refine ⟨(Γ i)ᵀ * t + (t.map (inst_normalized_inverse_data_linear i) + t * Γ i), ?_⟩
      have := congrArg (·.map (δ i)) ht
      simp only [auxiliary_minor_mul, transpose_map, deriv_adjoint_exponential] at this
      simp only [Matrix.map_add _ (map_add φ), Matrix.map_mul, transpose_map, Matrix.add_mul, Matrix.mul_add 𝓔ᵀ (_ * _ * _),
        show (t.map (inst_normalized_inverse_data_linear i)).map φ = (t.map φ).map (δ i) from Matrix.ext fun _ _ => h_diff_13 _ _]
      refine Eq.trans (Matrix.ext fun p q => by simp only [of_apply, map_apply, coefficient_linear_combination]; rfl) (this.trans ?_)
      simp only [transpose_mul, Matrix.mul_assoc]
  choose t ht using fun i => exists_integral_commutator_expansion (w i) (b i)
  let P : BoundedMatrixComparison L s.N n := ⟨fun b => ⟨_, (hL _).2 (exists_coordinate_value a affine_relation_system_and b)⟩, inst_normalized_inverse_data_linear, fun j => of fun i => t i j, h, Γ, of (ρ []), 0⟩
  have lm : ∀ z, 𝓔 * ad D.L μ.M z = P.ad φ (𝓔 *ᵥ z) * 𝓔 := intertwine_matrix_combination fun p => Matrix.ext fun i q => by
    refine Eq.trans ?_ ((congrFun (congrFun (ht i) p) q).trans ?_)
    · rw [h_arg_9053]
      change ∑ k, c.row (w i) (b i) k * _ = ∑ k, c.row (w i) (b i) k * _
      simp [ad, Pi.single_apply]
    · simp only [mul_apply, matrix_relation_combine, Matrix.sum_apply, sum_mul, mul_sum, mulVec_single_one]
      exact sum_comm.trans (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm)
  have re : Real c P φ 𝓔 := ⟨fun i => ⟨hφ ▸ (hc i).1, h_diff_13 i, hρ [] i, deriv_adjoint_exponential i⟩, rank_eq_rows_of_right_inverse mixed_anticommutator_eq_scaled_delta, lm⟩
  have h_loc_10028 : ∀ u e, φ ∘ P.exists_glued_residue_data u e = φ ∘ ρ u e := fun u e => un ((residue_vector_mul_eq_row re u e).trans (hρ u e).symm)
  have inj : Function.Injective φ := hφ ▸ ψ.injective.comp Subtype.val_injective
  have one : ∀ i, φ ∘ P.exists_glued_residue_data (w i) (b i) = Pi.single i 1 := fun i => un (by rw [residue_vector_mul_eq_row re, single_one_vecMul, h_arg_9053]; rfl)
  let P' : BoundedMatrixComparison μ.M s.N n := ⟨c.t, δ, fun i => (P.c i).map φ, φ ∘ h, fun i => (Γ i).map φ, P.l.map φ, 0⟩
  have up : P.bounded_lattice_pairs_of_mem φ ∅ P' := ⟨rfl, rfl, fun _ => rfl, by simp, fun i => ⟨(re.co i).1.symm, rfl, fun f => (h_diff_13 i f).symm⟩⟩
  refine ⟨P, 𝓔, affine_relations_of_mem_span up inj ⟨fun i j => ⟨c.dt i j, coordinate_derivations_commute_3 c i j⟩, lie_of_surjective_intertwiner mixed_anticommutator_eq_scaled_delta lm, ?_, fun i j => exists_period_isogeny_data ?_, fun i j => exists_period_isogeny_data ?_,
    fun i e => by rw [← map_glued_data up, h_loc_10028]; simpa using hh [i] e le_rfl, eq_top_iff.2 fun v _ => pi_eq_sum_univ' v ▸ sum_mem fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, _, (one i).symm.trans (map_glued_data up _ _)⟩)⟩ fun i => Submodule.subset_span
        ⟨_, _, funext fun k => inj (Eq.trans (by simp [Pi.single_apply, apply_ite φ]) (congrFun (one i) k).symm)⟩,
    fun _ => ⟨rfl, fun _ => rfl⟩, hφ ▸ re⟩
  · have z : ∀ u e, c.row u e ⬝ᵥ Y *ᵥ (φ ∘ h) = (φ ∘ ρ u e) ⬝ᵥ (φ ∘ h) := fun u e => by
      rw [← hρ, ← dotProduct_mulVec, mulVec_mulVec, mixed_anticommutator_eq_scaled_delta, one_mulVec]
    obtain ⟨g1, g2, -⟩ := bounded_algebraic_integer_of_matrix_bounds c weighted_projectors_mul_inverse tendsto_diagonal_of_uniform (ζ := Y *ᵥ (φ ∘ h)) (fun e => by rw [z]; simpa using hh [] e zero_le_one)
      fun i e => by rw [z]; simpa using hh [i] e le_rfl
    have e : matrix_relation_combine P'.c P'.h * 𝓔 = 𝓔 * ad D.L μ.M (Y *ᵥ (φ ∘ h)) := by rw [lm, mulVec_mulVec, mixed_anticommutator_eq_scaled_delta, one_mulVec]; rfl
    refine ⟨exists_period_isogeny_data ?_, exists_period_isogeny_data (Matrix.ext fun i => congrFun ?_)⟩
    · rw [pow_three, Matrix.mul_assoc, Matrix.mul_assoc, e, ← Matrix.mul_assoc _ 𝓔, e, Matrix.mul_assoc 𝓔, ← Matrix.mul_assoc _ 𝓔, e,
        Matrix.mul_assoc, ← pow_three, h_arg_9053]
      exact Matrix.ext fun i => congrFun (g1 _ _)
    · rw [Matrix.mul_assoc, e, Matrix.neg_mul]
      exact (vecMul_vecMul _ _ _).symm.trans (((congrArg (· ᵥ* _) (hρ [] i)).trans (g2 i)).trans (congrArg _ (hρ [] i).symm))
  · have e : ∀ p, P'.Γ i * matrix_relation_combine P'.c (𝓔 *ᵥ Pi.single p 1) - matrix_relation_combine P'.c (𝓔 *ᵥ Pi.single p 1) * P'.Γ i = matrix_relation_combine (fun j => (P'.c j).map (δ i))
        (𝓔 *ᵥ Pi.single p 1) + matrix_relation_combine P'.c (P'.Γ i *ᵥ 𝓔 *ᵥ Pi.single p 1) := fun p => exists_period_isogeny_data (by
      have := congrArg (·.map (δ i)) (lm (Pi.single p 1))
      simp only [auxiliary_minor_mul, map_ad_derivation_1, BoundedMatrixComparison.ad, matrix_relation_combine, derivation_sum_smul_matrix, deriv_adjoint_exponential] at this
      rw [show δ i ∘ Pi.single p (1 : μ.M) = 0 from funext fun k => by simp [Pi.single_apply, apply_ite (δ i)], ad_zero_2,
        Matrix.mul_zero, add_zero, Matrix.mul_assoc, lm, ← Matrix.mul_assoc, ← Matrix.mul_assoc] at this
      rw [Matrix.sub_mul, sub_eq_iff_eq_add, add_comm (matrix_relation_combine _ _), mulVec_mulVec, ← deriv_adjoint_exponential, mulVec_single_one (𝓔.map _)]
      simp only [mulVec_single_one] at this ⊢
      exact this)
    have f : ∀ z, P'.Γ i * matrix_relation_combine P'.c (𝓔 *ᵥ z) - matrix_relation_combine P'.c (𝓔 *ᵥ z) * P'.Γ i =
        matrix_relation_combine (fun j => (P'.c j).map (δ i)) (𝓔 *ᵥ z) + matrix_relation_combine P'.c (P'.Γ i *ᵥ 𝓔 *ᵥ z) := fun z => by
      rw [pi_eq_sum_univ' z]
      simp only [matrix_relation_combine_eq, mulVec_sum, mulVec_smul, map_sum, map_smul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul,
        Matrix.smul_mul, ← sum_sub_distrib, ← sum_add_distrib, ← smul_sub, ← smul_add]
      exact sum_congr rfl fun p _ => congrArg _ (e p)
    have := f (Y *ᵥ Pi.single j 1)
    rw [mulVec_mulVec, mixed_anticommutator_eq_scaled_delta, one_mulVec, matrix_combination_single, matrix_combination_single, mulVec_single_one] at this
    exact congrArg (· * 𝓔) this
  · have e : (𝓔.map (δ j)).map (δ i) = (𝓔.map (δ i)).map (δ j) := Matrix.ext fun _ _ => coordinate_derivations_commute_3 c i j _
    simp only [deriv_adjoint_exponential, auxiliary_minor_mul, ← Matrix.mul_assoc] at e
    rw [Matrix.sub_mul, Matrix.sub_mul, sub_eq_sub_iff_add_eq_add]
    exact e.trans (add_comm _ _)

end finite_scale_index.valuation_matrix_subring.P
