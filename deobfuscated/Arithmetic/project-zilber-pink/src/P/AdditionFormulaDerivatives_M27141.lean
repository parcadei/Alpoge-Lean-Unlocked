import P.PeriodLatticeTransform_M23627
import P.MemOfCoordinateExtension_M95504
import P.ScaledMulMemFiltration_M32929
import P.LinearFactorPowDvdOfWeightGap_M69060

set_option autoImplicit false
noncomputable section
namespace finite_scale_index
open Matrix Complex MvPolynomial
open SiegelGeometry (HomogeneousEliminationData ThresholdIndexedPath complex_family_growth exists_uniform_residue_bound ex)
namespace GroupActions
open finite_scale_index.finite_family_element Filter Topology
variable {D : IsHypersurfacePresentation} {x y : complex_coordinate_condition D.n ℝ} {ξ v : complex_coordinate_condition D.n ℂ} {a : ℂ}

theorem quadratic_action_on_eigenvector (h : DifferentialHeightData y a v) : D.exi_101 y *ᵥ v = -((2 : ℂ)⁻¹ * (I * a + a * a)) • v := by
  rw [IsHypersurfacePresentation.exi_101, neg_mulVec, smul_mulVec, add_mulVec, smul_mulVec, sq, ← mulVec_mulVec, h, mulVec_smul, h]
  module
theorem projection_eq_self_of_eigenvector (h : DifferentialHeightData y I v) : D.exi_101 y *ᵥ v = v := by
  rw [quadratic_action_on_eigenvector h, I_mul_I]; module
theorem differential_height_of_fixed_vector (hy : y ∈ D.X) (h : D.pm y *ᵥ ξ = ξ) : DifferentialHeightData y (-I) ξ := h ▸ projection_mem_negative_imaginary_eigenspace hy ξ
theorem quadratic_exp_projection_components (h : DifferentialHeightData y (-I) ξ) (wed_100 : DifferentialHeightData y I v) : D.exi_101 y *ᵥ D.e2 ξ *ᵥ v = v ∧
    (1 - D.exi_101 y - D.pm y) *ᵥ D.e2 ξ *ᵥ v = ad D.L ℂ ξ *ᵥ v := by
  have h1 := h.exists_integral_commutator_expansion wed_100
  have h2 := h.exists_integral_commutator_expansion h1
  have e : D.exi_101 y + D.pm y = -(D.complex_structure_intertwine y * D.complex_structure_intertwine y) := by rw [IsHypersurfacePresentation.exi_101, IsHypersurfacePresentation.pm, sq]; module
  rw [neg_add_cancel] at h1 h2
  rw [add_zero] at h2
  constructor
  · rw [quadratic_exp_mul_vec, mulVec_add, mulVec_add, mulVec_smul, projection_eq_self_of_eigenvector wed_100, quadratic_action_on_eigenvector h1, quadratic_action_on_eigenvector h2]; simp
  · rw [sub_sub, e, sub_neg_eq_add, add_mulVec, one_mulVec, ← mulVec_mulVec, quadratic_exp_mul_vec]
    unfold DifferentialHeightData at wed_100 h1 h2
    simp only [mulVec_add, mulVec_smul, wed_100, h1, h2, smul_smul, mul_assoc, neg_mul_neg, I_mul_I, zero_smul, mulVec_zero]
    module
theorem inj (hy : y ∈ D.X) (h : D.pm y *ᵥ ξ = ξ) (z : ∀ v, DifferentialHeightData y I v → ad D.L ℂ ξ *ᵥ v = 0) : ξ = 0 := by
  have w := differential_height_of_fixed_vector hy h
  refine eq_zero_of_mulVec_eq_zero (L.killing_det_ne_zero (R := ℂ) D.mem) (dotProduct_eq_zero _ fun u => ?_)
  have k : ∀ u, (D.complex_structure_intertwine y *ᵥ u) ⬝ᵥ scaled_mul_mem_filtration D.L ℂ *ᵥ ξ = I * (u ⬝ᵥ scaled_mul_mem_filtration D.L ℂ *ᵥ ξ) := fun u => by
    rw [IsHypersurfacePresentation.complex_structure_intertwine, L.ad_skew_adjoint, show ad D.L ℂ (block_mem_lie_algebra_iff y) *ᵥ ξ = -I • ξ from w, mulVec_smul, dotProduct_smul]; simp
  have a1 : (D.exi_101 y *ᵥ u) ⬝ᵥ scaled_mul_mem_filtration D.L ℂ *ᵥ ξ = u ⬝ᵥ scaled_mul_mem_filtration D.L ℂ *ᵥ ξ := by
    rw [IsHypersurfacePresentation.exi_101, neg_mulVec, smul_mulVec, add_mulVec, smul_mulVec, sq, ← mulVec_mulVec, neg_dotProduct, smul_dotProduct,
      add_dotProduct, smul_dotProduct, k (D.complex_structure_intertwine y *ᵥ u), k u]
    simp only [smul_eq_mul]
    linear_combination (-(u ⬝ᵥ scaled_mul_mem_filtration D.L ℂ *ᵥ ξ)) * I_mul_I
  have a2 := k (D.exi_101 y *ᵥ u)
  rw [a1, IsHypersurfacePresentation.complex_structure_intertwine, L.ad_mul_vec_eq_neg_swap, neg_dotProduct, L.ad_skew_adjoint, neg_neg, L.ad_mul_vec_eq_neg_swap, z _ (differential_height_matrix_apply hy u), neg_zero, mulVec_zero,
    dotProduct_zero] at a2
  rw [dotProduct_comm]
  exact (mul_eq_zero.1 a2.symm).resolve_left I_ne_zero
theorem addition_formula_derivatives (weighted_projectors_mul_inverse : N.zilber_pink_height_bound_13) (hx : x ∈ D.X) (h : D.pm x *ᵥ ξ = ξ) (t : D.PeriodUniformization ξ x y) :
    (∀ v, DifferentialHeightData x I v → DifferentialHeightData y I (D.e2 ξ *ᵥ v)) ∧ ∀ u, DifferentialHeightData y I u → DifferentialHeightData x I (D.e2 (-ξ) *ᵥ u) := by
  have w := differential_height_of_fixed_vector hx h
  have ww : DifferentialHeightData y I (block_mem_lie_algebra_iff y - D.e2 ξ *ᵥ block_mem_lie_algebra_iff x) := t.2 ▸ differential_height_matrix_apply t.1 _
  have c : D.e2 ξ * D.complex_structure_intertwine x = (D.complex_structure_intertwine y - ad D.L ℂ (block_mem_lie_algebra_iff y - D.e2 ξ *ᵥ block_mem_lie_algebra_iff x)) * D.e2 ξ := by
    rw [ad_sub_1, IsHypersurfacePresentation.complex_structure_intertwine, IsHypersurfacePresentation.complex_structure_intertwine, sub_sub_cancel]
    exact ((weighted_projectors_mul_inverse D).1 ξ (((weighted_projectors_mul_inverse D).2.2 x hx).2.1 ξ h)).2 _
  refine ⟨fun v wed_100 => ?_, fun u hu => ?_⟩
  · refine holds_after_finite_extension.NaturalScalarFamilyCondition.shifted_commutator_sandwich_eq_zero (E := (D.complex_structure_intertwine y).mulVecLin) (W := (ad D.L ℂ (block_mem_lie_algebra_iff y - D.e2 ξ *ᵥ block_mem_lie_algebra_iff x)).mulVecLin) I_mul_I
      (fun u => ?_) (fun u => ?_) ?_ <;> simp only [mulVecLin_apply]
    · rw [mulVec_mulVec, mulVec_mulVec, mul_assoc, mem_of_coordinate_extension t.1, neg_mulVec]
    · rw [mulVec_mulVec, ww.shift, add_mulVec, smul_mulVec, mulVec_mulVec]
    · rw [← mulVec_smul, ← show D.complex_structure_intertwine x *ᵥ v = I • v from wed_100, mulVec_mulVec v (D.e2 ξ), c, ← mulVec_mulVec, sub_mulVec,
        sub_sub_cancel]
  · have z := DifferentialHeightData.exists_bounded_local_ideal_expansion t.1 2 (ww.exists_integral_commutator_expansion hu) (by push_cast; ring) (by norm_num)
    have : D.complex_structure_intertwine x * D.e2 (-ξ) = D.e2 (-ξ) * (D.complex_structure_intertwine y - ad D.L ℂ (block_mem_lie_algebra_iff y - D.e2 ξ *ᵥ block_mem_lie_algebra_iff x)) := by
      rw [← one_mul (D.complex_structure_intertwine x), ← (e_neg_mul_of_eigenvector hx w).1, mul_assoc _ (D.e2 ξ), c, mul_assoc, mul_assoc, (e_neg_mul_of_eigenvector hx w).2, mul_one]
    rw [DifferentialHeightData, mulVec_mulVec, this, ← mulVec_mulVec, sub_mulVec, z, sub_zero, hu, mulVec_smul]
theorem differential_height_mul_vec {Q : transform_compatible D.n ℂ} (hy : y ∈ D.X) (h : (1 - D.exi_101 y) * Q = 0) (u : complex_coordinate_condition D.n ℂ) : DifferentialHeightData y I (Q *ᵥ u) := by
  rw [sub_mul, one_mul, sub_eq_zero] at h
  rw [h, ← mulVec_mulVec]; exact differential_height_matrix_apply hy _
theorem analytic_at_matrix_entry {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : E → complex_coordinate_condition D.n ℂ} {p : E} (h : AnalyticAt ℂ f p)
    (i j : Fin D.n) : AnalyticAt ℂ (fun q => D.e2 (f q) i j) p := by
  have k : ∀ i j, AnalyticAt ℂ (fun q => ad D.L ℂ (f q) i j) p := fun i j => by
    simp only [ad, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    exact Finset.analyticAt_fun_sum _ fun l _ => (analyticAt_pi_iff.1 h l).mul analyticAt_const
  simp only [IsHypersurfacePresentation.e2, sq, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul]
  exact (analyticAt_const.add (k i j)).add (analyticAt_const.mul (Finset.analyticAt_fun_sum _ fun l _ => (k i l).mul (k l j)))
theorem base_point_mem (D : IsHypersurfacePresentation) : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
theorem analytic_at_matrix_transform (ch : N.analytic_matrix_condition_17) (weighted_projectors_mul_inverse : N.zilber_pink_height_bound_13) (permuted_coordinate_valuation_gap : N.theta_locus_cardinality_criterion) (c : holds_after_finite_extension.HomogeneousConePresentation D) (hx : x ∈ D.X) {v : Fin c.N → ℂ} (wed_100 : v ∈ c.Ω) :
    AnalyticAt ℂ (fun v => D.co x (c.pt v)) v := by
  have h0 := base_point_mem D
  have pm : ∀ u, D.pm D.y₀ *ᵥ c.B *ᵥ u = c.B *ᵥ u := fun u => by rw [mulVec_mulVec, c.op.2.2.2.2]
  have is_term_eval_section : ∀ u, N.ProductFieldAutomorphism D (D.e2 (c.B *ᵥ u)) := fun u => (weighted_projectors_mul_inverse D).1 _ (((weighted_projectors_mul_inverse D).2.2 _ h0).2.1 _ (pm u))
  have tr : ∀ u ∈ c.Ω, N.real_pair_transform_condition D (D.e2 (c.B *ᵥ u)) D.y₀ (c.pt u) := fun u h => by
    have := ((((ch D).1 _ h0).2 _ (c.bij.1 u h).1).2.1)
    rwa [← (c.bij.2 _ (c.bij.1 u h).1).2.2, (c.bij.1 u h).2] at this
  obtain ⟨Φ, a, -, e⟩ := permuted_coordinate_valuation_gap D x hx _ (c.bij.1 v wed_100).1
  have g : AnalyticAt ℂ (fun u i j => D.e2 (c.B *ᵥ (u - v)) i j) v := analyticAt_pi_iff.2 fun i => analyticAt_pi_iff.2 fun j =>
    analytic_at_matrix_entry (((LinearMap.toContinuousLinearMap c.B.mulVecLin).analyticAt _).comp (analyticAt_id.sub analyticAt_const)) i j
  have g1 : (fun i j => D.e2 (c.B *ᵥ (v - v)) i j) = (1 : transform_compatible D.n ℂ) := by
    rw [sub_self, mulVec_zero, IsHypersurfacePresentation.e2, eq_zero_of_ad_eq_zero]; simp
  have matrix_reduction_of_auxiliary_bounds := g.continuousAt.tendsto
  rw [g1] at matrix_reduction_of_auxiliary_bounds
  refine (a.comp_of_eq g g1).congr ?_
  filter_upwards [matrix_reduction_of_auxiliary_bounds.eventually (e _ univ_mem), c.op.1.mem_nhds wed_100] with u h hu
  obtain ⟨z, -, t, r⟩ := h (is_term_eval_section _)
  have t' := ((((weighted_projectors_mul_inverse D).2.2 _ h0).2.2.2 _ _ (is_term_eval_section v) (tr v wed_100)).2.1 _ z (is_term_eval_section (u - v))).1 t
  rw [← exponential_add_of_fixed h0 (differential_height_of_fixed_vector h0 (pm _)) (differential_height_of_fixed_vector h0 (pm _)), ← mulVec_add, sub_add_cancel] at t'
  rw [← (((weighted_projectors_mul_inverse D).2.2 _ h0).2.2.2 _ _ (is_term_eval_section u) (tr u hu)).1 z t']
  exact r.symm

theorem invariant_forms_comparison (count_le_succ_height_mul_pi : F.lie_trace_nondegeneracy) (ch : N.analytic_matrix_condition_17) (weighted_projectors_mul_inverse : N.zilber_pink_height_bound_13) (permuted_coordinate_valuation_gap : N.theta_locus_cardinality_criterion) : G.compatible_threshold_extension_criterion := by
  intro D c U x o
  obtain ⟨-, -, -, -, -, li, fr, -⟩ := count_le_succ_height_mul_pi D U x o
  have b := Module.finBasisOfFinrankEq ℂ _ fr
  obtain ⟨π, hπ⟩ := (D.slice U x).subtype.exists_leftInverse_of_injective (Submodule.ker_subtype _)
  have pm : ∀ s : D.slice U x, D.pm x *ᵥ s.1 = s.1 := fun s => by
    obtain ⟨u, hu⟩ := s.2.2
    have w : DifferentialHeightData x (-I) s.1 := hu ▸ projection_mem_negative_imaginary_eigenspace o.1 u
    rw [IsHypersurfacePresentation.pm, smul_mulVec, sub_mulVec, smul_mulVec, sq, ← mulVec_mulVec, w, mulVec_smul, w, smul_smul, smul_smul,
      neg_mul_neg, mul_neg, I_mul_I]
    module
  let q : Option (Fin (D.dyadic_quadratic_valuation_bound U x)) × Option (Fin (D.dyadic_quadratic_valuation_bound U x)) → transform_compatible D.n ℂ := fun a => a.1.elim (a.2.elim (D.exi_101 x) fun _ => 0)
    fun i => a.2.elim (ad D.L ℂ (b i) * D.exi_101 x) fun j => (2 : ℂ)⁻¹ • (ad D.L ℂ (b i) * ad D.L ℂ (b j) * D.exi_101 x)
  have eq : ∀ z, G.period_lattice_transform q z = D.e2 (b.equivFun.symm z).1 * D.exi_101 x := fun z => by
    rw [Module.Basis.equivFun_symm_apply, Submodule.coe_sum, IsHypersurfacePresentation.e2, L.ad_sum_1, sq, Finset.sum_mul_sum]
    simp only [G.period_lattice_transform, q, Fintype.sum_prod_type, Fintype.sum_option, Option.elim, one_mul, mul_one, one_smul, smul_zero,
      Finset.sum_const_zero, add_zero, Finset.sum_add_distrib, Submodule.coe_smul, ad_smul_of_comm_ring, smul_mul_smul_comm, add_mul,
      Finset.sum_mul, Finset.smul_sum, add_assoc]
    simp only [smul_mul_assoc, smul_smul, mul_comm (2 : ℂ)⁻¹, zero_add]
  refine ⟨q, fun v => b.equivFun (π (D.co x (c.pt v))), fun v => D.e2 (-D.co x (c.pt v)), fun y hy z h => ?_,
    fun v wed_100 => ⟨((LinearMap.toContinuousLinearMap (b.equivFun.toLinearMap ∘ₗ π)).analyticAt _).comp (analytic_at_matrix_transform ch weighted_projectors_mul_inverse permuted_coordinate_valuation_gap c o.1 wed_100),
      analytic_at_matrix_entry (analytic_at_matrix_transform ch weighted_projectors_mul_inverse permuted_coordinate_valuation_gap c o.1 wed_100).neg, fun h => ?_⟩⟩
  · obtain ⟨p, t, -⟩ := ((ch D).1 x o.1).2 y hy
    rw [eq] at h
    generalize b.equivFun.symm z = s at h
    have p2 : D.pm x *ᵥ (-D.co x y + s.1) = -D.co x y + s.1 := by rw [mulVec_add, mulVec_neg, p, pm]
    have := inj o.1 p2 fun v wed_100 => by
      have k := (addition_formula_derivatives weighted_projectors_mul_inverse o.1 p t).2 _ (differential_height_mul_vec hy h.1 v)
      rw [← mulVec_mulVec, projection_eq_self_of_eigenvector wed_100, mulVec_mulVec, ← exponential_add_of_fixed o.1 (differential_height_of_fixed_vector o.1 p).exi_106 (differential_height_of_fixed_vector o.1 (pm s))] at k
      rw [← (quadratic_exp_projection_components (differential_height_of_fixed_vector o.1 p2) wed_100).2, sub_mulVec, sub_mulVec, one_mulVec, projection_eq_self_of_eigenvector k, k.pm rfl, sub_self, sub_zero]
    rw [li y hy, neg_add_eq_zero.1 this]; exact s.2
  · have hy := h.1
    obtain ⟨p, t, -⟩ := ((ch D).1 x o.1).2 _ hy
    have e : (π (D.co x (c.pt v))).1 = D.co x (c.pt v) :=
      congrArg Subtype.val (LinearMap.congr_fun hπ ⟨_, (li _ hy).1 h⟩)
    rw [eq, LinearEquiv.symm_apply_apply, e]
    refine ⟨ext_iff_mulVec.2 fun u => ?_, ext_iff_mulVec.2 fun u => ?_⟩
    · rw [← mulVec_mulVec, ← mulVec_mulVec, sub_mulVec, one_mulVec, projection_eq_self_of_eigenvector ((addition_formula_derivatives weighted_projectors_mul_inverse o.1 p t).1 _ (differential_height_matrix_apply o.1 u)), sub_self,
        zero_mulVec]
    · rw [← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, projection_eq_self_of_eigenvector ((addition_formula_derivatives weighted_projectors_mul_inverse o.1 p t).2 _ (differential_height_matrix_apply hy u)), mulVec_mulVec,
        (e_neg_mul_of_eigenvector o.1 (differential_height_of_fixed_vector o.1 p)).2, one_mulVec]

theorem exists_polynomial_eval_add_const {n : ℕ} (f : transform_compatible n ℂ →ₗ[ℂ] ℂ) (a : ℂ) : ∃ p : MvPolynomial (Fin n × Fin n) ℂ,
    ∀ Q : transform_compatible n ℂ, eval (fun r => Q r.1 r.2) p = f Q + a :=
  ⟨∑ r, MvPolynomial.X r * C (f (Matrix.single r.1 r.2 1)) + C a, fun Q => by
    conv_rhs => rw [Matrix.matrix_eq_sum_single Q]
    simp only [map_add, map_sum, map_mul, eval_X, eval_C, Fintype.sum_prod_type]
    congr 1
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [← smul_eq_mul, ← map_smul, Matrix.smul_single, smul_eq_mul, mul_one]⟩
theorem metric_condition_of_weighted_projectors (tb : SiegelGeometry.extension_elimination_condition) (ch : N.analytic_matrix_condition_17) (weighted_projectors_mul_inverse : N.zilber_pink_height_bound_13) : G.analytic_polynomial_hypothesis := by
  intro D y Q a ar ho cl rk
  have h0 := base_point_mem D
  have z0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := Metric.mem_ball_self one_pos
  have k := fun t ht => ((ch D).1 _ h0).2 _ (ar.2.1 t ht)
  let T : transform_compatible D.n ℂ → complex_coordinate_condition D.n ℂ →ₗ[ℂ] transform_compatible D.n ℂ × complex_coordinate_condition D.n ℂ := fun A =>
    (LinearMap.mulRight ℂ (D.exi_101 D.y₀ * A) ∘ₗ matrix_to_derivation_polynomial D.L ℂ).prod (1 - D.pm D.y₀).mulVecLin
  obtain ⟨S, hS⟩ := (T (Q 0)).exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 fun ξ h => by
    have a1 : ad D.L ℂ ξ * (D.exi_101 D.y₀ * Q 0) = 0 := congrArg Prod.fst h
    have a2 : (1 - D.pm D.y₀) *ᵥ ξ = 0 := congrArg Prod.snd h
    rw [sub_mulVec, one_mulVec, sub_eq_zero] at a2
    obtain ⟨-, u, hu⟩ := cl 0 z0
    refine inj h0 a2.symm fun v wed_100 => ?_
    rw [← (quadratic_exp_projection_components (differential_height_of_fixed_vector h0 (k 0 z0).1) wed_100).1, ← projection_eq_self_of_eigenvector ((addition_formula_derivatives weighted_projectors_mul_inverse h0 (k 0 z0).1 (k 0 z0).2.1).1 v wed_100), ← hu,
      ← mulVec_mulVec, mulVec_mulVec _ (D.exi_101 D.y₀), mulVec_mulVec _ (ad D.L ℂ ξ), a1, zero_mulVec])
  choose M hM using fun i j => exists_polynomial_eval_add_const (LinearMap.proj i ∘ₗ S ∘ₗ LinearMap.inl ℂ _ _ ∘ₗ
    LinearMap.mulLeft ℂ (ad D.L ℂ (Pi.single j 1) * D.exi_101 D.y₀)) (S (0, (1 - D.pm D.y₀) *ᵥ Pi.single j 1) i)
  choose r hr using fun i => exists_polynomial_eval_add_const (LinearMap.proj i ∘ₗ S ∘ₗ LinearMap.inl ℂ _ _ ∘ₗ
    LinearMap.mulLeft ℂ (1 - D.exi_101 D.y₀ - D.pm D.y₀)) 0
  have leibniz_defect_le_1 : ∀ t, (eval (exists_uniform_residue_bound Q t)).mapMatrix (Matrix.of M) = LinearMap.toMatrix' (S ∘ₗ T (Q t)) := fun t => by
    ext i j
    refine (hM i j (Q t)).trans ?_
    change S (_ * Q t, 0) i + _ = _
    rw [← Pi.add_apply (S _), ← map_add, Prod.mk_add_mk, add_zero, zero_add, mul_assoc, LinearMap.toMatrix'_apply]
    rfl
  refine (tb _ _ a _ _ ho ar.1 rk).2 fun j => ⟨Polynomial.C (Matrix.of M).det * Polynomial.X -
    Polynomial.C (((Matrix.of M).adjugate *ᵥ r) j), ⟨0, z0, fun e => ?_⟩, fun t ht => ?_⟩
  · have := congrArg (fun p => p.coeff 1) e
    simp only [Polynomial.coeff_map, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_one,
      Polynomial.coeff_C_ne_zero one_ne_zero, mul_one, sub_zero, Polynomial.coeff_zero] at this
    rw [RingHom.map_det, leibniz_defect_le_1, hS, LinearMap.toMatrix'_id, det_one] at this
    exact one_ne_zero this
  · have w := differential_height_of_fixed_vector h0 (k t ht).1
    have e1 : T (Q t) (D.co D.y₀ (y t)) = ((1 - D.exi_101 D.y₀ - D.pm D.y₀) * Q t, 0) := by
      refine Prod.ext (ext_iff_mulVec.2 fun u => ?_) ?_
      · have := quadratic_exp_projection_components w ((addition_formula_derivatives weighted_projectors_mul_inverse h0 (k t ht).1 (k t ht).2.1).2 _ (differential_height_mul_vec (ar.2.1 t ht) (cl t ht).1 u))
        rw [mulVec_mulVec _ (D.e2 _), (e_neg_mul_of_eigenvector h0 w).2, one_mulVec] at this
        change (ad D.L ℂ _ * (_ * _)) *ᵥ u = _
        rw [← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, this.1, this.2]
      · change (1 - D.pm D.y₀) *ᵥ _ = 0
        rw [sub_mulVec, one_mulVec, (k t ht).1, sub_self]
    have e2 : eval (exists_uniform_residue_bound Q t) ∘ r = (eval (exists_uniform_residue_bound Q t)).mapMatrix (Matrix.of M) *ᵥ D.co D.y₀ (y t) := by
      rw [leibniz_defect_le_1, LinearMap.toMatrix'_mulVec, LinearMap.comp_apply, e1]
      exact funext fun i => (hr i (Q t)).trans (add_zero _)
    have spe_100 := (eval (exists_uniform_residue_bound Q t)).map_mulVec (Matrix.of M).adjugate r j
    rw [e2, ← RingHom.mapMatrix_apply, RingHom.map_adjugate, mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec,
      ← RingHom.map_det] at spe_100
    simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X, Polynomial.eval_sub,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, spe_100]
    exact sub_self _
end GroupActions

end finite_scale_index
