import P.ProjectiveGeneratorsTrdegBound_M50219
import P.PrimeQuotientSubstitutionRelations_M82318
import P.MatrixBoundsOfEntrywiseApprox_M26085
import P.MemOfCoordinateExtension_M83225
import P.ScaledMulMemFiltration_M32929

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.analytic_matrix_data.S
open Matrix Complex Filter Topology MvPolynomial
open analytic_on_complex_ball (local_parameter)
open analytic_on_complex_ball.P (E intertwining_condition annihilator_estimate_of_mem exists_chart_for_parameter_fiber local_parameter_action_1 matrix_action_mem_of_maps_le exists_bounded_polynomial_coefficients)
variable {D : IsHypersurfacePresentation} (K : ScaledLaurentMonomialData D) {x y : complex_coordinate_condition D.n ℝ} {f : differential_generation_condition D} {k m r : ℕ} {S : Set (complex_coordinate_condition D.n ℝ)} {s : ℂ}

theorem star_matrix_inverse_identities : D.exi_101 D.y₀ = K.B.map star * K.A.map star ∧ K.A.map star * K.B.map star = 1 := by
  refine ⟨Eq.trans ?_ ((congrArg (·.map (starRingEnd ℂ)) K.norm_bound_operator_action.2.symm).trans Matrix.map_mul),
    (Matrix.map_mul (f := starRingEnd ℂ)).symm.trans
      ((congrArg (·.map (starRingEnd ℂ)) K.norm_bound_operator_action.1).trans (Matrix.map_one _ (map_zero _) (map_one _)))⟩
  rw [IsHypersurfacePresentation.exi_101, IsHypersurfacePresentation.pm, N.AnalyticDerivatives.ad_of_real, show (ad D.L ℝ D.y₀).map ofReal ^ 2 = (ad D.L ℝ D.y₀ ^ 2).map ofReal from
    (map_pow ofRealHom.mapMatrix _ 2).symm]
  ext i j
  simp only [Matrix.neg_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.map_apply, smul_eq_mul, map_mul,
    map_sub, conj_I, conj_ofReal, map_inv₀, map_ofNat]
  ring
def PeriodGrowthBounds (S : Set (complex_coordinate_condition D.n ℝ)) : Set (ℂ × (Fin K.N → ℂ)) := {0}ᶜ ×ˢ (K.cd '' S)
theorem number_field_generation_bounds_self : NumberFieldGenerationBounds D D.X := fun _ h => ⟨h, self_mem_nhdsWithin⟩
theorem period_growth_mem_nhds (h : NumberFieldGenerationBounds D S) (hx : x ∈ S) (s0 : s ≠ 0) : PeriodGrowthBounds K S ∈ 𝓝 (s, K.cd x) := prod_mem_nhds (isOpen_ne.mem_nhds s0)
  ((((Ab.tendsto_chart_point_within K.toHomogeneousConePresentation (h x hx).1).eventually (h x hx).2).and (K.op.1.eventually_mem (K.bij.2 x (h x hx).1).1)).mono
    fun v a => ⟨_, a.1, (K.bij.1 v a.2).2⟩)
def exists_integral_adjoint_separator (L : Matrix (Fin K.N) (Fin D.n) ℂ) (q : ℂ × (Fin K.N → ℂ)) : ℂ := q.1⁻¹ * (L * K.projection_inverse_identities q).det
def complex_transform_relation (Q : GeneratedDegreeBound D.n r) (k m : ℕ) (σ : ℂ →+* ℂ) (h : transform_compatible D.n ℂ) (θ : complex_coordinate_condition D.n ℝ → Fin r → ℂ) (G : complex_coordinate_condition D.n ℝ → transform_compatible D.n ℂ)
    (ω : Matrix (Fin K.N) (Fin D.n) ℂ → ℂ) (q : ℂ × (Fin K.N → ℂ)) : Prop :=
  DerivationEmbeddingInvariance Q D.L.c (K.B.map star) k σ (fun i => K.hat k (θ · i) q) (of fun i j => K.hat (k * m) (G · i j) q)
    (fun l i => exists_monic_division_degree_bound K.V (0, h *ᵥ Pi.single l 1) (K.hat k (θ · i)) q)
    (fun l i j => exists_monic_division_degree_bound K.V (0, h *ᵥ Pi.single l 1) (K.hat (k * m) (G · i j)) q) ω
theorem scaled_product_eq_basis_sum (complex_differentiable_iff_antilinear_zero : arithmetic_dedekind_domain_condition) (z : complex_coordinate_condition D.n ℂ) : K.scaled_product_le k z f y = ∑ l, z l * K.scaled_product_le k (Pi.single l 1) f y :=
  (congrArg ((fderiv ℂ (K.hat k f) (1, K.cd y)).toLinearMap ∘ₗ ((complex_differentiable_iff_antilinear_zero D K).2.1 (1, K.cd y)).1.mk' ∘ₗ LinearMap.inr ℂ ℂ _)
    (pi_eq_sum_univ' z)).trans (by simp only [map_sum, map_smul]; rfl)

section
variable (hy : y ∈ D.X)
include hy
theorem hat_apply_coordinate : K.hat k f (s, K.cd y) = s ^ k * f y := congrArg (s ^ k * f ·) (K.bij.2 y hy).2.1
theorem matrix_hat_eq_pow_smul (G : complex_coordinate_condition D.n ℝ → transform_compatible D.n ℂ) : (of fun i j => K.hat k (G · i j) (s, K.cd y)) = s ^ k • G y :=
  Matrix.ext fun i j => hat_apply_coordinate K (f := (G · i j)) hy
theorem matrix_reindex_sum_comm : K.projection_inverse_identities (s, K.cd y) = E D y * K.B.map star := congrArg (D.e2 · * K.B.map star) (K.bij.2 y hy).2.2
theorem analytic_at_hat (h : analytic_at_point D f y) : AnalyticAt ℂ (K.hat k f) (s, K.cd y) :=
  (analyticAt_fst.pow k).mul (((Ab.analytic_iff_analytic_at_chart K.toHomogeneousConePresentation hy).1 h).comp_of_eq analyticAt_snd rfl)
theorem lifted_derivative_eq (complex_differentiable_iff_antilinear_zero : arithmetic_dedekind_domain_condition) (h : analytic_at_point D f y) (z : ℂ × complex_coordinate_condition D.n ℂ) :
    exists_monic_division_degree_bound K.V z (K.hat k f) (s, K.cd y) = s ^ k * (k * z.1 * f y + K.scaled_product_le k z.2 f y) :=
  (((((complex_differentiable_iff_antilinear_zero D K).2.2.2.2 y hy).2 s).2 k f).2 h z).self_of_nhds.trans (hat_apply_coordinate K hy)
theorem residue_eval_of_small_pderiv (complex_differentiable_iff_antilinear_zero : arithmetic_dedekind_domain_condition) (h : analytic_at_point D f y) (g : transform_compatible D.n ℂ) :
    exists_monic_division_degree_bound K.V (1, g *ᵥ 0) (K.hat k f) (s, K.cd y) = k * K.hat k f (s, K.cd y) := by
  rw [lifted_derivative_eq K hy complex_differentiable_iff_antilinear_zero h, hat_apply_coordinate K hy, scaled_product_eq_basis_sum K complex_differentiable_iff_antilinear_zero]
  simp [mul_left_comm]
theorem affine_pullback_of_generators (cn : analytic_on_complex_ball.smooth_continuity_condition_2) (it : analytic_differentiability_condition_5) (complex_differentiable_iff_antilinear_zero : arithmetic_dedekind_domain_condition) (complex_of_rooted_direction_system : theta_relations_field_condition) {γ : matrix_transformation_group D.n} (a : real_matrix_condition D.L D.y₀ γ) {ι : Type} [Fintype ι]
    {u : ι → differential_generation_condition D} {c : ι → ℂ} (hf : f ∈ D.affine_pullback_mem) (hu : ∀ i, u i ∈ D.affine_pullback_mem)
    (e : ∀ x ∈ D.X, f (arithmeticAction_1 γ x) = D.automorphy_factor_pow_ne_zero_and_continuous (local_parameter D γ) x ^ k * ∑ i, c i * u i x) (G : transform_compatible D.n ℂ) (b : Fin D.n) :
    ∑ l, (D.automorphy_factor_pow_ne_zero_and_continuous (local_parameter D γ) y ^ m • (local_parameter D γ * G)) l b * K.scaled_product_le k (Pi.single l 1) f (arithmeticAction_1 γ y) =
      D.automorphy_factor_pow_ne_zero_and_continuous (local_parameter D γ) y ^ (m + k) * ∑ i, c i * ∑ l, G l b * K.scaled_product_le k (Pi.single l 1) (u i) y := by
  have t := fun x hx => complex_of_rooted_direction_system D K _ (local_parameter_action_1 a).1 x hx _ ((local_parameter_action_1 a).2.2 x hx)
  have n := fun x hx => pow_ne_zero k (analytic_on_complex_ball.P.valuation_subring_coordinate_criterion (y := x) cn a hx).1
  have q : K.scaled_product_le k (G · b) (exists_homogeneous_block_restriction D (local_parameter D γ) k f) y = ∑ i, c i * K.scaled_product_le k (G · b) (u i) y :=
    deriv_eq_sum_of_weighted_sum (fun i => analytic_at_hat K hy ((it D _).1.1 (hu i).1 y hy)) (Eventually.mono (period_growth_mem_nhds K number_field_generation_bounds_self hy one_ne_zero) (by
      rintro ⟨s, _⟩ ⟨-, x, hx, rfl⟩
      simp only [hat_apply_coordinate K hx, exists_homogeneous_block_restriction, (t x hx).1, e x hx, mul_div_cancel_left₀ _ (n x hx), Finset.mul_sum _ _ (s ^ k),
        mul_left_comm (s ^ k)])) _
  rw [((t y hy).2.2.2 k f ((it D _).1.1 hf.1 _ (matrix_action_mem_of_maps_le a hy))).2, exists_homogeneous_block_restriction, (t y hy).1, div_eq_iff (n y hy), scaled_product_eq_basis_sum K complex_differentiable_iff_antilinear_zero] at q
  simp only [scaled_product_eq_basis_sum K complex_differentiable_iff_antilinear_zero (G · b)] at q
  rw [pow_add, mul_assoc, mul_comm (_ ^ k), ← q, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _
variable (ch : N.analytic_matrix_condition_17) (weighted_projectors_mul_inverse : N.zilber_pink_height_bound_13)
include ch weighted_projectors_mul_inverse
theorem projection_inverse_identities : D.exi_101 y * (E D y * K.B.map star) = E D y * K.B.map star ∧
    E D y * K.B.map star * (K.A.map star * D.exi_101 y) = D.exi_101 y ∧ K.A.map star * (E D y * K.B.map star) = 1 := by
  obtain ⟨p, q⟩ := star_matrix_inverse_identities K
  have b : D.exi_101 D.y₀ * K.B.map star = K.B.map star := by rw [p, Matrix.mul_assoc, q, Matrix.mul_one]
  have a : K.A.map star * D.exi_101 D.y₀ = K.A.map star := by rw [p, ← Matrix.mul_assoc, q, Matrix.one_mul]
  refine ⟨?_, ?_, ?_⟩
  · rw [← b, ← Matrix.mul_assoc (E D y), ← Matrix.mul_assoc, (annihilator_estimate_of_mem ch weighted_projectors_mul_inverse hy).a]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (K.B.map star), ← p, analytic_on_complex_ball.P.exists_coordinate_slice_degree_lt_three ch weighted_projectors_mul_inverse hy,
      mul_nonsing_inv_cancel_left _ _ (annihilator_estimate_of_mem ch weighted_projectors_mul_inverse hy).u]
  · rw [← a, Matrix.mul_assoc, ← Matrix.mul_assoc (D.exi_101 _), (exists_chart_for_parameter_fiber ch weighted_projectors_mul_inverse hy).2.2, b, q]
theorem exists_homogeneous_of_bounded_polynomial {G : transform_compatible D.n ℂ} (h : (1 - D.exi_101 y) * G * D.exi_101 D.y₀ = 0) :
    G * K.B.map star = E D y * K.B.map star * (K.A.map star * G * K.B.map star) := by
  have e := congrArg (· * K.B.map star) h
  simp only [(star_matrix_inverse_identities K).1, Matrix.mul_assoc, (star_matrix_inverse_identities K).2, Matrix.mul_one, Matrix.zero_mul, Matrix.sub_mul, Matrix.one_mul,
    sub_eq_zero] at e
  rw [Matrix.mul_assoc (K.A.map star), e, ← Matrix.mul_assoc (K.A.map star), ← Matrix.mul_assoc (E D y * _), (projection_inverse_identities K hy ch weighted_projectors_mul_inverse).2.1]
end

theorem exists_bounded_rational_witness (ch : N.analytic_matrix_condition_17) (weighted_projectors_mul_inverse : N.zilber_pink_height_bound_13) (cn : analytic_on_complex_ball.smooth_continuity_condition_2) (lv : F.CanonicalHeights_1) (zero_free_polydisc_iff_ring_bifiltration : analytic_on_complex_ball.eventually_exists_automorphic_matrix) (it : analytic_differentiability_condition_5) (complex_differentiable_iff_antilinear_zero : arithmetic_dedekind_domain_condition) (complex_of_rooted_direction_system : theta_relations_field_condition) : valuative_matrix_condition_2 := by
  intro D K k r θ bs
  have ia := fun γ h => (((lv D 3).1 γ).1 h).1
  have d1 : ∀ γ ∈ D.norm_kronecker_eq_mul 3, (local_parameter D γ).det = 1 := fun γ h => bordered_matrix_identity γ (((lv D 3).1 γ).1 h).2
  have exists_valuation_comparison_family := fun j (f : differential_generation_condition D) (a : f ∈ intertwining_condition D) (b : ∀ γ ∈ D.norm_kronecker_eq_mul 3, ∀ y ∈ D.X, f (arithmeticAction_1 γ y) = D.automorphy_factor_pow_ne_zero_and_continuous (local_parameter D γ) y ^ (k * j) * f y) =>
    bs.2.2.2.2 j f ⟨a, b⟩
  have h1 := fun m G (h : EmbeddingParameters D (k * m) G) => exists_valuation_comparison_family (m * D.n) _ (det_and_adjugate_mem h.1).1 fun γ a y b => by
    simp only [(h.2 y b).2 γ a, det_smul, det_mul, d1 γ a, one_mul, Fintype.card_fin, ← pow_mul, mul_assoc]
  have mollify_support_and_fderiv := (complex_differentiable_iff_antilinear_zero D K).2.2.2.1
  refine ⟨?_, fun m G h => ?_⟩
  · choose P _ hP using fun a : {a : ℕ × (complex_coordinate_condition D.n ℝ → transform_compatible D.n ℂ) // EmbeddingParameters D (k * a.1) a.2} => h1 _ _ a.2
    obtain ⟨T, t1, t2⟩ := exists_ring_model_of_galois_rat_func P
    refine ⟨_, t1.image Subtype.val, fun _ ⟨a, _, e⟩ => e ▸ a.2, fun y hy => ?_⟩
    obtain ⟨m, hm⟩ := eventually_atTop.1 (zero_free_polydisc_iff_ring_bifiltration D 3 three_pos dvd_rfl y hy)
    obtain ⟨G, g1, g2, lift_compatibility_of_intertwining⟩ := hm (k * m) (Nat.le_mul_of_pos_left m bs.2.1)
    obtain ⟨a, u, v⟩ := t2 (θ y) ⟨(m, G), g1, lift_compatibility_of_intertwining⟩ ((hP _ y hy).symm.trans_ne g2)
    exact ⟨a, ⟨a, u, rfl⟩, (hP a y hy).trans_ne v⟩
  have abv_100 := fun j w (F : complex_coordinate_condition D.n ℝ → transform_compatible D.n ℂ) (e : k * j = k * m * (D.n - 1) + w) (a : ∀ i j, (F · i j) ∈ intertwining_condition D)
      (b : ∀ y ∈ D.X, ∀ γ ∈ D.norm_kronecker_eq_mul 3, F (arithmeticAction_1 γ y) = D.automorphy_factor_pow_ne_zero_and_continuous (local_parameter D γ) y ^ w • (local_parameter D γ * F y)) i l =>
    exists_valuation_comparison_family j (fun y => ((G y).adjugate * F y) i l) (sum_root_multiplicity_eq_degree ((det_and_adjugate_mem h.1).2 i) fun p => a p l) fun γ u y v => by
      simp only [(h.2 y v).2 γ u, b y v γ u, adjugate_smul, adjugate_mul_distrib, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.mul_assoc (G y).adjugate, ← Matrix.mul_assoc (local_parameter D γ).adjugate, adjugate_mul, d1 γ u, one_smul,
        Matrix.one_mul, Matrix.smul_apply, smul_eq_mul, Fintype.card_fin, e]
      ring
  refine ⟨h1 m G h, exists_valuation_comparison_family _ _ (pow_mem (det_and_adjugate_mem (F := fun y => K.A.map star * G y * K.B.map star) fun i j => sum_root_multiplicity_eq_degree
    (fun l => sum_root_multiplicity_eq_degree (fun _ => (intertwining_condition D).algebraMap_mem _) fun p => h.1 p l) fun _ => (intertwining_condition D).algebraMap_mem _).1 k)
    fun γ u y v => ?_, fun a => ⟨fun i => exists_valuation_comparison_family _ _ (sum_root_multiplicity_eq_degree (fun l => h.1 l a) fun l => mollify_support_and_fderiv _ _ _ (bs.2.2.1 i).1) fun γ u y v => ?_,
      fun i j => ?_⟩⟩
  · have e : K.A.map star * (local_parameter D γ * G y) * K.B.map star =
        K.A.map star * local_parameter D γ * E D y * K.B.map star * (K.A.map star * G y * K.B.map star) := by
      simpa only [Matrix.mul_assoc] using congrArg (K.A.map star * local_parameter D γ * ·) (exists_homogeneous_of_bounded_polynomial K v ch weighted_projectors_mul_inverse (h.2 y v).1)
    show (K.A.map star * G (arithmeticAction_1 γ y) * K.B.map star).det ^ k = _ * (K.A.map star * G y * K.B.map star).det ^ k
    rw [(h.2 y v).2 γ u, Matrix.mul_smul, Matrix.smul_mul, det_smul, e, det_mul, ← ((complex_differentiable_iff_antilinear_zero D K).2.2.2.2 y v).1, Fintype.card_fin]
    ring
  · simp only [(h.2 y v).2 γ u]
    simpa only [Finset.univ_unique, Finset.sum_singleton, one_mul, Nat.mul_succ] using affine_pullback_of_generators K v cn it complex_differentiable_iff_antilinear_zero complex_of_rooted_direction_system (ia γ u)
      (u := fun _ : Unit => (θ · i)) (c := fun _ => 1) (bs.2.2.1 i).1 (fun _ => (bs.2.2.1 i).1) (fun x hx => by
        rw [Fintype.sum_unique, one_mul]
        exact (bs.2.2.1 i).2 γ u x hx) (G y) a
  have e : k * (m * (D.n + 1)) = k * m * (D.n - 1) + (k * m + k * m) := by
    rw [show D.n + 1 = D.n - 1 + 2 by have := a.pos; omega]
    ring
  refine ⟨abv_100 _ _ _ e (fun i j => sum_root_multiplicity_eq_degree (fun l => h.1 l a) fun l => mollify_support_and_fderiv _ _ _ (h.1 i j)) (fun y v γ u => Matrix.ext fun i j => ?_) i j,
    ?_, fun m' G' h' => abv_100 _ _ G' (by ring) h'.1 (fun y v => (h'.2 y v).2) i j⟩
  · simp only [(h.2 y v).2 γ u]
    exact affine_pullback_of_generators K v cn it complex_differentiable_iff_antilinear_zero complex_of_rooted_direction_system (ia γ u) (h.1 i j) (fun p => h.1 p j)
      (fun x hx => congrFun (congrFun ((h.2 x hx).2 γ u) i) j) (G y) a
  · simp only [Matrix.mul_assoc]
    refine abv_100 _ _ (fun y => ad D.L ℂ (G y · a) * G y) e (N.AnalyticDerivatives.theta_conjugation_relation.mul (N.AnalyticDerivatives.local_section_family_1.ad fun l => h.1 l a) h.1) (fun y v γ u => ?_) i j
    simp only [(h.2 y v).2 γ u]
    refine (congrArg (· * _) (L.ad_smul_of_comm_ring _ (local_parameter D γ *ᵥ (G y · a)))).trans ?_
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← pow_add, ← Matrix.mul_assoc, (local_parameter_action_1 (ia γ u)).1.2]

variable {θ : complex_coordinate_condition D.n ℝ → Fin r → ℂ} {G : complex_coordinate_condition D.n ℝ → transform_compatible D.n ℂ}
theorem exists_local_modular_solution (ch : N.analytic_matrix_condition_17) (weighted_projectors_mul_inverse : N.zilber_pink_height_bound_13) (it : analytic_differentiability_condition_5) (complex_differentiable_iff_antilinear_zero : arithmetic_dedekind_domain_condition) (auxiliary_polynomial_substitution_1 : valuative_matrix_condition_2) (bs : AnalyticParametrization 3 k θ) (h : EmbeddingParameters D (k * m) G) :
    (∀ x ∈ D.X, (∀ i, analytic_at_point D (θ · i) x) ∧ ∀ a b, analytic_at_point D (G · a b) x) ∧
      ∃ Q : GeneratedDegreeBound D.n r, ∀ q ∈ PeriodGrowthBounds K D.X, complex_transform_relation K Q k m (.id ℂ) 1 θ G (exists_integral_adjoint_separator K · q) q := by
  have h0 := fun x hx => And.intro (fun i => (it D _).1.1 (bs.2.2.1 i).1.1 x hx) fun a b => (it D _).1.1 (h.1 a b).1 x hx
  obtain ⟨⟨scaled_corrections_mem_valuation_subring, a1, evr_100⟩, ⟨BinaryPolynomial_1, a2, blm_100⟩, c⟩ := (auxiliary_polynomial_substitution_1 D K k r θ bs).2 m G h
  choose finite_place_chordal_distance_properties a3 def_100 using fun a => (c a).1
  choose height_condition_finitely_generated_subfield le_one_sub_inv_mul par_102 using fun a i j => ((c a).2 i j).1
  choose exists_embedding_of_dvd_discr iterate_two_pow_le_ack auxiliary_height_bound using fun a i j => ((c a).2 i j).2.1
  refine ⟨h0, ⟨scaled_corrections_mem_valuation_subring, BinaryPolynomial_1, finite_place_chordal_distance_properties, height_condition_finitely_generated_subfield, exists_embedding_of_dvd_discr⟩, ?_⟩
  rintro ⟨s, _⟩ ⟨s0, y, hy, rfl⟩
  simp only [complex_transform_relation, exists_integral_adjoint_separator, hat_apply_coordinate K hy, matrix_reindex_sum_comm K hy, lifted_derivative_eq K hy complex_differentiable_iff_antilinear_zero ((h0 y hy).1 _), lifted_derivative_eq K hy complex_differentiable_iff_antilinear_zero ((h0 y hy).2 _ _), one_mulVec,
    mul_zero, zero_mul, zero_add]
  refine DerivationEmbeddingInvariance.smul (Q := ⟨scaled_corrections_mem_valuation_subring, BinaryPolynomial_1, finite_place_chordal_distance_properties, height_condition_finitely_generated_subfield, exists_embedding_of_dvd_discr⟩) (t := θ y) (g := G y) (dt := fun l i => K.scaled_product_le k (Pi.single l 1) (θ · i) y)
    (dg := fun l i j => K.scaled_product_le (k * m) (Pi.single l 1) (G · i j) y) (ω := fun L => (L * (E D y * K.B.map star)).det)
    ⟨evr_100 y hy, fun L => ?_, (def_100 · · y hy), (par_102 · · · y hy), (auxiliary_height_bound · · · y hy)⟩ a1 a2 a3 le_one_sub_inv_mul iterate_two_pow_le_ack s0
  show (L * G y * K.B.map star).det ^ k = eval (θ y) BinaryPolynomial_1 * (L * (E D y * K.B.map star)).det ^ k
  rw [← blm_100 y hy, Matrix.mul_assoc L, exists_homogeneous_of_bounded_polynomial K hy ch weighted_projectors_mul_inverse (h.2 y hy).1, ← Matrix.mul_assoc L, det_mul, mul_pow, mul_comm]

abbrev commutator_invariant_under_normalizer (k m : ℕ) (θ : complex_coordinate_condition D.n ℝ → Fin r → ℂ) (G : complex_coordinate_condition D.n ℝ → transform_compatible D.n ℂ) (w : transform_compatible D.n ℂ) :=
  pro_100 (fun i => K.hat k (θ · i)) (fun i j => K.hat (k * m) (G · i j)) w⁻¹
theorem exists_multiple_of_eigenvalue_mem (complex_differentiable_iff_antilinear_zero : arithmetic_dedekind_domain_condition) (Q : GeneratedDegreeBound D.n r) (k m : ℕ) : ∃ R : ℂ × complex_coordinate_condition D.n ℂ → _ → MvPolynomial (Fin r ⊕ (Fin D.n × Fin D.n) ⊕ Unit) ℂ,
    ∀ (σ : ℂ →+* ℂ) h θ G S (w : transform_compatible D.n ℂ), w.det = 1 → NumberFieldGenerationBounds D S →
      (∀ x ∈ S, (∀ i, analytic_at_point D (θ · i) x) ∧ ∀ a b, analytic_at_point D (G · a b) x) → (∀ q ∈ PeriodGrowthBounds K S, ∃ ω, complex_transform_relation K Q k m σ h θ G ω q) →
      ∀ s ≠ 0, ∀ x ∈ S, (G x).det ≠ 0 → ∀ j, AnalyticAt ℂ (commutator_invariant_under_normalizer K k m θ G w j) (s, K.cd x) ∧ ∀ z : ℂ × complex_coordinate_condition D.n ℂ,
        exists_monic_division_degree_bound K.V (σ z.1, (h * w) *ᵥ (σ ∘ z.2)) (commutator_invariant_under_normalizer K k m θ G w j) =ᶠ[𝓝 (s, K.cd x)]
          fun q => eval₂ σ (commutator_invariant_under_normalizer K k m θ G w · q) (R z j) := by
  refine (differential_family_estimate (E := ℂ × (Fin K.N → ℂ)) Q D.L.c (K.B.map star) k (k * m)).imp fun R hR σ h θ G S w tez_100 op ho uniform_bound_self_adjoint_integral_matrix s s0 x hx d => ?_
  have hX := (op x hx).1
  simp only [← mulVec_mulVec]
  refine hR σ _ (fun z => K.V (z.1, h *ᵥ z.2)) _ _ w tez_100
    (fun q => (((complex_differentiable_iff_antilinear_zero D K).2.1 q).1.mk' ∘ₗ LinearMap.prodMap .id h.mulVecLin).isLinear) (fun i => analytic_at_hat K hX ((ho x hx).1 i))
    (fun i j => analytic_at_hat K hX ((ho x hx).2 i j)) ((congrArg det (matrix_hat_eq_pow_smul K hX G)).trans_ne ((det_smul _ _).trans_ne
      (mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ s0)) d))) (Eventually.mono (period_growth_mem_nhds K op hx s0) fun q hq => ⟨uniform_bound_self_adjoint_integral_matrix q hq, ?_⟩)
  obtain ⟨s, _⟩ := q
  obtain ⟨-, x, hx, rfl⟩ := hq
  exact ⟨fun i => residue_eval_of_small_pderiv K (op x hx).1 complex_differentiable_iff_antilinear_zero ((ho x hx).1 i) h, fun i j => residue_eval_of_small_pderiv K (op x hx).1 complex_differentiable_iff_antilinear_zero ((ho x hx).2 i j) h⟩
theorem exists_bounded_conjugate_fields (z : ℂ × complex_coordinate_condition D.n ℂ) : (RingHom.id ℂ z.1, (1 * 1 : transform_compatible D.n ℂ) *ᵥ (RingHom.id ℂ ∘ z.2)) = z :=
  Prod.ext rfl (by rw [mul_one, one_mulVec]; rfl)

end finite_scale_index.analytic_matrix_data.S
