import P.AuxiliaryPolynomialBounds_M62117
import P.ExistsNonzeroMinorAndLargerVanish_M24906
import P.EvalWeightedHomogeneousScale_M87612
import P.ExistsAlgEquivOfFixedValues_M51786
import P.NormSqMulPowLeSumOfSquares_M17573
import P.ExistsMonicDivisionDegreeBound_M64069

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.AdjointGeneratingTriple.Pol_101
open finite_scale_index finite_scale_index.IsHypersurfacePresentation finite_scale_index.analytic_matrix_data finite_scale_index.analytic_matrix_data.AnalyticContinuity_5 Matrix Complex Filter Topology
open SiegelGeometry (HomogeneousEliminationData)
open analytic_on_complex_ball (local_parameter differential_height_family_condition)
open analytic_on_complex_ball.P (exists_bounded_polynomial_coefficients)
open holds_after_finite_extension.NaturalScalarFamilyCondition (admissible_of_mem_level)

structure IrreducibleChartCriterion : Prop where
  cn : analytic_on_complex_ball.smooth_continuity_condition_2
  ch : finite_scale_index.N.analytic_matrix_condition_17
  weighted_projectors_mul_inverse : finite_scale_index.N.zilber_pink_height_bound_13
  complex_of_rooted_direction_system : analytic_matrix_data.theta_relations_field_condition
  jacobian_matrix_identity : analytic_continuity_condition_9
  complex_differentiable_iff_antilinear_zero : arithmetic_dedekind_domain_condition
  it : analytic_differentiability_condition_5
  uniform_bound_self_adjoint_integral_matrix : analytic_on_complex_ball.analytic_matrix_hypothesis
  reindex_sigma_of_admissible : RationalBoxApproximation.paired_indices_of_signed_level_realization
  auxiliary_polynomial_substitution_1 : valuative_matrix_condition_2
  pf : indexed_substitution_condition
  transfer_definable_iff_from_distinguished_model : admissible_growth
  sp : local_coordinate_bound_of_large_subset
  affine_lie_morphism_of_torsion_fixed : compatible_etale_solutions_in_towers
  bounded_aeval_int : adjoint_dilate_cover
  blm_100 : analytic_polynomial_hypothesis_8
  norm_sq_mul_pow_le_sum_of_squares : MatrixNorms_1.compact_domain_coordinate_bound
  gp : polynomial_differentiation_condition_1.prime_power_residue_ring
  zero_free_polydisc_iff_ring_bifiltration : sized_presentation_condition
  li : intermediate_field_elimination_condition_1
section
variable {κ : Type} {a b c : κ → ℂ}
theorem homogeneous_elimination_symm : HomogeneousEliminationData a b → HomogeneousEliminationData b a := fun ⟨s, h, e⟩ => ⟨s⁻¹, inv_ne_zero h, by rw [e, inv_smul_smul₀ h]⟩
theorem homogeneous_elimination_trans : HomogeneousEliminationData a b → HomogeneousEliminationData b c → HomogeneousEliminationData a c := fun ⟨s, h, e⟩ ⟨t, h', e'⟩ => ⟨t * s, mul_ne_zero h' h, by rw [e', e, smul_smul]⟩
theorem homogeneous_elimination_of_smul_1 {s : ℂ} (n : b ≠ 0) (e : b = s • a) : HomogeneousEliminationData a b := ⟨s, fun z => n (by rw [e, z, zero_smul]), e⟩
theorem homogeneous_elimination_descends (σ : ℂ ≃+* ℂ) : HomogeneousEliminationData (σ ∘ a) (σ ∘ b) → HomogeneousEliminationData a b := fun ⟨s, h, e⟩ =>
  ⟨σ.symm s, (map_ne_zero _).2 h, funext fun i => σ.injective ((congrFun e i).trans (by simp))⟩
theorem homogeneous_elimination_of_proportional_products {n : ℕ} {t : ℂ} (n0 : 0 < n) (z : b ≠ 0) (h : ∀ I : Fin n → κ, ∏ l, b (I l) = t * ∏ l, a (I l)) : HomogeneousEliminationData a b := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 z
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero n0.ne'
  refine homogeneous_elimination_of_smul_1 (s := t * a i ^ n / b i ^ n) z (funext fun j => ?_)
  have := h (Fin.cons j fun _ => i)
  simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.prod_const] at this
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff (pow_ne_zero _ hi), this]
  ring
theorem coordinate_derivative_of_simple_root {𝓕 : Filter κ} {n : ℕ} {t u : ℂ} (n0 : 0 < n) (l : Tendsto a 𝓕 (𝓝 u)) (h : ∀ᶠ x in 𝓕, a x ^ n = t) : ∀ᶠ x in 𝓕, a x = u := by
  have := (((Polynomial.nthRoots n t).toFinset.finite_toSet.sdiff (t := {u})).isClosed.isOpen_compl.mem_nhds fun m => m.2 rfl)
  filter_upwards [l this, h] with x p q
  exact by_contra fun z => p ⟨by simpa [Polynomial.mem_nthRoots n0] using q, z⟩
end
section
variable {D : IsHypersurfacePresentation} {K : ScaledLaurentMonomialData D} (H : IrreducibleChartCriterion) {k w r M : ℕ} {θ θ' : complex_coordinate_condition D.n ℝ → Fin r → ℂ} {ψ : complex_coordinate_condition D.n ℝ → complex_coordinate_condition D.n ℝ} {J f f' : differential_generation_condition D}
  {x y : complex_coordinate_condition D.n ℝ} {z z' : ℂ × complex_coordinate_condition D.n ℂ} {ξ : complex_coordinate_condition D.n ℂ} {s s' : ℂ} {d : RationalAndLocalMatrixData D} {g : transform_compatible D.n ℝ}
variable (K k z f) in
def bidegree_component_1 : differential_generation_condition D := fun y => exists_monic_division_degree_bound K.V z (K.hat k f) (1, K.cd y)
theorem hat_apply_scaled (hy : y ∈ D.X) : K.hat k f (s, K.cd y) = s ^ k * f y := congrArg (s ^ k * f ·) (K.bij.2 y hy).2.1
theorem component_eventually_eq (e : f =ᶠ[𝓝[D.X] y] f') : bidegree_component_1 K k f z =ᶠ[𝓝[D.X] y] bidegree_component_1 K k f' z :=
  ((eventually_eventually_nhdsWithin.2 e).and self_mem_nhdsWithin).mono fun _ m => (AnalyticDerivatives_3.germ_congr_of_eventually_eq (hat_eventually_eq K m.2 m.1 1)).eq_of_nhds
theorem countable_field_growth_estimate (hy : y ∈ D.X) (s : ℂ) : Tendsto (fun p : ℂ × _ => K.pt p.2) (𝓝 (s, K.cd y)) (𝓝[D.X] y) :=
  (tendsto_chart_inverse K hy).comp (continuous_snd.tendsto (s, K.cd y))
theorem action_tendsto_within (a : differential_height_family_condition D g) (hy : y ∈ D.X) : Tendsto (g *ᵥ ·) (𝓝[D.X] y) (𝓝[D.X] (g *ᵥ y)) :=
  have := hy; (continuous_const.matrix_mulVec continuous_id).continuousWithinAt.tendsto_nhdsWithin a.2
variable (K k θ s y) in
def associated_submodule : Prop := ∀ u, (∀ i, fderiv ℂ (K.hat k (θ · i)) (s, K.cd y) u = 0) → u = 0
variable (K k θ θ' ψ J x) in
structure CompatibleTorsionAction : Prop where
  m : x ∈ D.X
  j : analytic_at_point D J x
  p : ∀ i, analytic_at_point D (fun y => K.cd (ψ y) i) x
  e : ∀ᶠ y in 𝓝[D.X] x, ψ y ∈ D.X ∧ θ' y = J y ^ k • θ (ψ y)
  n : J x ≠ 0
variable (K ψ J) in
def ZeroFreePolydisc (p : ℂ × (Fin K.N → ℂ)) : ℂ × (Fin K.N → ℂ) := (p.1 * J (K.pt p.2), K.cd (ψ (K.pt p.2)))
variable (w ψ J f) in
def det_rename_update_eq_update_row : differential_generation_condition D := fun y => J y ^ w * f (ψ y)
namespace CompatibleTorsionAction
variable (l : CompatibleTorsionAction K k θ θ' ψ J x)
include l
theorem ana_103 (s : ℂ) : AnalyticAt ℂ (ZeroFreePolydisc K ψ J) (s, K.cd x) := (analyticAt_fst.mul (((analytic_at_iff_chart K l.m).1 l.j).comp_of_eq analyticAt_snd rfl)).prod
  ((analyticAt_pi_iff.2 fun i => (analytic_at_iff_chart K l.m).1 (l.p i)).comp_of_eq analyticAt_snd rfl)
theorem val (s : ℂ) : ZeroFreePolydisc K ψ J (s, K.cd x) = (s * J x, K.cd (ψ x)) := by rw [ZeroFreePolydisc, (K.bij.2 x l.m).2.1]
theorem pow_mul_mem_of_span_mul_le : ψ x ∈ D.X := (l.e.self_of_nhdsWithin l.m).1
theorem hat (s : ℂ) : K.hat w (det_rename_update_eq_update_row w ψ J f) =ᶠ[𝓝 (s, K.cd x)] K.hat w f ∘ ZeroFreePolydisc K ψ J :=
  ((countable_field_growth_estimate l.m s).eventually l.e).mono fun p m => ((hat_apply_scaled m.1).trans (by rw [mul_pow, mul_assoc]; rfl)).symm
theorem integral_of_derivation_valuation_bounds (h : analytic_at_point D f (ψ x)) : analytic_at_point D (det_rename_update_eq_update_row w ψ J f) x :=
  analytic_of_hat_analytic K l.m one_ne_zero (((analytic_at_hat K l.pow_mul_mem_of_span_mul_le h _).comp_of_eq (l.ana_103 1) (l.val 1)).congr (l.hat 1).symm)
theorem exists_rational_intertwiner_of_weight_vanishing (i : Fin r) : (θ' · i) =ᶠ[𝓝[D.X] x] det_rename_update_eq_update_row k ψ J (θ · i) := l.e.mono fun _ m => congrFun m.2 i
theorem exists_bounded_integral_realization : HomogeneousEliminationData (θ (ψ x)) (θ' x) := ⟨_, pow_ne_zero k l.n, (l.e.self_of_nhdsWithin l.m).2⟩
theorem inj (h : ∀ i, analytic_at_point D (θ · i) (ψ x)) (i : associated_submodule K k θ' x 1) : Function.Injective (fderiv ℂ (ZeroFreePolydisc K ψ J) (1, K.cd x)) :=
  (injective_iff_map_eq_zero _).2 fun u e => i u fun j => by
    rw [((hat_eventually_eq K l.m (l.exists_rational_intertwiner_of_weight_vanishing j) 1).trans (l.hat 1)).fderiv_eq, fderiv_comp _ (l.val 1 ▸ (analytic_at_hat K l.pow_mul_mem_of_span_mul_le (h j) _).differentiableAt)
      (l.ana_103 1).differentiableAt, ContinuousLinearMap.comp_apply, e, map_zero]
theorem exists_finite_valuation_neighborhood (i : Function.Injective (fderiv ℂ (ZeroFreePolydisc K ψ J) (1, K.cd x))) {P : ℂ × (Fin K.N → ℂ) → Prop}
    (h : ∀ᶠ p in 𝓝 (1, K.cd x), P (ZeroFreePolydisc K ψ J p)) : ∀ᶠ y in 𝓝[D.X] ψ x, P (J x, K.cd y) := by
  have := (l.ana_103 1).hasStrictFDerivAt.map_nhds_eq_of_surj (LinearMap.range_eq_top.2 (LinearMap.injective_iff_surjective.1 i))
  rw [← eventually_map (P := P), this, l.val, one_mul] at h
  exact (tendsto_const_nhds.prodMk_nhds (K.ana_103.2 _ l.pow_mul_mem_of_span_mul_le)).eventually h
include H
theorem uniform_bound_of_projective_generators : Tendsto ψ (𝓝[D.X] x) (𝓝[D.X] ψ x) := ((tendsto_chart_inverse K l.pow_mul_mem_of_span_mul_le).comp (tendsto_pi_nhds.2 fun i =>
  ((H.it D _).2.1 x l.m (l.p i)).1)).congr' (l.e.mono fun _ m => (K.bij.2 _ m.1).2.1)
theorem mab_100 : ∀ᶠ y in 𝓝[D.X] x, CompatibleTorsionAction K k θ θ' ψ J y := by
  have := (H.it D _).2.1 x l.m l.j
  filter_upwards [self_mem_nhdsWithin, this.2.1, eventually_all.2 fun i => ((H.it D _).2.1 x l.m (l.p i)).2.1,
    eventually_eventually_nhdsWithin.2 l.e, this.1.tendsto.eventually_ne l.n] with y a b c d e using ⟨a, b, c, d, e⟩
end CompatibleTorsionAction
include H
def NormalizedMultiplicativeWeight (p : ℂ × (Fin K.N → ℂ)) : (ℂ × complex_coordinate_condition D.n ℂ) →ₗ[ℂ] ℂ × (Fin K.N → ℂ) := IsLinearMap.mk' _ ((H.complex_differentiable_iff_antilinear_zero D K).2.1 p).1
theorem bidegree_component_smul_add (a : ℂ) : bidegree_component_1 K k f (a • z + z') y = a * bidegree_component_1 K k f z y + bidegree_component_1 K k f z' y :=
  (congrArg _ (((NormalizedMultiplicativeWeight H _).map_add _ _).trans (congrArg (· + _) ((NormalizedMultiplicativeWeight H _).map_smul _ _)))).trans (by rw [map_add, map_smul]; rfl)
theorem hat_component_eventually_eq (hy : y ∈ D.X) (h : analytic_at_point D f y) (s : ℂ) : exists_monic_division_degree_bound K.V z (K.hat k f) =ᶠ[𝓝 (s, K.cd y)] K.hat k (bidegree_component_1 K k f z) :=
  (hat_derivative_eventually_eq K hy h s z).trans (hat_eventually_eq K hy ((((H.it D f).2.1 y hy h).2.1.and self_mem_nhdsWithin).mono fun _ m =>
    ((hat_derivative_eventually_eq K m.2 m.1 1 z).eq_of_nhds.trans ((hat_apply_scaled m.2).trans (by rw [one_pow, one_mul]))).symm) s)
theorem analytic_bidegree_component (hy : y ∈ D.X) (h : analytic_at_point D f y) : analytic_at_point D (bidegree_component_1 K k f z) y :=
  analytic_of_hat_analytic K hy one_ne_zero ((AnalyticDerivatives_3.analytic_at_directional_operator (analytic_at_potential K) (analytic_at_hat K hy h 1)).congr (hat_component_eventually_eq H hy h 1))
theorem transform_germ_unique (j : K.J d k f f') : analytic_at_point D f d.y ∧ analytic_at_point D f' d.y' ∧ ∀ f'', K.J d k f f'' ↔ f' =ᶠ[𝓝[D.X] d.y'] f'' :=
  let a := (H.jacobian_matrix_identity D K d).2.2.2.1 _ _ _ j; ⟨a.1, a.2.1, a.2.2.2.1⟩
theorem bidegree_component_pairing (j : K.J d k f f') : K.J d k (bidegree_component_1 K k f z) (bidegree_component_1 K k f' (d.τ z)) :=
  AnalyticDerivatives_3.conjugate_function_germs.congr (AnalyticDerivatives_3.conjugate_function_germs.exists_monic_division_degree_bound (analytic_at_potential K) j z) (hat_component_eventually_eq H d.ok.1 (transform_germ_unique H j).1 1) (hat_component_eventually_eq H d.ok.2.1 (transform_germ_unique H j).2.1 _)
theorem integral_of_derivation_valuation_bounds (m : f ∈ D.affine_pullback_mem) (hx : x ∈ D.X) : analytic_at_point D f x := (H.it D f).1.1 m.1 x hx
theorem quartic_height_map_of_real (K : ScaledLaurentMonomialData D) (a : differential_height_family_condition D g) (hx : x ∈ D.X) : exists_homogeneous_block_restriction D (g.map ofReal) k f x = height_estimate_of_quartic_duplication D g k f x :=
  congrArg (f · / _) (H.complex_of_rooted_direction_system D K _ (product_automorphism_complexify a.1) x hx _ (real_pair_transform_of_mul_vec_mem (a.2 x hx))).1
theorem bidegree_component_transformation (a : differential_height_family_condition D g) (hy : y ∈ D.X) (h : analytic_at_point D f (g *ᵥ y)) :
    bidegree_component_1 K k (height_estimate_of_quartic_duplication D g k f) (0, ξ) y = height_estimate_of_quartic_duplication D g k (bidegree_component_1 K k f (0, g.map ofReal *ᵥ ξ)) y :=
  ((component_eventually_eq (eventually_mem_nhdsWithin.mono fun _ => quartic_height_map_of_real H K a)).self_of_nhdsWithin hy).symm.trans
    ((((H.complex_of_rooted_direction_system D K _ (product_automorphism_complexify a.1) y hy _ (real_pair_transform_of_mul_vec_mem (a.2 y hy))).2.2.2 k f h).2 ξ).trans (quartic_height_map_of_real H K a hy))
theorem automorphy_of_analytic_transform (d : RationalAndLocalMatrixData D) (a : differential_height_family_condition D g) (hy : y ∈ D.X) : ∃ m : RationalAndLocalMatrixData D, m.σ = .refl ℂ ∧ m.y = y ∧ m.y' = g *ᵥ y ∧ m.h = g.map ofReal ∧
    ∀ k f, analytic_at_point D f (g *ᵥ y) → K.J m k (height_estimate_of_quartic_duplication D g k f) f := by
  obtain ⟨t, t1, t2, matrix_submodule_bound_combined, integral_base_of_positive_level, valuation_of_lie_reduction_1⟩ := (H.jacobian_matrix_identity D K d).2.2.2.2.2.2.2.2.2 _ (product_automorphism_complexify a.1) _ hy _ (real_pair_transform_of_mul_vec_mem (a.2 y hy))
  exact ⟨t, t1, t2, matrix_submodule_bound_combined, integral_base_of_positive_level, fun k f o => (((H.jacobian_matrix_identity D K t).2.2.2.2.2.2.2.2.1 t1).2 _ _ _).2 ⟨matrix_submodule_bound_combined ▸ o,
    eventually_mem_nhdsWithin.mono fun x hx => by rw [valuation_of_lie_reduction_1, one_pow, one_smul, integral_base_of_positive_level, quartic_height_map_of_real H K a hx]⟩⟩
theorem associated_submodule.scaled_from_cols_weight_le (i : associated_submodule K k θ y s) (hy : y ∈ D.X) (h : ∀ i, analytic_at_point D (θ · i) y) (n : s ≠ 0) (n' : s' ≠ 0) : associated_submodule K k θ y s' := fun u e => by
  have a := fun s j => (hat_component_eventually_eq (K := K) (k := k) (z := (u.1 / s', K.B *ᵥ u.2)) H hy (h j) s).eq_of_nhds.trans (hat_apply_scaled hy)
  simp only [exists_monic_division_degree_bound, pairing_apply_matrix_vector] at a
  have := i _ fun j => (a s j).trans (by
    rw [(mul_eq_zero.1 ((a s' j).symm.trans (by rw [mul_div_cancel₀ _ n']; exact e j))).resolve_left (pow_ne_zero _ n'), mul_zero])
  simpa [Prod.ext_iff, n, n'] using this
theorem period_matrix_dot_product (M0 : 0 < M) (lie_word_functional_list : 3 ∣ M) (B : AnalyticParametrization M k θ) (hy : y ∈ D.X) : associated_submodule K k θ y 1 := fun u e =>
  (injective_iff_map_eq_zero _).1 (H.zero_free_polydisc_iff_ring_bifiltration D K M k r θ M0 lie_word_functional_list B y hy).1 u (by
    rw [fderiv_pi fun i => (analytic_at_hat K hy (integral_of_derivation_valuation_bounds H (B.2.2.1 i).1 hy) 1).differentiableAt]; exact funext e)
theorem associated_submodule.exists_alg_equiv_of_fixed_values (i : associated_submodule K k θ d.y 1) (j : K.theta_pair_condition d k θ θ') : associated_submodule K k θ' d.y' 1 := by
  refine associated_submodule.scaled_from_cols_weight_le H (fun u e => ?_) d.ok.2.1 (fun i => (transform_germ_unique H (j i)).2.1) d.ok.2.2.2.1 one_ne_zero
  let L := NormalizedMultiplicativeWeight H (d.s, K.cd d.y') ∘ₗ LinearMap.prodMap .id (d.h * K.B.map d.σ).mulVecLin
  have a : ∀ u, (∀ i, fderiv ℂ (K.hat k (θ' · i)) (d.s, K.cd d.y') (L u) = 0) → u = 0 := fun u e => by
    have t : d.τ (d.σ.symm u.1, K.B *ᵥ (d.σ.symm ∘ u.2)) = (u.1, (d.h * K.B.map d.σ) *ᵥ u.2) := Prod.ext (d.σ.apply_symm_apply _) (by
      rw [← mulVec_mulVec]; exact congrArg (d.h *ᵥ ·) (funext fun i => by simp [mulVec, dotProduct]))
    have := i _ fun l => (map_eq_zero d.σ).1 ((AnalyticDerivatives_3.conjugate_function_germs.val (AnalyticDerivatives_3.conjugate_function_germs.exists_monic_division_degree_bound (analytic_at_potential K) (j l) _)).trans ((congrArg (exists_monic_division_degree_bound K.V · _ _) t).trans (e l)))
    simpa [pairing_apply_matrix_vector, Prod.ext_iff, funext_iff] using this
  obtain ⟨u, rfl⟩ := LinearMap.injective_iff_surjective.1 ((injective_iff_map_eq_zero L).2 fun u e => a u fun _ => by rw [e, map_zero]) u
  rw [a u e, map_zero]
theorem o097893 {U : Set (complex_coordinate_condition D.n ℝ)} (hy : y ∈ D.X) (u : U ∈ 𝓝[D.X] y) : ∃ S ⊆ U, NumberFieldGenerationBounds D S ∧ IsPreconnected S ∧ y ∈ S :=
  let ⟨ρ, _, a, _, b, _⟩ := (H.bounded_aeval_int D y hy).2.2.2 U u
  ⟨_, b, (H.blm_100 D y hy ρ).1, Set.inter_self (block_diagonal_adjoint D y ρ) ▸ (H.bounded_aeval_int D y hy).2.2.1 y hy ρ, ((H.blm_100 D y hy ρ).2.1 a).1⟩
theorem eventually_common_zero_condition {k' r' a : ℕ} {measure_parameter : _ → Fin r' → ℂ} (B₀ : AnalyticParametrization (D := D) 3 k' measure_parameter) (e : k = k' * a) (M0 : 0 < M) (lie_word_functional_list : 3 ∣ M) (B : AnalyticParametrization M k θ)
    (S : conjugate_coordinate_condition_1 d.σ θ) (hx : x ∈ D.X) (p : HomogeneousEliminationData (d.σ ∘ θ d.y) (θ x)) : ∃ θ' ψ J, K.theta_pair_condition d k θ θ' ∧ CompatibleTorsionAction K k θ θ' ψ J d.y' ∧ ψ d.y' = x := by
  subst e
  choose f j using fun i => (H.transfer_definable_iff_from_distinguished_model D K _ _ _ d.ok.1 ((H.pf D K _ _ _ B₀ _ d.ok.1 a).1 _
    (PolynomialExpansion_8.exi_111 H.cn H.uniform_bound_self_adjoint_integral_matrix H.reindex_sigma_of_admissible M0 (B.2.2.1 i) (one_mem _)).2)).1 d rfl
  replace j : K.theta_pair_condition d (k' * a) θ fun y i => f i y := j
  have q := homogeneous_elimination_symm (homogeneous_elimination_trans (PolynomialExpansion_8.elimination_of_theta_pair H.jacobian_matrix_identity j) p)
  obtain ⟨ψ, J, a, b, c, l⟩ := (H.zero_free_polydisc_iff_ring_bifiltration D K M _ r θ M0 lie_word_functional_list B x hx).2.2 _ d.ok.2.1 _ (fun i => (transform_germ_unique H (j i)).2.1) q fun n P u v => by
    obtain ⟨P, rfl⟩ := MvPolynomial.map_surjective (d.σ : ℂ →+* ℂ) d.σ.surjective P
    have t := galois_compatibility_homogeneous_eval K d j (u.of_map d.σ.injective)
    refine (((transform_germ_unique H t).2.2 _).1 (PolynomialExpansion_8.relation_congr_on H.jacobian_matrix_identity (PolynomialExpansion_8.semilinear_relation_smul H.jacobian_matrix_identity t 0) (fun y m => ?_) fun _ _ => rfl)).mono fun y m => m.trans (by simp)
    obtain ⟨x, o, s, s0, e⟩ := (S y m).1
    have := (hom u s _).trans ((congrArg (MvPolynomial.eval · _) e).symm.trans (v x o))
    rw [mul_eq_zero_iff_left (pow_ne_zero _ s0)] at this
    rw [zero_smul, eq_comm]
    exact (map_eq_zero (d.σ : ℂ →+* ℂ)).1 ((MvPolynomial.map_eval _ _ _).trans this)
  refine ⟨_, ψ, J, j, ⟨d.ok.2.1, b, c, l, fun z => ?_⟩, a⟩
  obtain ⟨s, s0, e⟩ := q
  obtain ⟨_, o, -⟩ := B.1
  exact smul_ne_zero s0 (o.model.ne x hx) (e.symm.trans ((l.self_of_nhdsWithin d.ok.2.1).2.trans (by rw [z, zero_pow B.2.1.ne', zero_smul])))
end

end PolynomialMethods.AdjointGeneratingTriple.Pol_101
