import P.ExistsMultipleOfEigenvalueMem_M71375
import P.AnalyticRealEstimate_M06464
import P.SectionsEqOnPreconnected_M04543
import P.ExistsUniformResidueBound_M58449
import P.HeightGrowthBoundsMono_M77963

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.multivariate_polynomial_condition_29.PolynomialAbsoluteValue_2
open finite_scale_index finite_scale_index.Z finite_scale_index.Z.Ari_100 Matrix Filter Topology Metric
open SiegelGeometry.F (exists_intermediate_field_with_indep_generators)
open finite_scale_index.holds_after_finite_extension (HomogeneousConePresentation)
open finite_scale_index.analytic_on_complex_ball (differential_height_family_condition)
section
variable {N : ℕ} {p : (Fin N → ℂ) → Fin N → ℂ} {v₀ : Fin N → ℂ} {ρ : ℝ}
theorem exists_basis_with_residue_control (a : AnalyticAt ℂ p v₀) (i : Function.Injective (fderiv ℂ p v₀)) :
    ∃ T : (Fin N → ℂ) ≃L[ℂ] Fin N → ℂ, HasStrictFDerivAt p (T : (Fin N → ℂ) →L[ℂ] Fin N → ℂ) v₀ :=
  ⟨(LinearEquiv.ofInjectiveEndo (fderiv ℂ p v₀).toLinearMap i).toContinuousLinearEquiv,
    a.hasStrictFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun _ => rfl)⟩
theorem lift {O K : Set (Fin N → ℂ)} (o : IsOpen O) (ana_103 : ∀ v ∈ O, AnalyticAt ℂ p v ∧ Function.Injective (fderiv ℂ p v))
    (k : IsCompact K) (h_loc_11427 : K ⊆ O) (h : ∀ v ∈ O, p v ∈ ball (p v₀) ρ →
      ∃ g, ContinuousOn g O ∧ (∀ v ∈ O, g v ∈ O ∧ p (g v) = p v) ∧ ∃ x ∈ K, v = g x) (m : v₀ ∈ O) (r : 0 < ρ) :
    ∃ σ, DifferentiableOn ℂ σ (ball (p v₀) ρ) ∧ σ (p v₀) = v₀ ∧ ∀ w ∈ ball (p v₀) ρ, σ w ∈ O ∧ p (σ w) = w := by
  classical
  have c := polynomial_differential_condition_15.matrix_growth_condition_holds O _ (p ∘ Subtype.val) (ball (p v₀) ρ) {f | Continuous f ∧ ∀ x, p (f x) = p x}
    (ContinuousOn.restrict fun v a => (ana_103 v a).1.continuousAt.continuousWithinAt) isOpen_ball
    (IsLocalHomeomorphOn.comp (t := O) (fun v a => (exists_basis_with_residue_control (ana_103 v a).1 (ana_103 v a).2).elim fun T h =>
      ⟨h.toOpenPartialHomeomorph p, h.mem_toOpenPartialHomeomorph_source, rfl⟩)
      o.isOpenEmbedding_subtypeVal.isLocalHomeomorph.isLocalHomeomorphOn fun x _ => x.2) (fun _ => id)
    fun b hb => ⟨Subtype.val ⁻¹' K, Topology.IsInducing.subtypeVal.isCompact_preimage' k (by simpa using h_loc_11427),
      mem_of_superset (isOpen_ball.mem_nhds hb) fun b' hb' x e => by
        obtain ⟨f, f1, f2, y, mixed_anticommutator_eq_scaled_delta, y2⟩ := h x x.2 (Set.mem_of_eq_of_mem e hb')
        exact ⟨fun z => ⟨f z, (f2 z z.2).1⟩, ⟨f1.restrict.subtype_mk _, fun z => (f2 z z.2).2⟩, ⟨y, h_loc_11427 mixed_anticommutator_eq_scaled_delta⟩, mixed_anticommutator_eq_scaled_delta, Subtype.ext y2⟩⟩
  have exi_122 := mem_ball_self (x := p v₀) r
  have := (convex_ball (p v₀) ρ).contractibleSpace ⟨_, exi_122⟩
  have := (isOpen_ball (x := p v₀) (ε := ρ)).locallyPathConnectedSpace
  obtain ⟨L, ⟨analytic_at_of_local_condition, l1⟩, -⟩ := c.existsUnique_continuousMap_lifts (⟨Subtype.val, continuous_subtype_val⟩ : C(ball (p v₀) ρ, _))
    (a₀ := ⟨_, exi_122⟩) (e₀ := ⟨v₀, m⟩) rfl fun v => v.2
  obtain ⟨g, hg⟩ : ∃ g : (Fin N → ℂ) → Fin N → ℂ, ∀ v : ball (p v₀) ρ, g v = L v :=
    ⟨fun v => if h : v ∈ ball (p v₀) ρ then L ⟨v, h⟩ else 0, fun v => dif_pos v.2⟩
  have gc : ContinuousOn g (ball (p v₀) ρ) :=
    continuousOn_iff_continuous_restrict.2 ((continuous_subtype_val.comp L.continuous).congr fun v => (hg v).symm)
  have e : ∀ w ∈ ball (p v₀) ρ, g w ∈ O ∧ p (g w) = w := fun w u => by
    rw [hg ⟨w, u⟩]; exact ⟨(L _).2, congrFun l1 ⟨w, u⟩⟩
  refine ⟨g, fun w u => ?_, (hg ⟨_, exi_122⟩).trans (congrArg Subtype.val analytic_at_of_local_condition), e⟩
  have n := isOpen_ball.mem_nhds u
  obtain ⟨T, t⟩ := exists_basis_with_residue_control (ana_103 _ (e w u).1).1 (ana_103 _ (e w u).1).2
  exact (HasFDerivAt.of_local_left_inverse (gc.continuousAt n) t.hasFDerivAt
    (mem_of_superset n fun x a => (e x a).2)).differentiableAt.differentiableWithinAt
theorem abs_det_le_pow_two (L : (Fin N → ℂ) →L[ℂ] Fin N → ℂ) {x : ℝ} (h : ‖L‖ ≤ x) : ‖L.det‖ ≤ N.factorial * x ^ N := by
  have := Matrix.det_le (A := LinearMap.toMatrix' L.toLinearMap) (abv := NormedField.toAbsoluteValue ℂ) (x := x) fun i j =>
    (norm_le_pi_norm (L (Pi.single j 1)) i).trans ((L.le_opNorm _).trans (by rwa [Pi.norm_single, norm_one, mul_one]))
  rwa [LinearMap.det_toMatrix', Fintype.card_fin, nsmul_eq_mul] at this
theorem one_le_inverse_branch_jacobian_bound {σ : (Fin N → ℂ) → Fin N → ℂ} {β : ℝ} (d : DifferentiableAt ℂ p (σ v₀)) (s : DifferentiableOn ℂ σ (ball v₀ ρ)) (r : 0 < ρ)
    (e : ∀ w ∈ ball v₀ ρ, ‖σ w‖ ≤ β ∧ p (σ w) = w) : 1 ≤ ‖(fderiv ℂ p (σ v₀)).det‖ * (N.factorial * (2 * β / ρ) ^ N) := by
  have n := ball_mem_nhds v₀ r
  have k : fderiv ℂ p (σ v₀) ∘L fderiv ℂ σ v₀ = .id ℂ _ := (d.hasFDerivAt.comp v₀ (s.differentiableAt n).hasFDerivAt).unique
    ((hasFDerivAt_id v₀).congr_of_eventuallyEq (mem_of_superset n fun w u => (e w u).2))
  have q : (fderiv ℂ p (σ v₀)).det * (fderiv ℂ σ v₀).det = 1 :=
    (LinearMap.det_comp _ _).symm.trans ((congrArg ContinuousLinearMap.det k).trans LinearMap.det_id)
  refine (norm_one (α := ℂ)).ge.trans (q ▸ norm_mul_le_of_le le_rfl (abs_det_le_pow_two _ (Complex.norm_fderiv_le_div_of_mapsTo_ball s (fun w u => ?_) r)))
  rw [mem_closedBall_iff_norm, two_mul]
  exact norm_sub_le_of_le (e w u).1 (e _ (mem_ball_self r)).1
theorem inj {q : (Fin N → ℂ) → Fin N → ℂ} {s : ℝ} (d : DifferentiableAt ℂ p v₀) (d' : DifferentiableAt ℂ q v₀)
    (i : Function.Injective (fderiv ℂ q v₀)) (h : ∀ᶠ v in 𝓝 v₀, ‖q v - q v₀‖ ≤ s * ‖p v - p v₀‖) : Function.Injective (fderiv ℂ p v₀) := by
  refine (injective_iff_map_eq_zero _).2 fun ξ e => (injective_iff_map_eq_zero _).1 i ξ (norm_le_zero_iff.1 ?_)
  have t : Tendsto (fun t : ℂ => v₀ + t • ξ) (𝓝[≠] 0) (𝓝 v₀) :=
    (Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds
  have := le_of_tendsto_of_tendsto (d'.hasFDerivAt.hasLineDerivAt ξ).tendsto_slope_zero.norm
    ((d.hasFDerivAt.hasLineDerivAt ξ).tendsto_slope_zero.norm.const_mul s) ((t.eventually h).mono fun x a => by
      simp only [norm_smul]
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left a (norm_nonneg _))
  rwa [e, norm_zero, mul_zero] at this
end
theorem norm_comp_sub_comp_le {σ κ : Type} [Fintype σ] [Fintype κ] (u v : κ → ℂ) (I : σ → κ) : ‖u ∘ I - v ∘ I‖ ≤ ‖u - v‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun a => norm_le_pi_norm (u - v) (I a)
def bilinear_indexed_matrix {κ : Type} (V : (κ → ℂ) → Prop) (T : Finset κ) (N : ℕ) (p : ℝ × ℝ) : Prop :=
  ∀ u, V u → (∀ i, ‖u i‖ ≤ 1) → (∀ i ∈ T, ∀ η : ℝ, ‖u i‖ ≤ η → 1 ≤ p.1 * η) → ∃ I : Fin N → κ, ∀ v v' (δ ε : ℝ), V v → V v' →
    p.2 * δ ≤ 1 → (∀ i, ‖v i - u i‖ ≤ δ) → (∀ i, ‖v' i - u i‖ ≤ δ) → 0 ≤ ε → (∀ a, ‖v (I a) - v' (I a)‖ ≤ ε) → ∀ i, ‖v i - v' i‖ ≤ p.2 * ε
set_option synthInstance.maxSize 20000 in
set_option synthInstance.maxHeartbeats 400000 in
theorem pointed_algebra_of_bilinear_matrix (finite_closure_of_mul_sub_mul : K.complex_series_automorphic_norm_condition) {R r N : ℕ} (b : ContainsSpecialLinear_1 R) (l : r ≤ R) {S : (Fin r → ℂ) × (Fin r → ℂ) → Prop} (h : bounded_automorphy_condition R S) (i₀ : Fin r) (T : Finset (Fin r)) :
    PointedDifferentialAlgebra (A 40 R) (bilinear_indexed_matrix (fun u => u i₀ = 1 ∧ S (u, u)) T N) := by
  have := finite_closure_of_mul_sub_mul.coordinate_row_pairing b
  have : K.ScaleDominates (K.coordinate_row_pairing b) r 0 := ⟨l⟩
  have h1 := (K.HasBoundedRelationComplexity.reindex_bounded_family (s := K.coordinate_row_pairing b) h).siegel_lattice_integrality.comp
  have h2 : PointedDifferentialAlgebra ((K.coordinate_row_pairing b).arithmetic_function_family_of_intertwining 9) fun u : Fin r → ℂ => u i₀ = 1 ∧ S (u, u) := K.unary_relation_complexity_bound (K.coordinate_row_pairing b) 9
  generalize (fun u : Fin r → ℂ => u i₀ = 1 ∧ S (u, u)) = V at h2 ⊢
  replace h1 := (K.HasBoundedRelationComplexity.reindex_bounded_family (s := K.coordinate_row_pairing b) h2).comp
  unfold bilinear_indexed_matrix
  exact K.quotient_mem_of_not_exceptional (K.coordinate_row_pairing b) 40

variable {D : IsHypersurfacePresentation} {κ : Type} [Fintype κ] {θ : complex_coordinate_condition D.n ℝ → κ → ℂ} {𝒯 : Finset (Finset κ)} {i₀ : κ} {y : complex_coordinate_condition D.n ℝ} {T : Finset κ} {u : κ → ℂ}
variable (θ i₀) in
def associated_submodule (u : κ → ℂ) : Prop := ∃ x ∈ D.X, θ x i₀ ≠ 0 ∧ exists_intermediate_field_with_indep_generators θ i₀ x = u
theorem galois_valuation_estimate (n : θ y i₀ ≠ 0) : ‖θ y - θ y i₀ • u‖ = ‖exists_intermediate_field_with_indep_generators θ i₀ y - u‖ * ‖θ y i₀‖ := by
  rw [mul_comm, ← norm_smul, smul_sub]
  exact congrArg (‖· - _‖) (funext fun b => (mul_div_cancel₀ _ n).symm)
variable (c : HomogeneousConePresentation D) (h : D.Base 3 θ 𝒯) (hA : ∀ k, AnalyticOnNhd ℂ (fun v => θ (c.pt v) k) c.Ω)
include hA in
theorem ana_103 {σ : Type} [Fintype σ] (I : σ → κ) {v} (m : v ∈ c.Ω) (n : θ (c.pt v) i₀ ≠ 0) : AnalyticAt ℂ (fun v => exists_intermediate_field_with_indep_generators θ i₀ (c.pt v) ∘ I) v :=
  analyticAt_pi_iff.2 fun _ => (hA _ v m).div (hA _ v m) n
include h
include c in
theorem homogeneous_dehomogenization_bound (hT : T ∈ 𝒯) (C : ℝ) : ∃ b : ℝ, ∀ y ∈ D.X, (∀ k ∈ T, ‖θ y‖ ≤ C * ‖θ y k‖) → ∃ γ ∈ D.norm_kronecker_eq_mul 3, ‖arithmeticAction_1 γ y‖ ≤ b := by
  obtain ⟨𝒞, fin, local_orbit_comparison, low⟩ := h.low
  choose! b hb using fun a ha => (low a ha).elim fun Θ x => holds_after_finite_extension.cone_extension_bound (θ := θ) c three_pos hT subset_rfl C x.1 x.2
  obtain ⟨b₀, evr_100⟩ := (fin.image b).bddAbove
  refine ⟨b₀, fun y m e => ?_⟩
  obtain ⟨γ, g, s, s1, s2⟩ := local_orbit_comparison _ m
  exact ⟨γ, g, (hb s s1 _ s2 fun k w => (holds_after_finite_extension.norm_le_coordinate_iff (elimination_data_of_arithmetic_action h g m)).2 (e k w)).trans (evr_100 ⟨s, s1, rfl⟩)⟩
include hA
theorem exists_column_choice_for_det_product (uniform_points_of_dehomogenization_2 : algebraic_dependence_condition_2) (m : associated_submodule θ i₀ u) : ∃ (I : Fin c.N → κ) (L : ℝ), ∃ W ∈ 𝓝 u, 0 ≤ L ∧ ∀ v ∈ W, ∀ v' ∈ W, associated_submodule θ i₀ v → associated_submodule θ i₀ v' →
    ‖v - v'‖ ≤ L * ‖v ∘ I - v' ∘ I‖ := by
  obtain ⟨y, m, n, rfl⟩ := m
  obtain ⟨v, wed_100, rfl⟩ : ∃ v ∈ c.Ω, c.pt v = y := ⟨_, (c.bij.2 y m).1, (c.bij.2 y m).2.1⟩
  obtain ⟨ψ, a1, a2, a3⟩ := uniform_points_of_dehomogenization_2 D 3 κ θ 𝒯 three_pos dvd_rfl h c i₀ v wed_100 n
  obtain ⟨I, hI⟩ := holds_after_finite_extension.exists_chart_for_parameter_fiber h hA wed_100 n
  obtain ⟨E, t⟩ := exists_basis_with_residue_control (ana_103 c hA I wed_100 n) hI
  have g := (ana_103 c hA id wed_100 n).hasStrictFDerivAt
  rw [← t.localInverse_apply_image] at g
  obtain ⟨L, W, tez_100, twm_100⟩ := (g.comp _ t.to_localInverse).exists_lipschitzOnWith
  have t1 : Tendsto ψ (𝓝 (exists_intermediate_field_with_indep_generators θ i₀ (c.pt v))) (𝓝 v) := by simpa only [a2.self_of_nhds] using a1.continuousAt.tendsto
  have t2 : Tendsto (fun u : κ → ℂ => u ∘ I) (𝓝 (exists_intermediate_field_with_indep_generators θ i₀ (c.pt v))) (𝓝 _) := (continuous_pi fun a => continuous_apply (I a)).tendsto _
  refine ⟨I, L, _, (t2.eventually tez_100).and (a3.and (t1.eventually t.eventually_left_inverse)), L.2, fun x a x' a' b b' => ?_⟩
  have k := twm_100.norm_sub_le a.1 a'.1
  have e := a.2.2
  have e' := a'.2.2
  rw [a.2.1 b] at e
  rw [a'.2.1 b'] at e'
  simp only [e, e', a.2.1 b, a'.2.1 b'] at k
  exact k
theorem aeval_option_eq_eval_map (uniform_points_of_dehomogenization_2 : algebraic_dependence_condition_2) (hT : T ∈ 𝒯) (τ : ℝ) : ∀ᶠ s in atTop, bilinear_indexed_matrix (associated_submodule θ i₀) T c.N (τ, s) := by
  refine mem_iff_ultrafilter.2 fun 𝒰 le => by_contra fun n => ?_
  have k := Ultrafilter.eventually_not.2 n
  simp only [bilinear_indexed_matrix, not_forall, associated_submodule, Set.mem_setOf_eq] at k
  obtain ⟨z, hz⟩ := (k.mono fun s ⟨_, ⟨x, a, b, e⟩, f, g, q⟩ => (⟨x, ⟨a, b⟩, e ▸ f, e ▸ g, e ▸ q⟩ :
    ∃ x, (x ∈ D.X ∧ θ x i₀ ≠ 0) ∧ (∀ i, ‖exists_intermediate_field_with_indep_generators θ i₀ x i‖ ≤ 1) ∧ (∀ i ∈ T, ∀ η : ℝ, ‖exists_intermediate_field_with_indep_generators θ i₀ x i‖ ≤ η → 1 ≤ τ * η) ∧ ¬ ∃ I : Fin c.N → κ,
      ∀ v v' (δ ε : ℝ), associated_submodule θ i₀ v → associated_submodule θ i₀ v' → s * δ ≤ 1 → (∀ i, ‖v i - exists_intermediate_field_with_indep_generators θ i₀ x i‖ ≤ δ) → (∀ i, ‖v' i - exists_intermediate_field_with_indep_generators θ i₀ x i‖ ≤ δ) → 0 ≤ ε →
        (∀ a, ‖v (I a) - v' (I a)‖ ≤ ε) → ∀ i, ‖v i - v' i‖ ≤ s * ε)).choice
  obtain ⟨u, -, t⟩ := (isCompact_closedBall (0 : κ → ℂ) 1).ultrafilter_le_nhds (𝒰.map fun s => exists_intermediate_field_with_indep_generators θ i₀ (z s))
    (le_principal_iff.2 (hz.mono fun _ a => mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg zero_le_one).2 a.2.1)))
  replace t : Tendsto (fun s => exists_intermediate_field_with_indep_generators θ i₀ (z s)) 𝒰 (𝓝 u) := t
  obtain ⟨-, y, mixed_anticommutator_eq_scaled_delta, -, -, y2⟩ := exists_matrix_family_of_nonzero_product c h three_pos 𝒰 (hz.mono fun _ a => a.1) t hT (Finset.prod_ne_zero_iff.2 fun k a e => by
    have := ge_of_tendsto ((tendsto_pi_nhds.1 t k).norm.const_mul τ) (hz.mono fun _ q => q.2.2.1 k a _ le_rfl)
    rw [e, norm_zero, mul_zero] at this
    exact not_lt.2 this one_pos)
  obtain ⟨I, L, W, tez_100, h_loc_19327, twm_100⟩ := exists_column_choice_for_det_product c h hA uniform_points_of_dehomogenization_2 ⟨y, mixed_anticommutator_eq_scaled_delta, y2⟩
  obtain ⟨r, tendsto_inv_pow_at_top_zero, analytic_tensor_entry⟩ := Metric.mem_nhds_iff.1 tez_100
  obtain ⟨s, a, s1, s2, mul_vec_eq_zero_of_det_ne_zero⟩ := (hz.and ((t.eventually (ball_mem_nhds u (half_pos tendsto_inv_pow_at_top_zero))).and
    (le ((eventually_ge_atTop L).and (eventually_ge_atTop (2 / r)))))).exists
  refine a.2.2.2 ⟨I, fun v v' δ ε b b' d e e' ε0 f i => ?_⟩
  have w : ∀ v : κ → ℂ, (∀ i, ‖v i - exists_intermediate_field_with_indep_generators θ i₀ (z s) i‖ ≤ δ) → v ∈ W := fun v e => analytic_tensor_entry (by
    have d0 : 0 ≤ δ := (norm_nonneg _).trans (e i)
    have d1 : dist v (exists_intermediate_field_with_indep_generators θ i₀ (z s)) ≤ δ := (dist_eq_norm _ _).trans_le ((pi_norm_le_iff_of_nonneg d0).2 e)
    have d2 := (mul_le_mul_of_nonneg_right mul_vec_eq_zero_of_det_ne_zero d0).trans d
    rw [div_mul_eq_mul_div, div_le_one tendsto_inv_pow_at_top_zero] at d2
    exact (dist_triangle _ _ _).trans_lt ((add_lt_add_of_le_of_lt d1 s1).trans_le (by linarith)))
  exact (norm_le_pi_norm (v - v') i).trans ((twm_100 v (w v e) v' (w v' e') b b').trans
    (mul_le_mul s2 ((pi_norm_le_iff_of_nonneg ε0).2 f) (norm_nonneg _) (h_loc_19327.trans s2)))
theorem valuation_bound_of_derivation_stability (hT : T ∈ 𝒯) (m : y ∈ D.X) (n : θ y i₀ ≠ 0) {I : Fin c.N → κ} {s : ℝ} (s0 : 0 < s) (u1 : ∀ k ∈ T, s⁻¹ ≤ ‖exists_intermediate_field_with_indep_generators θ i₀ y k‖)
    (exists_eval_growth_lipschitz : ∀ v v', associated_submodule θ i₀ v → associated_submodule θ i₀ v' → ‖v - exists_intermediate_field_with_indep_generators θ i₀ y‖ ≤ s⁻¹ → ‖v' - exists_intermediate_field_with_indep_generators θ i₀ y‖ ≤ s⁻¹ → ‖v - v'‖ ≤ s * ‖v ∘ I - v' ∘ I‖) :
    ∃ σ, DifferentiableOn ℂ σ (ball (exists_intermediate_field_with_indep_generators θ i₀ y ∘ I) (s⁻¹ * (s⁻¹ / 2))) ∧ σ (exists_intermediate_field_with_indep_generators θ i₀ y ∘ I) = c.cd y ∧
      ∀ w ∈ ball (exists_intermediate_field_with_indep_generators θ i₀ y ∘ I) (s⁻¹ * (s⁻¹ / 2)), σ w ∈ c.Ω ∧ exists_intermediate_field_with_indep_generators θ i₀ (c.pt (σ w)) ∘ I = w := by
  have d0 := inv_pos.2 s0
  have valuation_int_eq_one_of_not_dvd_1 : associated_submodule θ i₀ (exists_intermediate_field_with_indep_generators θ i₀ y) := ⟨y, m, n, rfl⟩
  have map_partial_sum : exists_intermediate_field_with_indep_generators θ i₀ (c.pt (c.cd y)) = exists_intermediate_field_with_indep_generators θ i₀ y := by rw [(c.bij.2 y m).2.1]
  generalize exists_intermediate_field_with_indep_generators θ i₀ y = u at *
  let O := {v ∈ c.Ω | θ (c.pt v) i₀ ≠ 0 ∧ ‖exists_intermediate_field_with_indep_generators θ i₀ (c.pt v) - u‖ < s⁻¹}
  have o : IsOpen O := isOpen_iff_mem_nhds.2 fun v a => Eventually.and (c.op.1.mem_nhds a.1) (((hA i₀ v a.1).continuousAt.eventually_ne a.2.1).and
    (((ana_103 c hA id a.1 a.2.1).continuousAt.sub continuousAt_const).norm.eventually_lt continuousAt_const a.2.2))
  have io : ∀ v ∈ O, associated_submodule θ i₀ (exists_intermediate_field_with_indep_generators θ i₀ (c.pt v)) := fun v a => ⟨_, (c.bij.1 v a.1).1, a.2.1, rfl⟩
  have local_congruence_of_intertwining : ∀ x ∈ D.X, θ x i₀ ≠ 0 → ‖exists_intermediate_field_with_indep_generators θ i₀ x - u‖ < s⁻¹ → c.cd x ∈ O := fun x a b e =>
    ⟨(c.bij.2 x a).1, (c.bij.2 x a).2.1.symm ▸ ⟨b, e⟩⟩
  obtain ⟨b, hb⟩ := homogeneous_dehomogenization_bound c h hT ((‖u‖ + s⁻¹ / 2) / (s⁻¹ / 2))
  have k := (isCompact_closedBall (0 : complex_coordinate_condition D.n ℝ) b).inter_right (L.lie_norm_bound _ _ _ D.mem).2.2.2.1
  have matrix_reduction_of_auxiliary_bounds := (continuous_at_gram_of_coordinates c h).mono (Set.inter_subset_right (s := closedBall 0 b))
  obtain ⟨σ, h1, h2, h3⟩ := lift (p := fun v => exists_intermediate_field_with_indep_generators θ i₀ (c.pt v) ∘ I) (v₀ := c.cd y) (ρ := s⁻¹ * (s⁻¹ / 2)) o
    (K := c.cd '' {x ∈ closedBall 0 b ∩ D.X | ‖θ x - θ x i₀ • u‖ ≤ s⁻¹ / 2 * ‖θ x i₀‖})
    (fun v a => ⟨ana_103 c hA I a.1 a.2.1, (holds_after_finite_extension.exists_chart_for_parameter_fiber h hA a.1 a.2.1).elim fun J blo_104 => inj (s := s) (ana_103 c hA I a.1 a.2.1).differentiableAt
      (ana_103 c hA J a.1 a.2.1).differentiableAt blo_104 (mem_of_superset (o.mem_nhds a) fun x e =>
        (norm_comp_sub_comp_le _ _ J).trans (exists_eval_growth_lipschitz _ _ (io x e) (io v a) e.2.2.le a.2.2.le))⟩)
    ((k.of_isClosed_subset (k.isClosed.isClosed_le (matrix_reduction_of_auxiliary_bounds.sub ((continuousOn_pi.1 matrix_reduction_of_auxiliary_bounds i₀).smul continuousOn_const)).norm
      (continuousOn_const.mul (continuousOn_pi.1 matrix_reduction_of_auxiliary_bounds i₀).norm)) (Set.sep_subset _ _)).image_of_continuousOn (c.ana_103.2.mono fun _ a => a.1.2))
    (by
      rintro _ ⟨x, ⟨a, e⟩, rfl⟩
      have z : θ x i₀ ≠ 0 := fun z => h.model.ne x a.2 (by simpa [z] using e)
      rw [galois_valuation_estimate z, mul_le_mul_iff_left₀ (norm_pos_iff.2 z)] at e
      exact local_congruence_of_intertwining x a.2 z (e.trans_lt (half_lt_self d0)))
    (fun v a e => by
      have x1 := (c.bij.1 v a.1).1
      have q : ‖exists_intermediate_field_with_indep_generators θ i₀ (c.pt v) - u‖ ≤ s⁻¹ / 2 := (exists_eval_growth_lipschitz _ _ (io v a) valuation_int_eq_one_of_not_dvd_1 a.2.2.le (by simpa using s0.le)).trans (by
        rw [mem_ball_iff_norm, map_partial_sum] at e
        exact (mul_le_mul_of_nonneg_left e.le s0.le).trans_eq (mul_inv_cancel_left₀ s0.ne' _))
      obtain ⟨γ, g, g1⟩ := hb _ x1 fun k w => (holds_after_finite_extension.norm_le_coordinate_iff (x := exists_intermediate_field_with_indep_generators θ i₀ (c.pt v))
        ⟨_, a.2.1, funext fun b => (mul_div_cancel₀ _ a.2.1).symm⟩).2 (by
          have a1 := norm_le_insert' (exists_intermediate_field_with_indep_generators θ i₀ (c.pt v)) u
          have a2 := norm_le_insert (exists_intermediate_field_with_indep_generators θ i₀ (c.pt v) k) (u k)
          have a3 : ‖exists_intermediate_field_with_indep_generators θ i₀ (c.pt v) k - u k‖ ≤ _ := norm_le_pi_norm (exists_intermediate_field_with_indep_generators θ i₀ (c.pt v) - u) k
          have le_one_sub_inv_mul := u1 k w
          rw [div_mul_eq_mul_div, le_div_iff₀ (half_pos d0)]
          exact mul_le_mul (by linarith) (by linarith) (half_pos d0).le (by positivity))
      have g2 := rescaled_vector_mem g x1
      have z := (right_coordinate_ne_zero (elimination_data_of_arithmetic_action h g x1) i₀).2 a.2.1
      refine ⟨fun v => c.cd (arithmeticAction_1 γ⁻¹ (c.pt v)), c.ana_103.2.comp ((continuous_const.matrix_mulVec continuous_id :
        Continuous (arithmeticAction_1 γ⁻¹)).comp_continuousOn (c.ana_103.1.continuousOn.mono fun _ a => a.1)) fun v a => rescaled_vector_mem (inv_mem g) (c.bij.1 v a.1).1,
        fun v a => ?_, _, ⟨arithmeticAction_1 γ (c.pt v), ⟨⟨mem_closedBall_zero_iff.2 g1, g2⟩, ?_⟩, rfl⟩, ?_⟩
      · have x1 := (c.bij.1 v a.1).1
        have p := elimination_data_of_arithmetic_action h (inv_mem g) x1
        exact ⟨local_congruence_of_intertwining _ (rescaled_vector_mem (inv_mem g) x1) ((right_coordinate_ne_zero p i₀).2 a.2.1) (projective_ratio_map (c₀ := i₀) p ▸ a.2.2), by
          rw [(c.bij.2 _ (rescaled_vector_mem (inv_mem g) x1)).2.1, projective_ratio_map p]⟩
      · rw [galois_valuation_estimate z, projective_ratio_map (elimination_data_of_arithmetic_action h g x1)]
        exact mul_le_mul_of_nonneg_right q (norm_nonneg _)
      · simp only [(c.bij.2 _ g2).2.1, ← analytic_on_complex_ball.P.matrix_mul_action_eq_comp_apply, inv_mul_cancel, analytic_on_complex_ball.P.one_matrix_action, (c.bij.1 v a.1).2])
    ⟨(c.bij.2 y m).1, (c.bij.2 y m).2.1.symm ▸ n, by simpa [map_partial_sum] using s0⟩ (by positivity)
  simp only [map_partial_sum] at h1 h2 h3
  exact ⟨σ, h1, h2, fun w a => ⟨(h3 w a).1.1, (h3 w a).2⟩⟩
omit h in
theorem low {t v} (bounded_relation_complexity_of_section_coordinate : differential_height_family_condition D t) (wed_100 : v ∈ c.Ω) (n : θ (t *ᵥ c.pt v) i₀ ≠ 0) {I : Fin c.N → κ} {w₀ : Fin c.N → ℂ} {ρ β : ℝ} (r : 0 < ρ)
    (norm_sq_mul_pow_le_sum_of_squares : ∀ y ∈ D.X, ‖c.cd y‖ ≤ β) (H : ∃ σ, DifferentiableOn ℂ σ (ball w₀ ρ) ∧ σ w₀ = c.cd (t *ᵥ c.pt v) ∧
      ∀ w ∈ ball w₀ ρ, σ w ∈ c.Ω ∧ exists_intermediate_field_with_indep_generators θ i₀ (c.pt (σ w)) ∘ I = w) :
    1 ≤ ‖(fderiv ℂ (fun v => exists_intermediate_field_with_indep_generators θ i₀ (t *ᵥ c.pt v) ∘ I) v).det‖ * (c.N.factorial * (2 * β / ρ) ^ c.N) := by
  obtain ⟨σ, h1, h2, h3⟩ := H
  have real_imag_entry_realizations := analytic_on_complex_ball.P.finite_family_inv bounded_relation_complexity_of_section_coordinate
  have m := c.bij.2 _ (bounded_relation_complexity_of_section_coordinate.2 _ (c.bij.1 v wed_100).1)
  have e : c.cd (t⁻¹ *ᵥ c.pt (σ w₀)) = v := by rw [h2, m.2.1, mulVec_mulVec, nonsing_inv_mul _ bounded_relation_complexity_of_section_coordinate.1.1, one_mulVec, (c.bij.1 v wed_100).2]
  have d : DifferentiableAt ℂ (fun v => exists_intermediate_field_with_indep_generators θ i₀ (t *ᵥ c.pt v) ∘ I) v :=
    (DifferentiableAt.comp (g := fun v => exists_intermediate_field_with_indep_generators θ i₀ (c.pt v) ∘ I) v (ana_103 c hA I m.1 (m.2.1.symm ▸ n)).differentiableAt
      (PolynomialDifferentials_2.analytic_real_estimate D c t bounded_relation_complexity_of_section_coordinate v wed_100).1.differentiableAt).congr_of_eventuallyEq
      (mem_of_superset (c.op.1.mem_nhds wed_100) fun x a => congrArg (exists_intermediate_field_with_indep_generators θ i₀ · ∘ I) (c.bij.2 _ (bounded_relation_complexity_of_section_coordinate.2 _ (c.bij.1 x a).1)).2.1.symm)
  rw [← e] at d ⊢
  refine one_le_inverse_branch_jacobian_bound (σ := fun w => c.cd (t⁻¹ *ᵥ c.pt (σ w))) d (fun w a =>
    (PolynomialDifferentials_2.analytic_real_estimate D c _ real_imag_entry_realizations _ (h3 w a).1).1.differentiableAt.comp_differentiableWithinAt w (h1 w a)) r fun w a => ?_
  have k := real_imag_entry_realizations.2 _ (c.bij.1 _ (h3 w a).1).1
  refine ⟨norm_sq_mul_pow_le_sum_of_squares _ k, ?_⟩
  rw [(c.bij.2 _ k).2.1, mulVec_mulVec, mul_nonsing_inv _ bounded_relation_complexity_of_section_coordinate.1.1, one_mulVec]
  exact (h3 w a).2
omit c h hA
theorem normalized_joint_value_eq : associated_submodule θ i₀ = fun u => u i₀ = 1 ∧ joint_value_condition D.X θ θ (u, u) := funext fun u => propext
  ⟨fun ⟨x, m, n, e⟩ => e ▸ ⟨div_self n, x, m, _, _, inv_ne_zero n, inv_ne_zero n,
    Prod.ext (funext fun _ => div_eq_inv_mul _ _) (funext fun _ => div_eq_inv_mul _ _)⟩, fun ⟨o, x, m, s, _, _, _, e⟩ => by
    obtain rfl : u = s • θ x := congrArg Prod.fst e
    have n := right_ne_zero_of_mul_eq_one o
    exact ⟨x, m, n, funext fun b => (div_eq_iff n).2 (by
      rw [Pi.smul_apply, smul_eq_mul, mul_right_comm, show s * θ x i₀ = 1 from o, one_mul])⟩⟩
theorem exists_map_of_cone_preserving {α : transform_compatible D.n ℚ} (h : D.OrderedFamilyIso D α) : ThetaOrbitSeparation D D α 0 := by
  refine ⟨h.2.2.1, ⟨by simp [ad], Submodule.span_eq_bot.2 fun _ ⟨_, _, x, u, o⟩ => ?_⟩, fun y m => (add_zero (exists_positive_trace_ratio α *ᵥ y)).symm ▸ h.2.2.2 y m⟩
  have b : D.Sub ⊥ := fun _ _ b hb => by rw [(Submodule.mem_bot ℚ).1 hb, mulVec_zero]; exact zero_mem _
  rw [o, (Submodule.mem_bot ℚ).1 ((sInf_le ⟨b, zero_mem _⟩ : D.subobject_of_weighted_submodule 0 ≤ ⊥) u), mulVec_zero]
theorem exists_exponential_counting_parameters {m b N : ℕ} {e d s : ℝ} (e0 : 0 < e) (em : e ≤ m) (s0 : 0 < s) (hs : s ≤ (m * (1 + m / e)) ^ m) (n1 : N.factorial ≤ m)
    (l : 4 * m * m ≤ b) (d0 : 0 ≤ d) (h : 1 ≤ d * (N.factorial * (2 * m / (s⁻¹ * (s⁻¹ / 2))) ^ N)) : (e / b) ^ b ≤ d := by
  have m1 : 1 ≤ m := N.factorial_pos.trans_le n1
  have power_growth_estimate_of_le_pow := N.self_le_factorial.trans n1
  have dot_product_singleton_words : (1 : ℝ) ≤ m := Nat.one_le_cast.2 m1
  have l' : (4 : ℝ) * m * m ≤ b := by exact_mod_cast l
  have evr_100 : 4 * m ≤ b / e := (le_div_iff₀ e0).2 (by nlinarith)
  have blm_100 : m * (1 + m / e) ≤ b / e := by
    rw [one_add_div e0.ne', ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by nlinarith) e0.le
  have def_100 := hs.trans (pow_le_pow_left₀ (by positivity) blm_100 m)
  have par_102 : (N.factorial : ℝ) ≤ b / e := (Nat.cast_le.2 n1).trans (by linarith)
  rw [← inv_div, inv_pow]
  generalize b / e = B at *
  have exi_122 : 1 ≤ B := by linarith
  rw [inv_le_iff_one_le_mul₀ (by positivity)]
  refine h.trans (mul_le_mul_of_nonneg_left (le_trans ?_ (pow_le_pow_right₀ exi_122 (show (m + m + 1) * N + 1 ≤ b by nlinarith))) d0)
  rw [show 2 * m / (s⁻¹ * (s⁻¹ / 2)) = s * s * (4 * m) by field_simp; norm_num, pow_succ', pow_mul, pow_succ, pow_add]
  gcongr
theorem iterate_bound_succ (j R : ℕ) : A (j + 1) R = A 1 (A j R) := Function.iterate_succ_apply' _ _ _

theorem exists_section_derivative_matrix (dyadic_quadratic_valuation_bound : holds_after_finite_extension.uniform_valuative_condition) (uniform_points_of_dehomogenization_2 : algebraic_dependence_condition_2) {F : ℕ → ℕ} {S : DerivationEmbeddingInvariance} (g : GradedFractionGenerators F) (nm : ExplicitInequalities_1 F S) (analytic_condition_of_graded_generators : differential_continuity_condition_36 F) : polynomial_boundedness (mem_succ_of_bounded_iteration F) S := by
  intro D R b sd l c hc x hx t i₀ bounded_relation_complexity_of_section_coordinate u1 n
  have B := sd.1
  have r1 : 3 ≤ R := le_trans (by norm_num) B
  have lv : Ari_100 3 R := ⟨three_pos, dvd_rfl, r1⟩
  have h := ((S.C D).base 3 three_pos dvd_rfl).1
  obtain ⟨-, -, -, -, integral_of_derivation_valuation_bounds⟩ := dyadic_quadratic_valuation_bound D c
  have hA := fun k => (integral_of_derivation_valuation_bounds _).1 (h.integral_of_derivation_valuation_bounds k).1
  have integral_block_form := nm.nm D 3 R sd lv
  have transfer_invariant_valuation_predicate := nm.transfer_invariant_valuation_predicate D D 1 0 3 3 R sd sd lv lv (fun i j => by
    rw [one_apply]; split_ifs
    exacts [Int.cast_one (R := ℚ) ▸ AckermannBounds_1.exists_int_eq_coordinate (by simp; omega) (by omega), AckermannBounds_1.zero_is_dependent (by omega)])
    (K.BoundedProjectionData.exists_bounded_local_ideal_expansion (s := K.coordinate_row_pairing B)).al (exists_map_of_cone_preserving ordered_family_iso_one)
  rw [show (fun y => (S.C D).θ 3 (exists_positive_trace_ratio (1 : transform_compatible D.n ℚ) *ᵥ y + 0)) = (S.C D).θ 3 from
    funext fun y => congrArg _ ((add_zero _).trans (one_action_eq y))] at transfer_invariant_valuation_predicate
  have vector_submodule_of_matrix : ContainsSpecialLinear_1 (F R) := (height_growth_bounds_iterate g sd 1).1
  have : K.ScaleDominates (K.product_coordinate_model_of_automorphic_norm g B) ((S.C D).r 3) 1 := ⟨integral_block_form.r⟩
  have : K.ScaleDominates (K.product_coordinate_model_of_automorphic_norm g B) c.N 0 := ⟨le_trans (by
    simpa using LinearMap.finrank_le_finrank_of_injective (f := c.B.mulVecLin) c.op.2.2.2.1) sd.2.1.1⟩
  obtain ⟨m, m1, dot_product_singleton_words, ad_cube_apply_eq_ad_apply, number_field_polynomial_data_2, core_condition_22⟩ : ∃ m : ℕ, 2 ^ (S.C D).r 3 ≤ m ∧ c.N.factorial ≤ m ∧ 4 * m * m ≤ b ∧ A 1 (A 40 (F R)) ≤ m ∧
      ∀ y ∈ D.X, ‖c.cd y‖ ≤ m := ⟨(K.product_coordinate_model_of_automorphic_norm g B).arithmetic_function_family_of_intertwining 7, K.o097893 _ _ 7, K.o097893 _ _ 7, (K.o097893 (K.product_coordinate_model_of_automorphic_norm g B) _ 9).trans (iterate_le_of_le_ninety_nine g l),
    (iterate_bound_succ 40 _).ge.trans (iterate_mono_3 g R (i := 1) (k := 7)), fun y a => (((analytic_condition_of_graded_generators.at g sd 0 7).2 c hc).2.2 y a).1⟩
  have m0 : 1 ≤ m := Nat.one_le_two_pow.trans m1
  have linear_independence_eq : (1 : ℝ) ≤ m := Nat.one_le_cast.2 m0
  obtain ⟨v, wed_100, rfl⟩ : ∃ v ∈ c.Ω, c.pt v = x := ⟨_, (c.bij.2 x hx.1).1, (c.bij.2 x hx.1).2.1⟩
  rw [(c.bij.1 v wed_100).2]
  have mixed_anticommutator_eq_scaled_delta := bounded_relation_complexity_of_section_coordinate.2 _ hx.1
  obtain ⟨T, hT, homogeneous_relation_matrix⟩ := Finset.exists_max_image _ (fun T : Finset _ => ∏ i ∈ T, ‖(S.C D).θ 3 (t *ᵥ c.pt v) i‖ / ‖(S.C D).θ 3 (t *ᵥ c.pt v)‖)
    ((h.model.exists_bounded_eliminant_of_invariant_family _ mixed_anticommutator_eq_scaled_delta).imp fun _ => And.left)
  obtain ⟨j, rfl⟩ := Finset.card_eq_one.1 (integral_block_form.one T hT)
  have e1 : exists_valuation_witnesses (S.C D) (t *ᵥ c.pt v) ≤ m * ‖exists_intermediate_field_with_indep_generators ((S.C D).θ 3) i₀ (t *ᵥ c.pt v) j‖ := (Finset.sum_le_card_nsmul _ _ _ homogeneous_relation_matrix).trans (by
    rw [nsmul_eq_mul, Finset.prod_singleton]
    refine mul_le_mul (Nat.cast_le.2 ((Finset.card_le_univ _).trans (by rwa [Fintype.card_finset, Fintype.card_fin])))
      (le_of_le_of_eq ?_ (norm_div _ _).symm) (by positivity) m.cast_nonneg
    exact div_le_div_of_nonneg_left (norm_nonneg _) (norm_pos_iff.2 n) (norm_le_pi_norm _ i₀))
  have e0 : 0 ≤ exists_valuation_witnesses (S.C D) (t *ᵥ c.pt v) := Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => by positivity
  generalize exists_valuation_witnesses (S.C D) (t *ᵥ c.pt v) = e at e0 e1 ⊢
  rcases e0.eq_or_lt with rfl | e0
  · exact ⟨fun _ => i₀, by rw [zero_div, zero_pow (by nlinarith)]; exact norm_nonneg _⟩
  have t0 : 0 < m / e := by positivity
  have e2 : 1 ≤ m / e * ‖exists_intermediate_field_with_indep_generators ((S.C D).θ 3) i₀ (t *ᵥ c.pt v) j‖ := by rwa [div_mul_eq_mul_div, one_le_div e0]
  have s1 : m / e ≤ (m * (1 + m / e)) ^ m := le_trans (by nlinarith) (le_self_pow₀ (by nlinarith) (by omega))
  have s0 := t0.trans_le s1
  obtain ⟨I, hI⟩ := polynomial_threshold_of_mono (NumberFieldPolynomials_5.exi_138 vector_submodule_of_matrix) (S := bilinear_indexed_matrix (associated_submodule ((S.C D).θ 3) i₀) {j} c.N) (normalized_joint_value_eq (θ := (S.C D).θ 3) ▸ pointed_algebra_of_bilinear_matrix K.box_parametrization_principle.local_height_condition_holds_3 vector_submodule_of_matrix integral_block_form.r transfer_invariant_valuation_predicate i₀ _)
    (aeval_option_eq_eval_map c h hA uniform_points_of_dehomogenization_2 hT) (fun τ τ' s _ le p u a a' k => p u a a' fun i o η q =>
      (k i o η q).trans (mul_le_mul_of_nonneg_right le ((norm_nonneg _).trans q))) number_field_polynomial_data_2 t0.le le_rfl _ ⟨_, mixed_anticommutator_eq_scaled_delta, n, rfl⟩ u1
    fun i o η q => e2.trans (mul_le_mul_of_nonneg_left (Finset.mem_singleton.1 o ▸ q) t0.le)
  refine ⟨I, exists_exponential_counting_parameters e0 (e1.trans (mul_le_of_le_one_right m.cast_nonneg (u1 j))) s0 le_rfl dot_product_singleton_words ad_cube_apply_eq_ad_apply (norm_nonneg _)
    (low c hA bounded_relation_complexity_of_section_coordinate wed_100 n (by positivity) core_condition_22 (valuation_bound_of_derivation_stability c h hA hT mixed_anticommutator_eq_scaled_delta n s0 (fun k o => ?_) fun w w' a a' p p' => ?_))⟩
  · rw [Finset.mem_singleton.1 o, inv_le_iff_one_le_mul₀' s0]
    exact e2.trans (mul_le_mul_of_nonneg_right s1 (norm_nonneg _))
  · exact (pi_norm_le_iff_of_nonneg (by positivity)).2 (hI w w' _ _ a a' (mul_inv_cancel₀ s0.ne').le
      (fun i => (norm_le_pi_norm (w - _) i).trans p) (fun i => (norm_le_pi_norm (w' - _) i).trans p') (norm_nonneg _)
      (norm_le_pi_norm (w ∘ I - w' ∘ I)))

end PolynomialMethods.multivariate_polynomial_condition_29.PolynomialAbsoluteValue_2
