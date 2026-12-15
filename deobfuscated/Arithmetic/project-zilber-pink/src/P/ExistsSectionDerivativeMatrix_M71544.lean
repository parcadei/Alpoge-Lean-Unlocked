import P.FiniteRelationWitnesses_M03304
import P.ExistsQuarticDuplicationMatrix_M74775
import P.ExistsFractionOfAdjoinEq_M67010
import P.ExistsRingMapsWithNilpotentImages_M64180
import P.TrdegOfIndependentCoordinatePolynomial_M99357

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.weight_submonoid.P
open Matrix Complex Filter Topology Sym_100.B finite_scale_index.analytic_on_complex_ball finite_scale_index.analytic_on_complex_ball.P finite_scale_index.fib_100.Ab finite_scale_index.H
open finite_scale_index.fib_100 (exists_auxiliary_polynomial_degree_bound SL)
open finite_scale_index.fib_100.ContinuousAnalyticMaps_1 (tendsto_diagonal_of_uniform)
open finite_scale_index.holds_after_finite_extension (HomogeneousConePresentation)
open finite_scale_index.holds_after_finite_extension.AnalyticContinuation_1 (eval_sum_elim_eq_algebra_map_mul killing_pairing_ne_zero coordinate_delta_identity pairing_projection_adjoint killing_pairing_ad_skew pairing_matrix_transform complex_structure_basis_mul_vec)
variable {D : IsHypersurfacePresentation} (c : HomogeneousConePresentation D) (hc : Lie.bounded_convex_lie_chart_laws) (ce : Lie.matrix_extension_property) (cn : smooth_continuity_condition_2) {x y : complex_coordinate_condition D.n ℝ} {g : transform_compatible D.n ℝ} {α β : transform_compatible D.n ℚ} {k : ℕ}
  {f f' : complex_coordinate_condition D.n ℝ → ℂ} {F F' : Fin (c.N + 1) → complex_coordinate_condition D.n ℝ → ℂ}

theorem diagonal_limit_congr (e : ∀ x ∈ D.X, f x = f' x) (hy : y ∈ D.X) : tendsto_diagonal_of_uniform c f y = tendsto_diagonal_of_uniform c f' y := by
  have : (fun v => f (c.pt v)) =ᶠ[𝓝 (c.cd y)] fun v => f' (c.pt v) :=
    (c.op.1.eventually_mem (c.bij.2 y hy).1).mono fun v h => e _ (c.bij.1 v h).1
  rw [tendsto_diagonal_of_uniform, tendsto_diagonal_of_uniform, e y hy, this.fderiv_eq]
theorem differential_matrix_relation (F : Fin (c.N + 1) → complex_coordinate_condition D.n ℝ → ℂ) (y : complex_coordinate_condition D.n ℝ) : exists_auxiliary_polynomial_degree_bound c F y = (of fun i => tendsto_diagonal_of_uniform c (F i) y).det := rfl
theorem auxiliary_degree_bound_congr (e : ∀ i, ∀ x ∈ D.X, F i x = F' i x) (hy : y ∈ D.X) : exists_auxiliary_polynomial_degree_bound c F y = exists_auxiliary_polynomial_degree_bound c F' y :=
  congrArg det (congrArg of (funext fun i => diagonal_limit_congr c (e i) hy))
theorem bounded_relation_complexity_of_section_coordinate (h : D.OrderedFamilyIso D α) : differential_height_family_condition D (exists_positive_trace_ratio α) :=
  ⟨⟨(isUnit_iff_isUnit_det _).1 (mulVec_injective_iff_isUnit.1 (L.bijective_mul_vec_and_image_cover h).1.1), L.hom_intertwines_ad h.2.2⟩, h.2.2.2⟩
theorem map_real_matrix_eq_complex_matrix (α : transform_compatible D.n ℚ) : (exists_positive_trace_ratio α).map ofReal = intermediate_field_of_polynomial_hypotheses α := Matrix.ext fun _ _ => ofReal_ratCast _
theorem ordered_iso_apply_mem (h : D.OrderedFamilyIso D α) (hx : x ∈ D.X) : aeval_preserves_congruence D α x ∈ D.X := h.2.2.2 x hx
theorem paired_matrix_action_mul (α β : transform_compatible D.n ℚ) (x : complex_coordinate_condition D.n ℝ) : aeval_preserves_congruence D (α * β) x = aeval_preserves_congruence D α (aeval_preserves_congruence D β x) :=
  (congrArg (· *ᵥ x) (Matrix.map_mul (f := Rat.castHom ℝ))).trans (mulVec_mulVec _ _ _).symm
theorem matrix_lift_mul_2 (α β : transform_compatible D.n ℚ) : intermediate_field_of_polynomial_hypotheses (α * β) = intermediate_field_of_polynomial_hypotheses α * intermediate_field_of_polynomial_hypotheses β := Matrix.map_mul (f := Rat.castHom ℂ)
theorem quartic_height_invariant (γ : matrix_transformation_group D.n) : sq_le_sum_norm_pow_sq (inv_height_bound_iff_mul_mem γ) k f = analytic_on_complex_ball.height_estimate_of_quartic_duplication D γ k f := funext fun x =>
  congrArg₂ (fun a b => f a / D.automorphy_factor_pow_ne_zero_and_continuous b x ^ k) (congrFun (local_approximation_bound.action_matrix_mul_vec γ) x) (Matrix.ext fun _ _ => Rat.cast_intCast _)
theorem coordinate_decomposition {M : ℕ} {κ : Type} {θ : complex_coordinate_condition D.n ℝ → κ → ℂ} (w : RationalBoxApproximation.DifferentialHeightData D M θ k) (i : κ) : D.OrthogonalTripotentDecomposition M k fun x => θ x i :=
  mul_one k ▸ (w.2 1 _).2 ⟨.X i, MvPolynomial.isHomogeneous_X ℂ i, fun _ _ => (MvPolynomial.eval_X _).symm⟩
theorem tripotent_decomposition_pow {M : ℕ} (h : D.OrthogonalTripotentDecomposition M k f) (n : ℕ) : D.OrthogonalTripotentDecomposition M (n * k) fun x => f x ^ n :=
  ⟨(intertwining_condition D).pow_mem h.1 n, fun γ i y hy => by simp only [h.2 γ i y hy]; ring⟩
theorem valuation_of_transcendence_basis {ι β : Type} [DecidableEq ι] (P : β → Prop) {F : ι → β} {f : β} (h : ∀ i, P (F i)) (h' : P f) (j i : ι) :
    P (Function.update F j f i) := (Function.forall_update_iff _ fun _ f => P f).2 ⟨h', fun _ _ => h _⟩ i
theorem integral_matrix_hypotheses_transfer {k j : ℕ} (h : 0 < k) : k * j = j + (k - 1) * j := by
  rw [← one_add_mul, Nat.add_sub_cancel' (show 1 ≤ k from h)]
theorem tripotent_decomposition_auxiliary (wo : holds_after_finite_extension.analytic_regularity_3) {M : ℕ} (h : ∀ i, D.OrthogonalTripotentDecomposition M k (F i)) : D.OrthogonalTripotentDecomposition M ((c.N + 1) * k + 1) (exists_auxiliary_polynomial_degree_bound c F) := wo D c M k F h

section
include cn
theorem automorphy_factor_action (a : differential_height_family_condition D g) (hy : y ∈ D.X) : D.automorphy_factor_pow_ne_zero_and_continuous (g.map ofReal) y ≠ 0 ∧
    ∀ g', D.automorphy_factor_pow_ne_zero_and_continuous (g' * g.map ofReal) y = D.automorphy_factor_pow_ne_zero_and_continuous g' (g *ᵥ y) * D.automorphy_factor_pow_ne_zero_and_continuous (g.map ofReal) y :=
  ((cn D).1 _ (product_automorphism_of_real a.1) y hy _ (((cn D).2.1 _ a).2 y hy)).imp_right And.left
theorem automorphy_factor_ne_zero_of_iso (h : D.OrderedFamilyIso D α) (hy : y ∈ D.X) : D.automorphy_factor_pow_ne_zero_and_continuous (intermediate_field_of_polynomial_hypotheses α) y ≠ 0 := map_real_matrix_eq_complex_matrix α ▸ (automorphy_factor_action cn (bounded_relation_complexity_of_section_coordinate h) hy).1
theorem family_action_mul (h : D.OrderedFamilyIso D β) (hx : x ∈ D.X) : sq_le_sum_norm_pow_sq (α * β) k f x = sq_le_sum_norm_pow_sq β k (sq_le_sum_norm_pow_sq α k f) x := by
  have := (automorphy_factor_action cn (bounded_relation_complexity_of_section_coordinate h) hx).2 (intermediate_field_of_polynomial_hypotheses α)
  rw [map_real_matrix_eq_complex_matrix] at this
  rw [sq_le_sum_norm_pow_sq, sq_le_sum_norm_pow_sq, sq_le_sum_norm_pow_sq, paired_matrix_action_mul, matrix_lift_mul_2, this, mul_pow, div_div]; rfl
theorem automorphic_evaluation_eq {M : ℕ} {γ : matrix_transformation_group D.n} (h : D.OrthogonalTripotentDecomposition M k f) (i : γ ∈ D.norm_kronecker_eq_mul M) (hx : x ∈ D.X) : analytic_on_complex_ball.height_estimate_of_quartic_duplication D γ k f x = f x := by
  rw [analytic_on_complex_ball.height_estimate_of_quartic_duplication, h.2 γ i x hx]
  exact mul_div_cancel_left₀ _ (pow_ne_zero _ (valuation_subring_coordinate_criterion cn (holds_after_finite_extension.NaturalScalarFamilyCondition.admissible_of_mem_level i) hx).1)
end

include hc ce
theorem exists_section_derivative_matrix (a : differential_height_family_condition D g) (hy : y ∈ D.X) {A : transform_compatible c.N ℂ} (e : D.pm (g *ᵥ y) * c.B * A = g.map ofReal * (D.pm y * c.B)) :
    D.automorphy_factor_pow_ne_zero_and_continuous (g.map ofReal) y * A.det = 1 := by
  obtain ⟨v, h, rfl⟩ : ∃ v ∈ c.Ω, c.pt v = y := ⟨_, (c.bij.2 y hy).1, (c.bij.2 y hy).2.1⟩
  have u := product_automorphism_of_real a.1
  have ga := complex_structure_equivariant a.1 (c.pt v)
  generalize g.map ofReal = g' at *
  have spe_100 : ∀ η w, D.complex_structure_intertwine D.y₀ *ᵥ η = I • η →
      killing_pairing_ne_zero D (g' *ᵥ D.e2 (c.B *ᵥ v) *ᵥ η) (c.B *ᵥ A *ᵥ w) = killing_pairing_ne_zero D η (c.B *ᵥ w) := fun η w e0 => by
    have f := holds_after_finite_extension.AnalyticContinuation_1.valuation_comparison_of_linear_forms c hc ce h e0
    have f' : D.complex_structure_intertwine (g *ᵥ c.pt v) *ᵥ g' *ᵥ D.e2 (c.B *ᵥ v) *ᵥ η = I • g' *ᵥ D.e2 (c.B *ᵥ v) *ᵥ η := by
      rw [mulVec_mulVec, ← ga, ← mulVec_mulVec, f, mulVec_smul]
    have z : ad D.L ℂ (c.B *ᵥ v) *ᵥ c.B *ᵥ w = 0 := holds_after_finite_extension.NaturalScalarFamilyCondition.wei_121 (E := (D.complex_structure_intertwine D.y₀).mulVecLin) (W := (ad D.L ℂ _).mulVecLin) holds_after_finite_extension.NaturalScalarFamilyCondition.local_polynomial
      (holds_after_finite_extension.NaturalScalarFamilyCondition.mem_of_coordinate_extension D.mem) (holds_after_finite_extension.NaturalScalarFamilyCondition.shift (complex_structure_basis_mul_vec c v)) (complex_structure_basis_mul_vec c w)
    have z' : ∀ x, killing_pairing_ne_zero D (ad D.L ℂ (c.B *ᵥ v) *ᵥ x) (c.B *ᵥ w) = 0 := fun x => by
      rw [← neg_eq_zero, ← killing_pairing_ad_skew, z, map_zero]
    have h1 : D.pm (g *ᵥ c.pt v) *ᵥ c.B *ᵥ A *ᵥ w = g' *ᵥ D.pm (c.pt v) *ᵥ c.B *ᵥ w := by
      rw [mulVec_mulVec, mulVec_mulVec, e]; simp only [← mulVec_mulVec]
    have h2 : ∀ s t, killing_pairing_ne_zero D (g' *ᵥ s) (g' *ᵥ t) = killing_pairing_ne_zero D s t := fun s t => by
      rw [pairing_matrix_transform, L.SurjectiveParabolicLieEndomorphism.scaled_mul_mem_filtration u.2 (mul_nonsing_inv _ u.1)]; exact (toBilin'_apply' _ _ _).symm
    rw [← holds_after_finite_extension.NaturalScalarFamilyCondition.projection_eq_self_of_eigenvector f', ← pairing_projection_adjoint, h1, h2, pairing_projection_adjoint, holds_after_finite_extension.NaturalScalarFamilyCondition.projection_eq_self_of_eigenvector f]
    simp only [IsHypersurfacePresentation.e2, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, map_add, map_smul,
      LinearMap.add_apply, LinearMap.smul_apply, z', smul_zero, add_zero]
  obtain ⟨G, g2, g1⟩ := exists_fraction_of_adjoin_eq c hc ce exists_bounded_polynomial_coefficients
  rw [c.op.2.2.2.2] at g1 g2
  have d : (1 + c.B * ((A - 1) * G)).det = A.det := by
    rw [det_one_add_mul_comm, Matrix.mul_assoc, g2, mul_one, add_sub_cancel]
  have k : (D.exi_101 D.y₀ * g' * D.e2 (c.B *ᵥ v) * D.exi_101 D.y₀ + (1 - D.exi_101 D.y₀))ᵀ * scaled_mul_mem_filtration D.L ℂ *
      (1 + c.B * ((A - 1) * G)) = scaled_mul_mem_filtration D.L ℂ := exists_endomorphism_of_transcendence_basis fun u x => by
    have b : ∀ s w, killing_pairing_ne_zero D (D.exi_101 D.y₀ *ᵥ s) (c.B *ᵥ w) = killing_pairing_ne_zero D s (c.B *ᵥ w) := fun s w => by
      rw [← pairing_projection_adjoint, holds_after_finite_extension.NaturalScalarFamilyCondition.negative_eigenvector_fixed_by_projection (complex_structure_basis_mul_vec c w)]
    have a := spe_100 _ (G *ᵥ x) (holds_after_finite_extension.NaturalScalarFamilyCondition.complex_structure_mul_projection D.mem u)
    rw [mulVec_mulVec x c.B, g1] at a
    rw [← pairing_matrix_transform, ← toBilin'_apply', Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, g1]
    change _ = killing_pairing_ne_zero D u x
    simp only [add_mulVec, sub_mulVec, one_mulVec, ← mulVec_mulVec, map_add, map_sub, LinearMap.add_apply,
      LinearMap.sub_apply, b, a, pairing_projection_adjoint, holds_after_finite_extension.NaturalScalarFamilyCondition.projection_eq_self_of_eigenvector (holds_after_finite_extension.NaturalScalarFamilyCondition.complex_structure_mul_projection D.mem _)]
    ring
  have := congrArg det k
  rw [det_mul, det_mul, det_transpose, d, mul_right_comm] at this
  rw [IsHypersurfacePresentation.automorphy_factor_pow_ne_zero_and_continuous, holds_after_finite_extension.AnalyticMap_3.lower_right_block c h]
  exact mul_right_cancel₀ (killing_det_ne_zero D.mem) (this.trans (one_mul _).symm)

theorem exists_germ_transform_matrix (a : differential_height_family_condition D g) (hy : y ∈ D.X) : ∃ T : transform_compatible c.N ℂ, D.automorphy_factor_pow_ne_zero_and_continuous (g.map ofReal) y * T.det = 1 ∧
    D.pm (g *ᵥ y) * c.B * T = g.map ofReal * (D.pm y * c.B) ∧ ∀ h, D.DifferentiablePointGerm h → ∃ r, ∀ f, D.DifferentiablePointGerm f →
      tendsto_diagonal_of_uniform c (fun x => h x * f (g *ᵥ x)) y = tendsto_diagonal_of_uniform c f (g *ᵥ y) ᵥ* eval_sum_elim_eq_algebra_map_mul (h y) r (h y • T) := by
  obtain ⟨G, g1, g2⟩ := exists_fraction_of_adjoin_eq c hc ce (a.2 y hy)
  obtain ⟨m1, dot_product_singleton_words, -⟩ := c.bij.2 y hy
  have polynomial_bound_transform := aev_100 c hc ce a m1 (G := G) (by rw [dot_product_singleton_words]; exact g1)
  rw [dot_product_singleton_words] at polynomial_bound_transform
  have e : D.pm (g *ᵥ y) * c.B * (G * (g.map ofReal * (D.pm y * c.B))) = g.map ofReal * (D.pm y * c.B) := by
    rw [← Matrix.mul_assoc, g2, ← Matrix.mul_assoc, ← automorphism_intertwines_projection a.1]
    exact ext_iff_mulVec.2 fun w => by simp only [← mulVec_mulVec, projection_mul_vec_idempotent hy]
  generalize G * (g.map ofReal * (D.pm y * c.B)) = T at polynomial_bound_transform e
  have d := fun f (a : D.DifferentiablePointGerm f) y hy => (((pull_differentiable_germ_iff c).1 a).differentiableAt (c.op.1.mem_nhds (c.bij.2 y hy).1)).hasFDerivAt
  refine ⟨T, exists_section_derivative_matrix c hc ce a hy e, e, fun h o => ⟨fun q => fderiv ℂ (fun v => h (c.pt v)) (c.cd y) (Pi.single q 1), fun f o' => ?_⟩⟩
  refine Eq.trans ?_ (congrFun (holds_after_finite_extension.AnalyticContinuation_1.row_mul_block_matrix (fun _ => f (g *ᵥ y))
    (fun _ => fderiv ℂ (fun v => f (c.pt v)) (c.cd (g *ᵥ y))) _ _ _) 0).symm
  have b := (d h o y hy).mul (HasFDerivAt.comp (g := fun v => f (c.pt v)) (c.cd y)
    (by rw [dot_product_singleton_words]; exact d f o' _ (a.2 y hy)) polynomial_bound_transform)
  rw [tendsto_diagonal_of_uniform, (b.congr_of_eventuallyEq (f₁ := fun v => h (c.pt v) * f (g *ᵥ c.pt v)) ((c.op.1.eventually_mem m1).mono fun v wed_100 => by
    simp only [Pi.mul_apply, Function.comp, (c.bij.2 _ (a.2 _ (c.bij.1 v wed_100).1)).2.1])).fderiv, mul_comm]
  refine congrArg (Fin.cons _) (funext fun q => ?_)
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul,
    Function.comp, dot_product_singleton_words, (c.bij.2 _ (a.2 y hy)).2.1, smul_mulVec, map_smul]
  exact add_comm _ _

theorem automorphy_transformation_formula (a : differential_height_family_condition D g) (hy : y ∈ D.X) (o : D.DifferentiablePointGerm f) (o' : ∀ i, D.DifferentiablePointGerm (F i)) :
    exists_auxiliary_polynomial_degree_bound c (fun i x => f x * F i (g *ᵥ x)) y * D.automorphy_factor_pow_ne_zero_and_continuous (g.map ofReal) y = f y ^ (c.N + 1) * exists_auxiliary_polynomial_degree_bound c F (g *ᵥ y) := by
  obtain ⟨T, j, -, h⟩ := exists_germ_transform_matrix c hc ce a hy
  obtain ⟨r, h⟩ := h f o
  rw [differential_matrix_relation, differential_matrix_relation, show (of fun i => tendsto_diagonal_of_uniform c (fun x => f x * F i (g *ᵥ x)) y) =
    (of fun i => tendsto_diagonal_of_uniform c (F i) (g *ᵥ y)) * eval_sum_elim_eq_algebra_map_mul (f y) r (f y • T) from funext fun i => h _ (o' i), det_mul, coordinate_delta_identity, det_smul,
    Fintype.card_fin]
  linear_combination f y ^ (c.N + 1) * (of fun i => tendsto_diagonal_of_uniform c (F i) (g *ᵥ y)).det * j

include cn
theorem det_scaled_derivations (hy : y ∈ D.X) (o : D.DifferentiablePointGerm f) (o' : ∀ i, D.DifferentiablePointGerm (F i)) :
    exists_auxiliary_polynomial_degree_bound c (fun i x => f x * F i x) y = f y ^ (c.N + 1) * exists_auxiliary_polynomial_degree_bound c F y := by
  have := automorphy_transformation_formula c hc ce (g := 1) ⟨⟨by simp, by simp⟩, by simp⟩ hy o o'
  rw [Matrix.map_one _ ofReal_zero ofReal_one, automorphy_factor_one cn hy, mul_one] at this
  simpa only [one_mulVec] using this
omit hc ce in
theorem reciprocal_automorphy_factor_formula (h : D.OrderedFamilyIso D α) (k : ℕ) : D.DifferentiablePointGerm fun x => 1 / D.automorphy_factor_pow_ne_zero_and_continuous (intermediate_field_of_polynomial_hypotheses α) x ^ k :=
  differentiable_germ_div_pow (f := fun _ => 1) ((intertwining_condition D).one_mem).1 (automorphy_factor_mem cn _).1 (fun _ => automorphy_factor_ne_zero_of_iso cn h) k
theorem auxiliary_polynomial_norm_bound (h : D.OrderedFamilyIso D α) (hy : y ∈ D.X) (o : ∀ i, D.DifferentiablePointGerm (F i)) :
    exists_auxiliary_polynomial_degree_bound c (fun i => sq_le_sum_norm_pow_sq α k (F i)) y = sq_le_sum_norm_pow_sq α ((c.N + 1) * k + 1) (exists_auxiliary_polynomial_degree_bound c F) y := by
  have := automorphy_transformation_formula c hc ce (bounded_relation_complexity_of_section_coordinate h) hy (reciprocal_automorphy_factor_formula cn h k) o
  have j := automorphy_factor_ne_zero_of_iso cn h hy
  rw [map_real_matrix_eq_complex_matrix] at this
  rw [auxiliary_degree_bound_congr c (F := fun i => sq_le_sum_norm_pow_sq α k (F i)) (F' := fun i x => 1 / D.automorphy_factor_pow_ne_zero_and_continuous (intermediate_field_of_polynomial_hypotheses α) x ^ k * F i (exists_positive_trace_ratio α *ᵥ x))
    (fun i x _ => (one_div_mul_eq_div _ _).symm) hy,
    eq_div_of_mul_eq j this, sq_le_sum_norm_pow_sq, pow_succ _ (_ * k), pow_mul', _root_.one_div_pow, one_div_mul_eq_div, div_div]
  rfl

omit hc ce cn in
theorem exists_orthogonal_decomposition (lv : finite_scale_index.F.CanonicalHeights_1) (wo : holds_after_finite_extension.analytic_regularity_3) (sl : SL) {C : D.LevelIndexedCoordinateFamily} (w : RationalBoxApproximation.DifferentialHeightData D 3 (C.θ 3) k) (h : D.OrderedFamilyIso D α) : ∃ M, 0 < M ∧ 3 ∣ M ∧
    (∀ i, D.OrthogonalTripotentDecomposition M k (sq_le_sum_norm_pow_sq α k (exists_rational_intertwiner_of_weight_vanishing C i))) ∧ ∀ a, D.OrthogonalTripotentDecomposition M (k * ((c.N + 1) * k + 1)) (map_polynomial_family_comp C c k α a) := by
  obtain ⟨M, p, s⟩ := (sl D α h).1 3 three_pos
  have a1 : ∀ i, D.OrthogonalTripotentDecomposition (3 * M) k (exists_rational_intertwiner_of_weight_vanishing C i) := fun i => tripotent_decomposition_transfer lv (dvd_mul_right _ _) (coordinate_decomposition w i)
  have a2 : ∀ i, D.OrthogonalTripotentDecomposition (3 * M) k (sq_le_sum_norm_pow_sq α k (exists_rational_intertwiner_of_weight_vanishing C i)) := fun i => tripotent_decomposition_transfer lv (dvd_mul_left _ _) (s k (exists_rational_intertwiner_of_weight_vanishing C i) (coordinate_decomposition w i))
  refine ⟨3 * M, by positivity, dvd_mul_right _ _, a2, fun a => ?_⟩
  have a3 : ∀ i, D.OrthogonalTripotentDecomposition (3 * M) k ((exists_rational_intertwiner_of_weight_vanishing C ∘ a.1) i) := fun i => a1 (a.1 i)
  have := tripotent_decomposition_mul (tripotent_decomposition_auxiliary c wo (valuation_of_transcendence_basis _ a3 (a2 a.2.2) a.2.1)) (tripotent_decomposition_pow (tripotent_decomposition_auxiliary c wo a3) (k - 1))
  rw [integral_matrix_hypotheses_transfer w.1]
  unfold map_polynomial_family_comp
  exact this

omit c in
theorem bounded_rename_monomial_mul_var (lv : finite_scale_index.F.CanonicalHeights_1) (wo : holds_after_finite_extension.analytic_regularity_3) (sl : SL) : entries_mem_product_coordinate_model := fun D C c k w α h a => by
  obtain ⟨M, -, -, a1, a2⟩ := exists_orthogonal_decomposition c lv wo sl w h
  refine ⟨(a2 a).1, fun γ i x hx => ⟨?_, ?_⟩⟩
  · refine congrArg (· * _) (auxiliary_degree_bound_congr c (fun j y hy => ?_) hx)
    rcases eq_or_ne j a.2.1 with rfl | n
    · rw [Function.update_self, Function.update_self, family_action_mul cn h hy, quartic_height_invariant, sq_le_sum_norm_pow_sq, sq_le_sum_norm_pow_sq, 
        automorphic_evaluation_eq cn (f := exists_rational_intertwiner_of_weight_vanishing C a.2.2) (coordinate_decomposition w _) i (ordered_iso_apply_mem h hy)]
    · rw [Function.update_of_ne n, Function.update_of_ne n]
  have g := (lv D 3).2 γ (holds_after_finite_extension.NaturalScalarFamilyCondition.admissible_of_mem_level i)
  have t : ∀ i, ∀ y ∈ D.X, exists_rational_intertwiner_of_weight_vanishing C i y = sq_le_sum_norm_pow_sq (inv_height_bound_iff_mul_mem γ) k (exists_rational_intertwiner_of_weight_vanishing C i) y := fun j y hy => by
    rw [quartic_height_invariant]; exact (automorphic_evaluation_eq cn (coordinate_decomposition w j) i hy).symm
  have e1 := auxiliary_polynomial_norm_bound c hc ce cn (k := k) (F := exists_rational_intertwiner_of_weight_vanishing C ∘ a.1) g hx fun _ => (coordinate_decomposition w _).1.1
  have e2 := auxiliary_polynomial_norm_bound c hc ce cn (k := k) (F := Function.update (exists_rational_intertwiner_of_weight_vanishing C ∘ a.1) a.2.1 (sq_le_sum_norm_pow_sq α k (exists_rational_intertwiner_of_weight_vanishing C a.2.2))) g hx
    ((Function.forall_update_iff _ fun _ f => D.DifferentiablePointGerm f).2 ⟨(a1 _).1.1, fun _ _ => (coordinate_decomposition w _).1.1⟩)
  rw [map_polynomial_family_comp, (auxiliary_degree_bound_congr c (F := exists_rational_intertwiner_of_weight_vanishing C ∘ a.1) (fun j => t (a.1 j)) hx).trans e1, (auxiliary_degree_bound_congr c (F := Function.update (exists_rational_intertwiner_of_weight_vanishing C ∘ a.1) a.2.1
    (sq_le_sum_norm_pow_sq (α * inv_height_bound_iff_mul_mem γ) k (exists_rational_intertwiner_of_weight_vanishing C a.2.2))) (fun j y hy => ?_) hx).trans e2, quartic_height_invariant, quartic_height_invariant, analytic_on_complex_ball.height_estimate_of_quartic_duplication, analytic_on_complex_ball.height_estimate_of_quartic_duplication,
    analytic_on_complex_ball.height_estimate_of_quartic_duplication, map_polynomial_family_comp, div_pow, div_mul_div_comm, ← pow_mul, ← pow_add, ← mul_one_add, Nat.add_sub_cancel' (show 1 ≤ k from w.1), mul_comm k]
  rcases eq_or_ne j a.2.1 with rfl | n
  · rw [Function.update_self, Function.update_self, family_action_mul cn g hy]
  · rw [Function.update_of_ne n, Function.update_of_ne n]; exact t _ y hy

end finite_scale_index.weight_submonoid.P
