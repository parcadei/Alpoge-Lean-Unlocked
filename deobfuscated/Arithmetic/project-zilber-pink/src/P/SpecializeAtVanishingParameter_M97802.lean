import P.WittFiltrationFinsetProd_M77555
import P.AdditionFormulaDerivatives_M27141

set_option autoImplicit false
noncomputable section
namespace ArithmeticMatrix.G
open Matrix Complex MvPolynomial Filter Topology Metric finite_scale_index finite_scale_index.GroupActions finite_scale_index.finite_family_element ArithmeticMatrix.A PeriodDomainRepresentation
open SiegelGeometry (WittCoordinateLift power_series_order_ideal stacked_period_matrix exists_uniform_residue_bound complex_family_growth)
open SiegelGeometry.holds_for_admissible_forms (sym)
open Sym_100.AnalyticCoordinates_1 (analytic_on_complex_ball)

theorem function_algebra_obstruction (ch : N.analytic_matrix_condition_17) (weighted_projectors_mul_inverse : N.zilber_pink_height_bound_13) {D : IsHypersurfacePresentation} {y : ℂ → complex_coordinate_condition D.n ℝ} {Q : ℂ → transform_compatible D.n ℂ} (ar : ∀ t ∈ ball (0 : ℂ) 1, y t ∈ D.X)
    (cl : ∀ t ∈ ball (0 : ℂ) 1, finite_scale_index.G.column_condition D (y t) (Q t)) (j) : ∃ p q : MvPolynomial _ ℂ, eval (exists_uniform_residue_bound Q 0) p ≠ 0 ∧
      ∀ t ∈ ball (0 : ℂ) 1, eval (exists_uniform_residue_bound Q t) p * D.co D.y₀ (y t) j = eval (exists_uniform_residue_bound Q t) q := by
  have h0 := base_point_mem D
  have z0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := Metric.mem_ball_self one_pos
  have k := fun t ht => ((ch D).1 _ h0).2 _ (ar t ht)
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
  refine ⟨(Matrix.of M).det, ((Matrix.of M).adjugate *ᵥ r) j, ?_, fun t ht => ?_⟩
  · rw [RingHom.map_det, leibniz_defect_le_1, hS, LinearMap.toMatrix'_id, det_one]
    exact one_ne_zero
  · have w := differential_height_of_fixed_vector h0 (k t ht).1
    have e1 : T (Q t) (D.co D.y₀ (y t)) = ((1 - D.exi_101 D.y₀ - D.pm D.y₀) * Q t, 0) := by
      refine Prod.ext (ext_iff_mulVec.2 fun u => ?_) ?_
      · have := quadratic_exp_projection_components w ((addition_formula_derivatives weighted_projectors_mul_inverse h0 (k t ht).1 (k t ht).2.1).2 _ (differential_height_mul_vec (ar t ht) (cl t ht).1 u))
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
    exact spe_100.symm

def specialize_at_vanishing_parameter (G : ℕ) : Matrix (Fin G) (power_series_order_ideal G) ℂ := fromCols 1 0
theorem first_projection_mul_from_rows {G : ℕ} (S T : WittCoordinateLift G) : specialize_at_vanishing_parameter G * fromRows S T = S := by simp [specialize_at_vanishing_parameter, fromCols_mul_fromRows]
theorem lower_projection_mul_from_rows {G : ℕ} (S T : WittCoordinateLift G) : lo G * fromRows S T = T := by simp [lo, fromCols_mul_fromRows]
section
variable {N N' : Type} [Fintype N] [DecidableEq N] [Fintype N'] [DecidableEq N']
theorem diagonal_blocks_factor_projection {p : Matrix N N ℂ} {p' : Matrix N' N' ℂ} {Q} (h : column_condition (fromBlocks p 0 0 p') (fromBlocks 1 0 0 0) Q) :
    ((1 - p) * Q.toBlocks₁₁ = 0 ∧ ∃ u, Q.toBlocks₁₁ * u = p) ∧ (1 - p') * Q.toBlocks₂₂ = 0 ∧ ∃ u, Q.toBlocks₂₂ * u = p' := by
  obtain ⟨⟨h1, u, h2⟩, h3⟩ := h
  rw [← fromBlocks_toBlocks Q] at h1 h2 h3
  rw [← fromBlocks_toBlocks u] at h2
  rw [one_sub_block_diagonal, ← fromBlocks_zero] at h1
  simp only [fromBlocks_multiply, fromBlocks_inj, Matrix.zero_mul, Matrix.mul_zero, Matrix.one_mul, Matrix.mul_one, add_zero,
    zero_add] at h1 h2 h3
  simp only [h3.2.1, ← h3.2.2.1, Matrix.zero_mul, add_zero, zero_add] at h2
  exact ⟨⟨h1.1, _, h2.1⟩, h1.2.2.2, _, h2.2.2.2⟩
omit [Fintype N] [DecidableEq N] [Fintype N'] [DecidableEq N'] in
theorem period_lattice_transform_block_diagonal {m : ℕ} (q : _ → Matrix N N ℂ) (q' : _ → Matrix N' N' ℂ) (z : Fin m → ℂ) :
    period_lattice_transform (fun a => fromBlocks (q a) 0 0 (q' a)) z = fromBlocks (period_lattice_transform q z) 0 0 (period_lattice_transform q' z) := by
  ext (i | i) (k | k) <;> simp [period_lattice_transform, Matrix.sum_apply]
end
variable {g r L M : ℕ} {B : PeriodDomainRepresentation g}
def elimination_ideal (x : B.P r) : Matrix (power_series_order_ideal (g + r) ⊕ Fin B.D.n) (power_series_order_ideal (g + r) ⊕ Fin B.D.n) ℂ := fromBlocks (stacked_period_matrix x.1 * lo (g + r)) 0 0 (B.D.exi_101 x.2)

theorem analytic_disc_rigidity (a : EmbeddingWeightHypotheses) (x : LieHeightHypotheses) {z : ℂ → B.P r} {Q} {n : ℕ} (m : ∀ t ∈ ball (0 : ℂ) 1, (z t).2 ∈ B.D.X) (integral_of_derivation_valuation_bounds : SiegelGeometry.DifferentiablePointGerm fun t => smooth_transition_chain_rule (z t))
    (ho : SiegelGeometry.DifferentiablePointGerm (exists_uniform_residue_bound Q)) (cl : ∀ t ∈ ball (0 : ℂ) 1, column_condition (elimination_ideal (z t)) (fromBlocks 1 0 0 0) (Q t)) (rk : complex_family_growth n (exists_uniform_residue_bound Q)) :
    complex_family_growth n fun t => smooth_transition_chain_rule (z t) := by
  have z0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  suffices ∀ j, ∃ p q : MvPolynomial _ ℂ, eval (exists_uniform_residue_bound Q 0) p ≠ 0 ∧ ∀ t ∈ ball (0 : ℂ) 1, eval (exists_uniform_residue_bound Q t) p * smooth_transition_chain_rule (z t) j = eval (exists_uniform_residue_bound Q t) q from
    (a.G.f.siegel_polynomial_condition_4 _ _ n _ _ ho integral_of_derivation_valuation_bounds rk).2 fun j => (this j).elim fun p ⟨q, h1, h2⟩ => ⟨.C p * .X - .C q, ⟨0, z0, fun e => h1 (by
      simpa [Polynomial.coeff_C] using congrArg (·.coeff 1) e)⟩, fun t u => by simp [h2 t u]⟩
  rintro (j | j)
  · obtain ⟨u, hu⟩ := (diagonal_blocks_factor_projection (cl 0 z0)).1.2
    let K := MvPolynomial ((power_series_order_ideal (g + r) ⊕ Fin B.D.n) × (power_series_order_ideal (g + r) ⊕ Fin B.D.n)) ℂ
    let P := fun A : Matrix (Fin (g + r)) (power_series_order_ideal (g + r)) ℂ => A.map (C : ℂ → K) *
      (of fun i k => MvPolynomial.X (.inl i, .inl k) : SiegelGeometry.upper_half_plane_relation (g + r) K) * (u * stacked_period_matrix (0 : WittCoordinateLift (g + r))).map (C : ℂ → K)
    have e : ∀ t A, (eval (exists_uniform_residue_bound Q t)).mapMatrix (P A) = A * (Q t).toBlocks₁₁ * (u * stacked_period_matrix (0 : WittCoordinateLift (g + r))) := fun t A => by
      rw [RingHom.mapMatrix_apply, Matrix.map_mul, Matrix.map_mul]
      congr 1
      exacts [congrArg₂ _ (Matrix.ext fun _ _ => eval_C _) (Matrix.ext fun _ _ => eval_X _), Matrix.ext fun _ _ => eval_C _]
    refine ⟨(P (lo (g + r))).det, (P (specialize_at_vanishing_parameter (g + r)) * (P (lo (g + r))).adjugate) j.1 j.2, ?_, fun t ht => ?_⟩
    · rw [RingHom.map_det, e, Matrix.mul_assoc, ← Matrix.mul_assoc _ u, hu, Matrix.mul_assoc, lo_mul_stacked_period_matrix, lo_mul_stacked_mul, det_one]
      exact one_ne_zero
    · have c := (diagonal_blocks_factor_projection (cl t ht)).1.1
      rw [sub_mul, one_mul, sub_eq_zero] at c
      have c' : (eval (exists_uniform_residue_bound Q t)).mapMatrix (P (specialize_at_vanishing_parameter (g + r))) = (z t).1 * (eval (exists_uniform_residue_bound Q t)).mapMatrix (P (lo (g + r))) := by
        rw [e, e, ← Matrix.mul_assoc (z t).1, ← Matrix.mul_assoc (z t).1]
        conv_lhs => rw [c, ← Matrix.mul_assoc, ← Matrix.mul_assoc (specialize_at_vanishing_parameter (g + r)), ← Matrix.mul_assoc (specialize_at_vanishing_parameter (g + r)), stacked_period_matrix, first_projection_mul_from_rows, Matrix.mul_assoc]
      refine Eq.symm (congrFun (congrFun (show (eval (exists_uniform_residue_bound Q t)).mapMatrix _ = eval (exists_uniform_residue_bound Q t) (P (lo (g + r))).det • (z t).1 from ?_) j.1) j.2)
      rw [map_mul, c', RingHom.map_adjugate, mul_assoc, mul_adjugate, RingHom.map_det, mul_smul_comm, mul_one]
  · obtain ⟨p, q, h⟩ := function_algebra_obstruction x.ch x.aut (Q := fun t => (Q t).toBlocks₂₂) m (fun t u => (diagonal_blocks_factor_projection (cl t u)).2) j
    exact ⟨rename (Prod.map .inr .inr) p, rename (Prod.map .inr .inr) q, by simp only [eval_rename]; exact h⟩

theorem invariant_forms_comparison (a : EmbeddingWeightHypotheses) (x : LieHeightHypotheses) (exists_square_decomposition_of_quartic : analytic_hypothesis_2) (G : SignedConeAction B r L M) {l : B.L r} {y} (exists_spanning_field_generators : lie_subspace_compatible l y) :
    ∃ (q : _ → holds_after_finite_extension.upper_half_plane_relation G.exists_iterate_stable_prime_subset ℂ) (η : holds_after_finite_extension.invariant_forms_submodule G.exists_iterate_stable_prime_subset → Fin (dyadic_quadratic_valuation_bound l y) → ℂ) (R : holds_after_finite_extension.invariant_forms_submodule G.exists_iterate_stable_prime_subset → holds_after_finite_extension.upper_half_plane_relation G.exists_iterate_stable_prime_subset ℂ),
      (∀ w, fromBlocks 1 0 0 0 * period_lattice_transform q w = period_lattice_transform q w * fromBlocks 1 0 0 0) ∧ (∀ z ∈ B.X r, ∀ w, (1 - elimination_ideal z) * period_lattice_transform q w = 0 → z ∈ analytic_sequence_of_auxiliary_hypotheses l y) ∧
      ∀ v ∈ G.exists_iterate_stable_prime_subset.X, G.field_range_le_of_ratios_generate v ∈ analytic_sequence_of_auxiliary_hypotheses l y → (AnalyticAt ℂ η v ∧ analytic_on_complex_ball R v) ∧ (1 - elimination_ideal (G.field_range_le_of_ratios_generate v)) * period_lattice_transform q (η v) = 0 ∧
        period_lattice_transform q (η v) * R v * elimination_ideal (G.field_range_le_of_ratios_generate v) = elimination_ideal (G.field_range_le_of_ratios_generate v) := by
  obtain ⟨⟨Ω, Φ, op, -, m0, e0, im, ana_103, scalar_eq_zero_of_tangent_relation, Ξ, b, h⟩, -⟩ := exists_square_decomposition_of_quartic g r B l y exists_spanning_field_generators
  generalize dyadic_quadratic_valuation_bound l y = m at *
  have product_mem_shifted_level : analytic_sequence_of_auxiliary_hypotheses l y ⊆ B.X r := fun z u => ⟨u.1.1, ((B.prod_map_permuted_ratio.2.1 _ _).1 u.2.1).2⟩
  have distinguished_field_element_1 := product_mem_shifted_level (im.le ⟨0, m0, e0⟩)
  have o := distinguished_field_element_1.2
  have pri_104 := (a.l.analytic_matrix_condition_20 g r _ distinguished_field_element_1.1).1.isUnit
  generalize is_admissible_matrix.exists_homogeneous_of_bounded_polynomial y.1 = F at h pri_104
  let Λ₀ := (Fintype.linearCombination ℂ (M := Fin (g + r) → Fin (g + r) → ℂ) Ξ).prod (Fintype.linearCombination ℂ b)
  replace h : ∀ w, ∀ z ∈ B.X r, (w ∈ Ω ∧ Φ w = z) ↔ (∃ k : WittCoordinateLift (g + r), k.det ≠ 0 ∧ stacked_period_matrix z.1 * k = F * fromRows (1 : WittCoordinateLift (g + r)) (of (Λ₀ w).1)) ∧
    B.D.co y.2 z.2 = (Λ₀ w).2 := h
  obtain ⟨Λ, hΛ⟩ := Λ₀.exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 fun w e => scalar_eq_zero_of_tangent_relation 0 m0
    ((HasDerivAt.unique ((ana_103 0 m0).differentiableAt.hasFDerivAt.hasLineDerivAt w) ((hasDerivAt_const _ (smooth_transition_chain_rule y)).congr_of_eventuallyEq
      (.of_forall fun t => congrArg smooth_transition_chain_rule ((h _ y distinguished_field_element_1).2 (by
        simpa only [map_add, map_smul, e, smul_zero, add_zero] using (h 0 y distinguished_field_element_1).1 ⟨m0, e0⟩)).2))).trans (map_zero _).symm))
  have pm : ∀ w, B.D.pm y.2 *ᵥ (Λ₀ w).2 = (Λ₀ w).2 := fun w => by
    obtain ⟨t, t1, t0⟩ := (((((continuous_id.smul continuous_const).tendsto' (0 : ℂ) _ (zero_smul _ w)).eventually (op.mem_nhds m0)).filter_mono
      (nhdsWithin_le_nhds (s := {0}ᶜ))).and self_mem_nhdsWithin).exists
    replace t1 : t • w ∈ Ω := t1
    have u := product_mem_shifted_level (im.le ⟨_, t1, rfl⟩)
    have := (((x.ch B.D).1 _ o).2 _ u.2).1
    rw [((h _ _ u).1 ⟨t1, rfl⟩).2, map_smul, Prod.smul_snd, mulVec_smul] at this
    exact smul_right_injective _ t0 this
  obtain ⟨q, eq⟩ : ∃ q, ∀ w, period_lattice_transform q w = fromBlocks (F * fromRows (1 : WittCoordinateLift (g + r)) (of (Λ₀ w).1) * lo (g + r)) 0 0 (B.D.e2 (Λ₀ w).2 * B.D.exi_101 y.2) :=
    ⟨_, fun w => (period_lattice_transform_block_diagonal (fun a => a.2.elim (a.1.elim (F * fromRows (1 : WittCoordinateLift (g + r)) (0 : WittCoordinateLift (g + r)) * lo (g + r)) fun i => F * fromRows (0 : WittCoordinateLift (g + r)) (Ξ i) * lo (g + r)) fun _ => 0)
      (fun a => a.1.elim (a.2.elim (B.D.exi_101 y.2) fun _ => 0) fun i => a.2.elim (ad B.D.L ℂ (b i) * B.D.exi_101 y.2) fun j =>
        (2 : ℂ)⁻¹ • (ad B.D.L ℂ (b i) * ad B.D.L ℂ (b j) * B.D.exi_101 y.2)) w).trans (by
      rw [show of (Λ₀ w).1 = ∑ i, w i • Ξ i from rfl, show fromRows (1 : WittCoordinateLift (g + r)) (∑ i, w i • Ξ i) =
        fromRows 1 0 + ∑ i, w i • fromRows 0 (Ξ i) by ext (i | i) k <;> simp [Matrix.sum_apply],
        show (Λ₀ w).2 = ∑ i, w i • b i from rfl, IsHypersurfacePresentation.e2, finite_scale_index.L.ad_sum_1, sq, Finset.sum_mul_sum]
      simp only [period_lattice_transform, Fintype.sum_prod_type, Fintype.sum_option, Option.elim, one_mul, mul_one, one_smul, smul_zero,
        Finset.sum_const_zero, add_zero, Finset.sum_add_distrib, ad_smul_of_comm_ring, smul_mul_smul_comm, add_mul, Finset.sum_mul, Finset.smul_sum,
        add_assoc, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
      simp only [smul_mul_assoc, smul_smul, mul_comm (2 : ℂ)⁻¹, zero_add, mul_comm (w _) (w _)])⟩
  let A := fun v : holds_after_finite_extension.invariant_forms_submodule G.exists_iterate_stable_prime_subset => F⁻¹ * stacked_period_matrix (G.field_range_le_of_ratios_generate v).1
  refine ⟨q, fun v => Λ (of.symm (lo (g + r) * A v * (specialize_at_vanishing_parameter (g + r) * A v)⁻¹), B.D.co y.2 (G.field_range_le_of_ratios_generate v).2), fun v => fromBlocks (stacked_period_matrix (0 : WittCoordinateLift (g + r)) * (specialize_at_vanishing_parameter (g + r) * A v) * lo (g + r)) 0 0
    (B.D.e2 (-B.D.co y.2 (G.field_range_le_of_ratios_generate v).2)), fun w => by rw [eq, block_diagonal_mul_2, block_diagonal_mul_2, one_mul, mul_one, zero_mul, mul_zero],
    fun z hz w e => im.le ⟨w, (h w z hz).2 ?_⟩, fun v wed_100 u => ?_⟩
  · rw [eq, elimination_ideal, one_sub_block_diagonal, block_diagonal_mul_2, ← fromBlocks_zero, fromBlocks_inj, sub_mul, one_mul, sub_eq_zero] at e
    obtain ⟨p, t, -⟩ := ((x.ch B.D).1 _ o).2 _ hz.2
    have e1 := congrArg (· * stacked_period_matrix (0 : WittCoordinateLift (g + r))) e.1.symm
    simp only [Matrix.mul_assoc, lo_mul_stacked_period_matrix, Matrix.mul_one] at e1
    refine ⟨⟨_, (isUnit_det_of_left_inverse (B := specialize_at_vanishing_parameter (g + r) * (F⁻¹ * stacked_period_matrix z.1)) ?_).ne_zero, e1⟩, neg_add_eq_zero.1 ?_⟩
    · rw [Matrix.mul_assoc, Matrix.mul_assoc, e1, nonsing_inv_mul_cancel_left _ _ pri_104, first_projection_mul_from_rows]
    have p2 : B.D.pm y.2 *ᵥ (-B.D.co y.2 z.2 + (Λ₀ w).2) = -B.D.co y.2 z.2 + (Λ₀ w).2 := by rw [mulVec_add, mulVec_neg, p, pm]
    refine inj o p2 fun v wed_100 => ?_
    have k := (addition_formula_derivatives x.aut o p t).2 _ (differential_height_mul_vec hz.2 e.2.2.2 v)
    rw [← mulVec_mulVec, projection_eq_self_of_eigenvector wed_100, mulVec_mulVec, ← exponential_add_of_fixed o (differential_height_of_fixed_vector o p).exi_106 (differential_height_of_fixed_vector o (pm w))] at k
    rw [← (quadratic_exp_projection_components (differential_height_of_fixed_vector o p2) wed_100).2, sub_mulVec, sub_mulVec, one_mulVec, projection_eq_self_of_eigenvector k, k.pm rfl, sub_self, sub_zero]
  obtain ⟨w, hw⟩ := im.ge u
  obtain ⟨⟨k, -, e1⟩, e2⟩ := (h w _ (product_mem_shifted_level u)).1 hw
  have spe_100 : A v * k = fromRows (1 : WittCoordinateLift (g + r)) (of (Λ₀ w).1) := by rw [Matrix.mul_assoc, e1, nonsing_inv_mul_cancel_left _ _ pri_104]
  have finite_prime_condition_of_max_valuation_diff : specialize_at_vanishing_parameter (g + r) * A v * k = 1 := by rw [Matrix.mul_assoc, spe_100, first_projection_mul_from_rows]
  have bound_mono_left : analytic_on_complex_ball A v := (analytic_on_complex_ball.const _).mul fun i k => i.rec (fun i => SiegelGeometry.holds_for_admissible_forms.analytic_at_sym_entry (analytic_at_precomposition _ v) i k) fun _ => analyticAt_const
  have ac : AnalyticAt ℂ (fun v => B.D.co y.2 (G.field_range_le_of_ratios_generate v).2) v := analytic_at_comp_reindex _ (analytic_at_matrix_transform x.ch x.aut x.mem_of_iterate_smul_relation G.c o wed_100.2)
  have hy := (product_mem_shifted_level u).2
  obtain ⟨p, t, -⟩ := ((x.ch B.D).1 _ o).2 _ hy
  refine ⟨⟨((LinearMap.toContinuousLinearMap Λ).analyticAt _).comp ((((analytic_on_complex_ball.const (lo (g + r))).mul bound_mono_left).mul (((analytic_on_complex_ball.const _).mul bound_mono_left).exi_104
    (isUnit_det_of_right_inverse finite_prime_condition_of_max_valuation_diff).ne_zero)).wei_100.prod ac), ?_⟩, ?_⟩
  · rintro (i | i) (k | k)
    exacts [((analytic_on_complex_ball.const _).mul ((analytic_on_complex_ball.const _).mul bound_mono_left)).mul (analytic_on_complex_ball.const _) i k, analyticAt_const, analyticAt_const, analytic_at_matrix_entry ac.neg i k]
  beta_reduce
  rw [inv_eq_right_inv finite_prime_condition_of_max_valuation_diff, Matrix.mul_assoc (lo (g + r)), spe_100, lower_projection_mul_from_rows, show Λ (of.symm (of (Λ₀ w).1), _) = w from (congrArg (fun s => Λ (_, s)) e2).trans
    (LinearMap.congr_fun hΛ w), eq, ← e1, ← e2, elimination_ideal, one_sub_block_diagonal, block_diagonal_mul_2, block_diagonal_mul_2, block_diagonal_mul_2, ← fromBlocks_zero, fromBlocks_inj, fromBlocks_inj]
  refine ⟨⟨by simp only [sub_mul, one_mul, Matrix.mul_assoc, lo_mul_stacked_mul, sub_self], rfl, rfl, ext_iff_mulVec.2 fun u => ?_⟩, ?_, rfl, rfl,
    ext_iff_mulVec.2 fun u => ?_⟩
  · rw [← mulVec_mulVec, ← mulVec_mulVec, sub_mulVec, one_mulVec, projection_eq_self_of_eigenvector ((addition_formula_derivatives x.aut o p t).1 _ (differential_height_matrix_apply o u)), sub_self, zero_mulVec]
  · generalize specialize_at_vanishing_parameter (g + r) * A v = k' at finite_prime_condition_of_max_valuation_diff
    simp only [Matrix.mul_assoc, lo_mul_stacked_mul]
    rw [← Matrix.mul_assoc k, mul_eq_one_comm.1 finite_prime_condition_of_max_valuation_diff, Matrix.one_mul]
  · rw [← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, projection_eq_self_of_eigenvector ((addition_formula_derivatives x.aut o p t).2 _ (differential_height_matrix_apply hy u)), mulVec_mulVec,
      (e_neg_mul_of_eigenvector o (differential_height_of_fixed_vector o p)).2, one_mulVec]
end ArithmeticMatrix.G
