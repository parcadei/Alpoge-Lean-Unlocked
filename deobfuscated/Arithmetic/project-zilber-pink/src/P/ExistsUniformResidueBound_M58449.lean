import P.FieldRangeLeOfRatiosGenerate_M20186
import P.ExistsIntegralCommutatorExpansion_M21339
import P.ScaledMulMemFiltration_M32929
import P.ExistsContinuousPolynomialDividedDiffe_M48218

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.analytic_on_complex_ball.P
open Matrix Complex Filter Topology Sym_100.B Sym_100.ContinuousMatrices_1
open finite_scale_index.N (ProductFieldAutomorphism real_pair_transform_condition analytic_matrix_condition_17 zilber_pink_height_bound_13)
open finite_scale_index.Lie (bounded_convex_lie_chart_laws matrix_extension_property dehomogenization_coeff_spec_1 matrix_descent_1)
variable {D : IsHypersurfacePresentation} {x y : complex_coordinate_condition D.n ℝ}

theorem analytic_adjoint_family : Continuous (ad D.L ℂ) := (matrix_to_derivation_polynomial D.L ℂ).continuous_of_finiteDimensional
theorem negated_matrix_parameter_bound : Continuous D.e2 := (continuous_const.add analytic_adjoint_family).add ((analytic_adjoint_family.pow 2).const_smul (2 : ℂ)⁻¹)
theorem block_coordinates_eq_real {n : ℕ} : Continuous (block_mem_lie_algebra_iff (n := n)) := continuous_pi fun i => continuous_ofReal.comp (continuous_apply i)
theorem projections_of_pos_eigenvector : Continuous D.exi_101 :=
  ((((analytic_adjoint_family.comp block_coordinates_eq_real).const_smul I).add ((analytic_adjoint_family.comp block_coordinates_eq_real).pow 2)).const_smul (2 : ℂ)⁻¹).neg
theorem continuous_coefficient_bound : Continuous (coefficient_bound_of_algebraic_independence D) :=
  continuous_const.matrix_mul (continuous_id.matrix_conjTranspose.matrix_mul continuous_const)
theorem continuous_matrix_bound (P : transform_compatible D.n ℂ) : Continuous (exists_computable_bound P) :=
  ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).add continuous_const

theorem size {ι : Type} {g : ι → transform_compatible D.n ℂ} {y : ι → complex_coordinate_condition D.n ℝ} (c : val_166 g) (m : ∀ i, orbit_approximation (D.exi_101 x) (D.exi_101 (y i)) (g i)) :
    ∃ C, ∀ i, ‖y i‖ * ‖(exists_computable_bound (D.exi_101 x) (coefficient_bound_of_algebraic_independence D (g i) * g i)).det‖ ≤ C := by
  have coordinate_field_const := c.map (continuous_id'.matrix_mul (((continuous_matrix_bound (D.exi_101 x)).comp' (continuous_coefficient_bound.matrix_mul
    continuous_id')).matrix_adjugate.matrix_mul (continuous_const.matrix_mul continuous_coefficient_bound))) fun i => (m i).exists_spanning_families_of_power_bound (m i).coefficient_bound_of_algebraic_independence
  have c1 := val_166.valuation_condition_of_map (matrix_to_derivation_polynomial D.L ℝ) ((injective_iff_map_eq_zero _).2 fun _ => eq_zero_of_ad_eq_zero D.mem)
    (f := fun i => ‖(exists_computable_bound (D.exi_101 x) (coefficient_bound_of_algebraic_independence D (g i) * g i)).det‖ • y i) (val_166.wei_100 fun p => val_166.wei_100 fun q => by
      obtain ⟨C, e⟩ := (coordinate_field_const.map (φ := fun M => 2 * ‖M p q‖)
        (continuous_const.mul (continuous_id.matrix_elem p q).norm) fun _ => rfl).le
      refine val_166.eventually_submatrix_height_bounded fun i => le_trans ?_ (e i)
      rw [map_smul, Matrix.smul_apply, Matrix.smul_apply, norm_smul, norm_smul, norm_norm, mul_left_comm, residue_entry_eq_scaled_transpose (y i), ad_of_real]
      exact mul_le_mul_of_nonneg_left (norm_entry_le_twice_frame_norm _ p q) (norm_nonneg _))
  exact (c1.map continuous_norm fun i => by rw [norm_smul, norm_norm, mul_comm]).le

theorem base_point_pairing_valuation (hc : bounded_convex_lie_chart_laws) (co : matrix_extension_property) : val_166 fun y : D.X => D.co D.y₀ y := by
  obtain ⟨b, -, o, -⟩ := hc _ D.L _ D.mem
  refine ⟨_, o.isCompact_closure.image (f := Lie.hermitian_pairing_eq_twice_norm_sq D.L D.y₀) (block_coordinates_eq_real.add ((block_coordinates_eq_real.comp
    (continuous_const.matrix_mulVec continuous_id)).const_smul I)), fun y => ?_⟩
  obtain ⟨v, h, e⟩ := b.surjOn y.2
  exact ⟨v, subset_closure h, ((co D _ exists_bounded_polynomial_coefficients).2.2 v h).1.symm.trans (congrArg _ e)⟩

theorem valuation_comparison_of_linear_forms : ∃ B, IntegralDifferentialBasis D.L D.y₀ D.y₀ B := by
  have p := D.mem
  have t := trace_eq_nat_le_finrank (e := -(ad D.L ℝ D.y₀ * ad D.L ℝ D.y₀)) (by
    rw [neg_mul_neg, ← mul_assoc, ← pow_three', p.1, neg_mul])
  have r : (-(ad D.L ℝ D.y₀ * ad D.L ℝ D.y₀)).rank = (ad D.L ℝ D.y₀).rank := le_antisymm
    (by rw [← mul_neg]; exact rank_mul_le_left _ _) (le_of_eq_of_le (by rw [mul_neg, ← pow_three, p.1, neg_neg])
      (rank_mul_le_right (ad D.L ℝ D.y₀) _))
  have u := congrArg re (trace_eq_nat_le_finrank (projection_projection_eq_inter (exists_bounded_polynomial_coefficients (D := D))))
  have sum_vanishes_iff_on_uniqueness_sets : (D.exi_101 D.y₀).trace.re = 2⁻¹ * (-(ad D.L ℝ D.y₀ * ad D.L ℝ D.y₀)).trace := by
    rw [residue_entry_eq_scaled_transpose, ad_of_real, thi_100, ← map_mul, ← map_neg]
    simp [trace, Finset.mul_sum]
  rw [sum_vanishes_iff_on_uniqueness_sets, t, r, natCast_re] at u
  have v : (ad D.L ℝ D.y₀).rank = 2 * (D.exi_101 D.y₀).rank := by
    have : ((ad D.L ℝ D.y₀).rank : ℝ) = 2 * (D.exi_101 D.y₀).rank := by linarith
    exact_mod_cast this
  let b := Module.finBasisOfFinrankEq ℂ (D.exi_101 D.y₀).mulVecLin.range (n := mollify_support_and_fderiv D.L D.y₀)
    (show (D.exi_101 D.y₀).rank = (ad D.L ℝ D.y₀).rank / 2 by omega)
  refine ⟨fun i j => (b j).1 i, exists_bounded_polynomial_coefficients, Matrix.ext fun i j => ?_, ?_⟩
  · obtain ⟨w, e⟩ := (b j).2
    refine congrFun (?_ : com_124 (ad D.L ℝ D.y₀) *ᵥ (b j).1 = I • (b j).1) i
    rw [← e, mulVecLin_apply, mulVec_mulVec, ← ad_of_real, complex_structure_mul_projection_1 exists_bounded_polynomial_coefficients, smul_mulVec]
  · rw [← rank_transpose]
    exact (LinearIndependent.rank_matrix (b.linearIndependent.map' _ (Submodule.ker_subtype _))).trans (Fintype.card_fin _)

theorem gram_det_reassociate {B : DifferentialGeneratingSystem D.L D.y₀} (h : IntegralDifferentialBasis D.L D.y₀ D.y₀ B) (M : transform_compatible D.n ℂ) :
    (exists_computable_bound (D.exi_101 D.y₀) M).det * ((of B)ᴴ * scaled_mul_mem_filtration D.L ℂ * of B).det = ((of B)ᴴ * scaled_mul_mem_filtration D.L ℂ * (M * of B)).det := by
  have s := matrix_polynomial_estimate_3 h
  have a := frame_matrix_mul (D := com_124 _) h.2.1
  rw [← ad_of_real, ← residue_entry_eq_scaled_transpose] at s a
  have e : exists_computable_bound (D.exi_101 D.y₀) M = 1 + of B * (((of B)ᴴ * scaled_mul_mem_filtration D.L ℂ * of B)⁻¹ * ((of B)ᴴ * scaled_mul_mem_filtration D.L ℂ) * ((M - 1) * D.exi_101 D.y₀)) := by
    rw [← Matrix.mul_assoc (of B), ← s, exists_computable_bound, sub_mul, mul_sub, one_mul, projection_projection_eq_inter exists_bounded_polynomial_coefficients, mul_assoc]
    abel
  rw [e, det_one_add_mul_comm, mul_comm, ← det_mul, Matrix.mul_assoc (_ * _)⁻¹, Matrix.mul_assoc (_ * _)⁻¹,
    Matrix.mul_add, mul_nonsing_inv_cancel_left _ _ (Sym_100.ContinuousMatrices_1.sum_100 h).isUnit, Matrix.mul_one,
    Matrix.mul_assoc _ (_ * D.exi_101 _), Matrix.mul_assoc (M - 1), a,
    Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, add_sub_cancel]

theorem pairing_lt_one_off_base_point (hc : bounded_convex_lie_chart_laws) (co : matrix_extension_property) (fr : dehomogenization_coeff_spec_1) (galois_valuation_estimate : matrix_descent_1) (hy : y ∈ D.X) (ne : y ≠ D.y₀) : sum_100 D y < 1 := by
  obtain ⟨b, h, rfl⟩ := (hc _ D.L _ D.mem).1.surjOn hy
  obtain ⟨s, t, c, f, ht, -⟩ := fr _ D.L _ D.mem b h.1
  obtain ⟨B, hB⟩ := valuation_comparison_of_linear_forms (D := D)
  have e := galois_valuation_estimate _ D.L _ D.mem b h s t c f B hB
  have a := gram_det_reassociate hB (coefficient_bound_of_algebraic_independence D (Lie.analytic_matrix_criterion D.L (Lie.hermitian_pairing_eq_twice_norm_sq D.L D.y₀ b)) * Lie.analytic_matrix_criterion D.L (Lie.hermitian_pairing_eq_twice_norm_sq D.L D.y₀ b))
  rw [Matrix.mul_assoc (coefficient_bound_of_algebraic_independence _ _), ← Matrix.mul_assoc _ (coefficient_bound_of_algebraic_independence _ _), Matrix.mul_assoc _ _ (coefficient_bound_of_algebraic_independence _ _),
    show ∀ M, scaled_mul_mem_filtration D.L ℂ * coefficient_bound_of_algebraic_independence D M = Mᴴ * scaled_mul_mem_filtration D.L ℂ from fun M => mul_nonsing_inv_cancel_left _ _ det_is_unit_1,
    ← Matrix.mul_assoc (of B)ᴴ, ← conjTranspose_mul, e] at a
  have q : ∀ i, 0 < 1 - t i ^ 2 := fun i => sub_pos.2 (pow_lt_one₀ (f.pos i).1.le (ht.1 h i) two_ne_zero)
  rw [exists_nonzero_eval_factor, E, ((co D _ exists_bounded_polynomial_coefficients).2.2 b h).1]
  refine (congrArg norm (mul_right_cancel₀ (Sym_100.ContinuousMatrices_1.sum_100 hB) a)).trans_lt ?_
  rw [norm_real, Real.norm_of_nonneg (Finset.prod_nonneg fun i _ => (Real.rpow_pos_of_pos (q i) _).le)]
  refine (Finset.prod_lt_prod_of_nonempty₀ (g := fun _ => 1) (fun i _ => Real.rpow_pos_of_pos (q i) _) (fun i _ =>
    Real.rpow_lt_one (q i).le (sub_lt_self _ (pow_pos (f.pos i).1 2)) ?_)
    (Finset.nonempty_iff_ne_empty.2 fun z => ne ?_)).trans_eq Finset.prod_const_one
  · have p := D.mem.2.dotProduct_mulVec_pos (f.pos i).2.1
    have k : (1 + ad D.L ℝ D.y₀ ^ 2) *ᵥ c i = 0 := (f.pos i).2.2.1
    rwa [star_trivial, neg_mulVec, ← mulVec_mulVec, two_smul, ← add_assoc, add_mulVec, k, zero_add,
      eq_neg_of_add_eq_zero_right ((add_mulVec _ _ _).symm.trans k), one_mulVec, mulVec_neg, neg_neg] at p
  · rw [f.sum, z, Finset.sum_empty, Lie.projective_residue_value, ad_eq_structure_matrix, map_zero]
    simp

abbrev norm_leading_coeff_mul_le (hx : x ∈ D.X) : IsHypersurfacePresentation := ⟨D.n, D.L, x, field_range_le_of_ratios_generate hx⟩
theorem rebase_carrier (hx : x ∈ D.X) : (norm_leading_coeff_mul_le hx).X = D.X := (connectedComponentIn_eq hx).symm
theorem local_bound_matrix_image (ch : analytic_matrix_condition_17) (weighted_projectors_mul_inverse : zilber_pink_height_bound_13) (hx : x ∈ D.X) (hy : y ∈ D.X) :
    sum_100 (norm_leading_coeff_mul_le hx) y * ‖D.automorphy_factor_pow_ne_zero_and_continuous (exists_bounded_integer_kernel_generators D x) y‖ ^ 2 = sum_100 D x * sum_100 D y := by
  obtain ⟨a, t, p⟩ := exists_chart_for_parameter_fiber (D := norm_leading_coeff_mul_le hx) ch weighted_projectors_mul_inverse ((rebase_carrier hx).ge hy)
  have m : ∀ M, ‖D.automorphy_factor_pow_ne_zero_and_continuous (coefficient_bound_of_algebraic_independence D (E D x) * M) x‖ = sum_100 D x * ‖(exists_computable_bound (D.exi_101 x) M).det‖ := fun M => by
    rw [automorphy_factor_eq_det, (annihilator_estimate_of_mem ch weighted_projectors_mul_inverse hx).det (annihilator_estimate_of_mem ch weighted_projectors_mul_inverse hx).coefficient_bound_of_algebraic_independence, norm_mul, exists_nonzero_eval_factor]
  have e1 := m (E (norm_leading_coeff_mul_le hx) y)
  have e2 := m (coefficient_bound_of_algebraic_independence D (E (norm_leading_coeff_mul_le hx) y) * E (norm_leading_coeff_mul_le hx) y)
  rw [automorphy_factor_cocycle ch weighted_projectors_mul_inverse hx a ⟨hy, t.2⟩, compression_eq_one ((congrArg (· * D.exi_101 x) (show D.exi_101 x * _ = D.exi_101 x from p)).trans (projection_projection_eq_inter hx)), det_one, norm_one, mul_one, norm_mul,
    involution_second_embedding] at e1
  rw [← mul_assoc, automorphy_factor_norm_sq_identity ch weighted_projectors_mul_inverse hx a ⟨hy, t.2⟩] at e2
  refine mul_left_cancel₀ (inner_product_bound_pos_1 ch weighted_projectors_mul_inverse hx).ne' ?_
  rw [← mul_assoc, (congrArg _ (exists_nonzero_eval_factor (D := norm_leading_coeff_mul_le hx) y)).trans e2.symm, ← e1, exists_bounded_integer_kernel_generators]
  ring

theorem encard_zero_free_polynomials_le : val_166 fun y : complex_coordinate_condition D.n ℝ => ((1 + ‖y‖)⁻¹, (1 + ‖y‖)⁻¹ • y) :=
  have p : ∀ y : complex_coordinate_condition D.n ℝ, 0 < 1 + ‖y‖ := fun y => by positivity
  (val_166.eventually_submatrix_height_bounded fun y => (Real.norm_of_nonneg (inv_pos.2 (p y)).le).trans_le
    (inv_le_one_of_one_le₀ (le_add_of_nonneg_right (norm_nonneg y)))).witt_filtration_finset_prod (val_166.eventually_submatrix_height_bounded (C := 1) fun y => by
      rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 (p y)).le]
      exact (inv_mul_le_one₀ (p y)).2 (le_add_of_nonneg_left zero_le_one))

theorem low (P : transform_compatible D.n ℂ) : ∃ C, ∀ y : complex_coordinate_condition D.n ℝ, ‖(exists_computable_bound P (D.exi_101 y)).det‖ ≤ C * (1 + ‖y‖) ^ (2 * D.n) := by
  have coeff_add_2 := (analytic_adjoint_family (D := D)).comp (block_coordinates_eq_real.comp (continuous_snd (X := ℝ)))
  have cr := continuous_ofReal.comp (continuous_fst (Y := complex_coordinate_condition D.n ℝ))
  obtain ⟨C, h⟩ := (encard_zero_free_polynomials_le.map (φ := fun p => ‖(P * -((2 : ℂ)⁻¹ • (((p.1 : ℂ) * I) • D.complex_structure_intertwine p.2 + D.complex_structure_intertwine p.2 ^ 2)) * P +
      (p.1 : ℂ) ^ 2 • (1 - P)).det‖) (((continuous_const.matrix_mul ((((cr.mul continuous_const).smul coeff_add_2).add
        (coeff_add_2.pow 2)).const_smul (2 : ℂ)⁻¹).neg).matrix_mul continuous_const).add
          ((cr.pow 2).smul continuous_const)).matrix_det.norm
    (f' := fun y => (1 + ‖y‖)⁻¹ ^ (2 * D.n) * ‖(exists_computable_bound P (D.exi_101 y)).det‖) fun y => by
      dsimp only
      generalize (1 + ‖y‖)⁻¹ = s
      rw [show D.complex_structure_intertwine (s • y) = (s : ℂ) • D.complex_structure_intertwine y from (congrArg (ad D.L ℂ) (funext fun _ => ofReal_mul _ _)).trans
        (L.ad_smul_of_comm_ring (s : ℂ) (block_mem_lie_algebra_iff y)), pow_mul, ← sq_abs, ← Real.norm_eq_abs, ← norm_real, ← norm_pow, ← norm_pow, ← norm_mul]
      refine congrArg _ (((det_smul _ _).trans (by rw [Fintype.card_fin])).symm.trans (congrArg _ ?_))
      simp only [exists_computable_bound, IsHypersurfacePresentation.exi_101, smul_pow, mul_neg, neg_mul, Matrix.mul_smul, Matrix.smul_mul, mul_add, add_mul]
      module).le
  exact ⟨C, fun y => by rw [mul_comm, ← inv_mul_le_iff₀ (by positivity), ← inv_pow]; exact h y⟩

theorem exists_uniform_residue_bound {ι κ : Type} [Fintype κ] {A : ι → Matrix κ κ ℝ} (h : val_166 A) : ∃ C, ∀ i p q, |A i p q| ≤ C :=
  let ⟨C, e⟩ := (h.map (continuous_norm (E := κ → κ → ℝ)) fun _ => rfl).le
  ⟨C, fun i p q => ((norm_le_pi_norm (A i p) q).trans (norm_le_pi_norm (G := fun _ => κ → ℝ) (A i) p)).trans (e i)⟩

theorem form_matrix_transform {g : transform_compatible D.n ℝ} (a : ProductFieldAutomorphism D g) (y : complex_coordinate_condition D.n ℝ) : D.exists_exponential_summability (g *ᵥ y) = g⁻¹ᵀ * (D.exists_exponential_summability y * g⁻¹) := by
  have e := mul_nonsing_inv g a.1
  have k := (L.SurjectiveParabolicLieEndomorphism.exi_104 a.2 e).scaled_mul_mem_filtration (nonsing_inv_mul g a.1)
  refine (congrArg (fun M => -(scaled_mul_mem_filtration D.L ℝ * M)) (L.SurjectiveParabolicLieEndomorphism.affine_map_intertwines (y := y) a.2 e)).trans ?_
  rw [IsHypersurfacePresentation.exists_exponential_summability, neg_mul, mul_neg, ← L.affine_map_intertwines]
  nth_rw 1 [← k]
  simp only [mul_assoc, nonsing_inv_mul_cancel_left _ _ a.1]

theorem large_degree_power_bounds : ∃ C, ∀ g, ProductFieldAutomorphism D g → ∀ i j, |g i j| ≤ C * (1 + ‖g *ᵥ D.y₀‖) ∧ |g⁻¹ i j| ≤ C * (1 + ‖g *ᵥ D.y₀‖) := by
  obtain ⟨C, h⟩ := exists_uniform_residue_bound (encard_zero_free_polynomials_le.map (φ := fun p => -(scaled_mul_mem_filtration D.L ℝ * (p.1 ^ 2 • 1 + (2 : ℝ) • ad D.L ℝ p.2 ^ 2)))
    (continuous_const.matrix_mul (((continuous_fst.pow 2).smul continuous_const).add
      ((((matrix_to_derivation_polynomial D.L ℝ).continuous_of_finiteDimensional.comp continuous_snd).pow 2).const_smul (2 : ℝ)))).neg
    (f' := fun y => (1 + ‖y‖)⁻¹ ^ 2 • D.exists_exponential_summability y) fun y => by
      simp only [IsHypersurfacePresentation.exists_exponential_summability, L.ad_smul_of_comm_ring, smul_pow, mul_add, Matrix.mul_smul]
      module)
  have c1 : val_166 fun g : {g : transform_compatible D.n ℝ // ProductFieldAutomorphism D g} => (1 + ‖g.1 *ᵥ D.y₀‖)⁻¹ • g.1⁻¹ :=
    val_166.wei_100 fun p => val_166.wei_100 fun q => val_166.eventually_submatrix_height_bounded fun g => by
      have := h (g.1 *ᵥ D.y₀) q q
      rw [form_matrix_transform g.2, sq, ← smul_mul_smul_comm, ← Matrix.mul_smul, ← transpose_smul] at this
      exact (differential_continuity_condition.ClosedProjectiveEmbedding.coeff_le_valuation_sum D.mem.2 (fun k => ((1 + ‖g.1 *ᵥ D.y₀‖)⁻¹ • g.1⁻¹) k q) p).trans
        (add_le_add le_rfl (le_of_abs_le this))
  obtain ⟨C₁, h₁⟩ := exists_uniform_residue_bound c1
  obtain ⟨C₂, h₂⟩ := exists_uniform_residue_bound (c1.map (φ := fun M => (scaled_mul_mem_filtration D.L ℝ)⁻¹ * (Mᵀ * scaled_mul_mem_filtration D.L ℝ)) (continuous_const.matrix_mul
    (continuous_id.matrix_transpose.matrix_mul continuous_const)) (f' := fun g => (1 + ‖g.1 *ᵥ D.y₀‖)⁻¹ • g.1) fun g => by
      have k := congrArg (· * g.1) ((L.SurjectiveParabolicLieEndomorphism.exi_104 g.2.2 (mul_nonsing_inv _ g.2.1)).scaled_mul_mem_filtration (nonsing_inv_mul _ g.2.1))
      simp only [nonsing_inv_mul_cancel_right _ _ g.2.1] at k
      simp only [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, k,
        nonsing_inv_mul_cancel_left _ _ (killing_det_ne_zero (R := ℝ) D.mem).isUnit])
  have u : ∀ s a : ℝ, 0 < s → |s⁻¹ * a| ≤ max C₂ C₁ → |a| ≤ max C₂ C₁ * s := fun s a p e => by
    rwa [abs_mul, abs_of_pos (inv_pos.2 p), inv_mul_le_iff₀' p] at e
  exact ⟨_, fun g a i j => ⟨u _ _ (by positivity) (le_max_of_le_left (h₂ ⟨g, a⟩ i j)),
    u _ _ (by positivity) (le_max_of_le_right (h₁ ⟨g, a⟩ i j))⟩⟩

theorem finite_family_inv {g : transform_compatible D.n ℝ} (a : differential_height_family_condition D g) : differential_height_family_condition D g⁻¹ := by
  have i := L.SurjectiveParabolicLieEndomorphism.exi_104 a.1.2 (mul_nonsing_inv g a.1.1)
  refine ⟨⟨isUnit_nonsing_inv_det _ a.1.1, i⟩, fun y hy => ?_⟩
  exact (isPreconnected_connectedComponentIn.image (g⁻¹ *ᵥ ·)
    (continuous_const.matrix_mulVec continuous_id).continuousOn).subset_connectedComponentIn
      ⟨_, a.2 _ exists_bounded_polynomial_coefficients, by simp only [mulVec_mulVec, nonsing_inv_mul _ a.1.1, one_mulVec]⟩
      (by rintro _ ⟨w, h, rfl⟩; exact i.homogeneous_system_of_integral_extension (nonsing_inv_mul g a.1.1) (field_range_le_of_ratios_generate h)) ⟨y, hy, rfl⟩

theorem exists_bounded_additive_pairing_cone (ch : analytic_matrix_condition_17) (weighted_projectors_mul_inverse : zilber_pink_height_bound_13) (hc : bounded_convex_lie_chart_laws) (co : matrix_extension_property) (fr : dehomogenization_coeff_spec_1) (galois_valuation_estimate : matrix_descent_1) : smooth_continuity_condition_2 := fun D => by
  refine ⟨fun g a x hx y t => ⟨fun z => ?_, automorphy_factor_cocycle ch weighted_projectors_mul_inverse hx a t, ?_⟩,
    fun g a => ⟨finite_family_inv a, fun y hy => ⟨a.2 y hy, by rw [L.complexify_mul_vec_1, sub_self, mulVec_zero]⟩⟩,
    fun γ h => ⟨⟨isUnit_det_of_right_inverse (lift_mul_inv_and_inv_mul γ).1, mul_ad_eq_ad_mul h⟩, fun y hy => h.2.subset ⟨y, hy, rfl⟩⟩,
    fun x hx y hy ne => ?_, ?_⟩
  · have := automorphy_factor_cocycle ch weighted_projectors_mul_inverse hx a t g⁻¹
    rw [z, mul_zero, nonsing_inv_mul _ a.1, automorphy_factor_eq_det, one_mul, compression_eq_one (by rw [(exists_chart_for_parameter_fiber ch weighted_projectors_mul_inverse hx).2.2, projection_projection_eq_inter exists_bounded_polynomial_coefficients]), det_one] at this
    exact one_ne_zero this
  · have k := congrArg conjTranspose (congrArg transpose (congrArg transpose
      (L.SurjectiveParabolicLieEndomorphism.scaled_mul_mem_filtration a.2 (mul_nonsing_inv g a.1))))
    rw [transpose_transpose, transpose_transpose, conjTranspose_mul, conjTranspose_mul, scaled_matrix_self_adjoint] at k
    rw [← automorphy_factor_norm_sq_identity ch weighted_projectors_mul_inverse hx a t, involution_second_embedding, exists_bounded_integer_kernel_generators, inv_eq_left_inv (B := coefficient_bound_of_algebraic_independence D g) (by
      rw [coefficient_bound_of_algebraic_independence, mul_assoc, mul_assoc]
      exact (congrArg _ k).trans (nonsing_inv_mul _ det_is_unit_1))]
  · have k := local_bound_matrix_image ch weighted_projectors_mul_inverse hx hy
    have p := mul_pos (inner_product_bound_pos_1 ch weighted_projectors_mul_inverse hx) (inner_product_bound_pos_1 ch weighted_projectors_mul_inverse hy)
    rw [← k] at p ⊢
    exact mul_lt_of_lt_one_left (pos_of_mul_pos_right p (norm_nonneg _))
      (pairing_lt_one_off_base_point (D := norm_leading_coeff_mul_le hx) hc co fr galois_valuation_estimate ((rebase_carrier hx).ge hy) ne.symm)
  obtain ⟨C₁, h₁⟩ := size ((base_point_pairing_valuation (D := D) hc co).map negated_matrix_parameter_bound fun _ => rfl) fun y => annihilator_estimate_of_mem ch weighted_projectors_mul_inverse y.2
  obtain ⟨C₂, h₂⟩ := low (D.exi_101 D.y₀)
  obtain ⟨C₃, h₃⟩ := ((base_point_pairing_valuation (D := D) hc co).map continuous_norm fun _ => rfl).le
  obtain ⟨C₄, h₄⟩ := large_degree_power_bounds (D := D)
  obtain ⟨C, b₁, b₂, b₃, b₄⟩ : ∃ C, C₁ ≤ C ∧ C₂ ≤ C ∧ C₃ ≤ C ∧ C₄ ≤ C := ⟨max (max C₁ C₂) (max C₃ C₄), by simp⟩
  refine ⟨C, 2 * D.n, fun y hy => ⟨inner_product_bound_pos_1 ch weighted_projectors_mul_inverse hy, ?_, (exists_nonzero_eval_factor y ▸ h₁ ⟨y, hy⟩ :).trans b₁, ?_, (h₃ ⟨y, hy⟩).trans b₃⟩,
    fun g a i j => (h₄ g a.1 i j).imp (·.trans (by gcongr)) (·.trans (by gcongr))⟩
  · rcases eq_or_ne y D.y₀ with rfl | ne
    · have := norm_transition_det_eq_one (D := D) ch weighted_projectors_mul_inverse exists_bounded_polynomial_coefficients
      rw [compression_eq_one (by rw [projection_projection_eq_inter exists_bounded_polynomial_coefficients, projection_projection_eq_inter exists_bounded_polynomial_coefficients]), det_one, norm_one, mul_one] at this
      exact this.le
    · exact (pairing_lt_one_off_base_point hc co fr galois_valuation_estimate hy ne).le
  · refine ((norm_transition_det_eq_one ch weighted_projectors_mul_inverse hy).symm.trans (mul_comm _ _)).trans_le
      (mul_le_mul_of_nonneg_right ((h₂ y).trans (by gcongr)) (norm_nonneg _))

end finite_scale_index.analytic_on_complex_ball.P
