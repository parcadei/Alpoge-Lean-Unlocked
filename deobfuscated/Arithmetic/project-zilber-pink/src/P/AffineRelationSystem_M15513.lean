import P.AnalyticRealEstimate_M06464

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace finite_scale_index.polynomial_differentiation_condition_1.AnalyticMatrixFamilies
open Matrix Complex Filter Topology Metric finite_scale_index.L finite_scale_index.analytic_on_complex_ball.Y finite_scale_index.Z.PolynomialDifferentials_2
open finite_scale_index.N (ProductFieldAutomorphism real_pair_transform_condition)
open finite_scale_index.N.AnalyticDerivatives (theta_conjugation_relation local_section_family_1 analytic_at_subalgebra matrix_condition_mul_1 product_automorphism_inv analytic_germ_iff_analytic_at)
open finite_scale_index.analytic_on_complex_ball (local_parameter smooth_continuity_condition_2 height_estimate_of_quartic_duplication sum_100)
open finite_scale_index.analytic_on_complex_ball.P (exists_bounded_polynomial_coefficients local_parameter_action_1)
open finite_scale_index.holds_after_finite_extension (HomogeneousConePresentation)
variable {D : IsHypersurfacePresentation} {ψ : complex_coordinate_condition D.n ℝ → ℂ} {k : ℕ} {x : complex_coordinate_condition D.n ℝ} {Z Z' n : complex_coordinate_condition D.n ℂ} {P c S : ℝ} {𝒲 : Submodule ℂ (complex_coordinate_condition D.n ℂ)}

variable (ψ k x Z) in
def val : ℂ := ψ (transform_point x (D.e2 Z)) / D.automorphy_factor_pow_ne_zero_and_continuous (D.e2 Z) x ^ k
variable (x Z) in
def AffineRelationSystem : Prop := ∃ y, real_pair_transform_condition D (D.e2 Z) x y
variable (𝒲) in
def Ab : Prop := ∀ Z ∈ 𝒲, ∀ Z' ∈ 𝒲, ad D.L ℂ Z * ad D.L ℂ Z' = ad D.L ℂ Z' * ad D.L ℂ Z ∧
  ∀ Z'' ∈ 𝒲, ad D.L ℂ Z * ad D.L ℂ Z' * ad D.L ℂ Z'' = 0
theorem Ab.algebraic_adjoin_of_dimension_gap (h : Ab 𝒲) (m : Z ∈ 𝒲) : ProductFieldAutomorphism D (D.e2 Z) := (zilber_pink_height_bound_holds_2 D).1 _ ((pow_three' _).trans ((h Z m Z m).2 Z m))
theorem Ab.add (h : Ab 𝒲) (m : Z ∈ 𝒲) (m' : Z' ∈ 𝒲) : D.e2 (Z + Z') = D.e2 Z * D.e2 Z' := by
  have h1 := (h Z m Z m).2 Z' m'
  have h2 := (h Z m Z' m').2 Z' m'
  have h3 := (h Z' m' Z m).1
  rw [IsHypersurfacePresentation.e2, IsHypersurfacePresentation.e2, IsHypersurfacePresentation.e2, ad_add_3]
  generalize ad D.L ℂ Z = A at h1 h2 h3 ⊢
  generalize ad D.L ℂ Z' = B at h1 h2 h3 ⊢
  simp only [sq, mul_add, add_mul, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, ← mul_assoc, h1, h2, h3, zero_mul, smul_zero]
  module
theorem local_condition_of_mem_1 (hx : x ∈ D.X) : AffineRelationSystem x 0 := ⟨x, by rw [e_two_zero]; exact N.AnalyticDerivatives.real_pair_one hx⟩
variable (ψ k P c n) in
structure PeriodicAffineRelations : Prop where
  ok : ∀ x ∈ D.X, ∀ ζ : ℂ, 0 ≤ ζ.im → AffineRelationSystem x (ζ • n)
  eve_101 : ∀ x ∈ D.X, ∀ m : ℤ, val ψ k x (((P * m : ℝ) : ℂ) • n) = ψ x
  homogeneous_relation_matrix : ∀ x ∈ D.X, ∀ S, (∀ s : ℝ, ‖val ψ k x ((s : ℂ) • n)‖ ≤ S) → ∀ t : ℝ, 0 ≤ t → ‖val ψ k x ((I * t) • n)‖ ≤ Real.exp (c * t) * S
theorem PeriodicAffineRelations.mono (d : PeriodicAffineRelations ψ k n P c) {c' : ℝ} (l : c ≤ c') : PeriodicAffineRelations ψ k n P c' := ⟨d.ok, d.eve_101, fun x hx S h t t0 =>
  (d.homogeneous_relation_matrix x hx S h t t0).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right l t0))
    ((norm_nonneg _).trans (h 0)))⟩
theorem valuation_le_aeval_pow (t : ℝ) : (I * t).im = t := by rw [I_mul_im, ofReal_re]
variable (cn : smooth_continuity_condition_2)
include cn
theorem automorphy_factor_action (h : Ab 𝒲) (hx : x ∈ D.X) (m : Z ∈ 𝒲) (m' : Z' ∈ 𝒲) (o : AffineRelationSystem x Z) (o' : AffineRelationSystem (transform_point x (D.e2 Z)) Z') :
    AffineRelationSystem x (Z' + Z) ∧ val ψ k x (Z' + Z) = val ψ k (transform_point x (D.e2 Z)) Z' / D.automorphy_factor_pow_ne_zero_and_continuous (D.e2 Z) x ^ k := by
  have t := (action_iff_mul_action zilber_pink_height_bound_holds_2 hx (h.algebraic_adjoin_of_dimension_gap m) (chosen_value_spec o) (h.algebraic_adjoin_of_dimension_gap m')).1 (chosen_value_spec o')
  exact ⟨⟨_, by rw [h.add m' m]; exact t⟩, by rw [val, val, h.add m' m, symplectic_transform_formula zilber_pink_height_bound_holds_2 hx (matrix_condition_mul_1 (h.algebraic_adjoin_of_dimension_gap m') (h.algebraic_adjoin_of_dimension_gap m)) t,
    ((cn D).1 _ (h.algebraic_adjoin_of_dimension_gap m) x hx _ (chosen_value_spec o)).2.1, mul_pow, div_div]⟩
theorem affine_relation_arithmetic_action {γ : matrix_transformation_group D.n} (g : real_matrix_condition D.L D.y₀ γ) (l : ∀ y ∈ D.X, ψ (arithmeticAction_1 γ y) = D.automorphy_factor_pow_ne_zero_and_continuous (local_parameter D γ) y ^ k * ψ y) (hx : x ∈ D.X)
    (level_integer_value : ProductFieldAutomorphism D (D.e2 Z)) (o : AffineRelationSystem x Z) : AffineRelationSystem (arithmeticAction_1 γ x) (local_parameter D γ *ᵥ Z) ∧
      val ψ k (arithmeticAction_1 γ x) (local_parameter D γ *ᵥ Z) = val ψ k x Z * D.automorphy_factor_pow_ne_zero_and_continuous (local_parameter D γ) x ^ k := by
  have weighted_projectors_mul_inverse := zilber_pink_height_bound_holds_2
  have a := local_parameter_action_1 g
  have e0 := quadratic_embedding_mul_vec a.1 (mul_nonsing_inv _ a.1.1) Z
  have aG : ProductFieldAutomorphism D (D.e2 (local_parameter D γ *ᵥ Z)) := by rw [e0]; exact matrix_condition_mul_1 a.1 (matrix_condition_mul_1 level_integer_value (product_automorphism_inv a.1 (mul_nonsing_inv _ a.1.1)))
  have e1 : D.e2 (local_parameter D γ *ᵥ Z) * local_parameter D γ = local_parameter D γ * D.e2 Z := by rw [e0, mul_assoc, mul_assoc, nonsing_inv_mul _ a.1.1, mul_one]
  have t := chosen_value_spec o
  have s := a.2.2 x hx
  have t2 := (action_iff_mul_action weighted_projectors_mul_inverse hx a.1 s aG).2 (by rw [e1]; exact (action_iff_mul_action weighted_projectors_mul_inverse hx level_integer_value t a.1).1 (a.2.2 _ t.1) :
    real_pair_transform_condition D _ x (arithmeticAction_1 γ (transform_point x (D.e2 Z))))
  have deriv_eq_sub_base_value := (cn D).1 _ level_integer_value x hx _ t
  have e := congrArg (· ^ k) ((((cn D).1 _ a.1 x hx _ s).2.1 _).symm.trans ((congrArg (D.automorphy_factor_pow_ne_zero_and_continuous · x) e1).trans (deriv_eq_sub_base_value.2.1 _)))
  simp only [mul_pow] at e
  refine ⟨⟨_, t2⟩, ?_⟩
  rw [val, val, symplectic_transform_formula weighted_projectors_mul_inverse s.1 aG t2, l _ t.1, div_mul_eq_mul_div, div_eq_div_iff (pow_ne_zero _ ((cn D).1 _ aG _ s.1 _ t2).1)
    (pow_ne_zero _ deriv_eq_sub_base_value.1)]
  linear_combination (-ψ (transform_point x (D.e2 Z))) * e
theorem PeriodicAffineRelations.conj (d : PeriodicAffineRelations ψ k n P c) (h : Ab 𝒲) (m : n ∈ 𝒲) {γ : matrix_transformation_group D.n} (g : real_matrix_condition D.L D.y₀ γ)
    (l : ∀ y ∈ D.X, ψ (arithmeticAction_1 γ y) = D.automorphy_factor_pow_ne_zero_and_continuous (local_parameter D γ) y ^ k * ψ y) : PeriodicAffineRelations ψ k (local_parameter D γ *ᵥ n) P c := by
  have q := fun x hx (ζ : ℂ) z => affine_relation_arithmetic_action cn g l hx (h.algebraic_adjoin_of_dimension_gap (𝒲.smul_mem ζ m)) (d.ok x hx ζ z)
  simp only [mulVec_smul] at q
  refine ⟨fun y hy => ?_, fun y hy => ?_, fun y hy => ?_⟩ <;> obtain ⟨x, hx, rfl⟩ := g.2.ge hy
  · exact fun ζ z => (q x hx ζ z).1
  · exact fun m => by rw [(q x hx _ (ofReal_im _).ge).2, d.eve_101 x hx, l x hx, mul_comm]
  intro S b t t0
  have j := norm_pos_iff.2 (pow_ne_zero k ((cn D).1 _ (local_parameter_action_1 g).1 x hx _ ((local_parameter_action_1 g).2.2 x hx)).1)
  rw [(q x hx _ (t0.trans_eq (valuation_le_aeval_pow t).symm)).2, norm_mul, ← le_div_iff₀ j, mul_div_assoc]
  exact d.homogeneous_relation_matrix x hx _ (fun s => (le_div_iff₀ j).2 (by rw [← norm_mul, ← (q x hx _ (ofReal_im _).ge).2]; exact b s)) t t0
theorem analytic_cone_composition (hψ : D.DifferentiablePointGerm ψ) (c : HomogeneousConePresentation D) {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {F : E → complex_coordinate_condition D.n ℂ}
    {p : E} (ana_103 : AnalyticAt ℂ F p) (ga : ∀ q, ProductFieldAutomorphism D (D.e2 (F q))) {v : Fin c.N → ℂ} (wed_100 : v ∈ c.Ω) (o : AffineRelationSystem (c.pt v) (F p)) :
    AnalyticAt ℂ (fun q : E × (Fin c.N → ℂ) => val ψ k (c.pt q.2) (F q.1)) (p, v) := by
  have weighted_projectors_mul_inverse := zilber_pink_height_bound_holds_2
  have is_term_eval_section : ∀ u, ProductFieldAutomorphism D (D.e2 (c.B *ᵥ u)) := fun u => (weighted_projectors_mul_inverse D).1 _ (((weighted_projectors_mul_inverse D).2.2 _ exists_bounded_polynomial_coefficients).2.1 _ (by rw [mulVec_mulVec, c.op.2.2.2.2]))
  have transcendence_basis_specialization_step : ∀ q : E × (Fin c.N → ℂ), q.2 ∈ c.Ω → ∀ y, real_pair_transform_condition D (D.e2 (F q.1)) (c.pt q.2) y ↔
      real_pair_transform_condition D (D.e2 (F q.1) * D.e2 (c.B *ᵥ q.2)) D.y₀ y := fun q hu y => by
    have tr := (((hypersurface_analytic_matrix_condition D).1 _ exists_bounded_polynomial_coefficients).2 _ (c.bij.1 _ hu).1).2.1
    rw [holds_after_finite_extension.AnalyticMap_3.lower_right_block c hu] at tr
    exact action_iff_mul_action weighted_projectors_mul_inverse exists_bounded_polynomial_coefficients (is_term_eval_section _) tr (ga _)
  have aG : theta_conjugation_relation (analytic_at_subalgebra (p, v)) fun q : E × (Fin c.N → ℂ) => D.e2 (F q.1) * D.e2 (c.B *ᵥ q.2) :=
    (local_section_family_1.e2 (analytic_germ_iff_analytic_at.2 (AnalyticAt.comp (f := Prod.fst) (x := (p, v)) ana_103 analyticAt_fst))).mul
      (local_section_family_1.e2 (analytic_germ_iff_analytic_at.2 (AnalyticAt.comp (f := Prod.snd) (x := (p, v)) (holds_after_finite_extension.AnalyticDifferentiation_5.polynomial_expression_bound_map_of_monomials c.B.mulVecLin v) analyticAt_snd)))
  have t := (transcendence_basis_specialization_step (p, v) wed_100 _).1 (chosen_value_spec o)
  obtain ⟨m1, -, dot_product_singleton_words⟩ := eventually_analytic_orbit_relation weighted_projectors_mul_inverse permuted_coordinate_valuation_gap exists_bounded_polynomial_coefficients aG (fun q => matrix_condition_mul_1 (ga _) (is_term_eval_section _)) t
  refine ((analytic_chart_pullback hψ (m1.mono fun q h => h.1) dot_product_singleton_words).div (AnalyticAt.pow (automorphy_factor_mem_ring aG D.y₀) k)
    (pow_ne_zero _ ((cn D).1 _ (matrix_condition_mul_1 (ga _) (is_term_eval_section _)) _ exists_bounded_polynomial_coefficients _ t).1)).congr ?_
  filter_upwards [m1, (continuous_snd.tendsto (p, v)).eventually (c.op.1.eventually_mem wed_100)] with q a b
  rw [val, symplectic_transform_formula weighted_projectors_mul_inverse (c.bij.1 _ b).1 (ga _) ((transcendence_basis_specialization_step q b _).2 a), automorphy_factor_eq_det _ (c.pt q.2), holds_after_finite_extension.AnalyticMap_3.lower_right_block c b]
  rfl

end finite_scale_index.polynomial_differentiation_condition_1.AnalyticMatrixFamilies
