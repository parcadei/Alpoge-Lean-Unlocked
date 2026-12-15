import P.EvalWeightedHomogeneousScale_M87612
import P.WeierstrassDedekindValuationCondition_M00724

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.analytic_matrix_data.AnalyticMatrixContinuity
open Matrix Complex Filter Topology AnalyticContinuity_5
open SiegelGeometry.holds_for_admissible_forms (matrix_analytic_on matrix_directional_derivative weierstrass_dedekind_valuation_condition weierstrass_analytic_differential_condition)
open finite_scale_index.N.AnalyticDerivatives (local_section_family_1 analytic_germ_iff_analytic_at)
open finite_scale_index.analytic_on_complex_ball.P (exists_bounded_polynomial_coefficients)
section
variable {E l m n : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [Fintype m] {s : Set E} {F : E → Matrix m n ℂ} {q v : E}

omit [Fintype m] in
theorem analytic_at_comp_reindex (A : Matrix m n ℂ) : matrix_analytic_on ℂ (fun _ : E => A) s := fun _ _ => analyticOnNhd_const
theorem left_mul_directional_deriv (A : Matrix l m ℂ) (h : matrix_analytic_on ℂ F s) :
    matrix_analytic_on ℂ (fun x => A * F x) s ∧ ∀ x ∈ s, ∀ v, matrix_directional_derivative ℂ (fun y => A * F y) x v = A * matrix_directional_derivative ℂ F x v :=
  ((weierstrass_dedekind_valuation_condition ℂ E s).1 l m n _ F (analytic_at_comp_reindex A) h).imp_right fun k x hx v => by
    rw [k x hx, show matrix_directional_derivative ℂ (fun _ : E => A) x v = 0 from Matrix.ext fun i j => by simp [matrix_directional_derivative], Matrix.zero_mul, zero_add]
theorem exists_continuous_normalized_matrix [Fintype n] [DecidableEq n] (A : Matrix n m ℂ) (G : Matrix m m ℂ) (h : matrix_analytic_on ℂ F {q}) (u : (A * G * F q).det ≠ 0) :
    matrix_analytic_on ℂ (fun p => G * F p * (A * G * F p)⁻¹) {q} ∧ ∀ v (X Y : Matrix m m ℂ) (W : Matrix n n ℂ), G * X = Y * G →
      matrix_directional_derivative ℂ F q v = X * F q - F q * W →
      ∀ Z : Matrix m n ℂ, Z = G * F q * (A * G * F q)⁻¹ → matrix_directional_derivative ℂ (fun p => G * F p * (A * G * F p)⁻¹) q v = Y * Z - Z * (A * (Y * Z)) ∧
        fderiv ℂ (fun p => (A * G * F p).det) q v = (A * G * F q).det * ((A * (Y * Z)).trace - W.trace) := by
  obtain ⟨a1, a2⟩ := left_mul_directional_deriv G h
  obtain ⟨evr_100, blm_100⟩ := left_mul_directional_deriv (A * G) h
  obtain ⟨c1, c2⟩ := (weierstrass_dedekind_valuation_condition ℂ E {q}).1 _ _ _ _ _ a1 (((weierstrass_dedekind_valuation_condition ℂ E {q}).2.2 n _ evr_100).2.2 fun x hx => hx ▸ u)
  refine ⟨c1, fun v X Y W e d Z z => ?_⟩
  obtain ⟨d1, d2⟩ := weierstrass_analytic_differential_condition ℂ E n _ q v evr_100 u
  have e1 : G * matrix_directional_derivative ℂ F q v = Y * (G * F q) - G * F q * W := by
    rw [d, Matrix.mul_sub, ← Matrix.mul_assoc, e, Matrix.mul_assoc, Matrix.mul_assoc]
  have e2 : (A * G * F q)⁻¹ * (A * G * matrix_directional_derivative ℂ F q v) = (A * G * F q)⁻¹ * (A * (Y * (G * F q))) - W := by
    rw [Matrix.mul_assoc A G (matrix_directional_derivative _ _ _ _), e1, Matrix.mul_sub, Matrix.mul_sub, ← Matrix.mul_assoc A _ W, ← Matrix.mul_assoc A G,
      nonsing_inv_mul_cancel_left _ _ u.isUnit]
  rw [c2 q rfl, d1, d2, a2 q rfl, blm_100 q rfl, e1, e2, trace_sub, trace_mul_comm, z]
  generalize (A * G * F q)⁻¹ = R
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_neg, Matrix.mul_assoc, and_true]
  abel
end
section
variable {E l m n : Type} [Fintype m] {S : Subring ((E → ℂ) × (E → ℂ))}
def intertwining_condition (S : Subring ((E → ℂ) × (E → ℂ))) (F F' : E → Matrix l n ℂ) : Prop := ∀ i j, ((F · i j), (F' · i j)) ∈ S
theorem intertwining_condition.mul {F F' : E → Matrix l m ℂ} {G G' : E → Matrix m n ℂ} (h : intertwining_condition S F F') (k : intertwining_condition S G G') :
    intertwining_condition S (fun q => F q * G q) fun q => F' q * G' q := fun i j => by
  convert S.sum_mem fun l (_ : l ∈ Finset.univ) => mul_mem (h i l) (k l j) using 1
  ext q <;> simp [mul_apply, Prod.fst_sum, Prod.snd_sum]
theorem intertwining_condition.trdeg_of_independent_coordinate_polynomials {F F' : E → Matrix m m ℂ} (h : intertwining_condition S F F') : (fun q => (F q).trace, fun q => (F' q).trace) ∈ S := by
  convert S.sum_mem fun l (_ : l ∈ Finset.univ) => h l l using 1
  ext q <;> simp [trace, Prod.fst_sum, Prod.snd_sum]
end
variable {D : IsHypersurfacePresentation} (K : ScaledLaurentMonomialData D) (weighted_projectors_mul_inverse : N.zilber_pink_height_bound_13)

theorem matrix_analytic_on_projection_inverse (s : Set (ℂ × (Fin K.N → ℂ))) : matrix_analytic_on ℂ K.projection_inverse_identities s := ((weierstrass_dedekind_valuation_condition ℂ _ s).1 _ _ _ _ _ (fun i j _ _ =>
  local_section_family_1.e2 (analytic_germ_iff_analytic_at.2 ((holds_after_finite_extension.AnalyticDifferentiation_5.polynomial_expression_bound_map_of_monomials K.B.mulVecLin _).comp analyticAt_snd)) i j) (analytic_at_comp_reindex _)).1
include weighted_projectors_mul_inverse
theorem projection_inverse_formula (p q : ℂ × (Fin K.N → ℂ)) : matrix_directional_derivative ℂ K.projection_inverse_identities p q = D.e2 (K.B *ᵥ p.2) * ad D.L ℂ (K.B *ᵥ q.2) * K.B.map star := by
  have c : ad D.L ℂ (K.B *ᵥ q.2) * ad D.L ℂ (K.B *ᵥ p.2) = ad D.L ℂ (K.B *ᵥ p.2) * ad D.L ℂ (K.B *ᵥ q.2) := by
    rw [← sub_eq_zero, ← L.ad_mul_vec_eq_commutator, fraction_field_polynomial_transport (projection_fixes_basis_image K _) (projection_fixes_basis_image K _), L.ad_zero_2]
  have t := exi_200 c (aeval_zero_of_universal_vanishing weighted_projectors_mul_inverse (projection_fixes_basis_image K _)) (by rw [← L.ad_add_3, ← mulVec_add, aeval_zero_of_universal_vanishing weighted_projectors_mul_inverse (projection_fixes_basis_image K _)])
    (by rw [← L.ad_sub_1, ← mulVec_sub, aeval_zero_of_universal_vanishing weighted_projectors_mul_inverse (projection_fixes_basis_image K _)])
  have e : ∀ s : ℂ, D.e2 (K.B *ᵥ (p.2 + s • q.2)) = D.e2 (K.B *ᵥ p.2) + s • (D.e2 (K.B *ᵥ p.2) * ad D.L ℂ (K.B *ᵥ q.2) +
      s • ((2 : ℂ)⁻¹ • ad D.L ℂ (K.B *ᵥ q.2) ^ 2)) := fun s => by
    simp only [IsHypersurfacePresentation.e2, mulVec_add, mulVec_smul, L.ad_add_3, L.ad_smul_of_comm_ring, sq, mul_add, add_mul, mul_smul_comm, smul_mul_assoc,
      one_mul, c, mul_assoc, t]
    module
  generalize D.e2 (K.B *ᵥ p.2) * ad D.L ℂ (K.B *ᵥ q.2) = M at e ⊢
  generalize (2 : ℂ)⁻¹ • ad D.L ℂ (K.B *ᵥ q.2) ^ 2 = M' at e
  ext i a
  refine (N.AnalyticDerivatives.fderiv_block_component (c := K.projection_inverse_identities p i a) (ψ := fun s => (M * K.B.map star) i a + s * (M' * K.B.map star) i a)
    (matrix_analytic_on_projection_inverse K {p} i a p rfl).differentiableAt (by fun_prop) fun s => ?_).trans (by simp)
  rw [ScaledLaurentMonomialData.projection_inverse_identities, Prod.snd_add, Prod.smul_snd, e, Matrix.add_mul, Matrix.smul_mul, Matrix.add_mul, Matrix.smul_mul]
  rfl
theorem projection_directional_derivative (x : ℂ × complex_coordinate_condition D.n ℂ) (p : ℂ × (Fin K.N → ℂ)) : matrix_directional_derivative ℂ K.projection_inverse_identities p (K.V x p) =
    ad D.L ℂ x.2 * K.projection_inverse_identities p - K.projection_inverse_identities p * (K.A.map star * (ad D.L ℂ x.2 * K.projection_inverse_identities p)) ∧
    (K.V x p).1 = p.1 * (x.1 - (K.A.map star * (ad D.L ℂ x.2 * K.projection_inverse_identities p)).trace) := by
  obtain ⟨p1, p2⟩ := star_matrix_inverse_identities K
  have i := mul_eq_one_comm.1 (holds_after_finite_extension.NaturalScalarFamilyCondition.e_neg_mul_of_eigenvector D.mem (N.AnalyticDerivatives.eigenvalue_neg_i_of_fixed_vector (N.AnalyticDerivatives.mem_of_coordinate_extension exists_bounded_polynomial_coefficients) (projection_fixes_basis_image K p.2)))
  rw [projection_inverse_formula K weighted_projectors_mul_inverse, analytic_transform_apply, mul_vec_projective_scaling]
  have g := ((weighted_projectors_mul_inverse D).1 _ (aeval_zero_of_universal_vanishing weighted_projectors_mul_inverse (projection_fixes_basis_image K p.2))).2 (D.e2 (-(K.B *ᵥ p.2)) *ᵥ x.2)
  rw [mulVec_mulVec, i, one_mulVec] at g
  generalize D.e2 (-(K.B *ᵥ p.2)) *ᵥ x.2 = b at g ⊢
  have m : D.pm D.y₀ *ᵥ D.pm D.y₀ *ᵥ b = D.pm D.y₀ *ᵥ b := by rw [← mul_vec_projective_scaling K b, projection_fixes_basis_image]
  have k := adjoint_intertwining_3 exists_bounded_polynomial_coefficients (Z := b - D.pm D.y₀ *ᵥ b) (by rw [mulVec_sub, m, sub_self])
  have pb : D.exi_101 D.y₀ * K.B.map star = K.B.map star := by rw [p1, Matrix.mul_assoc, p2, Matrix.mul_one]
  have ae : K.A.map star * D.e2 (K.B *ᵥ p.2) = K.A.map star := by
    have : K.A.map star * D.exi_101 D.y₀ = K.A.map star := by rw [p1, ← Matrix.mul_assoc, p2, Matrix.one_mul]
    rw [← this, Matrix.mul_assoc, analytic_on_complex_ball.P.bounded_aeval_int exists_bounded_polynomial_coefficients (projection_fixes_basis_image K _)]
  replace k := congrArg (· * K.B.map star) k
  simp only [Matrix.mul_assoc, pb] at k
  rw [← Matrix.mul_assoc, L.ad_sub_1, mul_sub, annihilator_mul_ad_eq_zero m, sub_zero, Matrix.sub_mul, p1] at k
  simp only [Matrix.mul_assoc] at k
  rw [ScaledLaurentMonomialData.projection_inverse_identities, ← Matrix.mul_assoc (ad D.L ℂ x.2), ← g, Matrix.mul_assoc _ (ad D.L ℂ b), ← Matrix.mul_assoc (K.A.map star), ae,
    Matrix.mul_assoc _ (K.B.map star), k, ← Matrix.mul_sub, sub_sub_cancel, Matrix.mul_assoc]
  refine ⟨rfl, congrArg (fun t => p.1 * (x.1 - t)) ?_⟩
  change (D.exi_101 D.y₀ * ad D.L ℂ b).trace = _
  rw [p1, Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc]

omit K in
theorem projection_inverse_identities (ch : N.analytic_matrix_condition_17) : ComplexMatrixHypotheses := by
  intro D K c n
  have u := c.ok.2.2.1.1
  have pair_eq_code_of_equality : ∀ y ∈ D.X, ∀ s, K.projection_inverse_identities (s, K.cd y) = analytic_on_complex_ball.P.E D y * K.B.map star := fun y hy s =>
    congrArg (D.e2 · * K.B.map star) (K.bij.2 y hy).2.2
  obtain ⟨Λ, l1, exists_square_decomposition_of_quartic⟩ : ∃ Λ : Matrix (Fin K.N) (Fin K.N) ℂ, K.lam c = c.s * det Λ ∧ (K.projection_inverse_identities (1, K.cd c.y)).map c.σ = c.h⁻¹ * K.projection_inverse_identities (c.s, K.cd c.y') * Λ :=
    ⟨_, rfl, by rw [pair_eq_code_of_equality _ c.ok.1, pair_eq_code_of_equality _ c.ok.2.1, Matrix.mul_assoc c.h⁻¹, ← valuation_comparison_of_linear_forms K c weighted_projectors_mul_inverse ch, nonsing_inv_mul_cancel_left _ _ u]⟩
  have exi_119 : n (c.s, K.cd c.y') * Λ = 1 := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc c.h⁻¹, ← exists_square_decomposition_of_quartic, ← exists_map_of_cone_preserving, pair_eq_code_of_equality _ c.ok.1, (AnalyticContinuity_5.projection_inverse_identities K weighted_projectors_mul_inverse ch c.ok.1).2.2, map_one_automorphism]
  have exists_affine_fourth_power_repr : (n (c.s, K.cd c.y')).det * Λ.det = 1 := by rw [← det_mul, exi_119, det_one]
  have n0 := left_ne_zero_of_mul_eq_one exists_affine_fourth_power_repr
  have ana_103 : ∀ q, AnalyticAt ℂ (fun p => (n p).det) q := fun q =>
    ((weierstrass_dedekind_valuation_condition ℂ _ {q}).2.2 _ _ (left_mul_directional_deriv _ (matrix_analytic_on_projection_inverse K _)).1).1 q rfl
  have R := fun q => exists_continuous_normalized_matrix ((K.A.map star).map c.σ) c.h⁻¹ (matrix_analytic_on_projection_inverse K {q})
  have g : ∀ x, c.h⁻¹ * ad D.L ℂ (c.τ x).2 = (ad D.L ℂ x.2).map c.σ * c.h⁻¹ := fun x => by
    have := c.ok.2.2.1.2 (c.σ ∘ x.2)
    rw [← mul_nonsing_inv_cancel_right _ (ad D.L ℂ (c.τ x).2) u, RationalAndLocalMatrixData.τ, ← this, mul_assoc, nonsing_inv_mul_cancel_left _ _ u]
    exact congrArg (· * _) (map_matrix_ad (c.σ : ℂ →+* ℂ) x.2)
  have ev := (ana_103 _).continuousAt.eventually_ne n0
  obtain ⟨T, hT⟩ : ∃ T : Set ((ℂ × (Fin K.N → ℂ) → ℂ) × (ℂ × (Fin K.N → ℂ) → ℂ)), ∀ P : _ → Prop, (∀ a ∈ T, P a) ↔
      (∀ a, P (fun _ => a, fun _ => c.σ a)) ∧ (∀ i a, P ((K.projection_inverse_identities · i a), fun p => (c.h⁻¹ * K.projection_inverse_identities p * (n p)⁻¹) i a)) ∧
        P (Prod.fst, fun p => p.1 / ((n p).det * K.lam c)) :=
    ⟨{b | (∃ a, _ = b) ∨ (∃ i a, _ = b) ∨ _ = b}, fun P => ⟨fun h => ⟨fun a => h _ (.inl ⟨a, rfl⟩),
      fun i a => h _ (.inr (.inl ⟨i, a, rfl⟩)), h _ (.inr (.inr rfl))⟩, fun h b m =>
        m.elim (fun ⟨a, e⟩ => e ▸ h.1 a) fun m => m.elim (fun ⟨i, a, e⟩ => e ▸ h.2.1 i a) fun e => e ▸ h.2.2⟩⟩
  obtain ⟨t1, t2, matrix_submodule_bound_combined⟩ := (hT (· ∈ Subring.closure T)).1 fun _ h => Subring.subset_closure h
  have m1 := fun x : complex_coordinate_condition D.n ℂ => intertwining_condition.mul (F := fun _ => ad D.L ℂ x) (F' := fun _ => (ad D.L ℂ x).map c.σ) (fun i j => t1 _) t2
  have dot_product_singleton_words := fun x => intertwining_condition.mul (F := fun _ => K.A.map star) (F' := fun _ => (K.A.map star).map c.σ) (fun i j => t1 _) (m1 x)
  refine ⟨n0, ((hT fun a => K.G c a.1 a.2).1 ((AnalyticDerivatives_3.analytic_period_condition_holds _ _ K.V (analytic_at_potential K) _ _ _ _).2.2.2.1 T ((hT _).2 ⟨fun a =>
    ⟨analyticAt_const, analyticAt_const, rfl, fun x => ⟨0, zero_mem _, .of_eq (AnalyticDerivatives_3.constant_division_term_eq_zero a), .of_eq (AnalyticDerivatives_3.constant_division_term_eq_zero _)⟩⟩,
    fun i a => ⟨matrix_analytic_on_projection_inverse K {_} i a _ rfl, (R _ n0).1 i a _ rfl, ?_, fun x => ⟨_, sub_mem (m1 x.2 i a) (intertwining_condition.mul t2 (dot_product_singleton_words x.2) i a),
      .of_forall fun q => congrFun₂ (projection_directional_derivative K weighted_projectors_mul_inverse x q).1 i a, ev.mono fun q h =>
        congrFun₂ ((R q h).2 _ _ _ _ (g x) (projection_directional_derivative K weighted_projectors_mul_inverse _ q).1 _ rfl).1 i a⟩⟩,
    analyticAt_fst, analyticAt_fst.div ((ana_103 _).mul analyticAt_const) ?_, ?_, fun x => ⟨_, mul_mem matrix_submodule_bound_combined (sub_mem (t1 x.1) (dot_product_singleton_words x.2).trdeg_of_independent_coordinate_polynomials),
      .of_forall fun q => (DFunLike.congr_fun fderiv_fst (K.V x q)).trans (projection_directional_derivative K weighted_projectors_mul_inverse x q).2, ev.mono fun q h => ?_⟩⟩))).2⟩
  · exact (congrFun₂ exists_square_decomposition_of_quartic i a).trans (by rw [← inv_eq_right_inv exi_119])
  · exact l1 ▸ mul_ne_zero n0 (mul_ne_zero c.ok.2.2.2.1 (right_ne_zero_of_mul_eq_one exists_affine_fourth_power_repr))
  · change c.σ 1 = c.s / _
    rw [l1, mul_left_comm, exists_affine_fourth_power_repr, mul_one, div_self c.ok.2.2.2.1, map_one]
  have := valuation_eval_degree_bound (k := 1) ((K.lam c)⁻¹ • ContinuousLinearMap.fst ℂ ℂ _).differentiableAt (ana_103 q).differentiableAt h (K.V (c.τ x) q)
  rw [ContinuousLinearMap.fderiv, ((R q h).2 _ _ _ _ (g x) (projection_directional_derivative K weighted_projectors_mul_inverse _ q).1 _ rfl).2, mul_div_cancel_left₀ _ h] at this
  refine ((congrArg (fderiv ℂ · q _) (funext fun p => show p.1 / (_ * _) = _ * p.1 / _ ^ 1 by ring)).trans this).trans ?_
  change (_ * (K.V (c.τ x) q).1 - _ * (_ * q.1)) / _ = q.1 / ((n q).det * K.lam c) * ((c.τ x).1 - trace ((K.A.map star).map c.σ *
    ((ad D.L ℂ x.2).map c.σ * (c.h⁻¹ * K.projection_inverse_identities q * ((K.A.map star).map c.σ * c.h⁻¹ * K.projection_inverse_identities q)⁻¹))))
  rw [(projection_directional_derivative K weighted_projectors_mul_inverse _ q).2]
  push_cast
  ring

end finite_scale_index.analytic_matrix_data.AnalyticMatrixContinuity
