import P.BoundedAlgebraicIntegerOfMatrixBounds_M70892

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.valuation_matrix_subring.P
open Matrix Finset Complex Filter Topology finite_scale_index.L
open analytic_matrix_data (ScaledLaurentMonomialData)
open integral_matrix_polynomial_bound (ValuativeRankOneBounds)
open holds_after_finite_extension.NaturalScalarFamilyCondition (mem_homogeneous_system_of_mem_domain complex_structure_mul_projection complex_structure_negative_projection projection_eq_self_of_eigenvector pm_mul_vec_apply projection_mul_vec_formula)
variable {D : IsHypersurfacePresentation} {K : ScaledLaurentMonomialData D} {μ : HolomorphicCoordinatePair K} {n N N' N'' : ℕ} {c : WeightedAutomorphyFactor μ n} {y : complex_coordinate_condition D.n ℝ} {A B R : Type} [CommRing A] [CommRing B]
  [CommRing R]

theorem substitution_comp (φ : A →+* B) (φ' : B →+* R) (g : Matrix (Fin N) (Fin N') B) (h : Matrix (Fin N') (Fin N'') R)
    (Q : MvPolynomial (Fin N) A) : exists_subst_hom_preserving_constant φ' h (exists_subst_hom_preserving_constant φ g Q) = exists_subst_hom_preserving_constant (φ'.comp φ) (g.map φ' * h) Q := by
  refine (MvPolynomial.eval₂_comp_left (MvPolynomial.eval₂Hom _ _) _ _ Q).trans (congrArg₂ (MvPolynomial.eval₂ · · Q)
    (RingHom.ext fun a => MvPolynomial.eval₂Hom_C _ _ _) ?_)
  rw [map_matrix_mul_vec_1, Matrix.map_mul, ← mulVec_mulVec]
  exact congrArg₂ _ (Matrix.ext fun _ _ => MvPolynomial.eval₂Hom_C _ _ _) (funext fun _ => MvPolynomial.eval₂Hom_X' _ _ _)
theorem subst_one_eq_map (φ : A →+* B) (Q : MvPolynomial (Fin N) A) : exists_subst_hom_preserving_constant φ 1 Q = MvPolynomial.map φ Q := by
  rw [exists_subst_hom_preserving_constant, Matrix.map_one _ (map_zero _) (map_one _), one_mulVec, MvPolynomial.map_eq_eval₂Hom_C_comp]; rfl
theorem substitution_comp_1 (φ : A →+* B) (φ' : B →+* R) (g : Matrix (Fin N) (Fin N') B) (Q : MvPolynomial (Fin N) A) :
    MvPolynomial.map φ' (exists_subst_hom_preserving_constant φ g Q) = exists_subst_hom_preserving_constant (φ'.comp φ) (g.map φ') Q := by rw [← subst_one_eq_map, substitution_comp, Matrix.mul_one]
theorem subst_mul_3 (φ : A →+* B) (g : Matrix (Fin N) (Fin N') B) (h : Matrix (Fin N') (Fin N'') B) (Q : MvPolynomial (Fin N) A) :
    exists_subst_hom_preserving_constant φ (g * h) Q = exists_subst_hom_preserving_constant (.id B) h (exists_subst_hom_preserving_constant φ g Q) := (substitution_comp φ (.id B) g h Q).symm
theorem subst_map (φ : A →+* B) (g : Matrix (Fin N) (Fin N') B) (Q : MvPolynomial (Fin N) A) :
    exists_subst_hom_preserving_constant (.id B) g (MvPolynomial.map φ Q) = exists_subst_hom_preserving_constant φ g Q := by rw [← subst_one_eq_map, ← subst_mul_3, Matrix.one_mul]
theorem rank_eq_of_ker_eq {m : ℕ} {S : Matrix (Fin N) (Fin m) ℂ} {T : Matrix (Fin N') (Fin m) ℂ} (h : ∀ x, S *ᵥ x = 0 ↔ T *ᵥ x = 0) :
    S.rank = T.rank := add_right_cancel (S.mulVecLin.finrank_range_add_finrank_ker.trans
  ((Submodule.ext h : LinearMap.ker S.mulVecLin = LinearMap.ker T.mulVecLin) ▸ T.mulVecLin.finrank_range_add_finrank_ker.symm))
theorem invariant_siegel_family_of_exp_action {E : Matrix (Fin N) (Fin D.n) ℂ} {X : Matrix (Fin D.n) (Fin N) ℂ} {S : Matrix (Fin N') (Fin D.n) ℂ} (e : E * X = 1)
    (h : ∀ x, E *ᵥ x = 0 → S *ᵥ x = 0) : S * X * E = S := ext_iff_mulVec.2 fun x => by
  rw [← sub_eq_zero, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_sub]
  exact h _ (by rw [mulVec_sub, mulVec_mulVec, e, one_mulVec, sub_self])
theorem analytic_growth_of_local_bounds {F : Type} [CommRing F] {m : ℕ} {ι : Type} {E : Matrix (Fin N) (Fin m) F} {X : Matrix (Fin m) (Fin N) F} (e : E * X = 1)
    {S T : Matrix ι (Fin N) F} (h : S * E = T * E) : S = T := by
  simpa only [Matrix.mul_assoc, e, Matrix.mul_one] using congrArg (· * X) h
theorem is_unit_left_of_matrix_mul {a b : transform_compatible N B} (h : IsUnit (a * b)) : IsUnit a :=
  (isUnit_iff_isUnit_det _).2 (isUnit_of_mul_isUnit_left (det_mul a b ▸ (isUnit_iff_isUnit_det _).1 h))
theorem ad_cube_eq_zero_of_eigenvector (hy : y ∈ D.X) {s : ℂ} (hs : s * s = -1) {q : complex_coordinate_condition D.n ℂ} (e : D.complex_structure_intertwine y *ᵥ q = s • q) : ad D.L ℂ q ^ 3 = 0 :=
  ext_iff_mulVec.2 fun x => by
    rw [pow_three, ← mulVec_mulVec, ← mulVec_mulVec, zero_mulVec]
    exact holds_after_finite_extension.NaturalScalarFamilyCondition.analytic_tensor_entry (E := (D.complex_structure_intertwine y).mulVecLin) (W := (ad D.L ℂ _).mulVecLin) hs (holds_after_finite_extension.NaturalScalarFamilyCondition.mem_of_coordinate_extension (mem_homogeneous_system_of_mem_domain hy)) (holds_after_finite_extension.NaturalScalarFamilyCondition.shift e) x

section
variable {P : BoundedMatrixComparison A N n} {φ : A →+* μ.M} {𝓔 : Matrix (Fin N) (Fin D.n) μ.M} (ok : P.AffineRelationSystem) (re : Real c P φ 𝓔)
include ok re
theorem basis_vector_mem_of_rows_mem (U : AddSubmonoid (complex_coordinate_condition D.n μ.M)) (s : ∀ a, ∀ r ∈ U, φ a • r ∈ U) (h : ∀ w b, c.row w b ∈ U) (i : Fin N) :
    𝓔 i ∈ U := by
  obtain ⟨k, z, r, e⟩ := Submodule.mem_span_set'.1 (ok.gen.ge trivial : Pi.single i 1 ∈ _)
  choose w b p using fun j => (r j).2
  refine (congrArg (· ∈ U) ?_).mp (U.sum_mem (t := univ) fun j _ => s (z j) _ (h (w j) (b j)))
  simp only [← residue_vector_mul_eq_row re, ← smul_vecMul, ← sum_vecMul]
  refine (congrArg (· ᵥ* 𝓔) (funext fun l => ?_)).trans (single_one_vecMul i 𝓔)
  simpa [p, Pi.single_apply, apply_ite φ] using congrArg φ (congrFun e l)
theorem mul_vec_eq_of_row_eq {u v : complex_coordinate_condition D.n μ.M} (h : ∀ w b, c.row w b ⬝ᵥ u = c.row w b ⬝ᵥ v) : 𝓔 *ᵥ u = 𝓔 *ᵥ v := funext fun i =>
  basis_vector_mem_of_rows_mem ok re ⟨⟨{r | r ⬝ᵥ u = r ⬝ᵥ v}, fun a b => by simp only [Set.mem_setOf_eq, add_dotProduct] at *; rw [a, b]⟩, by simp⟩
    (fun _ _ a => (smul_dotProduct _ _ _).trans ((congrArg _ a).trans (smul_dotProduct _ _ _).symm)) h i
theorem exists_dual_row_relations {Y : Matrix (Fin D.n) (Fin N) μ.M} (e : 𝓔 * Y = 1) : (∀ b, c.row [] b ⬝ᵥ Y *ᵥ (φ ∘ P.h) = 0) ∧
    ∀ i b, c.row [i] b ⬝ᵥ Y *ᵥ (φ ∘ P.h) = if i = b then -1 else 0 := by
  have : CharZero μ.M := charZero_of_injective_algebraMap (algebraMap ℂ μ.M).injective
  simp only [← residue_vector_mul_eq_row re, ← dotProduct_mulVec, mulVec_mulVec, e, one_mulVec, ← φ.map_dotProduct, ok.translated_coordinate_estimate]
  refine ⟨fun b => ?_, fun i b => by split_ifs <;> simp⟩
  have a := congrArg (· *ᵥ Y *ᵥ (φ ∘ P.h)) (re.lie.2 (Y *ᵥ (φ ∘ P.h)))
  simp only [← mulVec_mulVec, show ∀ x, ad D.L μ.M x *ᵥ x = 0 from fun x => funext fun k =>
    CharZero.eq_neg_self_iff.1 (congrFun (ad_mul_vec_eq_neg_swap x x) k), mulVec_zero] at a
  have g := congrArg (fun M => φ ∘ (M *ᵥ P.h)) ok.transfer_invariant_valuation_predicate.2
  simp only [mulVec_mulVec _ 𝓔, e, one_mulVec, BoundedMatrixComparison.ad] at a
  simp only [← mulVec_mulVec, map_matrix_mul_vec_1 φ P.l (_ *ᵥ _), map_matrix_mul_vec_1 φ (matrix_relation_combine _ _), map_matrix_relation_combine, ← a, mulVec_zero, neg_mulVec] at g
  exact neg_eq_zero.1 ((map_neg φ _).symm.trans (congrFun g b).symm)
end
theorem lift (hy : y ∈ D.X) {ι κ : Type} {S : Matrix ι κ μ.M} {S'} (h : is_complex_matrix_lift μ y S S') {ε : μ.O y →ₐ[ℂ] ℂ} (e : ∀ a, ε a = μ.val y a) :
    ∃ S₁ : Matrix ι κ (μ.O y), S₁.map (μ.O y).val.toRingHom = S ∧ S₁.map ε.toRingHom = S' :=
  ⟨of fun i j => ⟨_, (h i j).1⟩, rfl, Matrix.ext fun i j => (e _).trans (h i j).2⟩

theorem canonical_height_criterion (ch : finite_scale_index.N.analytic_matrix_condition_17) (weighted_projectors_mul_inverse : finite_scale_index.N.zilber_pink_height_bound_13) (tendsto_diagonal_of_uniform : dedekind_ideal_property) : weighted_irreducibility_automorphism_condition :=
    fun D s l H ν 𝒬 E₀ sh ⟨_, ⟨rk, analytic_at_of_local_condition, com_109, tendsto_inv_pow_at_top_zero, _⟩, symmetric_shear_conjugation⟩ K μ c A _ P φ 𝓔 y ε ok re r v => by
  have hy := r.1
  obtain ⟨⟨h_arg_4665, exists_uniform_adjoint_residual_bound⟩, -, ite_102⟩ := sh.inv
  replace exists_uniform_adjoint_residual_bound := fun g => (exists_uniform_adjoint_residual_bound ℂ ⟨_, trivial, inv_mul_cancel₀ (Nat.cast_ne_zero.2 h_arg_4665.factorial_ne_zero)⟩ g).1
  rw [← sh.exists_uniformization_lattice.1] at exists_uniform_adjoint_residual_bound ite_102
  have o : ∀ i k, 𝓔 i k ∈ μ.O y := basis_vector_mem_of_rows_mem ok re ⟨⟨{r | ∀ k, r k ∈ μ.O y}, fun a b k => add_mem (a k) (b k)⟩, fun _ => zero_mem _⟩
    (fun a _ b k => mul_mem (v a).1 (b k)) (matrix_action_apply_mem r)
  have ev : is_complex_matrix_lift μ y 𝓔 (𝓔.map (μ.val y)) := fun i k => ⟨o i k, rfl⟩
  refine ⟨o, ?_⟩
  generalize 𝓔.map (μ.val y) = V at ev
  have mv := fun (z : complex_coordinate_condition D.n ℂ) i => IntegralMatrixHypotheses.dot_singleton_coordinate hy (ev i) fun k => IntegralMatrixHypotheses.const hy (z k)
  have lm : ∀ z, V * ad D.L ℂ z = P.ad ε (V *ᵥ z) * V := fun z => Matrix.ext fun i j =>
    (ev.mul hy (is_complex_matrix_lift.ad hy fun k => IntegralMatrixHypotheses.const hy (z k)) i j).2.symm.trans ((congrArg (fun M => μ.val y (M i j)) (re.lie.2 _)).trans
      ((is_complex_matrix_lift.matrix_relation_combine hy (fun _ _ _ => v _) (mv z)).mul hy ev i j).2)
  have transformed_chart_value : ∀ w b, μ.val y ∘ c.row w b = (ε ∘ P.exists_glued_residue_data w b) ᵥ* V := fun w b => residue_vector_mul_eq_row re w b ▸ funext fun k =>
    (IntegralMatrixHypotheses.dot_singleton_coordinate hy (fun i => v _) fun i => ev i k).2
  have eventually_weighted_matrix_condition : ∀ x, V *ᵥ x = 0 ↔ is_admissible_complex_vector D x := fun x => ⟨fun h => (((tendsto_diagonal_of_uniform D K μ _ c).2 y r).1 x).2.2.1 fun w b _ => by
    rw [transformed_chart_value, ← dotProduct_mulVec, h, dotProduct_zero], fun h => funext fun i => (mv x i).2.symm.trans ((congrArg _ (congrFun
      ((mul_vec_eq_of_row_eq ok re fun w b => ((tendsto_diagonal_of_uniform D K μ _ c).1 x h w b).trans (dotProduct_zero _).symm).trans (mulVec_zero _)) i)).trans
        (IntegralMatrixHypotheses.exists_bounded_local_ideal_expansion hy).2)⟩
  obtain ⟨Y, hY⟩ := exists_right_inverse_of_full_rank ((rank_eq_of_ker_eq fun x => (eventually_weighted_matrix_condition x).trans (com_109 x).symm).trans rk)
  obtain ⟨X, hX⟩ := exists_right_inverse_of_full_rank rk
  obtain ⟨PairedArithmeticSchemes, hM⟩ := exists_right_inverse_of_full_rank re.lie.1
  have transform_germ_unique : ∀ w b z, IntegralMatrixHypotheses μ y (c.row w b ⬝ᵥ PairedArithmeticSchemes *ᵥ (φ ∘ P.h)) z → (μ.val y ∘ c.row w b) ⬝ᵥ Y *ᵥ (ε ∘ P.h) = z := fun w b z e => by
    rw [← residue_vector_mul_eq_row re, ← dotProduct_mulVec, mulVec_mulVec, hM, one_mulVec] at e
    rw [transformed_chart_value, ← dotProduct_mulVec, mulVec_mulVec, hY, one_mulVec]
    exact (IntegralMatrixHypotheses.dot_singleton_coordinate hy (fun i => v _) fun i => v _).2.symm.trans e.2
  obtain ⟨p, p1, -, -, -, closed_pair_orbit_bound⟩ := exists_ad_nilpotent_eigenvector_of_row_pairings weighted_projectors_mul_inverse tendsto_diagonal_of_uniform r (fun b => transform_germ_unique _ _ _ ((exists_dual_row_relations ok re hM).1 b ▸ IntegralMatrixHypotheses.exists_bounded_local_ideal_expansion hy)) fun i b => transform_germ_unique _ _ _ (by
    rw [(exists_dual_row_relations ok re hM).2]; split_ifs; exacts [(IntegralMatrixHypotheses.tendsto_of_flat_valuation_transfer hy).exi_106 hy, IntegralMatrixHypotheses.exists_bounded_local_ideal_expansion hy])
  rw [← eventually_weighted_matrix_condition, mulVec_sub, mulVec_mulVec, hY, one_mulVec, sub_eq_zero] at closed_pair_orbit_bound
  have analytic_condition_on_extension := analytic_on_complex_ball.P.annihilator_estimate_of_mem ch weighted_projectors_mul_inverse hy
  have level_coordinate_comparison : V * X * E₀ = V := invariant_siegel_family_of_exp_action hX fun x h => (eventually_weighted_matrix_condition x).2 ((com_109 x).1 h)
  refine ⟨?_, fun g gi => ?_⟩
  · have ex : ∀ Z, ad D.L ℂ Z ^ 3 = 0 → Lie.analytic_matrix_criterion s.L (E₀ *ᵥ Z) * E₀ = E₀ * D.e2 Z ∧ Lie.analytic_matrix_criterion s.L (E₀ *ᵥ Z) ∈ growth_subalgebra.G H ⊤ ⊤ := fun Z z =>
      ⟨by simp only [Lie.analytic_matrix_criterion, IsHypersurfacePresentation.e2, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
        Matrix.mul_smul, sq, ← Matrix.mul_assoc E₀, analytic_at_of_local_condition, Matrix.mul_assoc (ad s.L ℂ _)], ite_102 _ (analytic_growth_of_local_bounds hX (by
          simpa only [pow_three, ← Matrix.mul_assoc E₀, analytic_at_of_local_condition, Matrix.mul_assoc (ad s.L ℂ _), Matrix.mul_zero, Matrix.zero_mul]
            using congrArg (E₀ * ·) z))⟩
    have t := (analytic_on_complex_ball.P.exists_chart_for_parameter_fiber ch weighted_projectors_mul_inverse hy).2.1.2
    have e1 : D.complex_structure_intertwine D.y₀ *ᵥ D.co D.y₀ y = -I • D.co D.y₀ y := (((ch D).1 _ analytic_on_complex_ball.P.exists_bounded_polynomial_coefficients).2 y hy).1 ▸ complex_structure_negative_projection D.mem _
    obtain ⟨q, bracket_quadratic_form_le, definable_formula_exists_arrays⟩ : ∃ q, D.complex_structure_intertwine y *ᵥ q = I • q ∧ analytic_on_complex_ball.P.E D y *ᵥ (-I • block_mem_lie_algebra_iff D.y₀) = -I • block_mem_lie_algebra_iff y + p - q :=
      ⟨p - I • (block_mem_lie_algebra_iff y - analytic_on_complex_ball.P.E D y *ᵥ block_mem_lie_algebra_iff D.y₀), by rw [mulVec_sub, p1, mulVec_smul, ← t, complex_structure_mul_projection (mem_homogeneous_system_of_mem_domain hy), smul_sub I p],
        by rw [mulVec_smul]; module⟩
    obtain ⟨a1, a2⟩ := ex (-D.co D.y₀ y) (ad_cube_eq_zero_of_eigenvector analytic_on_complex_ball.P.exists_bounded_polynomial_coefficients holds_after_finite_extension.NaturalScalarFamilyCondition.local_polynomial (by rw [mulVec_neg, e1, smul_neg]))
    obtain ⟨evr_100, blm_100⟩ := ex q (ad_cube_eq_zero_of_eigenvector hy I_mul_I bracket_quadratic_form_le)
    have m := mul_mem a2 blm_100
    have z : (Lie.analytic_matrix_criterion s.L (E₀ *ᵥ -D.co D.y₀ y) * Lie.analytic_matrix_criterion s.L (E₀ *ᵥ q) * E₀) *ᵥ (-I • block_mem_lie_algebra_iff y + p) = E₀ *ᵥ (-I • block_mem_lie_algebra_iff D.y₀) := by
      have z0 : ∀ u, D.complex_structure_intertwine y *ᵥ u = I • u → ad D.L ℂ q *ᵥ u = 0 := fun u e => by
        rw [← projection_eq_self_of_eigenvector e, mulVec_mulVec, analytic_on_complex_ball.P.norm_bound_operator_action hy bracket_quadratic_form_le, zero_mulVec]
      have map_zeta_ratio_inv_action : ad D.L ℂ q *ᵥ (-I • block_mem_lie_algebra_iff y + p) = -q := by
        rw [mulVec_add, z0 p p1, add_zero, mulVec_smul, ad_mul_vec_eq_neg_swap, show ad D.L ℂ (block_mem_lie_algebra_iff y) *ᵥ q = _ from bracket_quadratic_form_le, neg_smul_neg, smul_smul,
          I_mul_I, neg_one_smul]
      rw [Matrix.mul_assoc, evr_100, ← Matrix.mul_assoc, a1, ← mulVec_mulVec, ← mulVec_mulVec, show D.e2 q *ᵥ _ = _ from Eq.trans (by
        rw [IsHypersurfacePresentation.e2, add_mulVec, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec, map_zeta_ratio_inv_action, mulVec_neg, z0 q bracket_quadratic_form_le, neg_zero,
          smul_zero, add_zero, sub_eq_add_neg]) definable_formula_exists_arrays.symm, mulVec_mulVec _ (D.e2 _), holds_after_finite_extension.NaturalScalarFamilyCondition.e_neg_mul_of_eigenvector D.mem e1, one_mulVec]
    generalize Lie.analytic_matrix_criterion s.L (E₀ *ᵥ -D.co D.y₀ y) * Lie.analytic_matrix_criterion s.L (E₀ *ᵥ q) = k at m z
    obtain ⟨u, transcendence_basis_specialization_step⟩ := ((exists_uniform_adjoint_residual_bound k).1 m).1
    have exists_uniform_exponent_for_matrix_coefficients : k * E₀ * Y * V = k * E₀ := invariant_siegel_family_of_exp_action hY fun x h => by rw [← mulVec_mulVec, (com_109 x).2 ((eventually_weighted_matrix_condition x).1 h), mulVec_zero]
    have eta_100 : ∀ x, k * E₀ * Y * P.ad ε (V *ᵥ x) = ad s.L ℂ ((k * E₀) *ᵥ x) * (k * E₀ * Y) := fun x => analytic_growth_of_local_bounds hY (by
      rw [Matrix.mul_assoc _ _ V, ← lm, ← Matrix.mul_assoc, Matrix.mul_assoc (ad _ _ _), exists_uniform_exponent_for_matrix_coefficients, Matrix.mul_assoc, analytic_at_of_local_condition,
        ← Matrix.mul_assoc, transcendence_basis_specialization_step, mulVec_mulVec, Matrix.mul_assoc])
    refine ⟨k * E₀ * Y, k, m, ⟨is_unit_left_of_matrix_mul (b := V * X) (by
      rwa [← Matrix.mul_assoc, exists_uniform_exponent_for_matrix_coefficients, Matrix.mul_assoc, hX, mul_one]), fun x => ?_, ?_⟩, exists_uniform_exponent_for_matrix_coefficients⟩
    · simpa only [mulVec_mulVec, hY, one_mulVec] using eta_100 (Y *ᵥ x)
    · rw [closed_pair_orbit_bound, eta_100, z, analytic_growth_of_local_bounds hX ((analytic_at_of_local_condition _).symm.trans (((congrArg _ (ad_smul_of_comm_ring _ _))).trans symmetric_shear_conjugation))]
  have u := (isUnit_iff_isUnit_det _).1 gi.1
  have lE : ∀ x, g * V * ad D.L ℂ x = ad s.L ℂ ((g * V) *ᵥ x) * (g * V) := fun x => by
    rw [Matrix.mul_assoc, lm, ← Matrix.mul_assoc, gi.2.1, mulVec_mulVec, Matrix.mul_assoc]
  have exists_kernel_vector_detecting_rows : ∀ x, (g * V) *ᵥ x = 0 ↔ is_admissible_complex_vector D x := fun x => by
    rw [← eventually_weighted_matrix_condition, ← mulVec_mulVec]; exact ⟨eq_zero_of_mulVec_eq_zero u.ne_zero, fun h => by rw [h, mulVec_zero]⟩
  have pow_mul_pow_mem := lE (-I • block_mem_lie_algebra_iff y + p)
  rw [← mulVec_mulVec, ← closed_pair_orbit_bound, adjoint_parabolic_conjugation gi] at pow_mul_pow_mem
  have split_variable_equiv : g * V * (Y * g⁻¹) = 1 := by rw [Matrix.mul_assoc, ← Matrix.mul_assoc V, hY, one_mul, mul_nonsing_inv _ u]
  have residue_coordinate_1 : g * V * X * E₀ = g * V := by rw [Matrix.mul_assoc g, Matrix.mul_assoc g, level_coordinate_comparison]
  refine ⟨?_, fun t => ?_⟩
  · generalize g * V = E at lE exists_kernel_vector_detecting_rows pow_mul_pow_mem split_variable_equiv
    have exists_finite_level_representatives : ∀ (E : Matrix (Fin s.N) (Fin D.n) ℂ) y, y ∈ D.X → (∀ x, E *ᵥ x = 0 ↔ is_admissible_complex_vector D x) → (E * D.exi_101 y).rank = (D.exi_101 y).rank :=
      fun E y m k => rank_eq_of_ker_eq fun x => by
        rw [← mulVec_mulVec, k]
        exact ⟨fun h => (smul_eq_zero_iff_right I_ne_zero).1 ((complex_structure_mul_projection (mem_homogeneous_system_of_mem_domain m) x).symm.trans (h y m)),
          fun h => h ▸ fun _ _ => mulVec_zero _⟩
    have stable_under_fiber_extension : ∀ a x, E a ⬝ᵥ ad D.L ℂ (-I • block_mem_lie_algebra_iff y + p) *ᵥ x = (((s.w a : ℕ) : ℂ) - 1) * (E a ⬝ᵥ x) := fun a x =>
      (congrFun (mulVec_mulVec x E _) a).trans (by rw [pow_mul_pow_mem, ← mulVec_mulVec, parabolic_conjugation_integrality, mulVec_diagonal]; rfl)
    have twm_100 : ∀ a x, s.w a ≠ 2 → D.complex_structure_intertwine y *ᵥ x = I • x → E a ⬝ᵥ x = 0 := fun a x h e => exists_definable_point (s := s) (two_ne_zero.isUnit)
      (Fin.lt_last_iff_ne_last.2 h) (by
        have := stable_under_fiber_extension a x
        rw [ad_add_3, add_mulVec, ← projection_eq_self_of_eigenvector e, mulVec_mulVec _ (ad _ _ p), analytic_on_complex_ball.P.norm_bound_operator_action hy p1, zero_mulVec, add_zero, projection_eq_self_of_eigenvector e, ad_smul_of_comm_ring,
          smul_mulVec, show ad D.L ℂ (block_mem_lie_algebra_iff y) *ᵥ x = _ from e, smul_smul, neg_mul, I_mul_I, neg_neg, one_smul] at this
        rw [Fin.val_last, Nat.cast_two]; linear_combination this)
    refine ⟨rank_eq_rows_of_right_inverse split_variable_equiv, lE, exists_kernel_vector_detecting_rows, ?_, fun a => ⟨fun h => dotProduct_eq_zero _ fun x => by
      rw [← dotProduct_mulVec, twm_100 a _ h (complex_structure_mul_projection (mem_homogeneous_system_of_mem_domain hy) x)], fun h => dotProduct_eq _ _ fun x => ?_⟩⟩
    · rw [exists_finite_level_representatives E y hy exists_kernel_vector_detecting_rows, ← tendsto_inv_pow_at_top_zero, exists_finite_level_representatives E₀ _ analytic_on_complex_ball.P.exists_bounded_polynomial_coefficients com_109]
      exact le_antisymm ((congrArg rank ((mul_nonsing_inv_cancel_left _ _ analytic_condition_on_extension.u).symm.trans (congrArg _ analytic_condition_on_extension.b.symm))).trans_le
        ((rank_mul_le_right _ _).trans (rank_mul_le_left _ _))) ((congrArg rank ((nonsing_inv_mul_cancel_left _ _ analytic_condition_on_extension.u).symm.trans
          (congrArg _ analytic_condition_on_extension.a.symm))).trans_le ((rank_mul_le_right _ _).trans (rank_mul_le_left _ _)))
    · have a0 : ad D.L ℂ (block_mem_lie_algebra_iff y) *ᵥ (x - D.pm y *ᵥ x - D.exi_101 y *ᵥ x) = 0 := by
        simp only [pm_mul_vec_apply, projection_mul_vec_formula, IsHypersurfacePresentation.complex_structure_intertwine, mulVec_sub, mulVec_add, mulVec_neg, mulVec_smul, holds_after_finite_extension.NaturalScalarFamilyCondition.mem_of_coordinate_extension (mem_homogeneous_system_of_mem_domain hy)]
        module
      have power_growth_estimate_of_le_pow : s.w a ≠ 2 := by simp [h]
      have := stable_under_fiber_extension a (x - D.pm y *ᵥ x - D.exi_101 y *ᵥ x)
      rw [ad_add_3, add_mulVec, ad_smul_of_comm_ring, smul_mulVec, a0, smul_zero, zero_add, twm_100 a _ power_growth_estimate_of_le_pow ((holds_after_finite_extension.NaturalScalarFamilyCondition.shift p1 _).trans (by
        rw [a0, mulVec_zero, zero_add])), dotProduct_sub, dotProduct_sub, twm_100 a _ power_growth_estimate_of_le_pow (complex_structure_mul_projection (mem_homogeneous_system_of_mem_domain hy) x), h] at this
      rw [← dotProduct_mulVec]
      simp only [Fin.val_zero, Nat.cast_zero] at this
      linear_combination -this
  have tV : ∀ Q ∈ 𝒬, exists_subst_hom_preserving_constant ε V (P.τ Q) = exists_subst_hom_preserving_constant (Int.castRingHom ℂ) E₀ Q := fun Q m => by
    obtain ⟨η, e⟩ := (μ.hom y hy).1
    obtain ⟨S, s1, s2⟩ := lift hy ev e
    obtain ⟨T, t1, t2⟩ := lift hy (is_complex_matrix_lift.const hy E₀) e
    have := congrArg (MvPolynomial.map η.toRingHom) (MvPolynomial.map_injective (μ.O y).val.toRingHom Subtype.val_injective
      (a₁ := exists_subst_hom_preserving_constant (φ.codRestrict (μ.O y) fun a => (v a).1) S (P.τ Q)) (a₂ := exists_subst_hom_preserving_constant (Int.castRingHom _) T Q) (by
        rw [substitution_comp_1, substitution_comp_1, s1, t1, RingHom.ext_int (RingHom.comp _ _) (Int.castRingHom _)]; exact t Q m))
    rwa [substitution_comp_1, substitution_comp_1, s2, t2, RingHom.ext_int (RingHom.comp _ (Int.castRingHom _)) (Int.castRingHom _),
      show η.toRingHom.comp _ = ε from RingHom.ext fun a => (e _).trans (v a).2] at this
  refine ⟨fun i => ⟨g * V * X, (exists_uniform_adjoint_residual_bound _).2 ⟨⟨.of_mul_eq_one (E₀ * (Y * g⁻¹)) (by rw [← Matrix.mul_assoc, residue_coordinate_1, split_variable_equiv]), fun x => analytic_growth_of_local_bounds hX ?_⟩,
    fun Q m => by rw [subst_mul_3, subst_mul_3, i.2 Q m, subst_map, tV Q m, ← subst_mul_3, hX, subst_one_eq_map]⟩, residue_coordinate_1.symm⟩, fun ⟨k, m, e⟩ => ⟨gi, fun Q a => by
      rw [← mul_one g, ← hY, ← Matrix.mul_assoc, e, subst_mul_3, subst_mul_3, ((exists_uniform_adjoint_residual_bound k).1 m).2 Q a, subst_map, ← tV Q a, ← subst_mul_3, hY, subst_one_eq_map]⟩⟩
  have := analytic_at_of_local_condition (X *ᵥ x)
  rw [mulVec_mulVec, hX, one_mulVec] at this
  rw [Matrix.mul_assoc _ _ E₀, ← this, ← Matrix.mul_assoc, residue_coordinate_1, lE, Matrix.mul_assoc (ad _ _ _), residue_coordinate_1, mulVec_mulVec]

end finite_scale_index.valuation_matrix_subring.P
