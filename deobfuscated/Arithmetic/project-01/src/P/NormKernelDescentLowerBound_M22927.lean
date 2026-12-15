import P.FiniteRelationWitnesses_M82685

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace AlgebraicCoordinates_1.T
open AlgebraicCoordinates_1.K
open E291425 (base_field)
open MvPolynomial hiding funext
open Matrix hiding map
open Module (finrank)
variable {K L : Type} [Field K] [Field L] {N e e' k l m : ℕ} {X Y : Set (finite_coordinate_space K N)}

variable [NumberField K] {σ : K →+* base_field} {U V : ℝ}
theorem norm_kernel_descent_lower_bound {f : DifferentialLieComparison K N e} (e1 : 1 ≤ e) (h : f.PrimitiveElementPresentation X Y) (g : GeneralPosition_1 (2 * (AlgebraicCoordinates_1.X.combine_algebra_blocks N e + e)) X) (a : wit_100 U X)
    (b : wit_100 U Y) {z : finite_coordinate_space base_field N} (z0 : z ≠ 0) : e * norm_kernel_descent z ≤ norm_kernel_descent ((f.map σ).arithmeticAction_1 z) + algebraic_relation_of_cofinite_specializations N (AlgebraicCoordinates_1.X.combine_algebra_blocks N e + e) * (U + 1) := by
  obtain ⟨L, _, _, j, s, z, rfl, rfl⟩ := exists_common_field_lift σ z
  rw [show (f.map (j.comp s)).arithmeticAction_1 (j ∘ z) = j ∘ (f.map s).arithmeticAction_1 z from funext fun i =>
    (congrArg _ (map_map s j _).symm).trans (eval_map_algebra_map_eq_aeval _ _ _), AlgebraicCoordinates_1.X.height_comp_embedding_eq_normalized_log_height, AlgebraicCoordinates_1.X.height_comp_embedding_eq_normalized_log_height]
  exact height_le_of_homogeneous_decomposition (fun i => by
      obtain ⟨A, -, w⟩ := AlgebraicCoordinates_1.X.exists_homogeneous_decomposition_2 (f.map s) e1 (Nat.le_add_right _ _) (isHomogeneous_X_pow i _)
      exact Ideal.mem_span_range_iff_exists_fun.2 ⟨A, w.symm⟩) (h.map s) ((map_gen s).2 g) (a.map s) (b.map s)
    fun w => z0 (by rw [w]; exact funext fun _ => map_zero j)
theorem exists_bounded_relation_coefficients (C : HomogeneousEliminationData σ m) {X : Set (finite_coordinate_space K 1)} (adjoin_image_eq_top_of_base_change : GeneralPosition_1 (2 * m) X) (a : wit_100 V X) (g : GL (Fin 3) base_field) (threshold_subspace_1 : 0 ≤ U)
    (b : ∀ t ∈ X, norm_kernel_descent (g.1 *ᵥ C.field_range_le_of_ratios_generate (σ ∘ t)) ≤ U) : ∃ (c : FiniteRelationWitnesses m → base_field) (r : base_field), r ≠ 0 ∧
      (∀ t, (fun i => eval t (has_deriv_at_analytic_curve c i)) = r • g.1 *ᵥ C.field_range_le_of_ratios_generate t) ∧
      norm_kernel_descent c ≤ 3 * (m + 1) ^ 2 * (U + m * V) + (3 * (m + 1) ^ 2) ^ 2 := by
  obtain ⟨L, _, _, j, s, G, rfl, hG⟩ := exists_common_field_lift σ fun p : _ × _ => g.1 p.1 p.2
  choose c hc using fun i => exists_homogeneous_monomial_expansion (IsHomogeneous.sum Finset.univ _ _ fun l _ => ((C.hom.1 l).map s).C_mul (G (i, l)))
  have e : ∀ t i, eval t (has_deriv_at_analytic_curve (j ∘ Function.uncurry c) i) = (g.1 *ᵥ C.field_range_le_of_ratios_generate t) i := fun t i => by
    rw [← map_curve_derivative, show has_deriv_at_analytic_curve (Function.uncurry c) i = _ from hc i]
    simp only [map_sum, map_mul, map_C, eval_C, eval₂_map, show ∀ p, j (G p) = _ from congrFun hG, eval_map]
    rfl
  have ev : ∀ (c : FiniteRelationWitnesses m → L) (t : finite_coordinate_space K 1) i, eval (j.comp s ∘ t) (has_deriv_at_analytic_curve (j ∘ c) i) =
      j (∑ μ, c (i, μ) * eval (s ∘ t) (exi_136 L 1 m μ)) := fun c t i => by
    rw [← map_curve_derivative]; exact (eval_map_algebra_map_eq_aeval j _ (s ∘ t)).trans (by simp [has_deriv_at_analytic_curve, smul_eval])
  have ne : ∀ t, t ≠ 0 → g.1 *ᵥ C.field_range_le_of_ratios_generate t ≠ 0 := fun t h => DifferentialLieComparison.linear_action_eq_mul_vec g _ ▸ (DifferentialLieComparison.polynomial_expression_bound_map_of_monomials g).arithmetic_action_ne_zero fun z =>
    h (C.eq_zero_of_residue_pairings t (congrFun z))
  obtain ⟨v, v1, v2, v3⟩ := small (fun p : X × Fin 3 × Fin 3 => siegel_lattice_integrality (fun i => ∑ μ, c i μ * eval (s ∘ p.1.1) (exi_136 L 1 m μ))
    (fun μ => eval (s ∘ p.1.1) (exi_136 L 1 m μ)) p.2.1 p.2.2) (J := U + m * V) (by have := a.nonneg_of_invariant_approximation adjoin_image_eq_top_of_base_change; positivity)
    (fun p => (siegel_integrality_height_le _ _ _ _).trans (add_le_add ((AlgebraicCoordinates_1.X.height_comp_embedding_eq_normalized_log_height j _).symm.trans_le ((congrArg norm_kernel_descent (funext fun i =>
      (ev (Function.uncurry c) _ i).symm.trans (e _ i))).trans_le (b _ p.1.2))) ((monomial_height_le_1 _ (a.map s _ ⟨_, p.1.2, rfl⟩).1).trans
      (mul_le_mul_of_nonneg_left (a.map s _ ⟨_, p.1.2, rfl⟩).2 m.cast_nonneg))))
    (LinearMap.pi fun i => Fintype.linearCombination L (exi_136 L 1 m) ∘ₗ LinearMap.funLeft L L (Prod.mk i))
    ⟨Function.uncurry c, fun z => ne 1 one_ne_zero (funext fun i => by
      rw [← e, ← map_curve_derivative, show has_deriv_at_analytic_curve (Function.uncurry c) i = 0 from congrFun z i, map_zero, map_zero]; rfl),
      fun p => (minor_dot_product _ _ _ _ _).trans (sub_eq_zero.2 (mul_comm _ _))⟩
  have u := fun i => ((DifferentialLieComparison.polynomial_expression_bound_map_of_monomials g⁻¹).hom i).aeval _ (is_homogeneous_curve_polynomial (j ∘ v))
  rw [mul_one] at u
  have w : ∀ t i, eval t (bind₁ (has_deriv_at_analytic_curve (j ∘ v)) ((DifferentialLieComparison.polynomial_expression_bound_map_of_monomials g⁻¹).F i)) = (g⁻¹.1 *ᵥ fun i => eval t (has_deriv_at_analytic_curve (j ∘ v) i)) i :=
    fun t i => (eval_bind_2 _ _ _).trans (congrFun (DifferentialLieComparison.linear_action_eq_mul_vec _ _) i)
  obtain ⟨r, hr⟩ := exists_common_scalar_of_cross_products C u fun i l => sub_eq_zero.1 (general_position_iff.1 ((map_gen (j.comp s)).2 adjoin_image_eq_top_of_base_change) _ _
    ((((C.hom.1 i).map _).mul (u l)).sub (((C.hom.1 l).map _).mul (u i))) (two_mul m).ge (by
      rintro _ ⟨t, x, rfl⟩
      obtain ⟨n, hn⟩ := Function.ne_iff.1 (DifferentialLieComparison.linear_action_eq_mul_vec g _ ▸ (DifferentialLieComparison.polynomial_expression_bound_map_of_monomials g).arithmetic_action_ne_zero (coordinate_map_ne_zero C (a t x).1))
      have : (fun i => eval (j.comp s ∘ t) (has_deriv_at_analytic_curve (j ∘ v) i)) = (eval (j.comp s ∘ t) (has_deriv_at_analytic_curve (j ∘ v) n) /
          (g.1 *ᵥ C.field_range_le_of_ratios_generate (j.comp s ∘ t)) n) • g.1 *ᵥ C.field_range_le_of_ratios_generate (j.comp s ∘ t) := funext fun i => by
        rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hn, ← e, ← e, ev, ev, ev, ev, ← map_mul, ← map_mul]
        exact congrArg j ((mul_comm _ _).trans ((sub_eq_zero.1 ((minor_dot_product _ _ _ _ _).symm.trans (v2 (⟨t, x⟩, n, i)))).trans
          (mul_comm _ _)))
      simp only [map_sub, map_mul, aeval_eq_bind₁, w, this, mulVec_smul, mulVec_mulVec, g.inv_mul, one_mulVec, eval_map,
        Pi.smul_apply, smul_eq_mul, HomogeneousEliminationData.field_range_le_of_ratios_generate]
      ring))
  have k : ∀ t, (fun i => eval t (has_deriv_at_analytic_curve (j ∘ v) i)) = r • g.1 *ᵥ C.field_range_le_of_ratios_generate t := fun t => by
    rw [← mulVec_smul, show r • C.field_range_le_of_ratios_generate t = _ from funext fun i => ((w t i).symm.trans ((congrArg _ (hr i)).trans (by
      rw [map_mul, eval_C, eval_map]; rfl))).symm, mulVec_mulVec, g.mul_inv, one_mulVec]
  refine ⟨j ∘ v, r, fun z => v1 (funext fun i => map_injective j j.injective ((map_curve_derivative j v i).trans
    (MvPolynomial.funext fun t => by simpa [z] using congrFun (k t) i))), k, (AlgebraicCoordinates_1.X.height_comp_embedding_eq_normalized_log_height j v).trans_le ?_⟩
  simpa [lie_hom_of_commutator] using v3
omit [NumberField K] in
theorem dvd_of_associated_map {m' : ℕ} (C : HomogeneousEliminationData σ m) (C' : HomogeneousEliminationData σ m') (h : Associated (map σ C.q) (map σ C'.q)) : C.q ∣ C'.q := by
  obtain ⟨u, h⟩ := h
  obtain ⟨r, -, e⟩ := isUnit_iff_eq_C_of_isReduced.1 u.isUnit
  obtain ⟨μ, n⟩ := ne_zero_iff.1 C.prime.ne_zero
  refine ⟨MvPolynomial.C (C'.q.coeff μ / C.q.coeff μ), map_injective σ σ.injective ?_⟩
  rw [map_mul, map_C, map_div₀, ← coeff_map, ← coeff_map, ← h, e, mul_comm _ (MvPolynomial.C r), coeff_C_mul,
    mul_div_cancel_right₀ _ n, mul_comm]
theorem arithmetic_action_lift_smul {δ b D n J : ℕ} {f : ProjectiveEndomorphismData K δ} (C : DifferentialEliminationSequence f σ b D n J) {j : ℕ} (h : j < J) (t : finite_coordinate_space base_field 1) :
    ∃ c : base_field, (C.C (j + 1)).field_range_le_of_ratios_generate (((C.φ j).map σ).arithmeticAction_1 t) = c • f.up σ ((C.C j).field_range_le_of_ratios_generate t) :=
  let ⟨c, e⟩ := (C.step j h).2.2.2
  ⟨σ c, funext fun i => by
    have := congrArg (eval₂Hom σ t) (e i)
    simp only [map_mul, eval₂Hom_bind₁, eval₂Hom_C, coe_eval₂Hom] at this
    exact Eq.trans (congrArg (eval₂ σ · _) (funext fun l => eval_map _ _ _)) this⟩

end AlgebraicCoordinates_1.T
