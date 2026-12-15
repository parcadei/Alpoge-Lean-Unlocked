import P.ContDiffAndPolynomialOfLinearGenerator_M74158
import P.IsIntegralOfPrimeLocalTests_M78918
import P.EvalWeightedHomogeneousScale_M40370
import P.TensorMapOfPureTensorFormula_M63722
import P.HomIntertwinesAd_M13423
set_option autoImplicit false
noncomputable section

namespace finite_scale_index.idempotent_component_hom.Q
open Matrix Complex Filter Topology
open MvPolynomial hiding funext
open W (BoundedArithmeticTheta BoundedAlgebraicInteger aeval_eq_zero_iff_of_prime_relation)
open W.IntegralCoordinates_3
open finite_scale_index.holds_after_finite_extension (HomogeneousConePresentation)
open finite_scale_index.analytic_on_complex_ball.P (pull_differentiable_germ_iff continuous_on_directional_derivative exists_bounded_polynomial_coefficients)
open finite_scale_index.fib_100.Ab (lam exists_fraction_of_adjoin_eq)
open SiegelGeometry.F (Alg_100)

theorem pullback_of_ad_intertwining (hc : Lie.bounded_convex_lie_chart_laws) (ce : Lie.matrix_extension_property) {D₀ D : IsHypersurfacePresentation} (c₀ : HomogeneousConePresentation D₀) (c : HomogeneousConePresentation D) {g : Matrix (Fin D.n) (Fin D₀.n) ℝ}
    (a : ∀ x, g * ad D₀.L ℝ x = ad D.L ℝ (g *ᵥ x) * g) (b : ∀ y ∈ D₀.X, g *ᵥ y ∈ D.X) {f : complex_coordinate_condition D.n ℝ → ℂ} (h : D.DifferentiablePointGerm f) :
    D₀.DifferentiablePointGerm fun x => f (g *ᵥ x) := by
  have m := fun x (hx : x ∈ c₀.Ω) => b _ (c₀.bij.1 x hx).1
  refine (pull_differentiable_germ_iff c₀).2 ((((pull_differentiable_germ_iff c).1 h).comp (f := fun v => c.cd (g *ᵥ c₀.pt v)) (fun v h => ?_)
    fun v wed_100 => (c.bij.2 _ (m v wed_100)).1).congr fun v wed_100 => congrArg f (c.bij.2 _ (m v wed_100)).2.1.symm)
  obtain ⟨G, e, -⟩ := exists_fraction_of_adjoin_eq c hc ce (m v h)
  obtain ⟨F, -, hF⟩ := holds_after_finite_extension.AnalyticMap_3.left c
  have ga : g.map ofReal * D₀.complex_structure_intertwine (c₀.pt v) = D.complex_structure_intertwine (g *ᵥ c₀.pt v) * g.map ofReal := by
    rw [IsHypersurfacePresentation.complex_structure_intertwine, IsHypersurfacePresentation.complex_structure_intertwine, L.ad_complexification, L.ad_complexification]
    exact (Matrix.map_mul (f := ofRealHom)).symm.trans ((congrArg (·.map ofRealHom) (a _)).trans Matrix.map_mul)
  have gp : g.map ofReal * D₀.pm (c₀.pt v) = D.pm (g *ᵥ c₀.pt v) * g.map ofReal := by
    simp only [IsHypersurfacePresentation.pm, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, sq, ← Matrix.mul_assoc, ga]
    simp only [Matrix.mul_assoc, ga]
  have o := c₀.op.1.eventually_mem h
  have d1 := (LinearMap.toContinuousLinearMap g.mulVecLin).hasFDerivAt.comp v (c₀.ana_103.1 v h).differentiableAt.hasFDerivAt
  have d2 : DifferentiableAt ℝ (fun v => c.cd (g *ᵥ c₀.pt v)) v :=
    (DifferentiableAt.comp (f := fun v => g *ᵥ c₀.pt v) v ((holds_after_finite_extension.AnalyticDifferentiation_5.polynomial_expression_bound_map_of_monomials (F.restrictScalars ℝ) _).comp
      (holds_after_finite_extension.AnalyticDifferentiation_5.analytic_at_symmetric_coordinate hc ce exists_bounded_polynomial_coefficients (m v h))).differentiableAt d1.differentiableAt).congr_of_eventuallyEq
        (o.mono fun x hx => (hF _ (m x hx)).symm)
  obtain ⟨m1, dot_product_singleton_words, -⟩ := c.bij.2 _ (m v h)
  have e1 := (HasFDerivAt.comp (g := c.pt) (f := fun v => c.cd (g *ᵥ c₀.pt v)) v
    (c.ana_103.1 _ m1).differentiableAt.hasFDerivAt d2.hasFDerivAt).unique
      (d1.congr_of_eventuallyEq (o.mono fun x hx => (c.bij.2 _ (m x hx)).2.1))
  refine (hasFDerivAt_of_restrictScalars ℝ (f' := LinearMap.toContinuousLinearMap (G * (g.map ofReal *
    (D₀.pm (c₀.pt v) * c₀.B))).mulVecLin) d2.hasFDerivAt (ContinuousLinearMap.ext fun w => ?_)).differentiableAt.differentiableWithinAt
  have e2 : fderiv ℝ c.pt (c.cd (g *ᵥ c₀.pt v)) (fderiv ℝ (fun v => c.cd (g *ᵥ c₀.pt v)) v w) = g *ᵥ fderiv ℝ c₀.pt v w :=
    congrArg (· w) e1
  have l := lam c hc ce m1 (fderiv ℝ (fun v => c.cd (g *ᵥ c₀.pt v)) v w)
  rw [e2, dot_product_singleton_words, show ∀ u, block_mem_lie_algebra_iff (g *ᵥ u) = g.map ofReal *ᵥ block_mem_lie_algebra_iff u from fun u => funext (RingHom.map_mulVec ofRealHom g u),
    mulVec_mulVec, ← gp, ← mulVec_mulVec, lam c₀ hc ce h, mulVec_smul] at l
  change (G * _) *ᵥ w = _
  rw [← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, smul_right_injective _ I_ne_zero l, mulVec_mulVec, mulVec_mulVec,
    Matrix.mul_assoc, e, one_mulVec]
theorem bounded_arithmetic_theta_comp {A A' κ : Type} [Fintype κ] {X : Set A} {X' : Set A'} {B k a} {b : A → κ → ℂ} (h : BoundedArithmeticTheta X B k a b) {g : A' → A}
    (m : ∀ y ∈ X', g y ∈ X) : BoundedArithmeticTheta X' B k (fun y => a (g y)) fun y => b (g y) :=
  h.imp fun _ q => ⟨q.1, q.2.1, fun y e => q.2.2.1 _ (m y e), q.2.2.2⟩
theorem bounded_arithmetic_theta_mono_congr_1 {A κ : Type} [Fintype κ] {X : Set A} {B B' k a a'} {b : A → κ → ℂ} (h : BoundedArithmeticTheta X B k a b) (l : B ≤ B')
    (e : ∀ y ∈ X, a' y = a y) : BoundedArithmeticTheta X B' k a' b := h.imp fun _ q => ⟨q.1, q.2.1, fun y m => e y m ▸ q.2.2.1 y m, fun σ x t z =>
  (q.2.2.2 σ x t z).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 l) (by positivity))⟩

theorem pull (hc : Lie.bounded_convex_lie_chart_laws) (ce : Lie.matrix_extension_property) (matrix_reduction_of_auxiliary_bounds : holds_after_finite_extension.differential_continuity_condition_36) : annihilator_analytic_continuation := by
  rintro D₀ D infinite_place_bounds_1 κ _ _ θ z α w w' B ⟨hm, wei_121, tez_100, constantZero_1, j, hj, eventually_eq_of_equal_invariants, d⟩
  refine ⟨fun x hx η eta_pos n ⟨_, s, s0, h⟩ => ?_, fun k B' F hF pri_104 => ?_⟩
  · obtain ⟨t, e⟩ := IsAlgClosed.exists_pow_nat_eq (s ^ w' * j x) wei_121
    exact ⟨n, t, ne_zero_pow wei_121.ne' (e.trans_ne (mul_ne_zero (pow_ne_zero _ s0) (eventually_eq_of_equal_invariants x hx))), fun i => scaled_correction_lift wei_121 (by positivity) (by
      rw [mul_pow, e, mul_assoc]; exact scaled_algebraic_integer_bound (theta_bound_apply (d i) hx) h)⟩
  obtain ⟨c₀, -⟩ := matrix_reduction_of_auxiliary_bounds D₀
  obtain ⟨c, -⟩ := matrix_reduction_of_auxiliary_bounds D
  have f : D₀.DifferentiablePointGerm fun x => F (aeval_eq_zero_iff_of_prime_relation α x) := pullback_of_ad_intertwining hc ce c₀ c (L.hom_intertwines_ad hm) hm.2 hF
  have d1 := (W.PolynomialDifferentials_4.polynomial_differentiation_property _ _ κ _ _ 0 _ _ _ _ 0 wei_121 (bounded_arithmetic_theta_comp (g := aeval_eq_zero_iff_of_prime_relation α) pri_104 hm.2)).2.1
  have d2 := (W.PolynomialDifferentials_4.polynomial_differentiation_property _ _ κ _ _ 0 _ _ _ _ 0 wei_121 d1).2.2.2.2 j
  refine ⟨_, (pull_differentiable_germ_iff c₀).2 ((((pull_differentiable_germ_iff c₀).1 hj).pow k).mul (((pull_differentiable_germ_iff c₀).1 f).pow w)),
    (W.PolynomialDifferentials_4.polynomial_differentiation_property _ _ _ _ _ B _ _ _ _ θ tez_100 d2).1 d, fun x hx => ⟨fun e => eq_zero_of_pow_eq_zero
      ((mul_eq_zero.1 e).resolve_left (pow_ne_zero _ (eventually_eq_of_equal_invariants x hx))), fun m o => ?_⟩⟩
  obtain ⟨w, rfl⟩ := Nat.exists_eq_add_one.2 wei_121
  exact (valuation_exponent_mul (valuation_neighborhood_comp_mul_vec _ hm.2 o) (valuation_eq_exp_neg_order (((continuous_on_directional_derivative c₀ hj x hx).pow k).mul ((continuous_on_directional_derivative c₀ f x hx).pow w)))).congr_left
    fun y => (mul_left_comm _ _ _).trans (congrArg _ (pow_succ' _ _).symm)

theorem submodule_polynomial_base_change {κ : Type} [Fintype κ] {q : MvPolynomial κ ℂ} {j : ℕ} (h : q.IsHomogeneous j) (z : q ∈ SmallParameterValuation κ) :
    ∃ A : ℝ, ∀ (σ : ℂ ≃+* ℂ) x, ‖eval₂Hom σ.toRingHom x q‖ ≤ A * ‖x‖ ^ j := by
  choose A hA using fun μ => (((minpoly ℤ (q.coeff μ)).rootSet_finite ℂ).image norm).bddAbove
  refine ⟨∑ μ ∈ q.support, A μ, fun σ x => ?_⟩
  rw [coe_eval₂Hom, eval₂_eq, Finset.sum_mul]
  refine norm_sum_le_of_le _ fun μ m => ?_
  have := hA μ ⟨σ (q.coeff μ), (minpoly.monic (is_integral_coeff z μ)).mem_rootSet.2 ((Polynomial.aeval_algHom_apply
    σ.toRingHom.toIntAlgHom _ _).trans (by rw [minpoly.aeval, map_zero])), rfl⟩
  rw [norm_mul, norm_prod, h.degree_eq_sum_deg_support m, ← Finset.prod_pow_eq_pow_sum]
  exact mul_le_mul this (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => (norm_pow _ _).trans_le
    (pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm x i) _)) (by positivity) ((norm_nonneg _).trans this)

open Z.A in
theorem finite_integer_condition_2 : bounded_arithmetic_theta_after_scaling := by
  rintro A κ _ Y k a b ⟨P, local_congruence_of_intertwining, ho, z⟩ st
  classical
  obtain ⟨B, s, hB⟩ := exists_separating_subalgebra ((Finset.range P.natDegree).biUnion fun m => (P.coeff m).coeffs).finite_toSet
  obtain ⟨φ, -⟩ := hB 1 one_ne_zero
  choose! G hG using fun m (q : m ∈ Finset.range P.natDegree) => exists_polynomial_lift_of_coeffs_subset B (a := P.coeff m) fun c e =>
    s (Finset.mem_biUnion.2 ⟨m, q, e⟩)
  have key : ∀ x ∈ Y, a x ^ P.natDegree + ∑ m ∈ Finset.range P.natDegree,
      aeval (b x) (map (φ : B →+* Alg_100) (G m)) * a x ^ m = 0 := fun x hx => by
    have := complex_polynomial_relation_transfer B φ (η := fun o : Option κ => o.elim (a x) (b x)) (G := X none ^ P.natDegree +
      ∑ m ∈ Finset.range P.natDegree, rename some (G m) * X none ^ m) (tensor_map_valuation_extension_condition_holds _ _ _ fun σ c => by
        obtain ⟨x', q, t, e1, e2⟩ := st σ c x hx
        have := (W.ValuedFieldIntegration.eval_weighted_homogeneous_smul_1 (RingHom.id ℂ) (fun n => (ho n).1) t _ _).trans (mul_eq_zero_of_right _ (z x' q))
        rw [← e2, Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ_comm, local_congruence_of_intertwining.coeff_natDegree, map_one, one_mul] at this
        simp only [map_add, map_sum, map_mul, map_pow, map_X, eval_X, map_rename, eval_rename]
        exact (congrArg _ (Finset.sum_congr rfl fun m q => congrArg (· * _) (congrArg₂ (fun u p => eval u p) e1 (hG m q)))).trans
          this)
    simp only [map_add, map_sum, map_mul, map_pow, map_X, aeval_X, map_rename, aeval_rename] at this
    exact this
  have : Algebra.IsAlgebraic ℤ Alg_100 := ⟨fun c => (isAlgebraic_algebraMap_iff (algebraMap Alg_100 ℂ).injective).1
    ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 (algebraic_number_map_is_algebraic c))⟩
  obtain ⟨N, is_compatible_lie_extension, hN⟩ := Algebra.IsAlgebraic.exists_integral_multiples (R := ℤ)
    ((Finset.range P.natDegree).biUnion fun m => (map (φ : B →+* Alg_100) (G m)).coeffs)
  obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le (mul_self_nonneg N)
  have bounded_relation_complexity_of_projection : (d : ℂ) = N * N := by exact_mod_cast hd.symm
  have hq : ∀ m ∈ Finset.range P.natDegree, (C ((d : ℂ) ^ (P.natDegree - m)) * map (algebraMap Alg_100 ℂ)
      (map (φ : B →+* Alg_100) (G m))).IsHomogeneous ((P.natDegree - m) * k) ∧ C ((d : ℂ) ^ (P.natDegree - m)) *
        map (algebraMap Alg_100 ℂ) (map (φ : B →+* Alg_100) (G m)) ∈ SmallParameterValuation κ := fun m q => ⟨((((hG m q ▸ (ho m).1 :
      (map (algebraMap B ℂ) (G m)).IsHomogeneous _).of_map Subtype.val_injective).map _).map _).C_mul _, polynomial_relation_of_bounded_coefficients fun μ => by
    obtain ⟨i, e⟩ := Nat.exists_eq_add_one.2 (Nat.sub_pos_of_lt (Finset.mem_range.1 q))
    rw [coeff_C_mul, coeff_map, e, pow_succ, mul_assoc]
    refine ((isIntegral_natCast d).pow i).mul ?_
    by_cases n : (map (φ : B →+* Alg_100) (G m)).coeff μ = 0
    · rw [n, map_zero, mul_zero]; exact isIntegral_zero
    · have := map_isIntegral_int (algebraMap Alg_100 ℂ) (hN _ (Finset.mem_biUnion.2 ⟨m, q, coeff_mem_coeffs μ n⟩))
      rw [zsmul_eq_mul, map_mul, map_intCast] at this
      rw [bounded_relation_complexity_of_projection, mul_assoc]
      exact (isIntegral_intCast N).mul this⟩
  choose! H hH using fun m q => submodule_polynomial_base_change (hq m q).1 (hq m q).2
  have c1 : 1 ≤ 1 + ∑ m ∈ Finset.range P.natDegree, |H m| := le_add_of_nonneg_right (by positivity)
  refine ⟨d, _, Int.natCast_pos.1 (hd ▸ mul_self_pos.2 is_compatible_lie_extension), homogeneous_family_estimate Y _ _ k _ _ b _ id _ (fun m => Finset.mem_range.1) hq
    (fun x hx => ?_) (zero_le_one.trans c1) (fun σ x m q => (hH m q σ x).trans ?_)
      ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))⟩
  · rw [← mul_zero ((d : ℂ) ^ P.natDegree), ← key x hx, mul_add, mul_pow, Finset.mul_sum]
    refine congrArg _ (Finset.sum_congr rfl fun m q => ?_)
    rw [map_mul, eval_C, eval_map, ← aeval_def, id, mul_pow, mul_mul_mul_comm, ← pow_add,
      Nat.sub_add_cancel (Finset.mem_range.1 q).le]
  · rw [mul_pow, ← pow_mul, mul_comm k]
    exact mul_le_mul_of_nonneg_right ((((le_abs_self _).trans (Finset.single_le_sum (f := fun m => |H m|)
      (fun _ _ => abs_nonneg _) q)).trans (le_add_of_nonneg_left zero_le_one)).trans
        (le_self_pow₀ c1 (Nat.sub_pos_of_lt (Finset.mem_range.1 q)).ne')) (by positivity)

end finite_scale_index.idempotent_component_hom.Q
