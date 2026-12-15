import Mathlib
import P.CoordinateEqConstantOutsideSupport_M76825
import P.EvalZeroOrEventuallyNeZero_M97975
import P.DerivEqSubBaseValue_M40863
import P.FiniteTypeOfOpenFiberPoint_M90807
import P.DetDenNeZero_M11879

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace EllipticFunctionArithmetic.E.PolynomialChart

open Metric

noncomputable section

theorem is_open_matrix_point_locus : IsOpen matrix_point_compatibility := isOpen_lt continuous_const Complex.continuous_im

theorem matrix_point_compatibility_preconnected : IsPreconnected matrix_point_compatibility := by
  have h : Convex ℝ {w : ℂ | (0 : ℝ) < Complex.imLm w} :=
    convex_halfSpace_gt Complex.imLm.isLinear 0
  exact h.isPreconnected

theorem imaginary_unit_mem_matrix_locus : Complex.I ∈ matrix_point_compatibility := by
  show (0 : ℝ) < Complex.I.im
  simp

theorem indep_empty {n : ℕ} (P : FinitePadicDifferentialData n) : Indep P ∅ := by
  intro Q hQ
  have : IsEmpty (↥(∅ : Finset (Fin n))) := ⟨fun x => (Finset.notMem_empty x.1 x.2).elim⟩
  have h0 := hQ Complex.I imaginary_unit_mem_matrix_locus
  rw [MvPolynomial.eq_C_of_isEmpty Q] at h0 ⊢
  rw [MvPolynomial.eval_C] at h0
  rw [h0, map_zero]

def exists_bounded_degree_map {n : ℕ} (Φ : Polynomial (Polynomial ℂ)) (k i : Fin n) : MvPolynomial (Fin n) ℂ :=
  Φ.eval₂ (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X k)) (MvPolynomial.X i)

theorem eval_univariate_lift {n : ℕ} (a : Polynomial ℂ) (k : Fin n) (x : Fin n → ℂ) :
    MvPolynomial.eval x (Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X k) a) = a.eval (x k) := by
  induction a using Polynomial.induction_on' with
  | add p q hp hq => simp [Polynomial.eval₂_add, hp, hq]
  | monomial m c => simp [Polynomial.eval₂_monomial]

theorem eval_bivariate_lift {n : ℕ} (Φ : Polynomial (Polynomial ℂ)) (k i : Fin n) (x : Fin n → ℂ) :
    MvPolynomial.eval x (exists_bounded_degree_map Φ k i) = Polynomial.evalEval (x k) (x i) Φ := by
  unfold exists_bounded_degree_map
  induction Φ using Polynomial.induction_on' with
  | add p q hp hq => simp [Polynomial.eval₂_add, hp, hq]
  | monomial m a =>
    simp [Polynomial.eval₂_monomial, Polynomial.evalEval, eval_univariate_lift]

def polynomial_expression_bound_map_of_monomials {K : Type} [Field K] [Algebra K ℂ] {n : ℕ} (ℓ : Module.Dual K ℂ)
    (Ψ : MvPolynomial (Fin n) ℂ) : MvPolynomial (Fin n) K :=
  ∑ m ∈ Ψ.support, MvPolynomial.monomial m (ℓ (Ψ.coeff m))

theorem eval_linear_fraction_generators {K : Type} [Field K] [Algebra K ℂ] {n : ℕ} (ℓ : Module.Dual K ℂ)
    (Ψ : MvPolynomial (Fin n) ℂ) (z : Fin n → K) :
    MvPolynomial.eval z (polynomial_expression_bound_map_of_monomials ℓ Ψ) = ℓ (MvPolynomial.eval (toC z) Ψ) := by
  rw [MvPolynomial.eval_eq' (toC z) Ψ]
  unfold polynomial_expression_bound_map_of_monomials
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  rw [MvPolynomial.eval_monomial, Finsupp.prod_pow]
  have h : (∏ j, toC z j ^ m j) = algebraMap K ℂ (∏ j, z j ^ m j) := by
    simp [toC, map_prod, map_pow]
  have h2 : Ψ.coeff m * algebraMap K ℂ (∏ j, z j ^ m j) = (∏ j, z j ^ m j) • Ψ.coeff m := by
    rw [Algebra.smul_def, mul_comm]
  rw [h, h2, map_smul, smul_eq_mul, mul_comm]

theorem aeval_to_complex {K : Type} [Field K] [Algebra K ℂ] {n : ℕ} (y : Fin n → K)
    (F : MvPolynomial (Fin n) K) :
    MvPolynomial.aeval (toC y) F = algebraMap K ℂ (MvPolynomial.eval y F) := by
  unfold toC
  rw [MvPolynomial.aeval_def, MvPolynomial.eval, MvPolynomial.coe_eval₂Hom,
    MvPolynomial.eval₂_comp_left]
  rfl

theorem imaginary_unit_mem_range (K : Type) [Field K] [IsAlgClosed K] [Algebra K ℂ] :
    Complex.I ∈ Set.range (algebraMap K ℂ) := by
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : K) two_pos
  have h : (algebraMap K ℂ t) ^ 2 = -1 := by rw [← map_pow, ht, map_neg, map_one]
  have h2 : (algebraMap K ℂ t - Complex.I) * (algebraMap K ℂ t + Complex.I) = 0 := by
    linear_combination h - Complex.I_sq
  rcases mul_eq_zero.1 h2 with h3 | h3
  · exact ⟨t, sub_eq_zero.1 h3⟩
  · refine ⟨-t, ?_⟩
    rw [map_neg]
    linear_combination -h3

theorem dense_range_algebra_map_complex (K : Type) [Field K] [IsAlgClosed K] [Algebra K ℂ] :
    Dense (Set.range (algebraMap K ℂ)) := by
  obtain ⟨ι, hι⟩ := imaginary_unit_mem_range K
  let g : ℝ × ℝ → ℂ := fun r => (r.1 : ℂ) + (r.2 : ℂ) * Complex.I
  have hg : Continuous g := by fun_prop
  have hgs : Function.Surjective g := fun z => ⟨(z.re, z.im), Complex.re_add_im z⟩
  have hq : DenseRange (Prod.map ((↑) : ℚ → ℝ) ((↑) : ℚ → ℝ)) :=
    Rat.denseRange_cast.prodMap Rat.denseRange_cast
  have hd : DenseRange (g ∘ Prod.map ((↑) : ℚ → ℝ) ((↑) : ℚ → ℝ)) := hgs.denseRange.comp hq hg
  apply Dense.mono _ hd
  rintro _ ⟨q, rfl⟩
  refine ⟨(q.1 : K) + (q.2 : K) * ι, ?_⟩
  simp [g, map_add, map_mul, map_ratCast, hι]

theorem infinite_inter_dense {W D : Set ℂ} (hW : IsOpen W) (hinf : W.Infinite) (hD : Dense D) :
    (W ∩ D).Infinite := by
  intro hfin
  rcases (W \ (W ∩ D)).eq_empty_or_nonempty with h | h
  · exact hinf (hfin.subset (Set.sdiff_eq_empty.1 h))
  · obtain ⟨x, hx, hxD⟩ := hD.inter_open_nonempty _ (hW.sdiff hfin.isClosed) h
    exact hx.2 ⟨hx.1, hxD⟩

theorem is_open_image_differential_factor (hJ1 : EllipticFunctionArithmetic.P.complex_sequence_estimate) (hJ2 : EllipticFunctionArithmetic.P.mutual_dependence_and_separation_1) : ∀ s ⊆ matrix_point_compatibility, IsOpen s → IsOpen (complex_differential_factor '' s) := by
  have han : AnalyticOnNhd ℂ complex_differential_factor matrix_point_compatibility := hJ1.1.1.analyticOnNhd is_open_matrix_point_locus
  rcases han.is_constant_or_isOpen matrix_point_compatibility_preconnected with ⟨w, hw⟩ | h
  · exfalso
    obtain ⟨τ, hτ⟩ := hJ2 (w + 1)
    have := hw (τ : ℂ) τ.im_pos
    rw [complex_restrict_upper_half_plane, hτ] at this
    simp at this
  · exact h

theorem differentiable_product_coeff : Differentiable ℂ eval_product_coeff_relation := fun _ =>
  ((differentiableAt_id.const_mul (2 * Real.pi * Complex.I)).cexp)

theorem coordinate_factor_image {n : ℕ} (hJ1 : EllipticFunctionArithmetic.P.complex_sequence_estimate) (hJ2 : EllipticFunctionArithmetic.P.mutual_dependence_and_separation_1) (C : FixedPairDecomposition n) (P : FinitePadicDifferentialData n)
    (hP : Over P C) (k : Fin n) (hk : k ∈ C.S) :
    IsOpen ((fun u => complex_differential_factor (P.β u k)) '' matrix_point_compatibility) ∧ ((fun u => complex_differential_factor (P.β u k)) '' matrix_point_compatibility).Infinite := by
  have h1 : DifferentiableOn ℂ (fun u : ℂ => (P.e k : ℂ) * u) matrix_point_compatibility :=
    (differentiable_id.const_mul _).differentiableOn
  have h2 : DifferentiableOn ℂ (fun u => P.φ k (eval_product_coeff_relation u)) matrix_point_compatibility :=
    (P.diff k).comp differentiable_product_coeff.differentiableOn
      (fun _ hu => EllipticFunctionArithmetic.P.PolynomialDifferentials_1.place_parameter_mem_unit_ball hu)
  have hd : DifferentiableOn ℂ (fun u => P.β u k) matrix_point_compatibility := h1.add h2
  rcases (hd.analyticOnNhd is_open_matrix_point_locus).is_constant_or_isOpen matrix_point_compatibility_preconnected with
    ⟨w, hw⟩ | ho
  · exact absurd ⟨w, hw⟩ (hP.2.2 k hk)
  have hV : IsOpen ((fun u => P.β u k) '' matrix_point_compatibility) := ho matrix_point_compatibility subset_rfl is_open_matrix_point_locus
  have hVs : (fun u => P.β u k) '' matrix_point_compatibility ⊆ matrix_point_compatibility := by
    rintro _ ⟨u, hu, rfl⟩
    exact EllipticFunctionArithmetic.P.PolynomialDifferentials_1.beta_mem_compatible_points P hu k
  have hVn : ((fun u => P.β u k) '' matrix_point_compatibility).Nonempty := ⟨_, Complex.I, imaginary_unit_mem_matrix_locus, rfl⟩
  have heq : (fun u => complex_differential_factor (P.β u k)) '' matrix_point_compatibility = complex_differential_factor '' ((fun u => P.β u k) '' matrix_point_compatibility) :=
    (Set.image_image complex_differential_factor (fun u => P.β u k) matrix_point_compatibility).symm
  rw [heq]
  exact ⟨is_open_image_differential_factor hJ1 hJ2 _ hVs hV, EllipticFunctionArithmetic.P.PolynomialDifferentials_1.infinite_image_complex_differential_factor hJ1 hV hVs hVn⟩

theorem exists_quartic_duplication_matrix {K : Type} [Field K] [IsAlgClosed K] [Algebra K ℂ] {n : ℕ}
    (h_le_13 : EllipticFunctionArithmetic.I.holds_for_admissible_forms) (h_arg_9230 : EllipticFunctionArithmetic.J.coefficient_bound_polynomial_matrix_condition) (h_arg_14170 : EllipticFunctionArithmetic.J.polynomial_matrix_property_2) (hJ1 : EllipticFunctionArithmetic.P.complex_sequence_estimate) (hJ2 : EllipticFunctionArithmetic.P.mutual_dependence_and_separation_1)
    (h_arg_12507 : differential_system_local_valuation_condition) (p : Ideal (MvPolynomial (Fin n) K)) (hp : p.IsPrime)
    (hdim : ringKrullDim (MvPolynomial (Fin n) K ⧸ p) ≤ 1) (T : Finset (Fin n))
    (h_le_7064 : coordinate_ideal_condition_1 T p) (C : FixedPairDecomposition n) (h_loc_16063 : C.V = complex_zero_locus_of_ideal p) (P : FinitePadicDifferentialData n) (hP : Over P C) :
    Indep P (C.S ∩ T) := by
  classical
  rcases (C.S ∩ T).eq_empty_or_nonempty with h0 | eva_108
  · rw [h0]
    exact indep_empty P
  rcases h_le_13 n C P (C.S ∩ T) hP eva_108 Finset.inter_subset_left with h | ⟨i, hi, k, hk, hik, g, hg⟩
  · exact h
  exfalso
  have h_mem_2404 : i ∈ T := (Finset.mem_inter.1 hi).2
  have h_mem_1543 : k ∈ T := (Finset.mem_inter.1 hk).2
  have h_mem_802 : k ∈ C.S := (Finset.mem_inter.1 hk).1
  obtain ⟨N, hrel⟩ : ∃ N : ℕ, ∀ u ∈ matrix_point_compatibility, complex_polynomial_relation N (complex_differential_factor (P.β u k)) (complex_differential_factor (P.β u i)) :=
    ⟨_, fun u hu => h_arg_14170 g _ _ (EllipticFunctionArithmetic.P.PolynomialDifferentials_1.beta_mem_compatible_points P hu k) (hg u hu)⟩
  have hN : 1 ≤ N := Nat.one_le_iff_ne_zero.2 (fun h0 =>
    not_complex_relation_zero _ _ (h0 ▸ hrel Complex.I imaginary_unit_mem_matrix_locus))
  obtain ⟨Φ, -, hΦ⟩ := h_arg_9230 N hN
  obtain ⟨y, hy, hny⟩ := h_le_7064.2 k h_mem_1543 i h_mem_2404 N (Ne.symm hik)
  have hc0 : Polynomial.evalEval (algebraMap K ℂ (y k)) (algebraMap K ℂ (y i)) Φ ≠ 0 :=
    fun h => hny ((hΦ _ _).1 h)
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : Module.Dual K ℂ,
      ℓ (Polynomial.evalEval (algebraMap K ℂ (y k)) (algebraMap K ℂ (y i)) Φ) ≠ 0 := by
    by_contra hc
    simp only [not_exists, ne_eq, not_not] at hc
    exact hc0 ((Module.forall_dual_apply_eq_zero_iff K _).1 hc)
  have h_loc_4150 : ∀ z : Fin n → K, MvPolynomial.eval z (polynomial_expression_bound_map_of_monomials ℓ (exists_bounded_degree_map Φ k i)) =
      ℓ (Polynomial.evalEval (algebraMap K ℂ (z k)) (algebraMap K ℂ (z i)) Φ) := by
    intro z
    rw [eval_linear_fraction_generators, eval_bivariate_lift]
    rfl
  have h_loc_15404 : polynomial_expression_bound_map_of_monomials ℓ (exists_bounded_degree_map Φ k i) ∉ p := fun h => hℓ (by rw [← h_loc_4150]; exact hy _ h)
  have hfin := (h_arg_12507 K n p hp hdim _ h_loc_15404).1
  obtain ⟨h_loc_22970, h_integrable_60⟩ := coordinate_factor_image hJ1 hJ2 C P hP k h_mem_802
  apply infinite_inter_dense h_loc_22970 h_integrable_60 (dense_range_algebra_map_complex K)
  apply (hfin.image (fun x => x k)).subset
  rintro a ⟨⟨u, hu, rfl⟩, a', ha'⟩
  have hxV : complex_coordinate_transform_1 (P.β u) ∈ complex_zero_locus_of_ideal p := h_loc_16063 ▸ hP.1 u hu
  have hnp : MvPolynomial.X k - MvPolynomial.C a' ∉ p := by
    intro hmem
    apply h_integrable_60
    apply (Set.finite_singleton (algebraMap K ℂ a')).subset
    rintro b ⟨u', hu', rfl⟩
    have h3 := (h_loc_16063 ▸ hP.1 u' hu' : complex_coordinate_transform_1 (P.β u') ∈ complex_zero_locus_of_ideal p) _ hmem
    simp only [map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_C, sub_eq_zero] at h3
    exact h3
  have hx0 : complex_coordinate_transform_1 (P.β u) ∈ complex_basic_locus p (MvPolynomial.X k - MvPolynomial.C a') := by
    refine ⟨hxV, ?_⟩
    simp only [map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_C, sub_eq_zero]
    exact ha'.symm
  obtain ⟨y', -, hxy⟩ := (h_arg_12507 K n p hp hdim _ hnp).2 _ hx0
  refine ⟨complex_coordinate_transform_1 (P.β u), ⟨hxV, ?_⟩, rfl⟩
  have h1 : algebraMap K ℂ (y' k) = complex_differential_factor (P.β u k) := (congrFun hxy k).symm
  have h2 : algebraMap K ℂ (y' i) = complex_differential_factor (P.β u i) := (congrFun hxy i).symm
  rw [hxy, aeval_to_complex, h_loc_4150, h1, h2, (hΦ _ _).2 (hrel u hu), map_zero, map_zero]

end

end EllipticFunctionArithmetic.E.PolynomialChart

namespace EllipticFunctionArithmetic.E

theorem polynomial_coordinate_criterion : polynomial_decomposition_condition := by
  intro h_le_13 h_arg_9230 h_arg_11705 _ hJ1 hJ2 h_arg_12507 K _ _ _ n p hp hdim T h_le_7064 C h_loc_16063 P hP
  exact PolynomialChart.exists_quartic_duplication_matrix h_le_13 h_arg_9230 h_arg_11705.1 hJ1 hJ2 h_arg_12507 p hp hdim T h_le_7064 C h_loc_16063 P hP

theorem double_block_equiv_of_admissible_forms (h_le_13 : EllipticFunctionArithmetic.I.holds_for_admissible_forms) (h_arg_12507 : differential_system_local_valuation_condition) : double_block_equiv :=
  polynomial_coordinate_criterion h_le_13 EllipticFunctionArithmetic.J.elliptic_polynomial_identity_1 EllipticFunctionArithmetic.J.polynomial_matrix_criterion_1 EllipticFunctionArithmetic.J.modular_polynomial_transform EllipticFunctionArithmetic.J.elliptic_complex_sequence_estimate
    EllipticFunctionArithmetic.J.mutual_dependence_and_separation h_arg_12507

end EllipticFunctionArithmetic.E
