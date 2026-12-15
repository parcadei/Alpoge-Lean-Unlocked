import P.ExistsAnalyticInverseAdd_M70514
import P.ContDiffAtComplexLinearApply_M70985
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AlgebraicCoordinates_1.DominatesAckermann
open MvPolynomial IntermediateField E291425 Matrix AlgebraicCoordinates_1.admissible_local_sections AlgebraicCoordinates_1.W
open ValuedFieldExtensions_6 (exists_intermediate_field_with_indep_generators trdeg_of_independent_coordinate_polynomials eval_eq_zero_of_mapped_theta_vanishing)
open AlgebraicCoordinates_1.MarkedFrame (GeneratedFunctionAlgebra filtered_span_condition polynomial_system_over_subfield Lift TorusCoordinateRealization polynomial_descent_of_iterate continuous_differential_condition)
noncomputable section
variable {κ Ω W : Type} [Field κ] [Field Ω] [Field W] {N : ℕ}

theorem exists_bounded_integral_realization {u v : Fin 2 → Ω} (hu : u ≠ 0) (h : v 0 * u 1 - v 1 * u 0 = 0) : ∃ ν : Ω, v = ν • u := by
  obtain ⟨k, hk⟩ := Function.ne_iff.1 hu
  refine ⟨v k / u k, _root_.funext fun i => ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hk]
  clear hk
  revert k i
  exact Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨rfl, (sub_eq_zero.1 h).symm⟩, Fin.forall_fin_two.2 ⟨sub_eq_zero.1 h, rfl⟩⟩

theorem eval_frobenius_scaling {σ : Type} (e : Ω →+* W) (y : σ → Ω) (A : MvPolynomial σ Ω) : eval (e ∘ y) (map e A) = e (eval y A) :=
  (map_eval e y A).symm

def polynomial_expression_bound_map_of_monomials (M : Matrix (Fin 2) (Fin 2) Ω) (h : M.det ≠ 0) : DifferentialLieComparison Ω 1 where
  F i := ∑ j, C (M i j) * X j
  d := 1
  d_pos := one_pos
  hom _ := .sum _ _ _ fun j _ => (isHomogeneous_X _ j).C_mul _
  common_zero_eq_zero y e := eq_zero_of_mulVec_eq_zero h (_root_.funext fun i => by simpa [mulVec, dotProduct] using e i)
theorem linear_fraction_action_eq_matrix_mul_vec [Algebra Ω W] {M : Matrix (Fin 2) (Fin 2) Ω} (h : M.det ≠ 0) (t : Fin 2 → W) :
    (polynomial_expression_bound_map_of_monomials M h).cont_diff_at_complex_linear_apply t = M.map (algebraMap Ω W) *ᵥ t := _root_.funext fun i => by simp [polynomial_expression_bound_map_of_monomials, DifferentialLieComparison.cont_diff_at_complex_linear_apply, mulVec, dotProduct]
theorem linear_fraction_apply {M : Matrix (Fin 2) (Fin 2) Ω} (h : M.det ≠ 0) (t : Fin 2 → Ω) : (polynomial_expression_bound_map_of_monomials M h).cont_diff_at_complex_linear_apply t = M *ᵥ t := linear_fraction_action_eq_matrix_mul_vec h t
theorem eval_pull (f : DifferentialLieComparison Ω N) (y : Fin (N + 1) → Ω) (A : GeneratedDegreeBound Ω N) : eval y (f.pull A) = eval (f.cont_diff_at_complex_linear_apply y) A := f.aeval_pull y A

def sum_sq_norm_inner_matrix_mul_vec_eq {R : Type} [CommRing R] (a b c : Fin 2 → R) : Matrix (Fin 2) (Fin 2) R :=
  !![b 1 * (a 0 * c 1 - a 1 * c 0), -b 0 * (a 0 * c 1 - a 1 * c 0);
    -a 1 * (c 0 * b 1 - c 1 * b 0), a 0 * (c 0 * b 1 - c 1 * b 0)]
theorem map_matrix_factorial_exp (e : Ω →+* W) (a b c : Fin 2 → Ω) : (sum_sq_norm_inner_matrix_mul_vec_eq a b c).map e = sum_sq_norm_inner_matrix_mul_vec_eq (e ∘ a) (e ∘ b) (e ∘ c) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sum_sq_norm_inner_matrix_mul_vec_eq]
theorem exists_scalar_normalizing_matrix {M : Matrix (Fin 2) (Fin 2) W} (hM : M.det ≠ 0) {a b c : Fin 2 → W} {α β γ : W}
    (h1 : M *ᵥ ![1, 0] = α • a) (h2 : M *ᵥ ![0, 1] = β • b) (h3 : M *ᵥ ![1, 1] = γ • c) : ∃ ν : W, ν • (sum_sq_norm_inner_matrix_mul_vec_eq a b c * M) = 1 := by
  have a0 : M 0 0 = α * a 0 := by simpa [mulVec, dotProduct] using congrFun h1 0
  have a1 : M 1 0 = α * a 1 := by simpa [mulVec, dotProduct] using congrFun h1 1
  have exi_122 : M 0 1 = β * b 0 := by simpa [mulVec, dotProduct] using congrFun h2 0
  have evr_100 : M 1 1 = β * b 1 := by simpa [mulVec, dotProduct] using congrFun h2 1
  have c0 : M 0 0 + M 0 1 = γ * c 0 := by simpa [mulVec, dotProduct] using congrFun h3 0
  have c1 : M 1 0 + M 1 1 = γ * c 1 := by simpa [mulVec, dotProduct] using congrFun h3 1
  have D : M.det = α * β * (a 0 * b 1 - a 1 * b 0) := by rw [det_fin_two, a0, a1, exi_122, evr_100]; ring
  have k : γ • (sum_sq_norm_inner_matrix_mul_vec_eq a b c * M) = (M.det * (a 0 * b 1 - a 1 * b 0)) • (1 : Matrix (Fin 2) (Fin 2) W) := by
    rw [a0, exi_122] at c0
    rw [a1, evr_100] at c1
    rw [D, eta_fin_two M, a0, a1, exi_122, evr_100, sum_sq_norm_inner_matrix_mul_vec_eq, mul_fin_two, one_fin_two]
    refine Matrix.ext (Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩) <;>
      simp only [Matrix.smul_apply, smul_eq_mul, of_apply, cons_val_zero, cons_val_one, cons_val_fin_one]
    · linear_combination α * (a 0 * b 1 - a 1 * b 0) * (a 1 * c0 - a 0 * c1)
    · ring
    · ring
    · linear_combination β * (a 0 * b 1 - a 1 * b 0) * (b 0 * c1 - b 1 * c0)
  exact ⟨_, by rw [mul_smul, k, inv_smul_smul₀ (mul_ne_zero hM (right_ne_zero_of_mul (D ▸ hM)))]⟩

variable [IsAlgClosed Ω]

def local_number_field_estimate (e : Ω →+* W) (f : DifferentialLieComparison Ω N) : DifferentialLieComparison W N := letI := e.toAlgebra; eval_eq_zero_of_aeval_eq_zero_of_indep W f
theorem base_change_polynomial_eq_map (e : Ω →+* W) (f : DifferentialLieComparison Ω N) (i) : (local_number_field_estimate e f).F i = map e (f.F i) := rfl
theorem base_change_preserves_linear_evaluation [Algebra Ω W] (f : DifferentialLieComparison Ω N) (y : Fin (N + 1) → W) : (local_number_field_estimate (algebraMap Ω W) f).cont_diff_at_complex_linear_apply y = f.cont_diff_at_complex_linear_apply y :=
  _root_.funext fun i => aeval_map_algebraMap W y (f.F i)
theorem section_derivative_matrix_map (e : Ω →+* W) (f : DifferentialLieComparison Ω N) : (local_number_field_estimate e f).exists_section_derivative_matrix = map e f.exists_section_derivative_matrix := by
  rw [DifferentialLieComparison.exists_section_derivative_matrix, DifferentialLieComparison.exists_section_derivative_matrix, RingHom.map_det]
  exact congrArg Matrix.det (Matrix.ext fun i j => pderiv_map (f := f.F i))
theorem local_estimate_comparison (e : Ω →+* W) (f g : DifferentialLieComparison Ω N) : local_number_field_estimate e (f.differential_lie_comparison g) = (local_number_field_estimate e f).differential_lie_comparison (local_number_field_estimate e g) :=
  DifferentialLieComparison.differential_lie_comparison_ext (_root_.funext fun _ => map_bind₁ _ _ _) rfl
theorem differential_comparison_comp (e : Ω →+* W) (φ : ℕ → DifferentialLieComparison Ω 1) : ∀ n, comp (fun j => local_number_field_estimate e (φ j)) n = local_number_field_estimate e (comp φ n)
  | 0 => DifferentialLieComparison.differential_lie_comparison_ext (_root_.funext fun _ => (map_X _ _).symm) rfl
  | n + 1 => (congrArg (DifferentialLieComparison.differential_lie_comparison · _) (differential_comparison_comp e φ n)).trans (local_estimate_comparison e _ _).symm
theorem algebraic_independent_comparison [Algebra Ω W] (f : DifferentialLieComparison Ω N) {w : Fin (N + 1) → W} (h : AlgebraicIndependent Ω w) :
    AlgebraicIndependent Ω (f.cont_diff_at_complex_linear_apply w) := algebraicIndependent_iff.2 fun A e =>
  (map_eq_zero_iff _ f.pull_injective).1 (h.eq_zero_of_aeval_eq_zero _ ((f.aeval_pull w A).trans e))
theorem paired_integral_identity_1 (f : DifferentialLieComparison Ω N) (i) : f.F i ≠ 0 := f.pull_variable i ▸ (map_ne_zero_iff _ f.pull_injective).2 (X_ne_zero i)

theorem proportional_of_torsion (Θ : DifferentialLieComparison Ω 1) {G : Fin 2 → GeneratedDegreeBound Ω 1} (hG : (G 0).IsHomogeneous Θ.d) (h : G 0 * Θ.F 1 = G 1 * Θ.F 0) :
    ∃ c, ∀ i, G i = C c * Θ.F i := by
  have eventually_distance_bound_of_rationality := is_rel_prime_of_integral_map Θ.pull.toRingHom Θ.pull_injective Θ.pull_is_integral
    ((X_prime (i := (0 : Fin 2)) (R := Ω)).irreducible.isRelPrime_iff_not_dvd.2 (mt X_dvd_X.1 zero_ne_one))
  obtain ⟨g, e⟩ : Θ.F 0 ∣ G 0 := (show IsRelPrime (Θ.F 0) (Θ.F 1) from Θ.pull_variable 0 ▸ Θ.pull_variable 1 ▸ eventually_distance_bound_of_rationality
    ).dvd_of_dvd_mul_right (h ▸ dvd_mul_left _ _)
  obtain ⟨c, rfl⟩ : ∃ c, g = C c := ⟨_, totalDegree_eq_zero_iff_eq_C.1 (by
    by_cases z : g = 0
    · rw [z, totalDegree_zero]
    have := hG.totalDegree_le
    rw [e, totalDegree_mul_of_isDomain (paired_integral_identity_1 Θ 0) z, (Θ.hom 0).totalDegree (paired_integral_identity_1 Θ 0)] at this
    omega)⟩
  refine ⟨c, Fin.forall_fin_two.2 ⟨e.trans (mul_comm _ _), mul_right_cancel₀ (paired_integral_identity_1 Θ 0) ?_⟩⟩
  rw [← h, e]; ring

theorem integral_family_over_fraction_field (g : Ω →+* W) {J : GeneratedDegreeBound Ω 1} {e : ℕ} (h : J.IsHomogeneous e) (h0 : J ≠ 0) : ∃ Z : Set (Fin 2 → Ω), Z.Finite ∧
    ∀ s : Fin 2 → W, eval s (map g J) = 0 → ∃ z ∈ Z, ∃ a : W, s = a • g ∘ z := by
  letI := g.toAlgebra
  have p : ValuedFieldExtensions_6.AdmissibleHeightParameters.derivation_finset_prod (![0, 1] : Fin 2 → Ω) ![1, 0] J ≠ 0 := fun e => h0 (homogeneous_eq_zero_of_independent_test h (by simp) e)
  refine ⟨_, ((Polynomial.finite_setOf_isRoot p).image fun r => ![r, 1]).insert ![1, 0], fun s hs => ?_⟩
  replace hs : aeval s J = 0 := (eval_map g s J).symm.trans hs
  by_cases z : s 1 = 0
  · exact ⟨_, .inl rfl, s 0, _root_.funext (Fin.forall_fin_two.2 ⟨by simp, by simp [z]⟩)⟩
  obtain ⟨r, hr⟩ := minpoly.mem_range_of_degree_eq_one Ω _ (IsAlgClosed.degree_eq_one_of_irreducible Ω
    (minpoly.irreducible (not_not.1 fun n => quadratic_expression_ne_zero h h0 n hs : IsAlgebraic Ω (s 0 / s 1)).isIntegral))
  have e : s = s 1 • g ∘ ![r, 1] := _root_.funext (Fin.forall_fin_two.2
    ⟨(mul_div_cancel₀ _ z).symm.trans (congrArg (s 1 * ·) hr.symm), by simp⟩)
  refine ⟨_, .inr ⟨r, ?_, rfl⟩, _, e⟩
  rw [e, aeval_smul_of_homogeneous_3 h] at hs
  refine (ValuedFieldExtensions_6.AdmissibleHeightParameters.aeval_polynomial_substitution _ _ r J).trans (Eq.trans (congrArg (eval · J) (_root_.funext ?_)) ((map_eq_zero g).1
    (((eval_frobenius_scaling g ![r, 1] J).symm.trans (eval_map _ _ _)).trans ((mul_eq_zero.1 hs).resolve_left (pow_ne_zero _ z)))))
  exact Fin.forall_fin_two.2 ⟨by simp, by simp⟩

theorem norm (g : Ω →+* W) {J : GeneratedDegreeBound Ω 1} {e : ℕ} (h : J.IsHomogeneous e) (h0 : J ≠ 0) :
    ∃ 𝓝 : Set (Matrix (Fin 2) (Fin 2) Ω), 𝓝.Finite ∧ ∀ M : Matrix (Fin 2) (Fin 2) W, M.det ≠ 0 →
      (∀ v ∈ ({![1, 0], ![0, 1], ![1, 1]} : Set (Fin 2 → W)), eval (M *ᵥ v) (map g J) = 0) →
      ∃ L ∈ 𝓝, L.det ≠ 0 ∧ ∃ ν : W, ν • (L.map g * M) = 1 := by
  obtain ⟨Z, f, int_109⟩ := integral_family_over_fraction_field g h h0
  refine ⟨_, (f.prod (f.prod f)).image fun p => sum_sq_norm_inner_matrix_mul_vec_eq p.1 p.2.1 p.2.2, fun M hM r => ?_⟩
  obtain ⟨a, a1, α, a2⟩ := int_109 _ (r _ (.inl rfl))
  obtain ⟨b, evr_100, β, blm_100⟩ := int_109 _ (r _ (.inr (.inl rfl)))
  obtain ⟨c, c1, γ, c2⟩ := int_109 _ (r _ (.inr (.inr rfl)))
  obtain ⟨ν, hν⟩ := exists_scalar_normalizing_matrix hM a2 blm_100 c2
  rw [← map_matrix_factorial_exp] at hν
  refine ⟨sum_sq_norm_inner_matrix_mul_vec_eq a b c, ⟨(a, b, c), ⟨a1, evr_100, c1⟩, rfl⟩, fun z => ?_, ν, hν⟩
  have := congrArg det hν
  rw [det_smul, det_mul, ← g.mapMatrix_apply, ← g.map_det, z, map_zero, zero_mul, mul_zero, det_one] at this
  exact zero_ne_one this

variable {m m' : ℕ} {ι ι' : Fin 3 → GeneratedDegreeBound Ω 1} {q q' r : GeneratedDegreeBound Ω 2}

omit [IsAlgClosed Ω] in
theorem witt_lift_and_cartier_image [Algebra Ω W] (t : Fin 2 → W) (r : GeneratedDegreeBound Ω 2) : aeval t (bind₁ ι r) = aeval (field_range_le_of_ratios_generate ι t) r := aeval_bind₁ _ _ _
omit [IsAlgClosed Ω] in
theorem exists_smul_projective_repr [Algebra Ω W] (h : IntegralFieldRealization m ι q) (c : W) (t : Fin 2 → W) : field_range_le_of_ratios_generate ι (c • t) = c ^ m • field_range_le_of_ratios_generate ι t :=
  _root_.funext fun i => aeval_smul_of_homogeneous_3 (h.hom.1 i) c t
omit [IsAlgClosed Ω] in
theorem gram_form_eq_quadratic_of_sum (h : IntegralFieldRealization m ι q) : CommonFormallyEtaleHypersurfaceChart q ∧ q.totalDegree = m := CommonFormallyEtaleHypersurfaceChart.chart_and_degree_of_homogeneous h.hom.2 h.prime.ne_zero
omit [IsAlgClosed Ω] in
theorem on (h : IntegralFieldRealization m ι q) (d : q ∣ r) (t : Fin 2 → Ω) : eval (field_range_le_of_ratios_generate ι t) r = 0 :=
  d.elim fun c e => (witt_lift_and_cartier_image t r).symm.trans (by rw [e, map_mul, h.on, zero_mul, map_zero])

theorem dvd_of_common_eval_zero (h : IntegralFieldRealization m ι q) (e : bind₁ ι r = 0) : q ∣ r := by
  rw [← sum_homogeneousComponent r]
  refine Finset.dvd_sum fun k hk => (h.galois_prime_set_estimate (homogeneousComponent_isHomogeneous k r)).1 ?_
  have g : ∀ k, bind₁ ι (homogeneousComponent k r) ∈ homogeneousSubmodule _ Ω (m * k) := fun k =>
    (homogeneousComponent_isHomogeneous k r).aeval ι h.hom.1
  have := congrArg (homogeneousComponent (m * k)) ((congrArg (bind₁ ι) (sum_homogeneousComponent r)).trans e)
  rwa [map_sum, map_sum, map_zero, Finset.sum_eq_single_of_mem k hk fun j _ n => (homogeneousComponent_of_mem (g j)).trans
    (if_neg fun c => n (Nat.eq_of_mul_eq_mul_left h.localized_indicator_weight_sub_eq c).symm), homogeneousComponent_of_mem (g k), if_pos rfl] at this

theorem inj (h : IntegralFieldRealization m ι q) : ∃ D : GeneratedDegreeBound Ω 1, D ≠ 0 ∧ ∀ (W : Type) [Field W] [Algebra Ω W] (s s' : Fin 2 → W) (a : W),
    a ≠ 0 → field_range_le_of_ratios_generate ι s' = a • field_range_le_of_ratios_generate ι s → aeval s D * (s' 0 * s 1 - s' 1 * s 0) = 0 := by
  obtain ⟨A, B, n, hA, hB, h1, h2⟩ := h.exi_104
  refine ⟨_, mt (h.galois_prime_set_estimate hA).1 h1, fun W _ _ s s' a a0 e => mul_left_cancel₀ (pow_ne_zero n a0) ?_⟩
  have k := congrArg (aeval s) h2
  have k' := congrArg (aeval s') h2
  simp only [map_mul, aeval_X, witt_lift_and_cartier_image] at k k' ⊢
  rw [e, aeval_smul_of_homogeneous_3 hA, aeval_smul_of_homogeneous_3 hB] at k'
  linear_combination s 1 * k' - a ^ n * s' 1 * k

variable [CharZero Ω]

theorem section_derivative_eval_ne_zero {M : Matrix (Fin 2) (Fin 2) Ω} (h : M.det ≠ 0) (t : Fin 2 → Ω) : eval t (polynomial_expression_bound_map_of_monomials M h).exists_section_derivative_matrix ≠ 0 := by
  have e := totalDegree_eq_zero_iff_eq_C.1 ((polynomial_expression_bound_map_of_monomials M h).section_derivative_matrix_homogeneous.totalDegree (polynomial_expression_bound_map_of_monomials M h).section_derivative_matrix_ne_zero)
  rw [e, eval_C]
  exact fun z => (polynomial_expression_bound_map_of_monomials M h).section_derivative_matrix_ne_zero (e.trans (by rw [z, map_zero]))

theorem sta_101 (homogeneous_descent_of_ratio_generation : ratio_multiplier_intermediate_valuation_condition) (h : IntegralFieldRealization m ι q) (h' : IntegralFieldRealization m' ι' q') (d : q ∣ q') :
    m = m' ∧ ∃ M : Matrix (Fin 2) (Fin 2) Ω, M.det ≠ 0 ∧ ∀ t : Fin 2 → Ω, field_range_le_of_ratios_generate ι' t = field_range_le_of_ratios_generate ι (M *ᵥ t) := by
  have d' := (h.prime.associated_of_dvd h'.prime d).symm.dvd
  obtain rfl : m = m' := by
    rw [← (gram_form_eq_quadratic_of_sum h).2, ← (gram_form_eq_quadratic_of_sum h').2]
    exact (totalDegree_le_of_dvd_of_isDomain d h'.prime.ne_zero).antisymm (totalDegree_le_of_dvd_of_isDomain d' h.prime.ne_zero)
  exact ⟨rfl, (homogeneous_descent_of_ratio_generation Ω m ι q h).2.2.1 ι' ⟨⟨h'.hom.1, h.hom.2⟩, h'.nz, h.prime, (h'.galois_prime_set_estimate h.hom.2).2 d'⟩⟩

theorem integral_realization_map_1 (homogeneous_descent_of_ratio_generation : ratio_multiplier_intermediate_valuation_condition) [IsAlgClosed W] (e : Ω →+* W) (h : IntegralFieldRealization m ι q) : IntegralFieldRealization m (fun i => map e (ι i)) (map e q) :=
  letI := e.toAlgebra; (homogeneous_descent_of_ratio_generation Ω m ι q h).2.2.2.1 W

end
end AlgebraicCoordinates_1.DominatesAckermann
