module
public import P.WeierstrassLevelStructure_M98458
public import P.EncardGeOfShortVector_M66300

@[expose] public section

noncomputable section

open has_bounded_polynomial_representation.V IntermediateFieldArithmetic Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace w_arith.scalar_extension_condition_1

section Valuation

variable {k K : Type} [Field k] [Field K] [Algebra k K]

private theorem valuation_algebra_map_le_one_2 (Q : PadicComplexValuation k K) (c : k) : Q.1 (algebraMap k K c) ≤ 1 := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · exact (Q.2.2 c hc).le

private theorem valuation_prime_pow_le {Q : PadicComplexValuation k K} {a : K} (ha : Q.1 a ≤ 1) {m : ℕ} (hm : m ≠ 0) :
    Q.1 (a ^ m) ≤ Q.1 a := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
  rw [map_pow, pow_succ]
  exact mul_le_of_le_one_left' (pow_le_one' ha m)

private theorem valuation_inv_lt_one {Q : PadicComplexValuation k K} {a : K} (ha : 1 < Q.1 a) : Q.1 a⁻¹ < 1 := by
  have ha0 : a ≠ 0 := by
    rintro rfl
    simp at ha
  refine lt_of_not_ge fun hs => ?_
  have h1 := le_mul_of_one_le_left' (b := Q.1 a⁻¹) (a := Q.1 a) hs
  rw [← map_mul, inv_mul_cancel₀ ha0, map_one] at h1
  exact absurd ha (not_lt.2 h1)

private theorem valuation_root_eq_one_2 (Q : PadicComplexValuation k K) {n : ℕ} {f : ℕ → K} {t : K}
    (pairing_neg_left : f n = 1) (hf : ∀ j ≤ n, Q.1 (f j) ≤ 1) (eq_zero_of_rat_mul_integral : Q.1 (f 0) = 1)
    (ht : ∑ j ∈ Finset.range (n + 1), f j * t ^ j = 0) : Q.1 t = 1 := by
  have hle : Q.1 t ≤ 1 := by
    refine le_of_not_gt fun hlt => ?_
    have exc_101 : t ≠ 0 := by
      rintro rfl
      simp at hlt
    have hs := valuation_inv_lt_one hlt
    have e : ∑ j ∈ Finset.range n, f j * t⁻¹ ^ (n - j) = -1 := by
      have h2 := congrArg (· * t⁻¹ ^ n) ht
      simp only [zero_mul, Finset.sum_mul] at h2
      rw [Finset.sum_range_succ, pairing_neg_left, one_mul, ← mul_pow, mul_inv_cancel₀ exc_101, one_pow] at h2
      have e2 : ∑ j ∈ Finset.range n, f j * t ^ j * t⁻¹ ^ n = ∑ j ∈ Finset.range n, f j * t⁻¹ ^ (n - j) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_lt (Finset.mem_range.1 hj)
        rw [hm, show j + m + 1 - j = m + 1 by omega, show j + m + 1 = j + (m + 1) by ring, pow_add, ← mul_assoc,
          mul_assoc (f j), ← mul_pow, mul_inv_cancel₀ exc_101, one_pow, mul_one]
      rw [← e2]
      linear_combination h2
    have h_lt_299 : Q.1 (∑ j ∈ Finset.range n, f j * t⁻¹ ^ (n - j)) < 1 := by
      refine Valuation.map_sum_lt _ one_ne_zero fun j hj => ?_
      have hj := Finset.mem_range.1 hj
      rw [map_mul]
      exact (mul_le_of_le_one_left' (hf j hj.le)).trans_lt ((valuation_prime_pow_le hs.le (by omega)).trans_lt hs)
    rw [e, Valuation.map_neg, map_one] at h_lt_299
    exact lt_irrefl _ h_lt_299
  refine le_antisymm hle (not_lt.1 fun hlt => ?_)
  have e : f 0 = -∑ j ∈ Finset.range n, f (j + 1) * t ^ (j + 1) := by
    rw [Finset.sum_range_succ'] at ht
    simp only [pow_zero, mul_one] at ht
    linear_combination ht
  have h0 : Q.1 (f 0) < 1 := by
    rw [e, Valuation.map_neg]
    refine Valuation.map_sum_lt _ one_ne_zero fun j hj => ?_
    have hj := Finset.mem_range.1 hj
    rw [map_mul]
    exact (mul_le_of_le_one_left' (hf (j + 1) (by omega))).trans_lt
      ((valuation_prime_pow_le hle (by omega)).trans_lt hlt)
  rw [eq_zero_of_rat_mul_integral] at h0
  exact lt_irrefl _ h0

private theorem rescaled_homogeneous_sum_eq_zero {n : ℕ} {f : ℕ → K} {a u W : K} (hu : u ≠ 0) (hW : W ≠ 0)
    (h : ∑ j ∈ Finset.range (n + 1), f j * a ^ j * u ^ (n - j) = 0) :
    ∑ j ∈ Finset.range (n + 1), f j / W ^ (n - j) * (a / (u * W)) ^ j = 0 := by
  have e : ∑ j ∈ Finset.range (n + 1), f j / W ^ (n - j) * (a / (u * W)) ^ j =
      (∑ j ∈ Finset.range (n + 1), f j * a ^ j * u ^ (n - j)) / (u * W) ^ n := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j hj => ?_
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))
    rw [Nat.add_sub_cancel_left, div_pow, mul_pow, div_mul_div_comm,
      div_eq_div_iff (mul_ne_zero (pow_ne_zero _ hW) (mul_ne_zero (pow_ne_zero _ hu) (pow_ne_zero _ hW)))
        (pow_ne_zero _ (mul_ne_zero hu hW))]
    ring
  rw [e, h, zero_div]

private theorem valuation_normalized_aeval_sub_lt_one (Q : PadicComplexValuation k K) {x : K} (hx : 1 < Q.1 x) {p : k[X]} {d : ℕ}
    (hp : p.natDegree ≤ d) : Q.1 (aeval x p / x ^ d - algebraMap k K (p.coeff d)) < 1 := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp at hx
  have hi := valuation_inv_lt_one hx
  have e : aeval x p / x ^ d - algebraMap k K (p.coeff d) =
      ∑ i ∈ Finset.range d, algebraMap k K (p.coeff i) * x⁻¹ ^ (d - i) := by
    rw [aeval_eq_sum_range' (Nat.lt_succ_of_le hp), Finset.sum_range_succ, add_div, Finset.sum_div]
    simp only [Algebra.smul_def]
    rw [mul_div_assoc, div_self (pow_ne_zero _ hx0), mul_one, add_sub_cancel_right]
    refine Finset.sum_congr rfl fun i hi => ?_
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_lt (Finset.mem_range.1 hi)
    rw [hm, show i + m + 1 - i = m + 1 by omega, inv_pow, ← div_eq_mul_inv,
      div_eq_div_iff (pow_ne_zero _ hx0) (pow_ne_zero _ hx0)]
    ring
  rw [e]
  refine Valuation.map_sum_lt _ one_ne_zero fun i hi' => ?_
  have := Finset.mem_range.1 hi'
  rw [map_mul]
  exact (mul_le_of_le_one_left' (valuation_algebra_map_le_one_2 Q _)).trans_lt
    ((valuation_prime_pow_le hi.le (by omega)).trans_lt hi)

private theorem normalized_eval_le_one (Q : PadicComplexValuation k K) {x : K} (hx : 1 < Q.1 x) {p : k[X]} {d : ℕ}
    (hp : p.natDegree ≤ d) : Q.1 (aeval x p / x ^ d) ≤ 1 := by
  rw [← sub_add_cancel (aeval x p / x ^ d) (algebraMap k K (p.coeff d))]
  exact Q.1.map_add_le (valuation_normalized_aeval_sub_lt_one Q hx hp).le (valuation_algebra_map_le_one_2 Q _)

private theorem normalized_eval_eq_one (Q : PadicComplexValuation k K) {x : K} (hx : 1 < Q.1 x) {p : k[X]} {d : ℕ}
    (hp : p.natDegree ≤ d) (hc : p.coeff d ≠ 0) : Q.1 (aeval x p / x ^ d) = 1 := by
  have h1 : Q.1 (algebraMap k K (p.coeff d)) = 1 := Q.2.2 _ hc
  have h := (valuation_normalized_aeval_sub_lt_one Q hx hp).trans_eq h1.symm
  rw [← sub_add_cancel (aeval x p / x ^ d) (algebraMap k K (p.coeff d)), Q.1.map_add_eq_of_lt_right h, h1]

end Valuation

private abbrev BranchCoordinateData.level_coordinates {s : WeightedBasisData} {k : Type} [Field k] [IsAlgClosed k] (b : BranchCoordinateData s k)
    (C : WeierstrassLevelStructure b.core) (c : s.σ.Γ) : Fin 3 → C.K :=
  s.σ.chart_coordinate C.ξ C.υ (ValuativeRankOneBounds.exists_local_hypersurface_presentation b.core) (ValuativeRankOneBounds.section_polynomial b.core) c

private theorem genus_factor_pos (s : WeightedBasisData) : 0 < s.σ.eight_times_genus_sub_one := by
  have := s.σ.two_le
  unfold ValuativeRankOneBounds.eight_times_genus_sub_one
  omega

variable {s : WeightedBasisData} {k : Type} [Field k] [IsAlgClosed k] {b : BranchCoordinateData s k} {P : PrimitiveElementDerivationData k} {A B : s.σ.Γ}
  {e : ℕ} (h : P.IsNormalizedClassScaling b A B e) (C : WeierstrassLevelStructure b.core)

private theorem branch_section_eval_eq_mul (A : s.σ.Γ) : ∃ lam : C.K, lam ≠ 0 ∧ ∀ c j,
    aevalAeval (b.point_x_coord C A) (b.point_y C A) (b.auxiliary_variable_polynomial_transform A (s.σ.s c j)) = b.level_coordinates C c j * lam := by
  have hpc := C.finite_condition_of_core.toPolynomialReconstructionConditions.polynomial_data_of_core
  have hD : rat_func_derivation k C.ξ (b.point_x_coord C A) ≠ 0 := (parameter_iff_derivation_ne_zero (b.valuation_condition_of_reconstruction C)).1 (hpc.valuation_growth_of_transcendental A)
  have hg := b.hypersurface_derivative_ne_zero C A
  refine ⟨aevalAeval (b.point_x_coord C A) (b.point_y C A) (derivative (b.exists_local_hypersurface_presentation A)) ^ (4 * s.σ.eight_times_genus_sub_one) /
    rat_func_derivation k C.ξ (b.point_x_coord C A) ^ 4, div_ne_zero (pow_ne_zero _ hg) (pow_ne_zero _ hD), fun c j => ?_⟩
  have wed_100 := C.finite_condition_of_core.value A (s.σ.s c j)
  simp only [ValuativeRankOneBounds.section_value, s.σ.weight_eq_four] at wed_100
  have e : b.level_coordinates C c j = s.σ.weighted_bivariate_value C.ξ C.υ (ValuativeRankOneBounds.exists_local_hypersurface_presentation b.core) (ValuativeRankOneBounds.section_polynomial b.core) A 4
      (b.auxiliary_variable_polynomial_transform A (s.σ.s c j)) := wed_100
  rw [e, ValuativeRankOneBounds.weighted_bivariate_value, bivariate_eval_term]
  field_simp

private theorem branch_derivative_bound_1 {Q : PadicComplexValuation k C.K} {z : C.K} (hz : derivation_regular_at (((4 : ℕ) : ℤ) • relative_derivation_at k C.ξ) z Q)
    (wed_100 : Q.1 (eval_bivariate_triple (b.level_coordinates C B) (b.exists_local_hypersurface_presentation B)) = Q.1 z ^ s.σ.eight_times_genus_sub_one) :
    iterated_derivative_bound (b.point_x_coord C B) (b.point_y C B) (b.exists_local_hypersurface_presentation B) Q := by
  refine ((C.finite_condition_of_core.exists_chart_for_parameter_fiber B).triple_derivative_iff Q).1 ?_
  unfold derivation_regular_at at hz ⊢
  rw [wed_100, hz, C.finite_condition_of_core.natDegree_eq B, ← WithZero.exp_nsmul]
  congr 1

include h

private theorem PrimitiveElementDerivationData.IsNormalizedClassScaling.normalized_section_sum {w : C.K} (hw : w ≠ 0) :
    ∑ j ∈ Finset.range (s.σ.eight_times_genus_sub_one + 1), aeval (b.point_x_coord C A) (P.χ.coeff j) / (w ^ s.σ.eight_times_genus_sub_one) ^ (s.σ.eight_times_genus_sub_one - j) *
      (eval_bivariate_triple (b.level_coordinates C B) (b.exists_local_hypersurface_presentation B) / (b.level_coordinates C A 0 * w) ^ s.σ.eight_times_genus_sub_one) ^ j = 0 := by
  obtain ⟨lam, homogeneous_pred, com_102⟩ := branch_section_eval_eq_mul C A
  have hpc := C.finite_condition_of_core.toPolynomialReconstructionConditions.polynomial_data_of_core
  have hp := b.function_field_presentation_of_point C A
  have hB0 : b.level_coordinates C B 0 ≠ 0 := (C.finite_condition_of_core.exists_chart_for_parameter_fiber B).local_factor_congruence.1
  have h_ne_zero_861 : b.level_coordinates C A 0 ≠ 0 := (C.finite_condition_of_core.exists_chart_for_parameter_fiber A).local_factor_congruence.1
  have hu : b.point_x_coord C B * aevalAeval (b.point_x_coord C A) (b.point_y C A) (b.auxiliary_variable_polynomial_transform A (s.σ.s B 0)) =
      aevalAeval (b.point_x_coord C A) (b.point_y C A) (b.auxiliary_variable_polynomial_transform A (s.σ.s B 1)) := by
    rw [com_102, com_102]
    change b.level_coordinates C B 1 / b.level_coordinates C B 0 * _ = _
    field_simp
  have wed_100 : b.point_y C B * aevalAeval (b.point_x_coord C A) (b.point_y C A) (b.auxiliary_variable_polynomial_transform A (s.σ.s B 0)) =
      aevalAeval (b.point_x_coord C A) (b.point_y C A) (b.auxiliary_variable_polynomial_transform A (s.σ.s B 2)) := by
    rw [com_102, com_102]
    change b.level_coordinates C B 2 / b.level_coordinates C B 0 * _ = _
    field_simp
  have mem_adjoint_orbit_approximation_1 : aevalAeval (b.point_x_coord C A) (b.point_y C A) (s.σ.bivariate_polynomial_1 b.exists_local_hypersurface_presentation (b.auxiliary_variable_polynomial_transform A) B) =
      aevalAeval (b.point_x_coord C A) (b.point_y C A) (b.auxiliary_variable_polynomial_transform A (s.σ.s B 0)) ^ (s.σ.eight_times_genus_sub_one - 1) *
        aevalAeval (b.point_x_coord C B) (b.point_y C B) (derivative (b.exists_local_hypersurface_presentation B)) :=
    ValuativeRankOneBounds.aeval_bivariate_reduction hu wed_100 (hpc.degree_condition_2 B).derivative_coeff_bound
  obtain ⟨r, hr⟩ := h.eqn
  have e0 : aevalAeval (b.point_x_coord C A) (b.point_y C A) (b.exists_local_hypersurface_presentation A * r) = 0 := by
    rw [map_mul, hp.aeval_eq_zero, zero_mul]
  rw [← hr] at e0
  simp only [map_sum, map_mul, map_pow, aevalAeval_C, mem_adjoint_orbit_approximation_1, com_102, pow_mul] at e0
  have e1 := rescaled_homogeneous_sum_eq_zero (W := w ^ s.σ.eight_times_genus_sub_one) (pow_ne_zero _ (mul_ne_zero h_ne_zero_861 homogeneous_pred)) (pow_ne_zero _ hw) e0
  refine (congrArg (fun t => ∑ j ∈ Finset.range (s.σ.eight_times_genus_sub_one + 1), aeval (b.point_x_coord C A) (P.χ.coeff j) /
    (w ^ s.σ.eight_times_genus_sub_one) ^ (s.σ.eight_times_genus_sub_one - j) * t ^ j) ?_).trans e1
  rw [eval_bivariate_triple, hpc.natDegree_eq B]
  obtain ⟨m, hm⟩ : ∃ m, s.σ.eight_times_genus_sub_one = m + 1 := ⟨_, (Nat.succ_pred_eq_of_pos (genus_factor_pos s)).symm⟩
  rw [hm, Nat.add_sub_cancel]
  field_simp
  ring

theorem PrimitiveElementDerivationData.IsNormalizedClassScaling.first_point_derivative_bound {Q : PadicComplexValuation k C.K} (hx : Q.1 (b.point_x_coord C A) ≤ 1)
    (hn : Q.1 (aeval (b.point_x_coord C A) P.n) = 1) : iterated_derivative_bound (b.point_x_coord C A) (b.point_y C A) (b.exists_local_hypersurface_presentation A) Q := by
  have hp := b.function_field_presentation_of_point C A
  have hy : Q.1 (b.point_y C A) ≤ 1 := valuation_le_one_of_monic Q hp.monic hp.aeval_eq_zero hx
  obtain ⟨r, hr⟩ := h.polar
  have e0 : aevalAeval (b.point_x_coord C A) (b.point_y C A) (b.exists_local_hypersurface_presentation A * r) = 0 := by
    rw [map_mul, hp.aeval_eq_zero, zero_mul]
  rw [← hr, map_sub, map_mul, map_pow, aevalAeval_C, sub_eq_zero] at e0
  refine ⟨hx, le_antisymm (bivariate_evaluation_valuation_le_one Q hx hy _) (not_lt.1 fun hlt => ?_)⟩
  have h1 : Q.1 (aevalAeval (b.point_x_coord C A) (b.point_y C A) (derivative (b.exists_local_hypersurface_presentation A)) ^ s.σ.eight_times_genus_sub_one *
      aevalAeval (b.point_x_coord C A) (b.point_y C A) P.size_le_4) < 1 := by
    rw [map_mul]
    exact (mul_le_of_le_one_right' (bivariate_evaluation_valuation_le_one Q hx hy _)).trans_lt
      ((valuation_prime_pow_le hlt.le (genus_factor_pos s).ne').trans_lt hlt)
  rw [e0, hn] at h1
  exact lt_irrefl _ h1

theorem PrimitiveElementDerivationData.IsNormalizedClassScaling.second_point_derivative_bound (he : 0 < e) {Q : PadicComplexValuation k C.K}
    (hQ : ¬(Q.1 (b.point_x_coord C A) ≤ 1 ∧ Q.1 (aeval (b.point_x_coord C A) P.n) = 1)) :
    iterated_derivative_bound (b.point_x_coord C B) (b.point_y C B) (b.exists_local_hypersurface_presentation B) Q := by
  have hA := C.finite_condition_of_core.exists_chart_for_parameter_fiber A
  have h_ne_zero_861 : b.level_coordinates C A 0 ≠ 0 := hA.local_factor_congruence.1
  have pairing_neg_left : aeval (b.point_x_coord C A) (P.χ.coeff s.σ.eight_times_genus_sub_one) = 1 := by rw [h.genus_polynomial_condition_2.1, map_one]
  by_cases hx : Q.1 (b.point_x_coord C A) ≤ 1
  · have hreg : ∀ p : k[X], Q.1 (aeval (b.point_x_coord C A) p) ≤ 1 := fun p => by
      simpa only [aevalAeval_C] using bivariate_evaluation_valuation_le_one Q hx hx (Polynomial.C p)
    have hnx : Q.1 (aeval (b.point_x_coord C A) P.n) < 1 := lt_of_le_of_ne (hreg _) fun e => hQ ⟨hx, e⟩
    obtain ⟨r, hr⟩ := h.exists_integer_of_power_basis_exists_root
    have e1 := congrArg (aeval (b.point_x_coord C A)) hr
    rw [map_sub, map_one, map_mul, map_mul, map_pow] at e1
    have hv1 : Q.1 (1 - aeval (b.point_x_coord C A) P.a * aeval (b.point_x_coord C A) P.n) = 1 :=
      Q.1.map_one_sub_of_lt (by rw [map_mul]; exact (mul_le_of_le_one_left' (hreg _)).trans_lt hnx)
    have h_loc_6042 : Q.1 (aeval (b.point_x_coord C A) P.auxiliary_poly) = 1 := by
      refine le_antisymm (hreg _) (not_lt.1 fun hlt => ?_)
      rw [e1, map_mul] at hv1
      have h2 : Q.1 (aeval (b.point_x_coord C A) P.auxiliary_poly ^ e) * Q.1 (aeval (b.point_x_coord C A) r) < 1 :=
        (mul_le_of_le_one_right' (hreg _)).trans_lt ((valuation_prime_pow_le hlt.le he.ne').trans_lt hlt)
      rw [hv1] at h2
      exact lt_irrefl _ h2
    have h0 : Q.1 (aeval (b.point_x_coord C A) (P.χ.coeff 0)) = 1 := by
      refine le_antisymm (hreg _) (not_lt.1 fun hlt => ?_)
      rw [PrimitiveElementDerivationData.auxiliary_poly, map_mul, aeval_C, map_mul] at h_loc_6042
      have h2 := (mul_le_of_le_one_left' (valuation_algebra_map_le_one_2 Q P.lcInv)).trans_lt hlt
      rw [h_loc_6042] at h2
      exact lt_irrefl _ h2
    have scaled_root_bound := valuation_root_eq_one_2 Q
      (f := fun j => aeval (b.point_x_coord C A) (P.χ.coeff j) / ((1 : C.K) ^ s.σ.eight_times_genus_sub_one) ^ (s.σ.eight_times_genus_sub_one - j))
      (by simp [pairing_neg_left]) (fun j _ => by simpa using hreg _) (by simpa using h0) (h.normalized_section_sum C one_ne_zero)
    rw [mul_one, map_div₀, map_pow, div_eq_one_iff_eq (pow_ne_zero _ (Q.1.ne_zero_iff.2 h_ne_zero_861))] at scaled_root_bound
    exact branch_derivative_bound_1 C ((hA.invariant_integral_iff_regular Q).1 hx) scaled_root_bound
  · have hx1 : 1 < Q.1 (b.point_x_coord C A) := lt_of_not_ge hx
    have hx0 : b.point_x_coord C A ≠ 0 := fun h0 => by simp [h0] at hx1
    have hs1 : derivation_regular_at (((4 : ℕ) : ℤ) • relative_derivation_at k C.ξ) (b.level_coordinates C A 0 * b.point_x_coord C A) Q := by
      have e2 : b.level_coordinates C A 0 * b.point_x_coord C A = b.level_coordinates C A 1 := by
        change _ * (b.level_coordinates C A 1 / b.level_coordinates C A 0) = _
        field_simp
      rw [e2]
      exact (hA.free Q).resolve_left fun h0 => hx ((hA.invariant_integral_iff_regular Q).2 h0)
    have h_loc_16179 : ∀ j ≤ s.σ.eight_times_genus_sub_one, Q.1 (aeval (b.point_x_coord C A) (P.χ.coeff j) /
        (b.point_x_coord C A ^ s.σ.eight_times_genus_sub_one) ^ (s.σ.eight_times_genus_sub_one - j)) ≤ 1 := by
      intro j _
      rw [← pow_mul, Nat.mul_comm s.σ.eight_times_genus_sub_one]
      exact normalized_eval_le_one Q hx1 (h.coeff_nat_degree_le j)
    have hl : P.lcInv * (P.χ.coeff 0).coeff (s.σ.eight_times_genus_sub_one * s.σ.eight_times_genus_sub_one) = 1 := by
      have h2 := h.weighted_coeff.1
      rwa [PrimitiveElementDerivationData.auxiliary_poly, coeff_C_mul] at h2
    have h0 : Q.1 (aeval (b.point_x_coord C A) (P.χ.coeff 0) /
        (b.point_x_coord C A ^ s.σ.eight_times_genus_sub_one) ^ (s.σ.eight_times_genus_sub_one - 0)) = 1 := by
      rw [Nat.sub_zero, ← pow_mul]
      exact normalized_eval_eq_one Q hx1 ((h.coeff_nat_degree_le 0).trans_eq (by rw [Nat.sub_zero]))
        (right_ne_zero_of_mul_eq_one hl)
    have scaled_root_bound := valuation_root_eq_one_2 Q
      (f := fun j => aeval (b.point_x_coord C A) (P.χ.coeff j) / (b.point_x_coord C A ^ s.σ.eight_times_genus_sub_one) ^ (s.σ.eight_times_genus_sub_one - j))
      (by simp [pairing_neg_left]) h_loc_16179 h0 (h.normalized_section_sum C hx0)
    rw [map_div₀, map_pow, div_eq_one_iff_eq (pow_ne_zero _ (Q.1.ne_zero_iff.2 (mul_ne_zero h_ne_zero_861 hx0)))] at scaled_root_bound
    exact branch_derivative_bound_1 C hs1 scaled_root_bound

end w_arith.scalar_extension_condition_1
