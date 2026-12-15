import P.ExistsCommonPolynomialDenominator_M75282

noncomputable section
namespace w_arith.UniformTestBounds.ValuationExtensions
open has_bounded_polynomial_representation.V IsLocalRing Polynomial IntermediateField Module ValuationRestriction_5
open scoped Classical Polynomial.Bivariate
set_option linter.unusedSectionVars false

variable {K L : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field L] [Algebra K L] [Mie_100 K L] {R : Subring K}
  {f z : L} {G : K[X][Y]} (E : MonicPlaneModel f z R G)
include E

theorem coordinate_derivative_of_simple_root : aevalAeval f z G = 0 := (E.ker G).2 dvd_rfl

theorem exists_factor_cyclic_quotient {p : K[X][Y]} (hp : p ∈ analytic_family_algebra R) (h : aevalAeval f z p = 0) : ∃ q ∈ analytic_family_algebra R, p = G * q := by
  obtain ⟨q, rfl⟩ := (E.ker p).1 h
  exact ⟨q, mem_analytic_algebra_of_monic_mul E.mem E.monic hp, rfl⟩

theorem aeval_derivative_ne_zero_1 (hf : Transcendental K f) : aevalAeval f z (derivative G) ≠ 0 := fun e => by
  have := finite_dimensional_adjoin_transcendental hf
  have n : G.natDegree ≠ 0 := E.degree ▸ finrank_pos.ne'
  exact n (derivative_eq_zero.1
    (eq_zero_of_dvd_of_natDegree_lt ((E.ker _).1 e) (natDegree_derivative_lt n)))

theorem monic_plane_model_top : MonicPlaneModel f z ⊤ G := ⟨mem_family_algebra_iff_coeff.2 fun _ _ => trivial, E.monic, E.degree, E.ker, E.top⟩

section
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (v : Valuation L Γ) (hA : ∀ y ∈ gen R {f, z}, v y ≤ 1)
  {s w r : L} {a c : K}
include hA

omit E in
theorem small {x : L} (h : v x < 1) {p : K[X][Y]} (hp : p ∈ analytic_family_algebra R) : v (x * aevalAeval f z p) < 1 := by
  rw [map_mul]; exact mul_lt_one_of_lt_of_le h (hA _ (aeval_aeval_mem_subring hp))

theorem residue_eq_of_cross_mul (hs : s ∈ gen R {f, z}) (hw : w ∈ gen R {f, z}) (ha : a ∈ R) (hc : c ∈ R) (u : v s = 1)
    (h1 : v (f - algebraMap K L a) < 1) (h2 : v (z - algebraMap K L c) < 1)
    (e : s * (f - algebraMap K L a) = (z - algebraMap K L c) * w) : v (aevalAeval f z (deriv_coordinate_ratio G)) = 1 := by
  replace hs := exists_eval_encoding hs
  obtain ⟨s, hs, rfl⟩ := hs
  replace hw := exists_eval_encoding hw
  obtain ⟨w, hw, rfl⟩ := hw
  obtain ⟨q, hq, k⟩ := exists_factor_cyclic_quotient E (sub_mem (mul_mem hs (sub_mem variable_mem_neg_weight (constant_mem_analytic_family ha)))
    (mul_mem (sub_mem variable_mem_analytic_family (constant_mem_analytic_family hc)) hw))
    (by simpa only [map_sub, map_mul, aevalAeval_C, aevalAeval_Y, aeval_X, aeval_C, sub_eq_zero] using e)
  replace k := congrArg (fun p => aevalAeval f z (deriv_coordinate_ratio p)) k
  simp only [deriv_coordinate_ratio_sub, deriv_coordinate_ratio_mul, deriv_coordinate_constant, coordinate_derivation_y, map_sub, map_mul, map_add, aevalAeval_C, aevalAeval_Y, aeval_X, aeval_C,
    derivative_X, derivative_C, map_one, map_zero, coordinate_derivative_of_simple_root E] at k
  refine (hA _ (aeval_aeval_mem_subring (derivative_ratio_coeff_mem E.mem))).antisymm (not_lt.1 fun l => u.not_lt ?_)
  convert v.map_add_lt (v.map_sub_lt (small v hA l hq) (small v hA h1 (derivative_ratio_coeff_mem hs))) (small v hA h2 (derivative_ratio_coeff_mem hw)) using 2
  linear_combination k

theorem valuation_comparison_of_cross_mul (hs : s ∈ gen R {f, z}) (hw : w ∈ gen R {f, z}) (ha : a ∈ R) (hc : c ∈ R) (u : v s = 1)
    (h1 : v (f - algebraMap K L a) < 1) (h2 : v (z - algebraMap K L c) < 1)
    (e : s * (z - algebraMap K L c) = (f - algebraMap K L a) * w) : v (aevalAeval f z (derivative G)) = 1 := by
  replace hs := exists_eval_encoding hs
  obtain ⟨s, hs, rfl⟩ := hs
  replace hw := exists_eval_encoding hw
  obtain ⟨w, hw, rfl⟩ := hw
  obtain ⟨q, hq, k⟩ := exists_factor_cyclic_quotient E (sub_mem (mul_mem hs (sub_mem variable_mem_analytic_family (constant_mem_analytic_family hc)))
    (mul_mem (sub_mem variable_mem_neg_weight (constant_mem_analytic_family ha)) hw))
    (by simpa only [map_sub, map_mul, aevalAeval_C, aevalAeval_Y, aeval_X, aeval_C, sub_eq_zero] using e)
  replace k := congrArg (fun p => aevalAeval f z (derivative p)) k
  simp only [derivative_mul, map_sub, map_mul, map_add, aevalAeval_C, aevalAeval_Y, aeval_X, aeval_C,
    derivative_X, derivative_C, map_one, map_zero, coordinate_derivative_of_simple_root E] at k
  refine (hA _ (aeval_aeval_mem_subring (derivative_coeff_coeff_mem_subring E.mem))).antisymm (not_lt.1 fun l => u.not_lt ?_)
  convert v.map_add_lt (v.map_sub_lt (small v hA l hq) (small v hA h2 (derivative_coeff_coeff_mem_subring hs))) (small v hA h1 (derivative_coeff_coeff_mem_subring hw)) using 2
  linear_combination k

theorem valuation_of_quadratic_relation (hs : s ∈ gen R {f, z}) (hw : w ∈ gen R {f, z}) (hr : r ∈ gen R {f, z}) (ha : a ∈ R) (hc : c ∈ R)
    (u : v (2 * s) = 1) (h1 : v (f - algebraMap K L a) < 1) (h2 : v z < 1) (h3 : v (algebraMap K L c) < 1)
    (e : s * z * z = (f - algebraMap K L a) * w + algebraMap K L c * r) (h4 : v (aevalAeval f z (derivative G)) < 1) :
    v (aevalAeval f z (derivative (derivative G))) = 1 := by
  replace hs := exists_eval_encoding hs
  obtain ⟨s, hs, rfl⟩ := hs
  replace hw := exists_eval_encoding hw
  obtain ⟨w, hw, rfl⟩ := hw
  replace hr := exists_eval_encoding hr
  obtain ⟨r, hr, rfl⟩ := hr
  obtain ⟨q, hq, k⟩ := exists_factor_cyclic_quotient E (sub_mem (mul_mem (mul_mem hs variable_mem_analytic_family) variable_mem_analytic_family)
    (add_mem (mul_mem (sub_mem variable_mem_neg_weight (constant_mem_analytic_family ha)) hw) (mul_mem (constant_mem_analytic_family hc) hr)))
    (by simpa only [map_sub, map_mul, map_add, aevalAeval_C, aevalAeval_Y, aeval_X, aeval_C, sub_eq_zero] using e)
  replace k := congrArg (fun p => aevalAeval f z (derivative (derivative p))) k
  simp only [derivative_mul, map_sub, map_mul, map_add, aevalAeval_C, aevalAeval_Y, aeval_X, aeval_C,
    derivative_X, derivative_C, derivative_one, map_one, map_zero, coordinate_derivative_of_simple_root E] at k
  refine (hA _ (aeval_aeval_mem_subring (derivative_coeff_coeff_mem_subring (derivative_coeff_coeff_mem_subring E.mem)))).antisymm (not_lt.1 fun l => u.not_lt ?_)
  convert v.map_sub_lt (v.map_add_lt (v.map_add_lt (small v hA l hq) (small v hA h4 (add_mem (derivative_coeff_coeff_mem_subring hq) (derivative_coeff_coeff_mem_subring hq))))
    (v.map_add_lt (small v hA h1 (derivative_coeff_coeff_mem_subring (derivative_coeff_coeff_mem_subring hw))) (small v hA h3 (derivative_coeff_coeff_mem_subring (derivative_coeff_coeff_mem_subring hr)))))
    (small v hA h2 (add_mem (mul_mem (derivative_coeff_coeff_mem_subring (derivative_coeff_coeff_mem_subring hs)) variable_mem_analytic_family) (nsmul_mem (derivative_coeff_coeff_mem_subring hs) 4))) using 2
  simp only [map_add, map_mul, map_natCast, aevalAeval_Y, nsmul_eq_mul]
  push_cast
  linear_combination k

end

theorem tangent_finrank_eq_trdeg_of_adjoin_eq_top (hf : Transcendental K f) (d : Derivation K L L) (P : PadicComplexValuation K L) (h1 : P.1 f ≤ 1) (h2 : P.1 z ≤ 1)
    (h : ∀ x, P.1 x ≤ 1 → ∃ s ∈ gen (⊤ : Subring K) {f, z}, P.1 s = 1 ∧ s * x ∈ gen (⊤ : Subring K) {f, z}) :
    P.1 (d f / aevalAeval f z (derivative G)) = P.1 (d P.u) := by
  replace E := monic_plane_model_top E
  have hA : ∀ y ∈ gen (⊤ : Subring K) {f, z}, P.1 y ≤ 1 := (gen_mono_of_span_le (C := P.1.valuationSubring.toSubring)).2
    ⟨fun a _ => valuation_algebra_map_le_one_3 P a, by rintro _ (rfl | rfl); exacts [h1, h2]⟩
  have n := aeval_derivative_ne_zero_1 E hf
  have k := value_direct_sum_ge_log_card (f := f) (z := z) d G
  rw [coordinate_derivative_of_simple_root E, map_zero] at k
  set θ := d f / aevalAeval f z (derivative G)
  have e1 : d f = aevalAeval f z (derivative G) * θ := (mul_div_cancel₀ _ n).symm
  have e2 : d z = -(aevalAeval f z (deriv_coordinate_ratio G) * θ) := mul_left_cancel₀ n (by rw [e1] at k; linear_combination -k)
  have le (y) (hy : y ∈ gen (⊤ : Subring K) {f, z}) : P.1 (d y) ≤ P.1 θ := by
    obtain ⟨p, hp, rfl⟩ := exists_eval_encoding hy
    have : d (aevalAeval f z p) = aevalAeval f z (deriv_coordinate_ratio p * derivative G - derivative p * deriv_coordinate_ratio G) * θ := by
      rw [value_direct_sum_ge_log_card, e1, e2, map_sub, map_mul, map_mul]; ring
    rw [this, map_mul]
    exact mul_le_of_le_one_left' (hA _ (aeval_aeval_mem_subring (mem_family_algebra_iff_coeff.2 fun _ _ => trivial)))
  refine le_antisymm ?_ ?_
  · have t1 := P.from_spec_eval_of_is_affine_open h1
    have t2 := P.from_spec_eval_of_is_affine_open h2
    have t0 : f - algebraMap K L (P.ev f) ≠ 0 := fun e => transcendental_iff_not_mem_range.1 hf ⟨_, (sub_eq_zero.1 e).symm⟩
    rcases le_total (P.1 (z - algebraMap K L (P.ev z))) (P.1 (f - algebraMap K L (P.ev f))) with l | l
    · obtain ⟨s, s1, s2, mul_vec_eq_zero_of_det_ne_zero⟩ := h (_ / _) ((map_div₀ _ _ _).trans_le (div_le_one_of_le₀ l zero_le))
      have := linear_map_bracket_condition d P h1
      rwa [e1, map_mul, valuation_comparison_of_cross_mul E P.1 hA s1 mul_vec_eq_zero_of_det_ne_zero trivial trivial s2 t1 t2 (by field_simp), one_mul] at this
    · have t0 : z - algebraMap K L (P.ev z) ≠ 0 := fun e => t0 (by simpa [e] using l)
      obtain ⟨s, s1, s2, mul_vec_eq_zero_of_det_ne_zero⟩ := h (_ / _) ((map_div₀ _ _ _).trans_le (div_le_one_of_le₀ l zero_le))
      have := linear_map_bracket_condition d P h2
      rwa [e2, Valuation.map_neg, map_mul, residue_eq_of_cross_mul E P.1 hA s1 mul_vec_eq_zero_of_det_ne_zero trivial trivial s2 t1 t2 (by field_simp),
        one_mul] at this
  · obtain ⟨s, s1, s2, mul_vec_eq_zero_of_det_ne_zero⟩ := h P.u (uniformizer_valuation_below_one P).le
    have : s * d P.u = d (s * P.u) - P.u * d s := by simp
    rw [show P.1 (d P.u) = P.1 (s * d P.u) by rw [map_mul, s2, one_mul], this]
    refine P.1.map_sub_le (le _ mul_vec_eq_zero_of_det_ne_zero) ?_
    rw [map_mul]
    exact (mul_le_of_le_one_left' (uniformizer_valuation_below_one P).le).trans (le _ s1)

omit E in
theorem neighborhood_condition_prod {d : Derivation K L L} (hd : d ≠ 0) (P : PadicComplexValuation K L) {y : L} (h : P.1 y < 1) :
    P.valuation_pow_degree_le_of_total_degree_le y = 1 ↔ P.1 (d y) = P.1 (d P.u) := by
  refine ⟨fun e => (valuation_derivative_uniformizer_1 hd P e).2, fun e => ?_⟩
  have l := valuation_div_uniformizer_le_one_of_lt_one P h
  have n : 0 < P.1 (d P.u) := by simpa [zero_lt_iff] using (valuation_derivative_uniformizer_1 hd P P.uniformizer_spec.2.1).1
  obtain ⟨w, rfl⟩ : ∃ w, y = P.u * w := ⟨_, (mul_div_cancel₀ _ (uniformizer_ne_zero_3 P)).symm⟩
  rw [mul_div_cancel_left₀ _ (uniformizer_ne_zero_3 P)] at l
  rcases l.eq_or_lt with l' | l'
  · rw [PadicComplexValuation.valuation_pow_degree_le_of_total_degree_le, map_mul, l', mul_one]; exact P.uniformizer_spec.2.1
  · refine (e.not_lt ?_).elim
    rw [d.leibniz, smul_eq_mul, smul_eq_mul]
    refine P.1.map_add_lt ?_ ?_ <;> rw [map_mul]
    · exact (mul_le_mul_right (linear_map_bracket_condition d P l) _).trans_lt (mul_lt_of_lt_one_left n (uniformizer_valuation_below_one P))
    · exact mul_lt_of_lt_one_left n l'

end w_arith.UniformTestBounds.ValuationExtensions
