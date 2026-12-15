import Mathlib
import P.ValueEqOfRangeEq_M31259
import P.EvaluationFieldCondition_M90011
import P.CubicConstantCoeff_M39309
import P.MarkedLabelAlgebraMap_M69380
import P.MarkedLabelAlgebraMap_M61209
import P.ArithmeticScaleBounds_M27417
import P.ExistsCountableCompatibleExtension_M87864
import P.WeierstrassCoordinateProperty_M03811
import P.WeierstrassCoordinateMatrixCondition_M87380

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace EllipticFunctionArithmetic.G.WeierstrassCoordinates_2

open WeierstrassCurve.Affine residue_matrix_condition_6.WeierstrassPolynomials_1.U

noncomputable section

def IntegralLieBracketBasis (τ : ℂ) (hτ : τ ∈ matrix_point_compatibility) : PeriodPair :=
  residue_matrix_condition_6.WeierstrassPolynomials_1.ZetaPolynomial.period_pair_of_im_div_pos 1 τ (by simpa using (show 0 < τ.im from hτ))

theorem mem_lattice_iff_exists_int_add_mul (τ : ℂ) (hτ : τ ∈ matrix_point_compatibility) (z : ℂ) :
    z ∈ (IntegralLieBracketBasis τ hτ).lattice ↔ ∃ m n : ℤ, (m : ℂ) + (n : ℂ) * τ = z := by
  rw [PeriodPair.mem_lattice]
  show (∃ m n : ℤ, (m : ℂ) * 1 + (n : ℂ) * τ = z) ↔ _
  simp only [mul_one]

theorem integer_period_relation_trivial_2 (τ : ℂ) (hτ : τ ∈ matrix_point_compatibility) (x y : ℤ) (h : (x : ℂ) + (y : ℂ) * τ = 0) :
    x = 0 ∧ y = 0 := by
  have hy : y = 0 := by
    have has_fderiv_at_im_of_has_deriv_at := congrArg Complex.im h
    simp only [Complex.add_im, Complex.intCast_im, Complex.mul_im, Complex.intCast_re,
      zero_mul, zero_add, Complex.zero_im, add_zero] at has_fderiv_at_im_of_has_deriv_at
    have hτ' : 0 < τ.im := hτ
    rcases mul_eq_zero.mp has_fderiv_at_im_of_has_deriv_at with h1 | h1
    · exact_mod_cast h1
    · exact absurd h1 hτ'.ne'
  subst hy
  refine ⟨?_, rfl⟩
  simpa using h

theorem complex_multiple_mem_lattice (L : PeriodPair) (k : ℤ) {z : ℂ} (hz : z ∈ L.lattice) : (k : ℂ) * z ∈ L.lattice := by
  have := L.lattice.smul_mem k hz
  rwa [zsmul_eq_mul] at this

theorem period_point_sub (l : ℂ) (L : PeriodPair) (h : residue_matrix_condition_6.WeierstrassPolynomials_1.eventually_cubic_difference_relation L (residue_matrix_condition_6.exists_adjoin_generator_smul_sq l) = residue_matrix_condition_6.f l) (a b : ℂ)
    (e : period_point L l a = period_point L l b) : a - b ∈ L.lattice := by
  obtain ⟨log_height_add_le_of_finrank_le, exists_det_difference_representation, -⟩ := period_point_uniformization l L h
  rw [← exists_det_difference_representation]
  have := log_height_add_le_of_finrank_le (a - b) b
  rw [sub_add_cancel, e] at this
  exact add_right_cancel (this.symm.trans (zero_add _).symm)

theorem cast_point_zsmul {l m : ℂ} (h : m = l) (P : (residue_matrix_condition_6.MarkedLabel m).toAffine.Point) (k : ℤ) :
    cast (congrArg (fun m : ℂ => (residue_matrix_condition_6.MarkedLabel m).toAffine.Point) h) (k • P) =
      k • cast (congrArg (fun m : ℂ => (residue_matrix_condition_6.MarkedLabel m).toAffine.Point) h) P := by
  subst h
  rfl

theorem weierstrass_map_zsmul (σ : ℂ →+* ℂ) (l : ℂ) (h : σ l = l) (P : (residue_matrix_condition_6.MarkedLabel l).toAffine.Point)
    (k : ℤ) : marked_affine_point_map σ l h (k • P) = k • marked_affine_point_map σ l h P := by
  unfold marked_affine_point_map
  rw [map_zsmul]
  exact cast_point_zsmul h _ k

theorem constant_coeff_pos_of_quadratic (τ : ℂ) (hτ : τ ∈ matrix_point_compatibility) (a b c : ℤ) (ha : 0 < a)
    (hq : (a : ℂ) * τ ^ 2 + (b : ℂ) * τ + (c : ℂ) = 0) : 0 < c := by
  have twisted_real_part_cosine_bound := congrArg Complex.re hq
  have has_fderiv_at_im_of_has_deriv_at := congrArg Complex.im hq
  simp only [Complex.add_re, Complex.mul_re, Complex.intCast_re, Complex.intCast_im, pow_two,
    Complex.add_im, Complex.mul_im, Complex.zero_re, Complex.zero_im] at twisted_real_part_cosine_bound has_fderiv_at_im_of_has_deriv_at
  have hy : 0 < τ.im := hτ
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hb : (b : ℝ) = -2 * a * τ.re := by
    have e : ((b : ℝ) + 2 * a * τ.re) * τ.im = 0 := by linear_combination has_fderiv_at_im_of_has_deriv_at
    rcases mul_eq_zero.mp e with e | e
    · linarith
    · exact absurd e hy.ne'
  rw [hb] at twisted_real_part_cosine_bound
  have hc : (c : ℝ) = a * τ.re ^ 2 + a * τ.im ^ 2 := by linear_combination twisted_real_part_cosine_bound
  have : (0 : ℝ) < c := by
    rw [hc]
    nlinarith [mul_nonneg ha'.le (sq_nonneg τ.re), mul_pos ha' (mul_pos hy hy)]
  exact_mod_cast this

theorem dvd_of_dvd_mul_of_primitive (a n b c : ℤ) (ha : a ≠ 0) (hp : ∀ e : ℤ, e ∣ a → e ∣ b → e ∣ c → IsUnit e)
    (hb : a ∣ n * b) (hc : a ∣ n * c) : a ∣ n := by
  obtain ⟨g, a', n', hg, hcop, rfl, rfl⟩ := Int.exists_gcd_one' (Int.gcd_pos_of_ne_zero_left n ha)
  have hg0 : (g : ℤ) ≠ 0 := by exact_mod_cast hg.ne'
  have co_mul_vec_eq_map_of_real_mul_vec : IsCoprime a' n' := Int.isCoprime_iff_gcd_eq_one.mpr hcop
  have hb' : a' ∣ n' * b := by
    have : a' * g ∣ (n' * b) * g := by rw [show n' * g * b = n' * b * g by ring] at hb; exact hb
    exact (mul_dvd_mul_iff_right hg0).mp this
  have hc' : a' ∣ n' * c := by
    have : a' * g ∣ (n' * c) * g := by rw [show n' * g * c = n' * c * g by ring] at hc; exact hc
    exact (mul_dvd_mul_iff_right hg0).mp this
  have hu := hp a' (dvd_mul_right a' g) (co_mul_vec_eq_map_of_real_mul_vec.dvd_of_dvd_mul_left hb')
    (co_mul_vec_eq_map_of_real_mul_vec.dvd_of_dvd_mul_left hc')
  rcases Int.isUnit_iff.mp hu with h1 | h1
  · subst h1
    exact ⟨n', by ring⟩
  · subst h1
    exact ⟨-n', by ring⟩

section Core

variable (τ : ℂ) (hτ : τ ∈ matrix_point_compatibility) (s : ℂ) (hs : s ≠ 0) (a b c : ℤ)

theorem dvd_of_scaled_lattice_mem (ha : 0 < a) (t : ℤ) (h : (t : ℂ) * (s / a) ∈ (scale_period_pair (IntegralLieBracketBasis τ hτ) s hs).lattice) :
    a ∣ t := by
  rw [mem_scaled_lattice_iff_inv_mul_mem_1, mem_lattice_iff_exists_int_add_mul] at h
  obtain ⟨m, n, e⟩ := h
  have ha0 : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have e' : ((a * m - t : ℤ) : ℂ) + ((a * n : ℤ) : ℂ) * τ = 0 := by
    have : s⁻¹ * ((t : ℂ) * (s / a)) = (t : ℂ) / a := by field_simp
    rw [this] at e
    push_cast
    field_simp at e
    linear_combination e
  obtain ⟨h1, -⟩ := integer_period_relation_trivial_2 τ hτ _ _ e'
  exact ⟨m, by linarith⟩

theorem scaled_period_lattice_condition (ha : 0 < a) (hp : ∀ e : ℤ, e ∣ a → e ∣ b → e ∣ c → IsUnit e)
    (hq : (a : ℂ) * τ ^ 2 + (b : ℂ) * τ + (c : ℂ) = 0) (z : ℂ)
    (h1 : (a : ℂ) * z ∈ (scale_period_pair (IntegralLieBracketBasis τ hτ) s hs).lattice)
    (h2 : ((a : ℂ) * τ) * z ∈ (scale_period_pair (IntegralLieBracketBasis τ hτ) s hs).lattice) :
    ∃ k : ℤ, z - (k : ℂ) * (s / a) ∈ (scale_period_pair (IntegralLieBracketBasis τ hτ) s hs).lattice := by
  rw [mem_scaled_lattice_iff_inv_mul_mem_1, mem_lattice_iff_exists_int_add_mul] at h1 h2
  obtain ⟨m, n, hmn⟩ := h1
  obtain ⟨dot_product_singleton_words, power_growth_estimate_of_le_pow, h_le_7304⟩ := h2
  have ha0 : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have e : ((a * dot_product_singleton_words + n * c : ℤ) : ℂ) + ((a * power_growth_estimate_of_le_pow - a * m + n * b : ℤ) : ℂ) * τ = 0 := by
    push_cast
    linear_combination (a : ℂ) * h_le_7304 - (a : ℂ) * τ * hmn + (n : ℂ) * hq
  obtain ⟨e1, e2⟩ := integer_period_relation_trivial_2 τ hτ _ _ e
  have hd : a ∣ n := dvd_of_dvd_mul_of_primitive a n b c ha.ne' hp ⟨m - power_growth_estimate_of_le_pow, by linarith⟩ ⟨-dot_product_singleton_words, by linarith⟩
  obtain ⟨n', rfl⟩ := hd
  refine ⟨m, ?_⟩
  rw [mem_scaled_lattice_iff_inv_mul_mem_1, mem_lattice_iff_exists_int_add_mul]
  refine ⟨0, n', ?_⟩
  push_cast at hmn ⊢
  have hss : s⁻¹ * s = 1 := inv_mul_cancel₀ hs
  have idempotent_1 : (a : ℂ) * (a : ℂ)⁻¹ = 1 := mul_inv_cancel₀ ha0
  rw [div_eq_mul_inv]
  linear_combination (a : ℂ)⁻¹ * hmn + ((m : ℂ) * (a : ℂ)⁻¹) * hss + (s⁻¹ * z - (n' : ℂ) * τ) * idempotent_1

end Core

theorem lattice_eq_of_congruent_generators (L M M'' : PeriodPair) (u triple_sub_one_mul_eq_zero : ℂ) (hM : period_pair_compatibility_1 L M u) (h_loc_9784 : period_pair_compatibility_1 L M'' triple_sub_one_mul_eq_zero)
    (com_109 x0 : ℤ) (h1 : triple_sub_one_mul_eq_zero - (com_109 : ℂ) * u ∈ L.lattice) (h2 : u - (x0 : ℂ) * triple_sub_one_mul_eq_zero ∈ L.lattice) :
    M''.lattice = M.lattice := by
  ext z
  rw [h_loc_9784 z, hM z]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k * com_109, ?_⟩
    have e : z - ((k * com_109 : ℤ) : ℂ) * u = (z - (k : ℂ) * triple_sub_one_mul_eq_zero) + (k : ℂ) * (triple_sub_one_mul_eq_zero - (com_109 : ℂ) * u) := by
      push_cast
      ring
    rw [e]
    exact add_mem hk (complex_multiple_mem_lattice L k h1)
  · rintro ⟨k, hk⟩
    refine ⟨k * x0, ?_⟩
    have e : z - ((k * x0 : ℤ) : ℂ) * triple_sub_one_mul_eq_zero = (z - (k : ℂ) * u) + (k : ℂ) * (u - (x0 : ℂ) * triple_sub_one_mul_eq_zero) := by
      push_cast
      ring
    rw [e]
    exact add_mem hk (complex_multiple_mem_lattice L k h2)

theorem lattice_relation_of_multiple_mem (L : PeriodPair) (u triple_sub_one_mul_eq_zero : ℂ) (a com_109 : ℤ) (ha : 0 < a)
    (matrix_comparison_of_local_data : triple_sub_one_mul_eq_zero - (com_109 : ℂ) * u ∈ L.lattice) (hau : (a : ℂ) * u ∈ L.lattice)
    (hinj : ∀ t : ℤ, (t : ℂ) * triple_sub_one_mul_eq_zero ∈ L.lattice → (t : ℂ) * u ∈ L.lattice)
    (h_loc_11950 : ∀ t : ℤ, (t : ℂ) * u ∈ L.lattice → a ∣ t) :
    ∃ x0 : ℤ, u - (x0 : ℂ) * triple_sub_one_mul_eq_zero ∈ L.lattice := by
  obtain ⟨g, k', a', hg, hcop, hk, ha'⟩ :=
    Int.exists_gcd_one' (Int.gcd_pos_of_ne_zero_right com_109 ha.ne')
  have hg0 : (g : ℤ) ≠ 0 := by exact_mod_cast hg.ne'
  have h_lt_1251 : a' ≠ 0 := by
    rintro rfl
    simp at ha'
    omega
  have h3 : (a' : ℂ) * triple_sub_one_mul_eq_zero ∈ L.lattice := by
    have e : (a' : ℂ) * triple_sub_one_mul_eq_zero = (a' : ℂ) * (triple_sub_one_mul_eq_zero - (com_109 : ℂ) * u) + (k' : ℂ) * ((a : ℂ) * u) := by
      rw [hk, ha']
      push_cast
      ring
    rw [e]
    exact add_mem (complex_multiple_mem_lattice L a' matrix_comparison_of_local_data) (complex_multiple_mem_lattice L k' hau)
  have hd := h_loc_11950 a' (hinj a' h3)
  have hg1 : (g : ℤ) = 1 := by
    rw [ha'] at hd
    have : a' * (g : ℤ) ∣ a' * 1 := by simpa using hd
    have h1 : (g : ℤ) ∣ 1 := (mul_dvd_mul_iff_left h_lt_1251).mp this
    have h2 : (0 : ℤ) < g := by exact_mod_cast hg
    exact Int.eq_one_of_dvd_one h2.le h1
  rw [hg1, mul_one] at hk ha'
  subst hk
  subst ha'
  obtain ⟨x, y, hxy⟩ := Int.isCoprime_iff_gcd_eq_one.mpr hcop
  refine ⟨x, ?_⟩
  have e : u - (x : ℂ) * triple_sub_one_mul_eq_zero = (-(x : ℂ)) * (triple_sub_one_mul_eq_zero - (com_109 : ℂ) * u) + (y : ℂ) * ((a : ℂ) * u) := by
    have : (x : ℂ) * com_109 + (y : ℂ) * a = 1 := by exact_mod_cast hxy
    linear_combination (-u) * this
  rw [e]
  have := complex_multiple_mem_lattice L (-x) matrix_comparison_of_local_data
  push_cast at this
  exact add_mem this (complex_multiple_mem_lattice L y hau)

end

end EllipticFunctionArithmetic.G.WeierstrassCoordinates_2

namespace EllipticFunctionArithmetic.G.WeierstrassCoordinates_2

open WeierstrassCurve.Affine residue_matrix_condition_6.WeierstrassPolynomials_1.U

noncomputable section

theorem intermediate_field_integer_condition_4 : weierstrass_integral_model := by
  intro F hF τ a b c hτ ha hp hq h_loc_3099
  obtain ⟨l, hlo_200, level_ne_one, hjl, constraint_indicator_product, h_arg_6158, h_ne_2, dimension_eq, h_loc_18111⟩ := intermediate_field_integer_bound_2 F hF (complex_differential_factor τ) h_loc_3099
  set r : ℂ := 2 * (a : ℂ) * τ + b with hr
  have rea_104 : r ^ 2 = ((b ^ 2 - 4 * a * c : ℤ) : ℂ) := by
    rw [hr]
    push_cast
    linear_combination (4 * (a : ℂ)) * hq
  have h_mem_727 : r ^ 2 ∈ constraint_indicator_product := by
    rw [rea_104]
    exact intCast_mem constraint_indicator_product _
  obtain ⟨joint_observable_filtration, h_loc_22585, h_arg_7371, dimension_eq_1, h_le_3676⟩ := weierstrass_coordinate_property constraint_indicator_product dimension_eq r h_mem_727
  have h_loc_23750 : (a : ℂ) * τ ∈ joint_observable_filtration := by
    have e : (a : ℂ) * τ = (r - (b : ℂ)) * ((2 : ℤ) : ℂ)⁻¹ := by
      rw [hr]
      push_cast
      ring
    rw [e]
    exact mul_mem (sub_mem h_arg_7371 (intCast_mem joint_observable_filtration b)) (inv_mem (intCast_mem joint_observable_filtration 2))
  have h_mem_1628 : l ∈ joint_observable_filtration := h_loc_22585 h_ne_2
  obtain ⟨h_loc_19327, -, h_arg_5478⟩ := residue_matrix_condition_6.WeierstrassPolynomials_1.weierstrass_zeta_criterion l hlo_200 level_ne_one
  obtain ⟨hJ1, hJ2, complex_real_data⟩ := EllipticFunctionArithmetic.J.elliptic_derivative_bound_1.2.1
  have h_loc_5157 : EllipticFunctionArithmetic.P.minimal_polynomial_matrix_identity (IntegralLieBracketBasis τ hτ) = EllipticFunctionArithmetic.P.minimal_polynomial_matrix_identity h_loc_19327 := by
    rw [hJ2 h_loc_19327 l h_arg_5478, hjl, hJ1 (IntegralLieBracketBasis τ hτ) (by show 0 < (τ / 1).im; simpa using (show 0 < τ.im from hτ))]
    show complex_differential_factor (τ / 1) = complex_differential_factor τ
    rw [div_one]
  obtain ⟨s, hs, hsL⟩ := complex_real_data _ _ h_loc_5157
  set L := scale_period_pair (IntegralLieBracketBasis τ hτ) s hs with hL
  have h_loc_22181 : L.lattice = h_loc_19327.lattice := by
    ext z
    rw [mem_scaled_lattice_iff_inv_mul_mem_1]
    constructor
    · intro h
      have : z ∈ (h_loc_19327.lattice : Set ℂ) := by
        rw [hsL]
        exact ⟨s⁻¹ * z, h, mul_inv_cancel_left₀ hs z⟩
      exact this
    · intro h
      have h' : z ∈ (h_loc_19327.lattice : Set ℂ) := h
      rw [hsL] at h'
      obtain ⟨y, hy, rfl⟩ := h'
      show s⁻¹ * (s * y) ∈ (IntegralLieBracketBasis τ hτ).lattice
      rwa [inv_mul_cancel_left₀ hs]
  have h_loc_2947 : residue_matrix_condition_6.WeierstrassPolynomials_1.eventually_cubic_difference_relation L (residue_matrix_condition_6.exists_adjoin_generator_smul_sq l) = residue_matrix_condition_6.f l := by
    obtain ⟨e2, spe_100⟩ := value_eq_of_range_eq L h_loc_19327 h_loc_22181
    unfold residue_matrix_condition_6.WeierstrassPolynomials_1.eventually_cubic_difference_relation
    rw [e2, spe_100]
    exact h_arg_5478
  set β : ℂ := (a : ℂ) * τ with hβ
  have h_le_4907 : 0 < τ.im := hτ
  have h_mem_2279 : β ∈ matrix_point_compatibility := by
    show 0 < ((a : ℂ) * τ).im
    have : ((a : ℂ) * τ).im = (a : ℝ) * τ.im := by simp
    rw [this]
    exact mul_pos (by exact_mod_cast ha) h_le_4907
  have h_ne_zero_1056 : β ≠ 0 := by
    intro h0
    have : β.im = 0 := by rw [h0]; simp
    exact absurd this (ne_of_gt h_mem_2279)
  have hc := constant_coeff_pos_of_quadratic τ hτ a b c ha hq
  set g : Matrix (Fin 2) (Fin 2) ℤ := !![0, a; -c, -b] with hg
  have h_loc_5630 : EllipticFunctionArithmetic.J.satisfies_hypersurface_equations g := by
    intro d hd
    have hei_103 := hd 0 1
    have hlo_156 := hd 1 0
    have h_loc_5274 := hd 1 1
    simp [hg] at hei_103 hlo_156 h_loc_5274
    exact hp d hei_103 h_loc_5274 hlo_156
  have h_lt_1143 : 0 < g.det := by
    rw [hg, Matrix.det_fin_two_of]
    nlinarith
  have hb1 : β * L.ω₁ = (g 0 0 : ℂ) * L.ω₁ + (g 0 1 : ℂ) * L.ω₂ := by
    show (a : ℂ) * τ * (s * 1) = ((0 : ℤ) : ℂ) * (s * 1) + (a : ℂ) * (s * τ)
    push_cast
    ring
  have hb2 : β * L.ω₂ = (g 1 0 : ℂ) * L.ω₁ + (g 1 1 : ℂ) * L.ω₂ := by
    show (a : ℂ) * τ * (s * τ) = ((-c : ℤ) : ℂ) * (s * 1) + ((-b : ℤ) : ℂ) * (s * τ)
    push_cast
    linear_combination s * hq
  obtain ⟨w, hw⟩ := weierstrass_coordinate_matrix_condition L β g h_loc_5630 h_lt_1143 hb1 hb2
  have h_loc_21710 : ∀ z ∈ L.lattice, β * z ∈ L.lattice := fun z hz => (hw z).2 ⟨0, by simpa using hz⟩
  have h_mem_1424 : β * w ∈ L.lattice := (hw w).2 ⟨1, by simp⟩
  have hcyc := period_field_of_weierstrass_condition analytic_weierstrass_field_criterion joint_observable_filtration l β h_mem_1628 h_loc_23750 h_ne_zero_1056 L h_loc_2947 h_loc_21710 w hw
  set u : ℂ := s / a with hu
  have ha0 : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  set N : ℕ := a.toNat with hN
  have h_loc_24857 : (N : ℂ) = (a : ℂ) := by
    have : ((N : ℕ) : ℤ) = a := Int.toNat_of_nonneg ha.le
    exact_mod_cast congrArg (fun z : ℤ => (z : ℂ)) this
  have lie_103 : 0 < N := by omega
  have hau : (a : ℂ) * u ∈ L.lattice := by
    have e : (a : ℂ) * u = L.ω₁ := by
      show (a : ℂ) * (s / a) = s * 1
      field_simp
    rw [e]
    exact L.ω₁_mem_lattice
  have h_le_634 : (N : ℂ) * u ∈ L.lattice := by rw [h_loc_24857]; exact hau
  have h_mem_1330 : β * u ∈ L.lattice := by
    have e : β * u = L.ω₂ := by
      show (a : ℂ) * τ * (s / a) = s * τ
      field_simp
    rw [e]
    exact L.ω₂_mem_lattice
  obtain ⟨M, hM⟩ := residue_matrix_condition_6.WeierstrassPolynomials_1.WeierstrassPolynomial_3.exists_period_pair_adjoin_1 L u N lie_103 h_le_634
  have hfix : ∀ σ : ℂ →+* ℂ, (∀ z ∈ joint_observable_filtration, σ z = z) → σ (EllipticFunctionArithmetic.P.minimal_polynomial_matrix_identity M) = EllipticFunctionArithmetic.P.minimal_polynomial_matrix_identity M := by
    intro σ h_loc_48
    have h_loc_16296 : σ l = l := h_loc_48 l h_mem_1628
    have h_loc_7642 : residue_matrix_condition_6.WeierstrassPolynomials_1.eventually_cubic_difference_relation L (residue_matrix_condition_6.exists_adjoin_generator_smul_sq (σ l)) = residue_matrix_condition_6.f (σ l) := by rw [h_loc_16296]; exact h_loc_2947
    obtain ⟨log_height_add_le_of_finrank_le, exists_det_difference_representation, -⟩ := period_point_uniformization l L h_loc_2947
    obtain ⟨-, h_loc_19213, h_surj_27⟩ := period_point_uniformization (σ l) L h_loc_7642
    obtain ⟨triple_sub_one_mul_eq_zero, hu3⟩ := h_surj_27 (map_of_real_mul σ l (period_point L l u))
    have h_loc_19392 : marked_affine_point_map σ l h_loc_16296 (period_point L l u) = period_point L l triple_sub_one_mul_eq_zero := period_point_transport σ l h_loc_16296 L _ triple_sub_one_mul_eq_zero hu3.symm
    obtain ⟨j, hj⟩ := (hw u).1 h_mem_1330
    have h_integrable_36 : period_point L l u = j • period_point L l w := by
      have e : u = (j : ℂ) * w + (u - (j : ℂ) * w) := by ring
      rw [e, log_height_add_le_of_finrank_le, period_point_int_mul l L h_loc_2947, (exists_det_difference_representation _).2 hj, add_zero]
    obtain ⟨i, hi⟩ := AddSubgroup.mem_zmultiples_iff.mp (hcyc σ h_loc_48)
    have h_loc_3777 : period_point L l triple_sub_one_mul_eq_zero = period_point L l (((j * i : ℤ) : ℂ) * w) := by
      rw [← h_loc_19392, h_integrable_36, weierstrass_map_zsmul, ← hi, smul_smul]
      exact (period_point_int_mul l L h_loc_2947 (j * i) w).symm
    have h_loc_8347 := period_point_sub l L h_loc_2947 _ _ h_loc_3777
    have h_mem_199 : β * triple_sub_one_mul_eq_zero ∈ L.lattice := by
      have e : β * triple_sub_one_mul_eq_zero = β * (triple_sub_one_mul_eq_zero - ((j * i : ℤ) : ℂ) * w) + ((j * i : ℤ) : ℂ) * (β * w) := by ring
      rw [e]
      exact add_mem (h_loc_21710 _ h_loc_8347) (complex_multiple_mem_lattice L _ h_mem_1424)
    have h_loc_13902 : (N : ℂ) * triple_sub_one_mul_eq_zero ∈ L.lattice := by
      rw [← h_loc_19213, mul_mem_lattice_iff_smul_eq_zero (σ l) L h_loc_7642 N triple_sub_one_mul_eq_zero, hu3, ← map_nsmul, ← mul_mem_lattice_iff_smul_eq_zero l L h_loc_2947 N u,
        (exists_det_difference_representation _).2 h_le_634, map_zero]
    have h_loc_167 : (a : ℂ) * triple_sub_one_mul_eq_zero ∈ L.lattice := by rw [← h_loc_24857]; exact h_loc_13902
    obtain ⟨com_109, matrix_comparison_of_local_data⟩ := scaled_period_lattice_condition τ hτ s hs a b c ha hp hq triple_sub_one_mul_eq_zero h_loc_167 h_mem_199
    have hinj : ∀ t : ℤ, (t : ℂ) * triple_sub_one_mul_eq_zero ∈ L.lattice → (t : ℂ) * u ∈ L.lattice := by
      intro t ht
      rw [← exists_det_difference_representation]
      apply map_of_real_mul_injective σ l
      rw [map_zero, period_point_int_mul l L h_loc_2947 t u, map_zsmul, ← hu3, ← period_point_int_mul (σ l) L h_loc_7642,
        (h_loc_19213 _).2 ht]
    have h_loc_11950 : ∀ t : ℤ, (t : ℂ) * u ∈ L.lattice → a ∣ t := fun t ht => dvd_of_scaled_lattice_mem τ hτ s hs a ha t ht
    obtain ⟨x0, hx0⟩ := lattice_relation_of_multiple_mem L u triple_sub_one_mul_eq_zero a com_109 ha matrix_comparison_of_local_data hau hinj h_loc_11950
    obtain ⟨M'', h_loc_9784⟩ := residue_matrix_condition_6.WeierstrassPolynomials_1.WeierstrassPolynomial_3.exists_period_pair_adjoin_1 L triple_sub_one_mul_eq_zero N lie_103 h_loc_13902
    obtain ⟨e2, spe_100⟩ := analytic_weierstrass_field_criterion σ l L L h_loc_2947 h_loc_7642 u N lie_103 h_le_634 M hM triple_sub_one_mul_eq_zero hu3 M'' h_loc_9784
    have h_loc_3002 := lattice_eq_of_congruent_generators L M M'' u triple_sub_one_mul_eq_zero hM h_loc_9784 com_109 x0 matrix_comparison_of_local_data hx0
    obtain ⟨f2, map_ring_bifiltration_exp_mul_exp⟩ := value_eq_of_range_eq M'' M h_loc_3002
    have h2' : σ M.g₂ = M.g₂ := by rw [← e2, f2]
    have h_loc_24669 : σ M.g₃ = M.g₃ := by rw [← spe_100, map_ring_bifiltration_exp_mul_exp]
    unfold EllipticFunctionArithmetic.P.minimal_polynomial_matrix_identity
    simp [map_div₀, h2', h_loc_24669, map_ofNat]
  have h_loc_12511 : EllipticFunctionArithmetic.P.minimal_polynomial_matrix_identity M = complex_differential_factor ((a : ℂ) * τ) := by
    have hsa : s / a ≠ 0 := div_ne_zero hs ha0
    set M0 := scale_period_pair (IntegralLieBracketBasis β h_mem_2279) (s / a) hsa with first_period_eq
    have h_loc_20013 : M.lattice = M0.lattice := by
      ext z
      rw [hM z, mem_scaled_lattice_iff_inv_mul_mem_1, mem_lattice_iff_exists_int_add_mul]
      constructor
      · rintro ⟨k, hk⟩
        rw [mem_scaled_lattice_iff_inv_mul_mem_1, mem_lattice_iff_exists_int_add_mul] at hk
        obtain ⟨m, n, e⟩ := hk
        refine ⟨k + a * m, n, ?_⟩
        have hss : s⁻¹ * s = 1 := inv_mul_cancel₀ hs
        have idempotent_1 : (a : ℂ) * (a : ℂ)⁻¹ = 1 := mul_inv_cancel₀ ha0
        rw [hu, div_eq_mul_inv] at e
        rw [inv_div, div_eq_mul_inv, hβ]
        push_cast
        linear_combination (a : ℂ) * e + (-(k : ℂ) * ((a : ℂ) * (a : ℂ)⁻¹)) * hss + (-(k : ℂ)) * idempotent_1
      · rintro ⟨m, n, e⟩
        refine ⟨m, ?_⟩
        rw [mem_scaled_lattice_iff_inv_mul_mem_1, mem_lattice_iff_exists_int_add_mul]
        refine ⟨0, n, ?_⟩
        have hss : s⁻¹ * s = 1 := inv_mul_cancel₀ hs
        have idempotent_1 : (a : ℂ) * (a : ℂ)⁻¹ = 1 := mul_inv_cancel₀ ha0
        rw [inv_div, div_eq_mul_inv, hβ] at e
        rw [hu, div_eq_mul_inv]
        push_cast
        linear_combination (a : ℂ)⁻¹ * e + ((m : ℂ) * (a : ℂ)⁻¹) * hss + (s⁻¹ * z - (n : ℂ) * τ) * idempotent_1
    have log_height_rat_cast_le_1 : M0.ω₂ / M0.ω₁ = (a : ℂ) * τ := by
      show s / a * β / (s / a * 1) = (a : ℂ) * τ
      rw [hβ]
      field_simp
    obtain ⟨f2, map_ring_bifiltration_exp_mul_exp⟩ := value_eq_of_range_eq M M0 h_loc_20013
    have : EllipticFunctionArithmetic.P.minimal_polynomial_matrix_identity M = EllipticFunctionArithmetic.P.minimal_polynomial_matrix_identity M0 := by
      unfold EllipticFunctionArithmetic.P.minimal_polynomial_matrix_identity
      rw [f2, map_ring_bifiltration_exp_mul_exp]
    rw [this, hJ1 M0 (by rw [log_height_rat_cast_le_1]; exact h_mem_2279), log_height_rat_cast_le_1]
  have h_loc_9981 : IsAlgebraic ℚ l := by
    have h1 : IsAlgebraic ℚ (⟨l, h_ne_2⟩ : constraint_indicator_product) := Algebra.IsAlgebraic.isAlgebraic _
    exact (IntermediateField.isAlgebraic_iff).mp h1
  obtain ⟨congruence_polynomial_substitution, h_arg_10379⟩ := general_linear_property_holds l L h_loc_9981 h_loc_2947 u N lie_103 h_le_634 M hM
  have h_loc_22308 : IsAlgebraic ℚ (EllipticFunctionArithmetic.P.minimal_polynomial_matrix_identity M) := by
    rw [← mem_algebraicClosure_iff] at congruence_polynomial_substitution h_arg_10379 ⊢
    unfold EllipticFunctionArithmetic.P.minimal_polynomial_matrix_identity
    refine div_mem (mul_mem ?_ (pow_mem congruence_polynomial_substitution 3)) (sub_mem (pow_mem congruence_polynomial_substitution 3) (mul_mem ?_ (pow_mem h_arg_10379 2)))
    · have := natCast_mem (algebraicClosure ℚ ℂ) 1728
      simp
    · have := natCast_mem (algebraicClosure ℚ ℂ) 27
      simp
  have h_loc_14272 : IsAlgebraic joint_observable_filtration (EllipticFunctionArithmetic.P.minimal_polynomial_matrix_identity M) := h_loc_22308.tower_top joint_observable_filtration
  obtain ⟨y, hy⟩ := EllipticFunctionArithmetic.C.elliptic_period_function_space_1.2 joint_observable_filtration (EllipticFunctionArithmetic.P.minimal_polynomial_matrix_identity M) h_loc_14272
    (fun σ' => hfix σ'.toRingHom (fun z hz => σ'.commutes ⟨z, hz⟩))
  refine ⟨joint_observable_filtration, le_trans h_arg_6158 h_loc_22585, dimension_eq_1, by omega, ?_, r, h_arg_7371, rea_104⟩
  rw [← h_loc_12511, ← hy]
  exact y.2

end

end EllipticFunctionArithmetic.G.WeierstrassCoordinates_2

namespace EllipticFunctionArithmetic.G

theorem weierstrass_intermediate_field_principle : weierstrass_integral_model := WeierstrassCoordinates_2.intermediate_field_integer_condition_4

end EllipticFunctionArithmetic.G
