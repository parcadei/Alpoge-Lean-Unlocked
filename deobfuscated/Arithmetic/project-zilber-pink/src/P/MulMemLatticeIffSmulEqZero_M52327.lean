import Mathlib
import P.CubicConstantCoeff_M39309
import P.DetDenNeZero_M11879
import P.ArithmeticScaleBounds_M27417
import P.ExistsPeriodPairAdjoin_M96322
import P.WeierstrassDedekindValuationCondition_M52144
import P.InterpolationBoundOfHeight_M36872
import P.WeierstrassMapAdditive_M72305

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace EllipticFunctionArithmetic.G.WeierstrassExtensions

open Polynomial WeierstrassCurve.Affine

noncomputable section

theorem legendre_j_formula (l : ℂ) : (residue_matrix_condition_6.MarkedLabel l).c₄ ^ 3 / (residue_matrix_condition_6.MarkedLabel l).Δ =
    256 * (l ^ 2 - l + 1) ^ 3 / (l ^ 2 * (l - 1) ^ 2) := by
  have h4 : (residue_matrix_condition_6.MarkedLabel l).c₄ = 16 * (l ^ 2 - l + 1) := by
    simp only [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄, residue_matrix_condition_6.MarkedLabel, residue_matrix_condition_6.exists_adjoin_generator_smul_sq]
    ring
  have hD : (residue_matrix_condition_6.MarkedLabel l).Δ = 16 * (l ^ 2 * (l - 1) ^ 2) := by
    simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
      WeierstrassCurve.b₈, residue_matrix_condition_6.MarkedLabel, residue_matrix_condition_6.exists_adjoin_generator_smul_sq]
    ring
  rw [h4, hD, mul_pow, show (16 : ℂ) ^ 3 = 16 * 256 by norm_num, mul_assoc,
    mul_div_mul_left _ _ (by norm_num : (16 : ℂ) ≠ 0)]

theorem exists_curve_variable_change (x : ℂ) : ∃ l : ℂ, l ≠ 0 ∧ l ≠ 1 ∧ (residue_matrix_condition_6.MarkedLabel l).c₄ ^ 3 / (residue_matrix_condition_6.MarkedLabel l).Δ = x := by
  have exists_weighted_homogeneous_monic_relation : (256 * (X ^ 2 - X + 1) ^ 3 - C x * X ^ 2 * (X - 1) ^ 2 : ℂ[X]).degree = 6 := by
    compute_degree!
  obtain ⟨l, hl⟩ := IsAlgClosed.exists_root
    (256 * (X ^ 2 - X + 1) ^ 3 - C x * X ^ 2 * (X - 1) ^ 2 : ℂ[X]) (by rw [exists_weighted_homogeneous_monic_relation]; decide)
  have he : 256 * (l ^ 2 - l + 1) ^ 3 = x * (l ^ 2 * (l - 1) ^ 2) := by
    have := hl.eq_zero
    simp at this
    linear_combination this
  have hlo_200 : l ≠ 0 := by
    rintro rfl
    norm_num at he
  have level_ne_one : l ≠ 1 := by
    rintro rfl
    norm_num at he
  refine ⟨l, hlo_200, level_ne_one, ?_⟩
  rw [legendre_j_formula, he, mul_div_assoc, div_self (mul_ne_zero (pow_ne_zero _ hlo_200)
    (pow_ne_zero _ (sub_ne_zero.mpr level_ne_one))), mul_one]

theorem marked_curve_j_formula (σ : ℂ →+* ℂ) (l : ℂ) :
    (residue_matrix_condition_6.MarkedLabel (σ l)).c₄ ^ 3 / (residue_matrix_condition_6.MarkedLabel (σ l)).Δ = σ ((residue_matrix_condition_6.MarkedLabel l).c₄ ^ 3 / (residue_matrix_condition_6.MarkedLabel l).Δ) := by
  rw [legendre_j_formula, legendre_j_formula]
  simp [map_div₀, map_mul, map_pow, map_sub, map_add, map_one, map_ofNat]

theorem conjugate_lattice_invariant (σ : ℂ →+* ℂ) (L' L'' : PeriodPair) (h2 : L''.g₂ = σ L'.g₂)
    (h3 : L''.g₃ = σ L'.g₃) : EllipticFunctionArithmetic.P.minimal_polynomial_matrix_identity L'' = σ (EllipticFunctionArithmetic.P.minimal_polynomial_matrix_identity L') := by
  unfold EllipticFunctionArithmetic.P.minimal_polynomial_matrix_identity
  rw [h2, h3]
  simp [map_div₀, map_mul, map_pow, map_sub, map_ofNat]

theorem period_identity_of_lattice_eq (L L' : PeriodPair) (h : L.lattice = L'.lattice) : EllipticFunctionArithmetic.P.minimal_polynomial_matrix_identity L = EllipticFunctionArithmetic.P.minimal_polynomial_matrix_identity L' := by
  obtain ⟨a, b⟩ := EllipticFunctionArithmetic.J.WeierstrassAnalysis.value_eq_of_range_eq L L' h
  unfold EllipticFunctionArithmetic.P.minimal_polynomial_matrix_identity
  rw [a, b]

theorem period_factor_eq_ratio_factor (a b : ℂ) (h : 0 < (b / a).im) :
    EllipticFunctionArithmetic.P.minimal_polynomial_matrix_identity (residue_matrix_condition_6.WeierstrassPolynomials_1.ZetaPolynomial.period_pair_of_im_div_pos a b h) = complex_differential_factor (b / a) :=
  EllipticFunctionArithmetic.J.elliptic_analytic_property.1 _ h

theorem mul_mem_lattice_iff_smul_eq_zero (l : ℂ) (L : PeriodPair) (hc : residue_matrix_condition_6.WeierstrassPolynomials_1.eventually_cubic_difference_relation L (residue_matrix_condition_6.exists_adjoin_generator_smul_sq l) = residue_matrix_condition_6.f l) (z : ℂ)
    (k : ℕ) : (k : ℂ) * z ∈ L.lattice ↔ k • period_point L l z = 0 := by
  obtain ⟨log_height_add_le_of_finrank_le, exists_det_difference_representation, -⟩ := residue_matrix_condition_6.WeierstrassPolynomials_1.WeierstrassPolynomials_2.weierstrass_map_additive l L hc
  have e : period_point L l ((k : ℂ) * z) = k • period_point L l z := by
    have := map_nsmul (residue_matrix_condition_6.WeierstrassPolynomials_1.WeierstrassPolynomials_2.marked_curve_uniformization l L log_height_add_le_of_finrank_le) k z
    rw [nsmul_eq_mul] at this
    exact this
  rw [← e]
  exact (exists_det_difference_representation _).symm

theorem first_period_ne_zero_of_im_div_pos (L : PeriodPair) (h : 0 < (L.ω₂ / L.ω₁).im) : L.ω₁ ≠ 0 := by
  intro h0
  rw [h0, div_zero, Complex.zero_im] at h
  exact lt_irrefl _ h

theorem lattice_ratio_extension_estimate (l : ℂ) (iterated_ratio_closure L'' : PeriodPair) (hc : residue_matrix_condition_6.WeierstrassPolynomials_1.eventually_cubic_difference_relation iterated_ratio_closure (residue_matrix_condition_6.exists_adjoin_generator_smul_sq l) = residue_matrix_condition_6.f l)
    (h_loc_10644 : residue_matrix_condition_6.WeierstrassPolynomials_1.Med_100 iterated_ratio_closure) (w : ℂ) (hA : period_pair_compatibility_1 iterated_ratio_closure L'' w) (N : ℕ) (hN : 0 < N)
    (h_le_1960 : (N : ℂ) * w ∈ iterated_ratio_closure.lattice) (stable_subspace_of_commuting_span : ∀ k : ℕ, 0 < k → (k : ℂ) * w ∈ iterated_ratio_closure.lattice → N ≤ k) :
    complex_polynomial_relation N (EllipticFunctionArithmetic.P.minimal_polynomial_matrix_identity iterated_ratio_closure) (EllipticFunctionArithmetic.P.minimal_polynomial_matrix_identity L'') := by
  obtain ⟨P, hP, h_loc_7282⟩ := residue_matrix_condition_6.WeierstrassPolynomials_1.weierstrass_zeta_formula L''
  have hsub : iterated_ratio_closure.lattice ≤ P.lattice := by
    rw [hP]
    intro z hz
    exact (hA z).2 ⟨0, by simpa using hz⟩
  obtain ⟨m0, n0, e0⟩ := PeriodPair.mem_lattice.mp (hsub (PeriodPair.mem_lattice.mpr ⟨1, 0, by simp⟩ : iterated_ratio_closure.ω₁ ∈ iterated_ratio_closure.lattice))
  obtain ⟨m1, n1, e1⟩ := PeriodPair.mem_lattice.mp (hsub (PeriodPair.mem_lattice.mpr ⟨0, 1, by simp⟩ : iterated_ratio_closure.ω₂ ∈ iterated_ratio_closure.lattice))
  set M : Matrix (Fin 2) (Fin 2) ℤ := !![m0, n0; m1, n1] with h_arg_5284
  have h0 : iterated_ratio_closure.ω₁ = (M 0 0 : ℂ) * P.ω₁ + (M 0 1 : ℂ) * P.ω₂ := by simpa [M] using e0.symm
  have h1 : iterated_ratio_closure.ω₂ = (M 1 0 : ℂ) * P.ω₁ + (M 1 1 : ℂ) * P.ω₂ := by simpa [M] using e1.symm
  have h_loc_11950 := residue_matrix_condition_6.WeierstrassPolynomials_1.weierstrass_matrix_condition l iterated_ratio_closure P M hc h0 h1
  have h_loc_2541 : residue_matrix_condition_6.WeierstrassPolynomials_1.U.period_kernel_subgroup iterated_ratio_closure P (residue_matrix_condition_6.exists_adjoin_generator_smul_sq l) (residue_matrix_condition_6.MarkedLabel l) = residue_matrix_condition_6.WeierstrassPolynomials_1.U.period_kernel_subgroup iterated_ratio_closure L'' (residue_matrix_condition_6.exists_adjoin_generator_smul_sq l) (residue_matrix_condition_6.MarkedLabel l) := by
    simp only [residue_matrix_condition_6.WeierstrassPolynomials_1.U.period_kernel_subgroup, hP]
  rw [h_loc_2541, marked_label_span_eq_zmultiples l iterated_ratio_closure L'' hc w hA, residue_matrix_condition_6.valuation_pow_degree_le_of_total_degree_le, Nat.card_zmultiples] at h_loc_11950
  have hao : addOrderOf (period_point iterated_ratio_closure l w) = N := by
    refine (addOrderOf_eq_iff hN).2 ⟨(mul_mem_lattice_iff_smul_eq_zero l iterated_ratio_closure hc w N).1 h_le_1960, fun m hm hm0 h => ?_⟩
    exact absurd (stable_subspace_of_commuting_span m hm0 ((mul_mem_lattice_iff_smul_eq_zero l iterated_ratio_closure hc w m).2 h)) (not_le.2 hm)
  rw [hao] at h_loc_11950
  have hwP : w ∈ P.lattice := by
    rw [hP]
    exact (hA w).2 ⟨1, by simp⟩
  have hprim := residue_matrix_condition_6.WeierstrassPolynomials_1.weierstrass_polynomial_condition_holds iterated_ratio_closure P M h0 h1 ⟨w, hwP, fun k hk h_le_3285 => h_loc_11950 ▸ stable_subspace_of_commuting_span k hk h_le_3285⟩
  have hP1 := first_period_ne_zero_of_im_div_pos P h_loc_7282.1
  have coefficient_norm_4 := first_period_ne_zero_of_im_div_pos iterated_ratio_closure h_loc_10644.1
  set z := iterated_ratio_closure.ω₂ / iterated_ratio_closure.ω₁ with h_arg_1171
  set z' := P.ω₂ / P.ω₁ with h_loc_15669
  have hz : z * iterated_ratio_closure.ω₁ = iterated_ratio_closure.ω₂ := div_mul_cancel₀ _ coefficient_norm_4
  have hz' : z' * P.ω₁ = P.ω₂ := div_mul_cancel₀ _ hP1
  have key : z * ((m0 : ℂ) + n0 * z') = m1 + n1 * z' := by
    apply mul_left_cancel₀ hP1
    linear_combination hz + z * e0 - e1 + (z * n0 - n1) * hz'
  have twisted_real_part_cosine_bound := congrArg Complex.re key
  have has_fderiv_at_im_of_has_deriv_at := congrArg Complex.im key
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.intCast_re,
    Complex.intCast_im] at twisted_real_part_cosine_bound has_fderiv_at_im_of_has_deriv_at
  have h_loc_14830 : M.det = m0 * n1 - n0 * m1 := by simp [M, Matrix.det_fin_two_of]
  have hS : ((m0 * n1 - n0 * m1 : ℤ) : ℝ) * z'.im =
      z.im * (((m0 : ℝ) + n0 * z'.re) ^ 2 + (n0 * z'.im) ^ 2) := by
    push_cast
    linear_combination (-((m0 : ℝ) + n0 * z'.re)) * has_fderiv_at_im_of_has_deriv_at + ((n0 : ℝ) * z'.im) * twisted_real_part_cosine_bound
  have hpos : 0 < M.det := by
    have eva_108 : M.det ≠ 0 := by
      intro h
      rw [h] at h_loc_11950
      simp at h_loc_11950
      omega
    have wed_100 : 0 < z'.im := h_loc_7282.1
    have hb : 0 < z.im := h_loc_10644.1
    have hnn : (0 : ℝ) ≤ ((m0 * n1 - n0 * m1 : ℤ) : ℝ) := by
      by_contra hlt
      push Not at hlt
      have : ((m0 * n1 - n0 * m1 : ℤ) : ℝ) * z'.im < 0 := mul_neg_of_neg_of_pos hlt wed_100
      rw [hS] at this
      have : 0 ≤ z.im * (((m0 : ℝ) + n0 * z'.re) ^ 2 + (n0 * z'.im) ^ 2) := by positivity
      linarith
    rw [h_loc_14830] at eva_108 ⊢
    have : (0 : ℤ) ≤ m0 * n1 - n0 * m1 := by exact_mod_cast hnn
    omega
  set g : Matrix (Fin 2) (Fin 2) ℤ := !![n1, m1; n0, m0] with h_arg_11927
  have h_loc_19718 : g.det = M.det := by
    rw [h_loc_14830]
    simp [g, Matrix.det_fin_two_of]
    ring
  have h_loc_3178 : mobius_relation g z' z := by
    refine ⟨h_loc_19718 ▸ hpos, ?_⟩
    exact (by linear_combination (-1 : ℂ) * key :
      ((n1 : ℤ) : ℂ) * z' + ((m1 : ℤ) : ℂ) = z * (((n0 : ℤ) : ℂ) * z' + ((m0 : ℤ) : ℂ)))
  have hR := EllipticFunctionArithmetic.J.natural_matrix_criterion g z' z h_loc_7282.1 h_loc_3178
  have hcont : EllipticFunctionArithmetic.J.continuous_at_gram_of_coordinates g = 1 := by
    apply hprim
    have dA : ((EllipticFunctionArithmetic.J.continuous_at_gram_of_coordinates g : ℕ) : ℤ) ∣ (((g 0 0).gcd (g 0 1) : ℕ) : ℤ) := Int.gcd_dvd_left _ _
    have h_le_1636 : ((EllipticFunctionArithmetic.J.continuous_at_gram_of_coordinates g : ℕ) : ℤ) ∣ (((g 1 0).gcd (g 1 1) : ℕ) : ℤ) := Int.gcd_dvd_right _ _
    have h_loc_17845 := dA.trans (Int.gcd_dvd_left (g 0 0) (g 0 1))
    have h_loc_23662 := dA.trans (Int.gcd_dvd_right (g 0 0) (g 0 1))
    have h_le_4510 := h_le_1636.trans (Int.gcd_dvd_left (g 1 0) (g 1 1))
    have h_loc_24500 := h_le_1636.trans (Int.gcd_dvd_right (g 1 0) (g 1 1))
    intro i j
    fin_cases i <;> fin_cases j
    · exact h_loc_24500
    · exact h_le_4510
    · exact h_loc_23662
    · exact h_loc_17845
  have hN' : (g.det / ((EllipticFunctionArithmetic.J.continuous_at_gram_of_coordinates g : ℕ) : ℤ) ^ 2).toNat = N := by
    rw [hcont, h_loc_19718]
    simp only [Nat.cast_one, one_pow, Int.ediv_one]
    omega
  rw [hN'] at hR
  rw [EllipticFunctionArithmetic.J.elliptic_analytic_property.1 iterated_ratio_closure h_loc_10644.1, ← period_identity_of_lattice_eq P L'' hP, EllipticFunctionArithmetic.J.elliptic_analytic_property.1 P h_loc_7282.1]
  exact EllipticFunctionArithmetic.J.polynomial_matrix_holds _ _ _ hR

theorem elliptic_intermediate_field_bound (hTR : EllipticFunctionArithmetic.G.weierstrass_arithmetic_condition_31) : EllipticFunctionArithmetic.G.intermediate_field_bound_predicate := by
  rintro σ N x y ⟨τ, τ', hτ', rfl, rfl⟩
  have hN : 0 < N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · exfalso
      have h1 := τ'.im_pos
      rw [← UpperHalfPlane.coe_im, hτ', h] at h1
      simp at h1
    · exact h
  have h_le_2560 : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  obtain ⟨l, hlo_200, level_ne_one, hlj⟩ := exists_curve_variable_change (modular_function τ)
  obtain ⟨L, -, hc⟩ := residue_matrix_condition_6.WeierstrassPolynomials_1.weierstrass_zeta_criterion l hlo_200 level_ne_one
  have hτ : 0 < ((τ : ℂ) / 1).im := by simpa using τ.im_pos
  have hj0 : EllipticFunctionArithmetic.P.minimal_polynomial_matrix_identity (residue_matrix_condition_6.WeierstrassPolynomials_1.ZetaPolynomial.period_pair_of_im_div_pos 1 τ hτ) = modular_function τ := by
    rw [period_factor_eq_ratio_factor, div_one, EllipticFunctionArithmetic.complex_restrict_upper_half_plane]
  have h_loc_132 : EllipticFunctionArithmetic.P.minimal_polynomial_matrix_identity L = modular_function τ := (EllipticFunctionArithmetic.J.elliptic_analytic_property.2.1 L l hc).trans hlj
  obtain ⟨s, hs, h_le_610⟩ := EllipticFunctionArithmetic.J.elliptic_analytic_property.2.2 _ L (hj0.trans h_loc_132.symm)
  have pair_entry_mem_adjoin : ∀ z : ℂ, z ∈ L.lattice ↔ ∃ m n : ℤ, s * ((m : ℂ) + n * τ) = z := by
    intro z
    have e : z ∈ (L.lattice : Set ℂ) ↔
        z ∈ (fun u => s * u) '' ((residue_matrix_condition_6.WeierstrassPolynomials_1.ZetaPolynomial.period_pair_of_im_div_pos 1 τ hτ).lattice : Set ℂ) := by
      rw [h_le_610]
    rw [SetLike.mem_coe] at e
    rw [e]
    constructor
    · rintro ⟨u, hu, rfl⟩
      obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hu
      exact ⟨m, n, by change s * ((m : ℂ) + n * τ) = s * ((m : ℂ) * 1 + n * τ); ring⟩
    · rintro ⟨m, n, rfl⟩
      exact ⟨_, PeriodPair.mem_lattice.mpr ⟨m, n, rfl⟩,
        by change s * ((m : ℂ) * 1 + n * τ) = s * ((m : ℂ) + n * τ); ring⟩
  have hsN : (N : ℂ) * (s / N) = s := mul_div_cancel₀ s h_le_2560
  have h_le_1960 : (N : ℂ) * (s / N) ∈ L.lattice := (pair_entry_mem_adjoin _).2 ⟨1, 0, by rw [hsN]; simp⟩
  have stable_subspace_of_commuting_span : ∀ k : ℕ, 0 < k → (k : ℂ) * (s / N) ∈ L.lattice → N ≤ k := by
    intro k hk h_le_3285
    obtain ⟨m, n, e⟩ := (pair_entry_mem_adjoin _).1 h_le_3285
    have e1 : s * ((N : ℂ) * ((m : ℂ) + n * τ) - k) = 0 := by
      linear_combination (N : ℂ) * e + (k : ℂ) * hsN
    have e2 : (N : ℂ) * ((m : ℂ) + n * τ) - k = 0 := (mul_eq_zero.mp e1).resolve_left hs
    have spe_100 : (((N : ℤ) * n : ℤ) : ℂ) * (τ : ℂ) + (((N : ℤ) * m - k : ℤ) : ℂ) = 0 := by
      push_cast
      linear_combination e2
    obtain ⟨-, h2⟩ := EllipticFunctionArithmetic.J.WeierstrassAnalysis.period_relation_trivial τ spe_100
    have hk' : (k : ℤ) = N * m := by linarith
    have h_loc_25007 : (0 : ℤ) < N := by exact_mod_cast hN
    have h_loc_22265 : (0 : ℤ) < k := by exact_mod_cast hk
    have hm : 1 ≤ m := by
      by_contra hm
      push Not at hm
      nlinarith
    have : (N : ℤ) ≤ k := by nlinarith
    exact_mod_cast this
  obtain ⟨L', hL'⟩ := residue_matrix_condition_6.WeierstrassPolynomials_1.WeierstrassPolynomial_3.exists_period_pair_adjoin_1 L (s / N) N hN h_le_1960
  have hq : s * (τ : ℂ) / (s / N) = (τ' : ℂ) := by
    rw [hτ']
    field_simp
  have hQ : 0 < (s * (τ : ℂ) / (s / N)).im := by
    rw [hq]
    exact τ'.im_pos
  have h_loc_23428 : (residue_matrix_condition_6.WeierstrassPolynomials_1.ZetaPolynomial.period_pair_of_im_div_pos (s / N) (s * τ) hQ).lattice = L'.lattice := by
    ext z
    rw [PeriodPair.mem_lattice, hL']
    constructor
    · rintro ⟨a, b, rfl⟩
      refine ⟨a, (pair_entry_mem_adjoin _).2 ⟨0, b, ?_⟩⟩
      change s * (((0 : ℤ) : ℂ) + b * τ) = (a : ℂ) * (s / N) + b * (s * τ) - a * (s / N)
      push_cast
      ring
    · rintro ⟨k, hk⟩
      obtain ⟨m, n, e⟩ := (pair_entry_mem_adjoin _).1 hk
      refine ⟨k + N * m, n, ?_⟩
      change ((k + N * m : ℤ) : ℂ) * (s / N) + n * (s * τ) = z
      push_cast
      linear_combination e + (m : ℂ) * hsN
  have h_loc_7449 : EllipticFunctionArithmetic.P.minimal_polynomial_matrix_identity L' = modular_function τ' := by
    rw [← period_identity_of_lattice_eq _ _ h_loc_23428, period_factor_eq_ratio_factor, hq, EllipticFunctionArithmetic.complex_restrict_upper_half_plane]
  have h_le_6533 : σ l ≠ 0 := (map_ne_zero σ).mpr hlo_200
  have hσ1 : σ l ≠ 1 := fun h => level_ne_one (σ.injective (h.trans σ.map_one.symm))
  obtain ⟨iterated_ratio_closure, h_arg_4006, hcs⟩ := residue_matrix_condition_6.WeierstrassPolynomials_1.weierstrass_zeta_criterion (σ l) h_le_6533 hσ1
  obtain ⟨-, -, hsurj⟩ := residue_matrix_condition_6.WeierstrassPolynomials_1.WeierstrassPolynomials_2.weierstrass_map_additive (σ l) iterated_ratio_closure hcs
  obtain ⟨w'', hw''⟩ := hsurj (map_of_real_mul σ l (period_point L l (s / N)))
  have key : ∀ k : ℕ, (k : ℂ) * w'' ∈ iterated_ratio_closure.lattice ↔ (k : ℂ) * (s / N) ∈ L.lattice := by
    intro k
    rw [mul_mem_lattice_iff_smul_eq_zero (σ l) iterated_ratio_closure hcs, mul_mem_lattice_iff_smul_eq_zero l L hc]
    change k • residue_matrix_condition_6.WeierstrassPolynomials_1.U.point_of_period_pair iterated_ratio_closure (residue_matrix_condition_6.exists_adjoin_generator_smul_sq (σ l)) (residue_matrix_condition_6.MarkedLabel (σ l)) w'' = 0 ↔ _
    rw [hw'', ← map_nsmul, map_eq_zero_iff _ (map_of_real_mul_injective σ l)]
  obtain ⟨L'', h_loc_9724⟩ := residue_matrix_condition_6.WeierstrassPolynomials_1.WeierstrassPolynomial_3.exists_period_pair_adjoin_1 iterated_ratio_closure w'' N hN ((key N).2 h_le_1960)
  obtain ⟨h2, h3⟩ := hTR σ l L iterated_ratio_closure hc hcs (s / N) N hN h_le_1960 L' hL' w'' hw'' L'' h_loc_9724
  have hR := lattice_ratio_extension_estimate (σ l) iterated_ratio_closure L'' hcs h_arg_4006 w'' h_loc_9724 N hN ((key N).2 h_le_1960)
    (fun k hk h_le_3285 => stable_subspace_of_commuting_span k hk ((key k).1 h_le_3285))
  rwa [conjugate_lattice_invariant σ L' L'' h2 h3, h_loc_7449, EllipticFunctionArithmetic.J.elliptic_analytic_property.2.1 iterated_ratio_closure (σ l) hcs, marked_curve_j_formula, hlj] at hR

end

end EllipticFunctionArithmetic.G.WeierstrassExtensions

namespace EllipticFunctionArithmetic.G

theorem intermediate_field_linear_bound : intermediate_field_bound_predicate := WeierstrassExtensions.elliptic_intermediate_field_bound analytic_weierstrass_field_criterion

end EllipticFunctionArithmetic.G
