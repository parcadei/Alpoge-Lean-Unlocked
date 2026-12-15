import Mathlib
import P.ExistsNonzeroMinorAndLargerVanish_M83831
import P.HomogeneousEliminationData_M51396
import P.ExistsIntegralLiftOfInteger_M40516
import P.ExistsSectionDerivativeMatrix_M13195
import P.AdjointRelationOfLocalCoordinates_M22227

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AnalyticFieldExtensions_1.GL.MatrixIndexSets

noncomputable section

open Filter Topology AnalyticFieldExtensions_1.F AnalyticFieldExtensions_1.GL

def Int_101 (ε : ℝ) : ℝ := 1 / (ε * Real.log 2) + 1

theorem one_le_centroid_extension (ε : ℝ) (hε : 0 < ε) : 1 ≤ Int_101 ε := by
  have hL : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have : 0 < 1 / (ε * Real.log 2) := one_div_pos.mpr (mul_pos hε hL)
  unfold Int_101
  linarith

theorem succ_le_constant_mul_rpow_pow (ε : ℝ) (hε : 0 < ε) (p : ℕ) (hp : 2 ≤ p) (k : ℕ) :
    ((k : ℝ) + 1) ≤ Int_101 ε * ((p : ℝ) ^ ε) ^ k := by
  have hL : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h_lt_598 : 0 < ε * Real.log 2 := mul_pos hε hL
  have h2 : (2 : ℝ) ^ ε ≤ (p : ℝ) ^ ε :=
    Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hp) hε.le
  have h3 : 1 + ε * Real.log 2 ≤ (2 : ℝ) ^ ε := by
    have e : Real.log 2 * ε = ε * Real.log 2 := mul_comm _ _
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), e]
    linarith [Real.add_one_le_exp (ε * Real.log 2)]
  have h4 : (1 + ε * Real.log 2) ^ k ≤ ((p : ℝ) ^ ε) ^ k :=
    pow_le_pow_left₀ (by linarith) (h3.trans h2) k
  have h5 : 1 + (k : ℝ) * (ε * Real.log 2) ≤ (1 + ε * Real.log 2) ^ k :=
    one_add_mul_le_pow (by linarith) k
  have abv_100 : (1 / (ε * Real.log 2)) * ((k : ℝ) * (ε * Real.log 2)) = k := by
    field_simp
  have hB : 0 ≤ Int_101 ε := (zero_le_one.trans (one_le_centroid_extension ε hε))
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h7 : 0 ≤ (k : ℝ) * (ε * Real.log 2) := mul_nonneg hk h_lt_598.le
  have h_loc_9582 : 0 < 1 / (ε * Real.log 2) := one_div_pos.mpr h_lt_598
  calc ((k : ℝ) + 1) ≤ Int_101 ε * (1 + (k : ℝ) * (ε * Real.log 2)) := by
        have e : Int_101 ε * (1 + (k : ℝ) * (ε * Real.log 2)) =
            1 / (ε * Real.log 2) + (1 / (ε * Real.log 2)) * ((k : ℝ) * (ε * Real.log 2)) + 1 +
              (k : ℝ) * (ε * Real.log 2) := by
          unfold Int_101; ring
        rw [e, abv_100]
        linarith
    _ ≤ _ := mul_le_mul_of_nonneg_left (h5.trans h4) hB

theorem succ_le_cutoff_mul_rpow_pow (ε : ℝ) (hε : 0 < ε) (M : ℕ) (hM : ∀ p : ℕ, M ≤ p → 2 ≤ (p : ℝ) ^ ε)
    (p : ℕ) (hp : 2 ≤ p) (k : ℕ) :
    ((k : ℝ) + 1) ≤ (if p < M then Int_101 ε else 1) * ((p : ℝ) ^ ε) ^ k := by
  split_ifs with h
  · exact succ_le_constant_mul_rpow_pow ε hε p hp k
  · rw [one_mul]
    have h1 : ((k : ℝ) + 1) ≤ (2 : ℝ) ^ k := by
      have : k + 1 ≤ 2 ^ k := Nat.lt_two_pow_self
      exact_mod_cast this
    exact h1.trans (pow_le_pow_left₀ (by norm_num) (hM p (not_lt.mp h)) k)

theorem analytic_parameter_estimate_1 (ε : ℝ) (hε : 0 < ε) :
    ∀ p : ℕ, ⌈(2 : ℝ) ^ (1 / ε)⌉₊ ≤ p → 2 ≤ (p : ℝ) ^ ε := by
  intro p hp
  have h1 : (2 : ℝ) ^ (1 / ε) ≤ p := (Nat.le_ceil _).trans (by exact_mod_cast hp)
  have h2 : ((2 : ℝ) ^ (1 / ε)) ^ ε ≤ (p : ℝ) ^ ε :=
    Real.rpow_le_rpow (Real.rpow_nonneg (by norm_num) _) h1 hε.le
  rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hε.ne', Real.rpow_one] at h2
  exact h2

theorem analytic_weierstrass_field_criterion : AnalyticFieldExtensions_1.GL.weierstrass_arithmetic_condition_31 := by
  intro ε hε
  refine ⟨Int_101 ε ^ ⌈(2 : ℝ) ^ (1 / ε)⌉₊, fun N hN => ?_⟩
  have hM := analytic_parameter_estimate_1 ε hε
  have lie_103 : N ≠ 0 := by omega
  have height_bound_prod : ∏ p ∈ N.primeFactors, p ^ (N.factorization p) = N := by
    have h := Nat.prod_factorization_pow_eq_self lie_103
    rw [Nat.prod_factorization_eq_prod_primeFactors] at h
    exact h
  have log_size_le : (N : ℝ) ^ ε = ∏ p ∈ N.primeFactors, (((p : ℝ) ^ ε) ^ (N.factorization p)) := by
    have e : (N : ℝ) = ∏ p ∈ N.primeFactors, ((p : ℝ) ^ (N.factorization p)) := by
      exact_mod_cast height_bound_prod.symm
    rw [e, ← Real.finsetProd_rpow _ _ (fun p _ => by positivity)]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [← Real.rpow_natCast_mul (Nat.cast_nonneg p), ← Real.rpow_mul_natCast (Nat.cast_nonneg p)]
    congr 1
    ring
  rw [Nat.card_divisors lie_103, log_size_le]
  push_cast
  calc ∏ p ∈ N.primeFactors, ((N.factorization p : ℝ) + 1)
      ≤ ∏ p ∈ N.primeFactors,
          ((if p < ⌈(2 : ℝ) ^ (1 / ε)⌉₊ then Int_101 ε else 1) * ((p : ℝ) ^ ε) ^ (N.factorization p)) :=
        Finset.prod_le_prod₀ (fun p _ => by positivity)
          (fun p hp => succ_le_cutoff_mul_rpow_pow ε hε _ hM p (Nat.prime_of_mem_primeFactors hp).two_le _)
    _ = (∏ p ∈ N.primeFactors, (if p < ⌈(2 : ℝ) ^ (1 / ε)⌉₊ then Int_101 ε else 1)) *
          ∏ p ∈ N.primeFactors, ((p : ℝ) ^ ε) ^ (N.factorization p) := Finset.prod_mul_distrib
    _ ≤ Int_101 ε ^ ⌈(2 : ℝ) ^ (1 / ε)⌉₊ * ∏ p ∈ N.primeFactors, ((p : ℝ) ^ ε) ^ (N.factorization p) := by
        apply mul_le_mul_of_nonneg_right _ (Finset.prod_nonneg fun p _ => by positivity)
        rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
        apply pow_le_pow_right₀ (one_le_centroid_extension ε hε)
        calc (N.primeFactors.filter (fun p => p < ⌈(2 : ℝ) ^ (1 / ε)⌉₊)).card
            ≤ (Finset.range ⌈(2 : ℝ) ^ (1 / ε)⌉₊).card := by
              apply Finset.card_le_card
              intro p hp
              rw [Finset.mem_filter] at hp
              exact Finset.mem_range.mpr hp.2
          _ = ⌈(2 : ℝ) ^ (1 / ε)⌉₊ := Finset.card_range _

open Classical in
def restrict_ultrafilter_specialization (D : ModularDivisibilityData) (T : ℕ → ℝ) (S : UltrafilterSpecialization D.n 0) (Ti : Finset (Fin D.n)) : UltrafilterSpecialization D.n 0 :=
  fun m => (S m).filter (fun x => ∀ i ∈ adjoint_relation_of_local_coordinates D, (3 * T m ^ 2 < (x.1 i).im ↔ i ∈ Ti))

open Classical in
theorem intermediate_field_linear_bound : AnalyticFieldExtensions_1.GL.intermediate_field_bound_predicate := by
  intro hP D T N S g h_loc_10516 h_arg_11799 contains_special_linear_2
  obtain ⟨Ti, S', hsub, h_loc_15676, hF⟩ := hP (X D.n 0) T h_loc_10516.1 S (Finset (Fin D.n))
    (fun Ti => restrict_ultrafilter_specialization D T S Ti) contains_special_linear_2
    (Filter.Eventually.of_forall fun m x hx =>
      ⟨(adjoint_relation_of_local_coordinates D).filter (fun i => 3 * T m ^ 2 < (x.1 i).im),
        Finset.mem_filter.mpr ⟨hx, fun i hi =>
          ⟨fun h => Finset.mem_filter.mpr ⟨hi, h⟩, fun h => (Finset.mem_filter.mp h).2⟩⟩⟩)
  refine ⟨S', Ti ∩ adjoint_relation_of_local_coordinates D, hsub, h_loc_15676, Finset.inter_subset_right,
    Filter.Eventually.of_forall fun m x hx i hi => ?_⟩
  have h0 : x ∈ restrict_ultrafilter_specialization D T S Ti m := hF m hx
  have h := (Finset.mem_filter.mp h0).2 i hi
  rw [h, Finset.mem_inter]
  exact ⟨fun h' => ⟨h', hi⟩, fun h' => h'.1⟩

theorem to_real_apply {n : ℕ} (g : analytic_coordinate_space n) (i : Fin n) (r s : Fin 2) :
    toR g i r s = ((g i r s : ℤ) : ℝ) := rfl

theorem det_real_cast_matrix {n : ℕ} (g : analytic_coordinate_space n) (i : Fin n) : (toR g i).det = (((g i).det : ℤ) : ℝ) := by
  rw [Matrix.det_fin_two, Matrix.det_fin_two, to_real_apply, to_real_apply, to_real_apply, to_real_apply]
  push_cast
  ring

theorem imaginary_part_mul_denominator_sq {a b c d : ℝ} {z z' : ℂ}
    (h : (a : ℂ) * z' + (b : ℂ) = z * ((c : ℂ) * z' + (d : ℂ))) :
    z.im * ((c * z'.re + d) ^ 2 + (c * z'.im) ^ 2) = (a * d - b * c) * z'.im := by
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_im,
    Complex.mul_im] at h1 h2
  linear_combination (c * z'.im) * h1 - (c * z'.re + d) * h2

theorem imaginary_part_lower_bound {z : ℂ} (h1 : |z.re| ≤ 1 / 2) (h2 : 1 ≤ ‖z‖) (h3 : 0 < z.im) : 4 / 5 ≤ z.im := by
  have e : ‖z‖ ^ 2 = z.re * z.re + z.im * z.im := by rw [Complex.sq_norm, Complex.normSq_apply]
  have hn : 1 ≤ ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have hr : z.re * z.re ≤ 1 / 4 := by
    have h0 := abs_nonneg z.re
    have e2 : |z.re| * |z.re| = z.re * z.re := abs_mul_abs_self z.re
    nlinarith
  nlinarith

theorem valuation_det_le_mul_prod {a b c d T : ℝ} (ha : |a| ≤ T) (hb : |b| ≤ T) (hc : |c| ≤ T) (hd : |d| ≤ T) :
    a * d - b * c ≤ 2 * T ^ 2 := by
  have hT : 0 ≤ T := (abs_nonneg a).trans ha
  have h1 : a * d ≤ T * T :=
    (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul ha hd (abs_nonneg _) hT)
  have h2 : -(b * c) ≤ T * T :=
    (neg_le_abs _).trans (by rw [abs_mul]; exact mul_le_mul hb hc (abs_nonneg _) hT)
  nlinarith

theorem int_cast_zero_or_one_le_sq (k : ℤ) : (k : ℝ) = 0 ∨ 1 ≤ (k : ℝ) ^ 2 := by
  rcases eq_or_ne k 0 with h | h
  · left
    simp [h]
  · right
    have h1 : (1 : ℤ) ≤ |k| := Int.one_le_abs h
    have h2 : (1 : ℤ) ≤ k ^ 2 := by nlinarith [sq_abs k, abs_nonneg k]
    exact_mod_cast h2

theorem mobius_high_imaginary_part_constraint {a b c d T : ℝ} {z z' : ℂ} (hT : 1 ≤ T) (ha : |a| ≤ T) (hb : |b| ≤ T)
    (hc : |c| ≤ T) (hd : |d| ≤ T) (hci : c = 0 ∨ 1 ≤ c ^ 2) (coordinate_height_bound_one : |z.re| ≤ 1 / 2)
    (hz2 : 1 ≤ ‖z‖) (hz3 : 0 < z.im) (hz' : 3 * T ^ 2 < z'.im)
    (h : (a : ℂ) * z' + (b : ℂ) = z * ((c : ℂ) * z' + (d : ℂ))) : c = 0 := by
  rcases hci with h0 | h1
  · exact h0
  exfalso
  have hk := imaginary_part_mul_denominator_sq h
  have hy := imaginary_part_lower_bound coordinate_height_bound_one hz2 hz3
  have hΔ := valuation_det_le_mul_prod ha hb hc hd
  have polynomial_relation_iff : 1 ≤ T ^ 2 := by nlinarith
  have h_ne_zero_1007 : 0 < z'.im := by linarith
  have wed_100 : z'.im ^ 2 ≤ (c * z'.im) ^ 2 := by rw [mul_pow]; nlinarith [sq_nonneg z'.im]
  have h3 : z.im * z'.im ^ 2 ≤ 2 * T ^ 2 * z'.im := by
    have h4 : z.im * z'.im ^ 2 ≤ z.im * ((c * z'.re + d) ^ 2 + (c * z'.im) ^ 2) :=
      mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (c * z'.re + d)]) hz3.le
    rw [hk] at h4
    exact h4.trans (mul_le_mul_of_nonneg_right hΔ h_ne_zero_1007.le)
  have h4 : z.im * z'.im ≤ 2 * T ^ 2 := by
    by_contra hcon
    rw [not_le] at hcon
    nlinarith
  nlinarith [mul_le_mul_of_nonneg_right hy h_ne_zero_1007.le]

theorem fixed_point_im_le {a b c d T : ℝ} {z : ℂ} (hT : 1 ≤ T) (ha : |a| ≤ T) (hb : |b| ≤ T)
    (hc : |c| ≤ T) (hd : |d| ≤ T) (hc1 : 1 ≤ c ^ 2) (hz3 : 0 < z.im)
    (h : (a : ℂ) * z + (b : ℂ) = z * ((c : ℂ) * z + (d : ℂ))) : z.im ≤ 3 * T ^ 2 := by
  have hk := imaginary_part_mul_denominator_sq h
  have hΔ := valuation_det_le_mul_prod ha hb hc hd
  rw [mul_comm (a * d - b * c)] at hk
  have h1 : (c * z.re + d) ^ 2 + (c * z.im) ^ 2 = a * d - b * c := mul_left_cancel₀ hz3.ne' hk
  have h2 : z.im ^ 2 ≤ (c * z.im) ^ 2 := by rw [mul_pow]; nlinarith [sq_nonneg z.im]
  have h3 : z.im ^ 2 ≤ 2 * T ^ 2 := by nlinarith [sq_nonneg (c * z.re + d)]
  have polynomial_relation_iff : 1 ≤ T ^ 2 := by nlinarith
  nlinarith

theorem mobius_imaginary_part_bound {a b c d T : ℝ} {z z' : ℂ} (hT : 3 ≤ T) (ha : |a| ≤ T) (hb : |b| ≤ T)
    (hc : |c| ≤ T) (hd : |d| ≤ T) (hci : c = 0 ∨ 1 ≤ c ^ 2) (hdi : d = 0 ∨ 1 ≤ d ^ 2)
    (dif_105 : 0 < a * d - b * c) (coordinate_height_bound_one : |z.re| ≤ 1 / 2) (hz3 : 0 < z.im) (h_arg_9355 : 4 / 5 ≤ z'.im)
    (hz' : z'.im ≤ 3 * T ^ 2)
    (h : (a : ℂ) * z' + (b : ℂ) = z * ((c : ℂ) * z' + (d : ℂ))) : ‖z‖ ≤ T ^ 6 := by
  have hk := imaginary_part_mul_denominator_sq h
  have hΔ := valuation_det_le_mul_prod ha hb hc hd
  have polynomial_relation_iff : 1 ≤ T ^ 2 := by nlinarith
  have hy : z.im ≤ 6 * T ^ 4 := by
    rcases hci with h0 | h1
    · subst h0
      have exists_normalized_moment_derivative : 1 ≤ d ^ 2 := by
        rcases hdi with h' | h'
        · subst h'
          simp at dif_105
        · exact h'
      have e : z.im * d ^ 2 = (a * d - b * 0) * z'.im := by rw [← hk]; ring
      have ha' : z.im ≤ z.im * d ^ 2 := by nlinarith
      have hb' : (a * d - b * 0) * z'.im ≤ 2 * T ^ 2 * z'.im :=
        mul_le_mul_of_nonneg_right hΔ (by linarith)
      have hc' : 2 * T ^ 2 * z'.im ≤ 2 * T ^ 2 * (3 * T ^ 2) :=
        mul_le_mul_of_nonneg_left hz' (by positivity)
      nlinarith
    · have h_ne_zero_1007 : 0 < z'.im := by linarith
      have wed_100 : z'.im ^ 2 ≤ (c * z'.im) ^ 2 := by rw [mul_pow]; nlinarith [sq_nonneg z'.im]
      have h3 : z.im * z'.im ^ 2 ≤    2 * T ^ 2 * z'.im := by
        have h4 : z.im * z'.im ^ 2    ≤ z.im * ((c * z'.re + d) ^ 2 + (c * z'.im) ^ 2) :=
          mul_le_mul_of_nonneg_left   (by nlinarith [sq_nonneg (c * z'.re + d)]) hz3.le
        rw [hk] at h4
        exact h4.trans (mul_le_mul_of_nonneg_right hΔ h_ne_zero_1007.le)
      have h4 : z.im * z'.im ≤ 2 *    T ^ 2 := by
        by_contra hcon
        rw [not_le] at hcon
        nlinarith
      have h5 : z.im * (4 / 5) ≤ z.im * z'.im := mul_le_mul_of_nonneg_left h_arg_9355 hz3.le
      nlinarith
  have integral_base_eq : 1 ≤ T ^ 4 := by nlinarith
  have abv_100 : 9 * T ^ 4 ≤ T ^ 6 := by
    have e : T ^ 6 = T ^ 2 * T ^ 4 := by ring
    rw [e]
    have h_le_889 : 9 ≤ T ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right h_le_889 (by positivity : (0 : ℝ) ≤ T ^ 4)]
  calc ‖z‖ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im z
    _ ≤ 1 / 2 + 6 * T ^ 4 := by rw [abs_of_pos hz3]; linarith
    _ ≤ T ^ 6 := by linarith

theorem general_linear_property_holds : AnalyticFieldExtensions_1.GL.weierstrass_arithmetic_hypothesis := by
  intro D T N S g Ti h_loc_10516 h_loc_20917 hTi h_mem_1067
  filter_upwards [h_loc_20917, h_mem_1067, h_loc_10516.1.eventually_ge_atTop 3] with m hR hO h3 x hx i
  obtain ⟨⟨hb, dif_105, int_109⟩, -⟩ := hR x hx
  have pol_110 : (1 : ℝ) ≤ T m := by linarith
  obtain ⟨twisted_real_part_cosine_bound, hnm, has_fderiv_at_im_of_has_deriv_at, factorial_smul_divided_power, heq, -⟩ := int_109.2 i
  obtain ⟨h_cont_6, hnm', h_cont_127, -, heq', h_loc_22289⟩ := int_109.2 (D.a i)
  have exists_uniform_lattice_bound_1 : ∀ j r s, |toR (g m x) j r s| ≤ T m := by
    intro j r s
    rw [to_real_apply]
    exact hb j r s
  have ci : ∀ j r s, toR (g m x) j r s = 0 ∨ 1 ≤ (toR (g m x) j r s) ^ 2 :=
    fun j r s => int_cast_zero_or_one_le_sq _
  rw [Matrix.det_fin_two] at factorial_smul_divided_power
  constructor
  · intro hj
    have hj0 := hTi hj
    have h_loc_15676 : 3 * T m ^ 2 < (x.1 (D.a i)).im := (hO x hx (D.a i) hj0).mpr hj
    have hc0 : toR (g m x) i 1 0 = 0 :=
      mobius_high_imaginary_part_constraint pol_110 (exists_uniform_lattice_bound_1 i 0 0) (exists_uniform_lattice_bound_1 i 0 1) (exists_uniform_lattice_bound_1 i 1 0) (exists_uniform_lattice_bound_1 i 1 1) (ci i 1 0) twisted_real_part_cosine_bound hnm has_fderiv_at_im_of_has_deriv_at h_loc_15676 heq
    have h_le_6229 : g m x i 1 0 = 0 := by
      rw [to_real_apply] at hc0
      exact_mod_cast hc0
    refine ⟨h_le_6229, ?_⟩
    have hd := dif_105 i
    rw [Matrix.det_fin_two, h_le_6229, mul_zero, sub_zero] at hd
    exact hd
  · intro hj
    have hle : (x.1 (D.a i)).im ≤ 3 * T m ^ 2 := by
      by_cases hj0 : D.a i ∈ adjoint_relation_of_local_coordinates D
      · exact not_lt.mp (fun h => hj ((hO x hx (D.a i) hj0).mp h))
      · have mem_of_coeff_mem : D.a i ∈ D.FilteredCoefficientConditions := by
          by_contra hn
          exact hj0 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, D.idempotent_1 i, hn⟩)
        obtain ⟨idempotent_1, hc⟩ := h_loc_22289 mem_of_coeff_mem
        rw [idempotent_1] at heq'
        have hc1 : 1 ≤ (toR (g m x) (D.a i) 1 0) ^ 2 := (ci _ 1 0).resolve_left hc
        exact fixed_point_im_le pol_110 (exists_uniform_lattice_bound_1 _ 0 0) (exists_uniform_lattice_bound_1 _ 0 1) (exists_uniform_lattice_bound_1 _ 1 0) (exists_uniform_lattice_bound_1 _ 1 1) hc1 h_cont_127 heq'
    exact mobius_imaginary_part_bound h3 (exists_uniform_lattice_bound_1 i 0 0) (exists_uniform_lattice_bound_1 i 0 1) (exists_uniform_lattice_bound_1 i 1 0) (exists_uniform_lattice_bound_1 i 1 1) (ci i 1 0) (ci i 1 1)
      factorial_smul_divided_power twisted_real_part_cosine_bound has_fderiv_at_im_of_has_deriv_at (imaginary_part_lower_bound h_cont_6 hnm' h_cont_127) hle heq

def integer_index_set (N : ℕ) : Finset ℤ :=
  N.divisors.image (fun d : ℕ => (d : ℤ)) ∪ N.divisors.image (fun d : ℕ => -(d : ℤ))

theorem card_integer_index_set_le (N : ℕ) : (integer_index_set N).card ≤ 2 * N.divisors.card := by
  unfold integer_index_set
  calc _ ≤ (N.divisors.image (fun d : ℕ => (d : ℤ))).card +
        (N.divisors.image (fun d : ℕ => -(d : ℤ))).card := Finset.card_union_le _ _
    _ ≤ N.divisors.card + N.divisors.card := add_le_add Finset.card_image_le Finset.card_image_le
    _ = 2 * N.divisors.card := by ring

theorem mem_integer_index_set_of_mul_eq {N : ℕ} (hN : N ≠ 0) {a b : ℤ} (h : a * b = (N : ℤ)) : a ∈ integer_index_set N := by
  have hd : a.natAbs ∈ N.divisors := by
    rw [Nat.mem_divisors]
    refine ⟨?_, hN⟩
    have h1 : a ∣ (N : ℤ) := ⟨b, h.symm⟩
    have h2 := Int.natAbs_dvd_natAbs.mpr h1
    simpa using h2
  unfold integer_index_set
  rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
  rcases Int.natAbs_eq a with e | e
  · exact Or.inl ⟨a.natAbs, hd, e.symm⟩
  · exact Or.inr ⟨a.natAbs, hd, e.symm⟩

def matrix_function_bound (N : ℕ) : Finset (ℤ × ℤ) := (integer_index_set N).image (fun a => (a, (N : ℤ) / a))

theorem card_factor_pairs_le (N : ℕ) : (matrix_function_bound N).card ≤ 2 * N.divisors.card :=
  Finset.card_image_le.trans (card_integer_index_set_le N)

theorem mem_factor_pairs_of_mul_eq {N : ℕ} (hN : N ≠ 0) {a b : ℤ} (h : a * b = (N : ℤ)) : (a, b) ∈ matrix_function_bound N := by
  have ha : a ≠ 0 := by
    rintro rfl
    rw [zero_mul] at h
    exact hN (by exact_mod_cast h.symm)
  refine Finset.mem_image.mpr ⟨a, mem_integer_index_set_of_mul_eq hN h, ?_⟩
  rw [Int.eq_ediv_of_mul_eq_right ha h]

theorem finite_matrix_exponent_estimate {n : ℕ} (IsTerm η ε C' : ℝ) (hT : 2 ≤ IsTerm) (h_loc_7038 : ε * n ≤ η / 8) (hε : 0 ≤ ε)
    (hC' : 1 ≤ C') (h_loc_9582 : (2 * C') ^ n ≤ IsTerm ^ (η / 8)) (padic_matrix_condition : Fin n → ℕ)
    (h_le_6503 : ∀ i, (padic_matrix_condition i : ℝ) ≤ 2 * IsTerm ^ 2)
    (hτ : ∀ i, ((padic_matrix_condition i).divisors.card : ℝ) ≤ C' * (padic_matrix_condition i : ℝ) ^ ε) (I : Finset (Fin n)) :
    ((Fintype.piFinset (fun i => if i ∈ I then matrix_function_bound (padic_matrix_condition i) else {((0 : ℤ), (0 : ℤ))})).card : ℝ)
      ≤ IsTerm ^ (η / 2) := by
  rw [Fintype.card_piFinset, Nat.cast_prod]
  have adj_101 : (0 : ℝ) ≤ IsTerm := by linarith
  have h_loc_17865 : 1 ≤ IsTerm ^ (3 * ε) := Real.one_le_rpow (by linarith) (by linarith)
  have hfac : ∀ i, (((if i ∈ I then matrix_function_bound (padic_matrix_condition i) else {((0 : ℤ), (0 : ℤ))}).card : ℕ) : ℝ)
      ≤ 2 * C' * IsTerm ^ (3 * ε) := by
    intro i
    split_ifs with hi
    · have h1 : (padic_matrix_condition i : ℝ) ≤ IsTerm ^ 3 := by
        nlinarith [h_le_6503 i, sq_nonneg IsTerm, mul_nonneg (sq_nonneg IsTerm) (sub_nonneg.2 hT)]
      have h2 : (padic_matrix_condition i : ℝ) ^ ε ≤ (IsTerm ^ 3) ^ ε := Real.rpow_le_rpow (Nat.cast_nonneg _) h1 hε
      have h3 : (IsTerm ^ 3 : ℝ) ^ ε = IsTerm ^ (3 * ε) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul adj_101]
        norm_num
      have h4 : C' * (padic_matrix_condition i : ℝ) ^ ε ≤ C' * IsTerm ^ (3 * ε) :=
        mul_le_mul_of_nonneg_left (h2.trans_eq h3) (by linarith)
      have h5 : ((matrix_function_bound (padic_matrix_condition i)).card : ℝ) ≤ 2 * ((padic_matrix_condition i).divisors.card : ℝ) := by
        exact_mod_cast card_factor_pairs_le (padic_matrix_condition i)
      linarith [hτ i]
    · rw [Finset.card_singleton, Nat.cast_one]
      nlinarith
  calc ∏ i, (((if i ∈ I then matrix_function_bound (padic_matrix_condition i) else {((0 : ℤ), (0 : ℤ))}).card : ℕ) : ℝ)
      ≤ ∏ _i : Fin n, (2 * C' * IsTerm ^ (3 * ε)) :=
        Finset.prod_le_prod₀ (fun i _ => Nat.cast_nonneg _) (fun i _ => hfac i)
    _ = (2 * C' * IsTerm ^ (3 * ε)) ^ n := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ = (2 * C') ^ n * IsTerm ^ (3 * ε * n) := by rw [mul_pow, ← Real.rpow_mul_natCast adj_101]
    _ ≤ IsTerm ^ (η / 8) * IsTerm ^ (3 * η / 8) := by
        apply mul_le_mul h_loc_9582 (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
          (Real.rpow_nonneg adj_101 _) (Real.rpow_nonneg adj_101 _)
    _ = IsTerm ^ (η / 2) := by
        rw [← Real.rpow_add (by linarith)]
        congr 1
        ring

open Classical in
theorem general_linear_finset_condition : AnalyticFieldExtensions_1.GL.modular_divisibility_bound := by
  intro h_arg_13424 hPc h_arg_386 D T N S g I h_loc_10516 h_loc_20917 contains_special_linear_2 hI
  obtain ⟨η, hη, hcard⟩ := contains_special_linear_2
  have hε : 0 < η / (8 * ((D.n : ℝ) + 1)) := by positivity
  obtain ⟨C, hC⟩ := h_arg_386 _ hε
  have h_loc_7038 : η / (8 * ((D.n : ℝ) + 1)) * D.n ≤ η / 8 := by
    have e : η / (8 * ((D.n : ℝ) + 1)) * ((D.n : ℝ) + 1) = η / 8 := by
      rw [← div_div, div_mul_cancel₀ _ (by positivity : ((D.n : ℝ) + 1) ≠ 0)]
    have h1 : η / (8 * ((D.n : ℝ) + 1)) * D.n ≤ η / (8 * ((D.n : ℝ) + 1)) * ((D.n : ℝ) + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) hε.le
    linarith
  have integral_finset : (1 : ℝ) ≤ max C 1 := le_max_right _ _
  let φ : ℕ → X D.n 0 → Fin D.n → ℤ × ℤ :=
    fun m x i => if i ∈ I then (g m x i 0 0, g m x i 1 1) else (0, 0)
  let local_orbit_comparison : ℕ → Finset (Finset (X D.n 0)) :=
    fun m => ((S m).image (φ m)).image (fun v => (S m).filter (fun x => φ m x = v))
  have hcov : ∀ᶠ m in IrreducibleChartCriterion, ((local_orbit_comparison m).card : ℝ) ≤ T m ^ (η / 2) ∧
      ∀ x ∈ S m, ∃ B ∈ local_orbit_comparison m, x ∈ B := by
    have polynomial_relation_iff := h_loc_10516.1.eventually_ge_atTop 2
    have h_le_209 := ((tendsto_rpow_atTop (by positivity : (0 : ℝ) < η / 8)).comp h_loc_10516.1).eventually_ge_atTop
      ((2 * max C 1) ^ D.n)
    filter_upwards [h_loc_20917, hI, polynomial_relation_iff, h_le_209] with m hR hIm h2 h_le_7698
    refine ⟨?_, fun x hx => ⟨(S m).filter (fun y => φ m y = φ m x),
      Finset.mem_image.mpr ⟨φ m x, Finset.mem_image_of_mem _ hx, rfl⟩,
      Finset.mem_filter.mpr ⟨hx, rfl⟩⟩⟩
    by_cases eva_108 : (S m).Nonempty
    · obtain ⟨x0, hx0⟩ := eva_108
      obtain ⟨⟨analytic_polynomial_condition_of_special_linear, h_loc_2247, h_diff⟩, -⟩ := hR x0 hx0
      have h_le_1119 : ∀ i, N m i ≠ 0 := by
        intro i h0
        have hp := (h_diff.2 i).2.2.2.1
        rw [det_real_cast_matrix, h_loc_2247 i, h0] at hp
        simp at hp
      have h_le_6503 : ∀ i, (N m i : ℝ) ≤ 2 * T m ^ 2 := by
        intro i
        have e : (N m i : ℝ) = (g m x0 i 0 0 : ℝ) * (g m x0 i 1 1 : ℝ) -
            (g m x0 i 0 1 : ℝ) * (g m x0 i 1 0 : ℝ) := by
          have hd := h_loc_2247 i
          rw [Matrix.det_fin_two] at hd
          exact_mod_cast hd.symm
        rw [e]
        exact valuation_det_le_mul_prod (analytic_polynomial_condition_of_special_linear i 0 0) (analytic_polynomial_condition_of_special_linear i 0 1) (analytic_polynomial_condition_of_special_linear i 1 0) (analytic_polynomial_condition_of_special_linear i 1 1)
      have hτ : ∀ i, ((N m i).divisors.card : ℝ) ≤ max C 1 * (N m i : ℝ) ^ (η / (8 * ((D.n : ℝ) + 1))) := by
        intro i
        have h1 := hC (N m i) (Nat.one_le_iff_ne_zero.mpr (h_le_1119 i))
        have h3 : C * (N m i : ℝ) ^ (η / (8 * ((D.n : ℝ) + 1))) ≤
            max C 1 * (N m i : ℝ) ^ (η / (8 * ((D.n : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        linarith
      have hsub : (S m).image (φ m) ⊆
          Fintype.piFinset (fun i => if i ∈ I then matrix_function_bound (N m i) else {((0 : ℤ), (0 : ℤ))}) := by
        intro v wed_100
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp wed_100
        rw [Fintype.mem_piFinset]
        intro i
        by_cases hi : i ∈ I
        · simp only [φ, if_pos hi]
          exact mem_factor_pairs_of_mul_eq (h_le_1119 i) (hIm x hx i hi).2
        · simp only [φ, if_neg hi]
          exact Finset.mem_singleton_self _
      have h_loc_20465 := finite_matrix_exponent_estimate (T m) η _ (max C 1) h2 h_loc_7038 hε.le integral_finset h_le_7698 (N m) h_le_6503 hτ I
      have hc1 : (local_orbit_comparison m).card ≤ ((S m).image (φ m)).card := Finset.card_image_le
      have nor_101 := Finset.card_le_card hsub
      have hc3 : ((local_orbit_comparison m).card : ℝ) ≤
          ((Fintype.piFinset (fun i => if i ∈ I then matrix_function_bound (N m i) else {((0 : ℤ), (0 : ℤ))})).card : ℝ) := by
        exact_mod_cast hc1.trans nor_101
      exact hc3.trans h_loc_20465
    · have hS0 : S m = ∅ := Finset.not_nonempty_iff_eq_empty.mp eva_108
      have h_le_1258 : local_orbit_comparison m = ∅ := by simp [local_orbit_comparison, hS0]
      rw [h_le_1258, Finset.card_empty, Nat.cast_zero]
      exact Real.rpow_nonneg (by linarith) _
  obtain ⟨S', hsub, h_loc_15676, exi_115⟩ := hPc (X D.n 0) T h_loc_10516.1 S η hη hcard local_orbit_comparison hcov
  let elliptic_quotient_parameter : ℕ → Fin D.n → ℤ × ℤ := fun m =>
    if h : ∃ v, S' m ⊆ (S m).filter (fun x => φ m x = v) then h.choose else fun _ => (0, 0)
  refine ⟨S', fun m i => (elliptic_quotient_parameter m i).1, fun m i => (elliptic_quotient_parameter m i).2, hsub, h_loc_15676, ?_⟩
  filter_upwards [exi_115] with m hm x hx i hi
  obtain ⟨B, hB, hSB⟩ := hm
  obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hB
  have hex : ∃ v, S' m ⊆ (S m).filter (fun x => φ m x = v) := ⟨v, hSB⟩
  have h_loc_23247 : elliptic_quotient_parameter m = hex.choose := by
    simp only [elliptic_quotient_parameter]
    rw [dif_pos hex]
  have hx' := (Finset.mem_filter.mp (hex.choose_spec hx)).2
  rw [← h_loc_23247] at hx'
  have hxi := congrFun hx' i
  simp only [φ, if_pos hi] at hxi
  show g m x i 0 0 = (elliptic_quotient_parameter m i).1 ∧ g m x i 1 1 = (elliptic_quotient_parameter m i).2
  rw [← hxi]
  exact ⟨rfl, rfl⟩

end

end AnalyticFieldExtensions_1.GL.MatrixIndexSets
