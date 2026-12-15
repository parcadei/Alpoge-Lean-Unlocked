import P.ModelLiftingPrinciples_M83199
import P.LaurentDerivativeCoeff_M92195
import P.LaurentSeriesSmulEqMul_M17460
import P.ConstantCoeffMul_M95089
import P.ConstantCoeffAevalRatMvPolynomial_M98630

noncomputable section

open MvPolynomial Matrix
open scoped LaurentSeries
open HahnSeries (single)


namespace w_arith.PolynomialLinearAlgebra_1.PolynomialHeights_1.MvPolynomialCoeffMap
open Genus_1 PowerSeriesSubalgebra

variable {R : Type} [CommRing R]

private lemma laurent_derivative_coeff (f : R⸨X⸩) (n : ℤ) :
    (LaurentSeries.derivative R f).coeff n = ((n + 1 : ℤ) : R) * f.coeff (n + 1) := by
  rw [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff, Nat.cast_one,
    Ring.choose_one_right, zsmul_eq_mul]

private lemma derivative_mem_laurent_subalgebra {f : R⸨X⸩} (hf : f ∈ laurent_series_subalgebra R) :
    LaurentSeries.derivative R f ∈ laurent_series_subalgebra R := by
  rw [mem_subalgebra_iff_negative_coeff_zero] at hf ⊢
  intro n hn
  rw [laurent_derivative_coeff]
  rcases lt_or_eq_of_le (show n + 1 ≤ 0 by omega) with h | h
  · rw [hf _ h, mul_zero]
  · rw [h, Int.cast_zero, zero_mul]

private lemma coeff_one_mul_1 {a b : R⸨X⸩} (ha : a ∈ laurent_series_subalgebra R) (hb : b ∈ laurent_series_subalgebra R) :
    (a * b).coeff 1 = a.coeff 1 * b.coeff 0 + a.coeff 0 * b.coeff 1 := by
  have h := congrArg (fun f : R⸨X⸩ => f.coeff 0)
    (DifferentialIntegration.number_field_absolute_value_comparison_2.PolynomialSubstitution_18.laurent_derivative_mul a b)
  simp only [HahnSeries.coeff_add] at h
  rw [constant_coeff_mul (derivative_mem_laurent_subalgebra ha) hb, constant_coeff_mul ha (derivative_mem_laurent_subalgebra hb),
    laurent_derivative_coeff, laurent_derivative_coeff, laurent_derivative_coeff] at h
  simpa using h

private lemma cross_product_apply_cyclic {A : Type} [CommRing A] (a b : Fin 3 → A) (l : Fin 3) :
    (a ⨯₃ b) l = a (l + 1) * b (l + 2) - a (l + 2) * b (l + 1) := by
  fin_cases l <;> simp [cross_apply]

private lemma aeval_scaled_algebra_map_of_homogeneous {A : Type} [CommRing A] [Algebra R A] {σ : Type}
    {P : MvPolynomial σ R} {n : ℕ} (hP : P.IsHomogeneous n) (u : A) (v : σ → A) :
    aeval (fun j => u * v j) P = u ^ n * aeval v P := by
  simp only [aeval_def, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have exists_weighted_homogeneous_monic_relation := hP (mem_support_iff.1 hd)
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  have : ∑ j ∈ d.support, d j = n := by
    rw [← exists_weighted_homogeneous_monic_relation, Finsupp.weight_apply, Finsupp.sum]
    simp
  rw [this]
  ring

private lemma chart_linear_coeff_minor_eq {G : CommonFormallyEtaleHypersurfaceChart R} {x : Fin 3 → R} {X : Fin 3 → R⸨X⸩} {ρ : R⸨X⸩}
    (h : etale_chart_series_condition G x X ρ) (l : Fin 3) :
    x (l + 1) * (X (l + 2)).coeff 1 - x (l + 2) * (X (l + 1)).coeff 1 =
      ρ.coeff 0 * aeval x (pderiv l G) := by
  have hX : ∀ j, X j ∈ laurent_series_subalgebra R := fun j => mem_subalgebra_iff_negative_coeff_zero.2 (h.2.1 j).2
  have hρ : ρ ∈ laurent_series_subalgebra R := mem_subalgebra_iff_negative_coeff_zero.2 h.2.2.1
  have h1 := congrArg (fun f : R⸨X⸩ => f.coeff 0) (congrFun h.2.2.2.2 l)
  simp only [cross_product_apply_cyclic, Pi.smul_apply, smul_eq_mul, prime_factors_at_chart, HahnSeries.coeff_sub] at h1
  rw [constant_coeff_mul (hX _) (derivative_mem_laurent_subalgebra (hX _)),
    constant_coeff_mul (hX _) (derivative_mem_laurent_subalgebra (hX _)),
    constant_coeff_mul hρ (aeval_mem_laurent_subalgebra _ _ hX), constant_coeff_aeval_4 _ _ hX,
    laurent_derivative_coeff, laurent_derivative_coeff] at h1
  have hx : (fun j => (X j).coeff 0) = x := funext fun j => (h.2.1 j).1
  rw [hx, (h.2.1 _).1, (h.2.1 _).1] at h1
  rw [show aeval x (pderiv l G) = eval x (pderiv l G) from rfl]
  simpa using h1

private lemma exists_normalized_laurent_coordinates (hR : IsField R) {δ : ℕ} {G : CommonFormallyEtaleHypersurfaceChart R} (hG : G.IsHomogeneous δ)
    {x : Fin 3 → R} {X : Fin 3 → R⸨X⸩} {ρ : R⸨X⸩} (h : etale_chart_series_condition G x X ρ) (i : Fin 3) (hi : x i ≠ 0) :
    ∃ Y : Fin 3 → R⸨X⸩, (∀ j, Y j ∈ laurent_series_subalgebra R ∧ (Y j).coeff 0 = x j) ∧
      Y i = algebraMap R R⸨X⸩ (x i) ∧ aeval Y G = 0 ∧ exists_lift_of_reduction Y = exists_lift_of_reduction X ∧
      ∀ l, x (l + 1) * (Y (l + 2)).coeff 1 - x (l + 2) * (Y (l + 1)).coeff 1 =
        ρ.coeff 0 * aeval x (pderiv l G) := by
  let _ : Field R := hR.toField
  have hX : ∀ j, X j ∈ laurent_series_subalgebra R := fun j => mem_subalgebra_iff_negative_coeff_zero.2 (h.2.1 j).2
  obtain ⟨z, hz, h_loc_21766⟩ := exists_laurent_inverse_of_unit_coeff (hX i)
    (by rw [(h.2.1 i).1]; exact isUnit_iff_ne_zero.2 hi)
  have hc : ∀ a : R, (algebraMap R R⸨X⸩ a).coeff 0 = a := fun a => by
    rw [algebra_map_eq_single_zero_3]; simp
  have hxz : x i * z.coeff 0 = 1 := by
    have := congrArg (fun f : R⸨X⸩ => f.coeff 0) h_loc_21766
    simp only [constant_coeff_mul (hX i) hz, (h.2.1 i).1] at this
    simpa using this
  set u := algebraMap R R⸨X⸩ (x i) * z with h_arg_6372
  have hu : u ∈ laurent_series_subalgebra R := Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) hz
  have hu0 : u.coeff 0 = 1 := by
    rw [h_arg_6372, constant_coeff_mul (Subalgebra.algebraMap_mem _ _) hz, hc, hxz]
  have huX : ∀ j, (u * X j).coeff 0 = (X j).coeff 0 := fun j => by
    rw [constant_coeff_mul hu (hX j), hu0, one_mul]
  have hunit : IsUnit u := by
    refine IsUnit.of_mul_eq_one (X i * algebraMap R R⸨X⸩ (x i)⁻¹) ?_
    calc u * (X i * algebraMap R R⸨X⸩ (x i)⁻¹)
        = algebraMap R R⸨X⸩ (x i * (x i)⁻¹) * (X i * z) := by rw [h_arg_6372, map_mul]; ring
      _ = 1 := by rw [mul_inv_cancel₀ hi, map_one, h_loc_21766, one_mul]
  refine ⟨fun j => u * X j, fun j => ⟨Subalgebra.mul_mem _ hu (hX j), by rw [huX, (h.2.1 j).1]⟩,
    ?_, ?_, PolynomialReduction_7.reduction_lift_scale X u hunit huX, fun l => ?_⟩
  · simp only [h_arg_6372]
    rw [mul_assoc, mul_comm z, h_loc_21766, mul_one]
  · rw [aeval_scaled_algebra_map_of_homogeneous hG, h.1, mul_zero]
  · simp only
    rw [coeff_one_mul_1 hu (hX _), coeff_one_mul_1 hu (hX _), hu0, (h.2.1 _).1, (h.2.1 _).1,
      ← chart_linear_coeff_minor_eq h l]
    ring

private lemma etale_chart_lift_unique (cells : Genus_1.OppositeUnipotentFactorization.CoreHypotheses) {G : CommonFormallyEtaleHypersurfaceChart R} {x : Fin 3 → R}
    {Y Y' : Fin 3 → R⸨X⸩} {i j k : Fin 3} (hl : ∀ l, l = i ∨ l = j ∨ l = k) (hjk : j ≠ k)
    (hik : i ≠ k) (hY : ∀ l, Y l ∈ laurent_series_subalgebra R ∧ (Y l).coeff 0 = x l)
    (hY' : ∀ l, Y' l ∈ laurent_series_subalgebra R ∧ (Y' l).coeff 0 = x l)
    (h_le_3682 : Y i = algebraMap R R⸨X⸩ (x i)) (h_arg_574 : Y' i = algebraMap R R⸨X⸩ (x i))
    (h_loc_22666 : aeval Y G = 0) (h_arg_11757 : aeval Y' G = 0) (hj : IsUnit ((Y j).coeff 1))
    (hj' : IsUnit ((Y' j).coeff 1)) (hk : IsUnit (aeval x (pderiv k G))) :
    ∃ (μ : Rˣ) (Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩), has_unit_multiplier μ Φ ∧ (fun l => Φ (Y l)) = Y' := by
  have hc : ∀ (a : R) (n : ℤ), (algebraMap R R⸨X⸩ a).coeff n = if n = 0 then a else 0 := by
    intro a n
    rw [algebra_map_eq_single_zero_3, HahnSeries.coeff_single]
    split_ifs <;> simp_all
  have param : ∀ Z : Fin 3 → R⸨X⸩, (∀ l, Z l ∈ laurent_series_subalgebra R ∧ (Z l).coeff 0 = x l) →
      IsUnit ((Z j).coeff 1) → ∃ (μ : Rˣ) (Ψ : R⸨X⸩ ≃ₐ[R] R⸨X⸩), has_unit_multiplier μ Ψ ∧
        Ψ (single 1 1) = Z j - algebraMap R R⸨X⸩ (x j) := by
    intro Z int_109 h_mem_858
    obtain ⟨Ψ, ⟨hΨ, h_loc_5081⟩, -⟩ := cells.specializes_to_endomorphism_polynomial.ring_law R h_mem_858.unit (Z j - algebraMap R R⸨X⸩ (x j))
      (by rw [HahnSeries.coeff_sub, hc]; simp) (fun n hn => by
        rw [HahnSeries.coeff_sub, hc]
        rcases lt_or_eq_of_le (show n ≤ 0 by omega) with h | rfl
        · rw [mem_subalgebra_iff_negative_coeff_zero.1 (int_109 j).1 n h]; simp [h.ne]
        · rw [(int_109 j).2]; simp)
    exact ⟨_, Ψ, hΨ, h_loc_5081⟩
  obtain ⟨μ, Ψ, hΨ, h_loc_5081⟩ := param Y hY hj
  obtain ⟨μ', h_loc_7724, h_loc_20096, h_arg_5559⟩ := param Y' hY' hj'
  have exists_bihomogeneous_coordinates := cells.specializes_to_endomorphism_polynomial.submodule_eq_2 R
  have hsymm := ((exists_bihomogeneous_coordinates.2 μ).2 Ψ hΨ).1
  have hΦ := ((exists_bihomogeneous_coordinates.2 μ⁻¹).2 Ψ.symm hsymm).2.1 μ' h_loc_7724 h_loc_20096
  set Φ := Ψ.symm.trans h_loc_7724 with h_arg_12975
  have h_analytic_2 : ∀ a : R, Φ (algebraMap R R⸨X⸩ a) = algebraMap R R⸨X⸩ a := fun a => Φ.commutes a
  have h_loc_17891 : Φ (Y j) = Y' j := by
    have e : Y j = (Y j - algebraMap R R⸨X⸩ (x j)) + algebraMap R R⸨X⸩ (x j) := by ring
    rw [e, map_add, h_analytic_2, ← h_loc_5081, h_arg_12975, AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply, h_arg_5559]
    ring
  have h_inj_59 : Φ (Y i) = Y' i := by rw [h_le_3682, h_analytic_2, h_arg_574]
  have h_loc_22581 : ∀ l, Φ (Y l) ∈ laurent_series_subalgebra R ∧ (Φ (Y l)).coeff 0 = x l := fun l => by
    have := hΦ 0 (Y l) (mem_subalgebra_iff_negative_coeff_zero.1 (hY l).1)
    refine ⟨mem_subalgebra_iff_negative_coeff_zero.2 this.1, ?_⟩
    rw [this.2, zpow_zero, Units.val_one, one_mul, (hY l).2]
  refine ⟨_, Φ, hΦ, MvPolynomialToPolynomial_1.simple_root_coordinate_unique G _ Y' k (fun l => (h_loc_22581 l).1)
    (fun l => (hY' l).1) (fun l hl' => ?_) (by rw [(h_loc_22581 k).2, (hY' k).2]) ?_ h_arg_11757 ?_⟩
  · rcases hl l with rfl | rfl | rfl
    · exact h_inj_59
    · exact h_loc_17891
    · exact absurd rfl hl'
  · have := comp_aeval_apply (Φ : R⸨X⸩ →ₐ[R] R⸨X⸩) (f := Y) G
    rw [h_loc_22666, map_zero] at this
    exact this.symm
  · rw [constant_coeff_aeval_4 _ _ (fun l => (h_loc_22581 l).1)]
    have : (fun l => (Φ (Y l)).coeff 0) = x := funext fun l => (h_loc_22581 l).2
    rw [this]
    exact hk

private lemma fin_three_cyclic_add (i : Fin 3) :
    i + 1 + 1 = i + 2 ∧ i + 1 + 2 = i ∧ i + 2 + 1 = i ∧ i + 2 + 2 = i + 1 := by
  fin_cases i <;> decide

private lemma fin_three_cyclic_cases_2 (i : Fin 3) :
    (∀ l, l = i ∨ l = i + 1 ∨ l = i + 2) ∧ i + 1 ≠ i + 2 ∧ i ≠ i + 2 ∧ i ≠ i + 1 := by
  fin_cases i <;> decide

theorem compare_etale_chart_series (cells : Genus_1.OppositeUnipotentFactorization.CoreHypotheses) (hR : IsField R) {δ : ℕ} {G : CommonFormallyEtaleHypersurfaceChart R}
    (hG : G.IsHomogeneous δ) {x : Fin 3 → R} {X X' : Fin 3 → R⸨X⸩} {ρ ρ' : R⸨X⸩}
    (hX : etale_chart_series_condition G x X ρ) (hX' : etale_chart_series_condition G x X' ρ') (hx : x ≠ 0) (hg : prime_factors_at_chart G x ≠ 0) :
    ∃ (μ : Rˣ) (Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩), has_unit_multiplier μ Φ ∧
      (exists_lift_of_reduction X).map (Φ : R⸨X⸩ →ₐ[R] R⸨X⸩) = exists_lift_of_reduction X' := by
  let _ : Field R := hR.toField
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
  obtain ⟨Y, hY, h_le_3682, h_loc_22666, h_arg_14637, h_exists_169⟩ := exists_normalized_laurent_coordinates hR hG hX i hi
  obtain ⟨Y', hY', h_arg_574, h_arg_11757, h_arg_3362, h_arg_7709⟩ := exists_normalized_laurent_coordinates hR hG hX' i hi
  obtain ⟨e1, e2, spe_100, finite_prime_condition_of_max_valuation_diff⟩ := fin_three_cyclic_add i
  obtain ⟨hl, h12, h_ne_143, hei_103⟩ := fin_three_cyclic_cases_2 i
  suffices ∃ (μ : Rˣ) (Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩), has_unit_multiplier μ Φ ∧ (fun l => Φ (Y l)) = Y' by
    obtain ⟨μ, Φ, hΦ, h_arg_7162⟩ := this
    have is_unit_of_matrix_base_change := PolynomialReduction_7.map_reduction_lift Y Φ (fun l => by
      have := hΦ 0 (Y l) (mem_subalgebra_iff_negative_coeff_zero.1 (hY l).1)
      rw [this.2, zpow_zero, Units.val_one, one_mul])
    refine ⟨μ, Φ, hΦ, ?_⟩
    rw [← h_arg_14637, is_unit_of_matrix_base_change, ← h_arg_3362]
    exact congrArg exists_lift_of_reduction h_arg_7162
  have rel : ∀ (Z : Fin 3 → R⸨X⸩) (r : R), Z i = algebraMap R R⸨X⸩ (x i) →
      (∀ l, x (l + 1) * (Z (l + 2)).coeff 1 - x (l + 2) * (Z (l + 1)).coeff 1 =
        r * aeval x (pderiv l G)) →
      -(x i * (Z (i + 2)).coeff 1) = r * aeval x (pderiv (i + 1) G) ∧
        x i * (Z (i + 1)).coeff 1 = r * aeval x (pderiv (i + 2) G) ∧
        r * (x i * aeval x (pderiv i G) + x (i + 1) * aeval x (pderiv (i + 1) G) +
          x (i + 2) * aeval x (pderiv (i + 2) G)) = 0 := by
    intro Z r int_109 hZc
    have hci : (Z i).coeff 1 = 0 := by rw [int_109, algebra_map_eq_single_zero_3]; simp
    have a := hZc (i + 1)
    have b := hZc (i + 2)
    have c := hZc i
    rw [e1, e2, hci] at a
    rw [spe_100, finite_prime_condition_of_max_valuation_diff, hci] at b
    refine ⟨by linear_combination a, by linear_combination b, ?_⟩
    linear_combination (-x i) * c + (-x (i + 1)) * a + (-x (i + 2)) * b
  have h_lt_505 : ρ.coeff 0 ≠ 0 := hX.2.2.2.1.ne_zero
  have h_loc_12009 : ρ'.coeff 0 ≠ 0 := hX'.2.2.2.1.ne_zero
  obtain ⟨a, b, d⟩ := rel Y _ h_le_3682 h_exists_169
  obtain ⟨a', b', -⟩ := rel Y' _ h_arg_574 h_arg_7709
  have h_loc_7661 := (mul_eq_zero.1 d).resolve_left h_lt_505
  by_cases h2 : aeval x (pderiv (i + 2) G) = 0
  · have h1 : aeval x (pderiv (i + 1) G) ≠ 0 := by
      intro h1
      apply hg
      have h0 : aeval x (pderiv i G) = 0 := by
        rw [h1, h2, mul_zero, mul_zero, add_zero, add_zero] at h_loc_7661
        exact (mul_eq_zero.1 h_loc_7661).resolve_left hi
      funext l
      rcases hl l with rfl | rfl | rfl
      · exact h0
      · exact h1
      · exact h2
    refine etale_chart_lift_unique cells (i := i) (j := i + 2) (k := i + 1)
      (fun l => by rcases hl l with h | h | h <;> simp [h]) h12.symm hei_103 hY hY' h_le_3682 h_arg_574 h_loc_22666 h_arg_11757
      (isUnit_iff_ne_zero.2 fun hc => ?_) (isUnit_iff_ne_zero.2 fun hc => ?_) (isUnit_iff_ne_zero.2 h1)
    · rw [hc, mul_zero, neg_zero] at a
      exact mul_ne_zero h_lt_505 h1 a.symm
    · rw [hc, mul_zero, neg_zero] at a'
      exact mul_ne_zero h_loc_12009 h1 a'.symm
  · refine etale_chart_lift_unique cells (i := i) (j := i + 1) (k := i + 2) hl h12 h_ne_143 hY hY' h_le_3682 h_arg_574
      h_loc_22666 h_arg_11757 (isUnit_iff_ne_zero.2 fun hc => ?_) (isUnit_iff_ne_zero.2 fun hc => ?_)
      (isUnit_iff_ne_zero.2 h2)
    · rw [hc, mul_zero] at b
      exact mul_ne_zero h_lt_505 h2 b.symm
    · rw [hc, mul_zero] at b'
      exact mul_ne_zero h_loc_12009 h2 b'.symm

end w_arith.PolynomialLinearAlgebra_1.PolynomialHeights_1.MvPolynomialCoeffMap
