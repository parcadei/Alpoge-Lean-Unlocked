import P.LaurentSeriesSmulEqMul_M45309
import P.AevalPderivPolynomialAeval_M24923

noncomputable section

namespace w_arith.PolynomialLinearAlgebra_1.ConePolynomialSystem

open MeasureTheory Set Filter Topology Metric Polynomial
open scoped LaurentSeries ENNReal ComplexOrder
open Genus_1 ArithmeticProducts
open Hyperbolic_1 (Space_1 exists_bounded_radical_certificate)
open Genus_1 ArithmeticProducts
open Hyperbolic_1 (Space_1 exists_bounded_radical_certificate)

namespace analytic_differentiation

theorem norm_comparable_to_pow_near_zero {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (eva_108 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), f s ≠ 0) :
    ∃ m : ℕ, ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∀ᶠ s in 𝓝 (0 : ℂ),
      a * ‖s‖ ^ m ≤ ‖f s‖ ∧ ‖f s‖ ≤ b * ‖s‖ ^ m := by
  have hnz : ¬ ∀ᶠ z in 𝓝 (0 : ℂ), f z = 0 := by
    intro h
    obtain ⟨z, hz⟩ := (eva_108.and (nhdsWithin_le_nhds h)).exists
    exact hz.1 hz.2
  obtain ⟨n, u, hu, hu0, hfu⟩ := hf.exists_eventuallyEq_pow_smul_nonzero_iff.mpr hnz
  have hpos : 0 < ‖u 0‖ := norm_pos_iff.mpr hu0
  have hc := hu.continuousAt.norm
  have h1 : ∀ᶠ z in 𝓝 (0 : ℂ), ‖u 0‖ / 2 < ‖u z‖ := hc.eventually (lt_mem_nhds (by linarith))
  have h2 : ∀ᶠ z in 𝓝 (0 : ℂ), ‖u z‖ < 2 * ‖u 0‖ := hc.eventually (gt_mem_nhds (by linarith))
  refine ⟨n, ‖u 0‖ / 2, by positivity, 2 * ‖u 0‖, by positivity, ?_⟩
  filter_upwards [hfu, h1, h2] with z hz coordinate_height_bound_one hz2
  rw [hz, sub_zero, smul_eq_mul, norm_mul, norm_pow]
  have := pow_nonneg (norm_nonneg z) n
  constructor <;> nlinarith

theorem coordinate_derivative_of_simple_root {N : ℕ} (hN : 0 < N) {P : ℂ → Prop} (h : ∀ᶠ s in 𝓝[≠] (0 : ℂ), P (s ^ N)) :
    ∀ᶠ t in 𝓝[≠] (0 : ℂ), P t := by
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h ⊢
  obtain ⟨ε, hε, hP⟩ := h
  refine ⟨ε ^ N, by positivity, fun t ht exc_101 => ?_⟩
  obtain ⟨s, rfl⟩ := IsAlgClosed.exists_pow_nat_eq t hN
  refine hP ?_ ?_
  · rw [dist_zero_right] at ht ⊢
    rw [norm_pow] at ht
    exact (pow_lt_pow_iff_left₀ (norm_nonneg _) hε.le hN.ne').mp ht
  · simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at exc_101 ⊢
    rintro rfl
    exact exc_101 (zero_pow hN.ne')

theorem rpow_add_div_cancel {q : ℝ} (hq : 0 < q) {N : ℕ} (hN : 0 < N) (w m : ℕ) (e : ℤ) :
    (q ^ N) ^ ((w : ℝ) * ((e : ℝ) / N + (m : ℝ) / N)) = (q ^ (e : ℝ) * q ^ m) ^ w := by
  rw [← Real.rpow_natCast_mul hq.le]
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have : (N : ℝ) * ((w : ℝ) * ((e : ℝ) / N + (m : ℝ) / N)) = ((e : ℝ) + (m : ℝ)) * (w : ℕ) := by
    field_simp
  rw [this, Real.rpow_mul_natCast hq.le, Real.rpow_add hq, Real.rpow_natCast]

theorem rpow_sub_div_mul_sq {q : ℝ} (hq : 0 < q) {N : ℕ} (hN : 0 < N) (P m : ℕ) (e : ℤ) :
    (q ^ N) ^ (2 * ((P : ℝ) * ((e : ℝ) / N) - (m : ℝ) / N)) * (q ^ m) ^ 2 =
      (q ^ (e : ℝ)) ^ (2 * P) := by
  rw [← Real.rpow_natCast_mul hq.le, ← Real.rpow_mul_natCast hq.le, ← pow_mul,
    ← Real.rpow_natCast q (m * 2), ← Real.rpow_add hq]
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  congr 1
  push_cast
  field_simp
  ring

end analytic_differentiation

theorem analytic_differentiation : analytic_map_regularity_condition := by
  intro h_loc_23519 h_arg_8425 hNB g N e C C' hg hM hC
  obtain ⟨hN, r, hr, hdiff, com_102, Φ, hcont, hiso⟩ := hM
  set μ : ℂ → ℂˣ := fun s => if h : s = 0 then 1 else Units.mk0 s h ^ e with hμ
  have h_loc_11211 : ∀ s : ℂ, s ≠ 0 → ‖((μ s : ℂˣ) : ℂ)‖ = ‖s‖ ^ (e : ℝ) := by
    intro s hs
    simp only [hμ, hs, ↓reduceDIte, Units.val_zpow_eq_zpow_val, Units.val_mk0, norm_zpow,
      Real.rpow_intCast]
  have analytic_geometry : C ((0 : ℂ) ^ N) = C 0 := by rw [zero_pow hN.ne']
  have h_loc_19040 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), s ≠ 0 ∧ ‖s‖ < r := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (ball_mem_nhds (0 : ℂ) hr)]
      with s hs hs'
    exact ⟨hs, by simpa using hs'⟩
  have h_loc_17480 : ∀ s : ℂ, s ≠ 0 → ‖s‖ < r → (C (s ^ N)).OrderedFamilyIso (C' s) (μ s) (Φ s) := by
    intro s hs hsr
    have := hiso (Units.mk0 s hs) hsr
    simpa [hμ, hs] using this
  have hdisc : pair_decomposition_family_condition C' := ⟨r, hr, hdiff, com_102⟩
  have finite_set_condition_7 := fun j w => hNB g (fun s => C (s ^ N)) C' μ j w hg hdisc (by
    filter_upwards [h_loc_19040] with s hs
    refine ⟨(hC _).1, (hC _).2.1, (hC _).2.2.1, ?_, Φ s, h_loc_17480 s hs.1 hs.2⟩
    simp only [analytic_geometry]; exact (hC _).2.2.2.1)
  obtain ⟨han, -⟩ := finite_set_condition_7 0 0
  obtain ⟨m, a, ha, b, hb, hab⟩ := analytic_differentiation.norm_comparable_to_pow_near_zero han (by
    obtain ⟨M, hM⟩ := (finite_set_condition_7 0 0).2
    exact hM.mono fun s hs => hs.1)
  simp only [analytic_geometry] at hab
  have h_loc_8800 : ∀ s, row_100 (C' s) (C (s ^ N)) = row_100 (C' s) (C 0) := by
    intro s; simp only [row_100, localized_indicator_weight_sub_eq, (hC (s ^ N)).2.2.2.1]
  have hpos : ∀ s, ∑ a, localized_indicator_weight_sub_eq (C (s ^ N)) a = ∑ a, localized_indicator_weight_sub_eq (C 0) a := by
    intro s; simp only [localized_indicator_weight_sub_eq, (hC (s ^ N)).2.2.2.1]
  refine ⟨(m : ℝ) / N, by positivity, fun j w => ?_, ?_⟩
  · obtain ⟨-, M, hM⟩ := finite_set_condition_7 j w
    refine ⟨M / a ^ w, analytic_differentiation.coordinate_derivative_of_simple_root hN ?_⟩
    filter_upwards [hM, h_loc_19040, nhdsWithin_le_nhds hab] with s hs hs' hab'
    simp only [analytic_geometry] at hs
    have hq : 0 < ‖s‖ := norm_pos_iff.mpr hs'.1
    rw [norm_pow, analytic_differentiation.rpow_add_div_cancel hq hN, le_div_iff₀ (by positivity)]
    calc ‖(C (s ^ N)).c j w‖ * (‖s‖ ^ (e : ℝ) * ‖s‖ ^ m) ^ w * a ^ w
        = ‖(C (s ^ N)).c j w‖ * (‖s‖ ^ (e : ℝ) * (a * ‖s‖ ^ m)) ^ w := by ring
      _ ≤ ‖(C (s ^ N)).c j w‖ * (‖s‖ ^ (e : ℝ) * ‖row_100 (C' s) (C 0)‖) ^ w := by
          gcongr; exact hab'.1
      _ = ‖(↑(μ s) * row_100 (C' s) (C 0)) ^ w * (C (s ^ N)).c j w‖ := by
          rw [norm_mul, norm_pow, norm_mul, h_loc_11211 s hs'.1]; ring
      _ ≤ M := hs.2
  · obtain ⟨c, hc, h_mem_1800⟩ := h_arg_8425 g C' hg hdisc
    refine ⟨c / b ^ 2, by positivity, analytic_differentiation.coordinate_derivative_of_simple_root hN ?_⟩
    obtain ⟨-, M, hM⟩ := finite_set_condition_7 0 0
    filter_upwards [hM, h_loc_19040, nhdsWithin_le_nhds hab, nhdsWithin_le_nhds h_mem_1800]
      with s hs hs' hab' h_le_7681 H hH
    simp only [analytic_geometry] at hs
    have hq : 0 < ‖s‖ := norm_pos_iff.mpr hs'.1
    have hsr : s ∈ ball (0 : ℂ) r := mem_ball_zero_iff.mpr hs'.2
    have hint' : IsIntegrallyClosed (C' s).ring := by
      have h1 := (hC (s ^ N)).2.2.2.2
      rw [← (h_loc_17480 s hs'.1 hs'.2).2]
      exact @IsIntegrallyClosed.of_equiv _ _ _ _
        ((Φ s).subalgebraMap (C (s ^ N)).ring).toRingEquiv h1
    obtain ⟨H', h_le_7456⟩ := (h_loc_23519 g (C' s) (com_102 s hsr).2 hint').1
    have heq := (h_loc_23519 g (C (s ^ N)) (hC _).1 (hC _).2.2.2.2).2 (C' s) (μ s) (Φ s) H H'
      (hC _).2.1 (com_102 s hsr).2 (h_loc_17480 s hs'.1 hs'.2) hH h_le_7456
    rw [h_loc_8800, hpos, h_loc_11211 s hs'.1] at heq
    have hc' := h_le_7681 H' h_le_7456
    have h_lt_203 : 0 < ‖row_100 (C' s) (C 0)‖ := norm_pos_iff.mpr hs.1
    have key := analytic_differentiation.rpow_sub_div_mul_sq hq hN (∑ a, localized_indicator_weight_sub_eq (C 0) a) m e
    rw [norm_pow]
    set X := (‖s‖ ^ N) ^ (2 * (((∑ a, localized_indicator_weight_sub_eq (C 0) a : ℕ) : ℝ) * ((e : ℝ) / N) - (m : ℝ) / N))
    set Y := ‖s‖ ^ m
    set A2 := (‖s‖ ^ (e : ℝ)) ^ (2 * ∑ a, localized_indicator_weight_sub_eq (C 0) a)
    set m768693 := ‖row_100 (C' s) (C 0)‖
    have hA : A2 * c ≤ A2 * H'.det.re := mul_le_mul_of_nonneg_left hc' (by positivity)
    have h_le_1959 : m768693 ^ 2 ≤ (b * Y) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hab'.2 2
    have analytic_polynomial_condition_of_special_linear : b ≠ 0 := hb.ne'
    refine le_of_mul_le_mul_right ?_ (pow_pos h_lt_203 2)
    calc c / b ^ 2 * X * m768693 ^ 2 ≤ c / b ^ 2 * X * (b * Y) ^ 2 := by gcongr
      _ = c * (X * Y ^ 2) := by field_simp
      _ = A2 * c := by rw [key]; ring
      _ ≤ A2 * H'.det.re := hA
      _ = H.det.re * m768693 ^ 2 := heq.symm

end w_arith.PolynomialLinearAlgebra_1.ConePolynomialSystem
