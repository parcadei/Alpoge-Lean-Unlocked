import P.PrimeIdealExtensionStep_M21861
import P.EvalAppendRenameRight_M50171
import P.EventuallyNumberFieldApproximation_M74777
import P.EventuallyAvoidSmallDivisors_M74735

section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.polynomial_point_condition
variable [w_arith.Pri_100.Ari_100]
open MetricCone
variable {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {C : ℝ} {n C₀ : ℕ}
theorem _root_.w_arith.Pri_100.uniform_measure_of_box_bounds (hA : UniformBoxBounds d C) (c : ℕ)
    [w_arith.Pri_100.has_normalized_inverse_data (C : ℝ)] : ∃ C' : ℕ, C' = 7 * c + 1 ∧
        (∀ᶠ s : Sc in w_arith.Pri_100.valuation_bound_of_canonical_data, ∀ {k : ℕ} (E : DenseRationalPlaceSystem.IntegralUnimodularTuple A k) (R Q : ℕ),
    1 ≤ Q → (∀ v, E.R v = R) → (∀ v, E.exists_factorial_unit_threshold_of_std v = !![1, ((v : ℕ) : ℤ); 0, 1]) → E.H = k → (k : ℝ) ≤
        s.lam ^ c →
    (R : ℝ) ≤ s.lam ^ c → d.D (E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin (Q, 1))) ≤ ∑ v, d.D (E.z v) +
      Real.log Q * (isi_100 (E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin (Q, 1))).exists_maximal_ideal_of_valuation *
          (∑ v, isi_100 (E.z v).exists_maximal_ideal_of_valuation - isi_100 (E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin (Q, 1))).exists_maximal_ideal_of_valuation)) +
      s.lam ^ C') := by
  refine ⟨7 * c + 1, by omega, ?_⟩
  filter_upwards [w_arith.Pri_100.eventually_le_scale_parameter (8 * C) (w_arith.Pri_100.eight_mul_le_scale C),
    w_arith.Pri_100.eventually_le_scale_parameter 1 (w_arith.Pri_100.le_threshold_of_le_million (by norm_num))] with s hC h1 k E R Q hQ hR hg
        hH hk hR'
  refine (box_height_log_bound hA E hQ hR hg).trans (add_le_add_right ?_ _)
  have hl : 1 ≤ s.lam ^ c := one_le_pow₀ h1
  have := hA.nonneg
  have h₀ : 0 ≤ prime_measure_bound C k R k := by
    have h₃ : 0 ≤ Real.log (2 * k) := by exact_mod_cast Real.log_natCast_nonneg (2 * k)
    have h₄ : 0 ≤ Real.log (2 * k * R) := by exact_mod_cast Real.log_natCast_nonneg (2 * k * R)
    unfold prime_measure_bound
    positivity
  calc (k + 1) * prime_measure_bound C k R E.H ≤ (s.lam ^ c + s.lam ^ c) * (4 * C * (s.lam ^ c) ^ 6) := by
        rw [hH]
        gcongr
        exact prime_measure_bound_le hA.nonneg hl hk hR'
    _ = 8 * C * s.lam ^ (7 * c) := by ring
    _ ≤ s.lam * s.lam ^ (7 * c) := by gcongr
    _ = s.lam ^ (7 * c + 1) := by ring
variable (hA : UniformBoxBounds d C) (h₀ : 10 ≤ C₀)
include h₀
theorem _root_.w_arith.Pri_100.eventually_avoid_small_divisors (C₁ : ℝ)
    [w_arith.Pri_100.has_normalized_inverse_data (C₁ : ℝ)] : ∀ᶠ s : Sc in w_arith.Pri_100.valuation_bound_of_canonical_data, ∀ k Q : ℕ, 1 ≤ Q → (k : ℝ) ≤ s.lam →
        Real.log Q ≤ C₁ * s.J →
    hol_101 (s.inu_100 1) fun p : TupleClosureAxioms C₀ s.J => ∀ v : Fin k, ¬ ((p.1.1 : ℕ) : ℤ) ∣ (Q : ℤ) + (v : ℕ) := by
  filter_upwards [w_arith.Pri_100.eventually_ninth_pow_le_bound h₀,
    w_arith.Pri_100.eventually_le_scale (2 * C₁ + 2) (w_arith.Pri_100.twice_add_two_le_threshold C₁),
    w_arith.Pri_100.eventually_mul_pow_le_scale 1 2 (w_arith.Pri_100.le_threshold_of_le_million (by norm_num)) (w_arith.Pri_100.arithmetic_function_family_of_intertwining (by intro _ _; omega)),
    w_arith.Pri_100.eventually_scale_bounds] with s hn hC h2 ⟨ht, core_of_structural_hypotheses, h_le_2706⟩ k Q hQ hk exh_100
  have hl : 0 < s.lam := by linarith
  have blo_104 : 1 ≤ s.J := by linarith
  have hQ' : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have one : ∀ v : Fin k, hol_101 (s.inu_100 2) fun p : TupleClosureAxioms C₀ s.J =>
      ¬ ((p.1.1 : ℕ) : ℤ) ∣ (Q : ℤ) + (v : ℕ) := fun v => by
    refine hol_101.exists_coeff_not_dvd (by omega) ?_
    have wed_100 : ((v : ℕ) : ℝ) ≤ s.J := (Nat.cast_le.2 v.2.le).trans (hk.trans h_le_2706)
    have height_cons_one_le_sum : (0 : ℝ) ≤ (v : ℕ) := Nat.cast_nonneg _
    have h₁ : Real.log |(((Q : ℤ) + (v : ℕ) : ℤ) : ℝ)| ≤ Real.log Q + (v : ℕ) := by
      push_cast
      rw [abs_of_pos (by linarith)]
      calc Real.log (Q + (v : ℕ)) ≤ Real.log (Q * ((v : ℕ) + 1)) :=
            Real.log_le_log (by linarith) (by nlinarith)
        _ = Real.log Q + Real.log ((v : ℕ) + 1) := Real.log_mul (by linarith) (by linarith)
        _ ≤ _ := by linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < (v : ℕ) + 1 by linarith)]
    have h₂ : s.J ^ 2 ≤ s.inu_100 2 * s.J ^ 9 := by
      rw [Sc.inu_100, inv_pow, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
      calc s.J ^ 2 * s.lam ^ 2 ≤ s.J ^ 2 * s.J := by gcongr; linarith
        _ = s.J ^ 3 := by ring
        _ ≤ _ := pow_le_pow_right₀ blo_104 (by norm_num)
    have h₃ : 0 ≤ s.inu_100 2 := by unfold Sc.inu_100; positivity
    calc _ ≤ (2 * C₁ + 2) * s.J := by linarith
      _ ≤ s.J * s.J := by gcongr
      _ ≤ s.inu_100 2 * s.J ^ 9 := by rwa [← sq]
      _ ≤ _ := by gcongr
  refine (hol_101.outside_exception_forall one).mono ?_ fun _ h => h
  calc k * s.inu_100 2 ≤ s.lam * s.lam⁻¹ ^ 2 := by unfold Sc.inu_100; gcongr
    _ = s.inu_100 1 := by unfold Sc.inu_100; field_simp
include hA
end Ari_102.PrimeLocalAnalysis.polynomial_point_condition
