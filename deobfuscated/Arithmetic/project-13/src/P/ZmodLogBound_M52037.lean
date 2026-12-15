import P.AdmissibleScale_M54950
import P.EventuallyAvoidSmallDivisors_M86183
import P.PrimeIdealExtensionStep_M21861

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w_arith.E.PrimeResidueEstimates
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone
open Ari_102.PrimeLocalAnalysis.polynomial_point_condition (prime_ideal_extension_step tra_117 uniform_criterion_of_nonvanishing integral_tuple_of_filtration)
open w_arith.Pri_100 (Ari_100)

theorem zmod_log_bound : affine_chart_condition := by
  intro _ A d C s _ _ k z R Q hf hz hA h_loc_2816 hQ hk hR exh_100 hD
  haveI : Pri_100.has_normalized_inverse_data (2 : ℝ) := ⟨(by norm_num : (2 : ℝ) ≤ ((10 : ℕ) : ℝ)).trans
      (Pri_100.has_normalized_inverse_data.le (x := ((10 : ℕ) : ℝ)))⟩
  have h₀ : (10 : ℕ) ≤ 10 := le_rfl
  have hdvd := Pri_100.eventually_iff_affine_relations.1 (Pri_100.eventually_avoid_small_divisors h₀ 2) s h_loc_2816
  obtain ⟨_, _, _, anti⟩ := Pri_100.eventually_iff_affine_relations.1 Pri_100.eventually_pos_and_antitone s h_loc_2816
  obtain ⟨ht, core_of_structural_hypotheses, h_le_2706⟩ := Pri_100.eventually_iff_affine_relations.1 Pri_100.eventually_scale_bounds s h_loc_2816
  have hl : 2 ≤ s.lam := ht.trans core_of_structural_hypotheses
  have arithmetic_compatibility_of_three_comparisons : ((integral_tuple_of_filtration z R hf hz).arithmetic_compatibility_of_three_comparisons : ℝ) ≤ s.lam * s.lam ^ 2 := by
    have : (integral_tuple_of_filtration z R hf hz).arithmetic_compatibility_of_three_comparisons = k * R := by simp [weighted_atlas_transform.Data_1.arithmetic_compatibility_of_three_comparisons, integral_tuple_of_filtration, tra_117]
    rw [this, Nat.cast_mul]
    gcongr
  have hlo_133 := Pri_100.eventually_iff_affine_relations.1 (Pri_100.eventually_tuple_exception_bound hA h₀ 5
      (Pri_100.arithmetic_function_family_of_intertwining (by intro _ _; omega))) s h_loc_2816
    (integral_tuple_of_filtration z R hf hz) (arithmetic_compatibility_of_three_comparisons.trans (by rw [← pow_succ']; gcongr <;> linarith))
    ((Real.log_le_self (by positivity)).trans ?_) hD
  · refine (hlo_133.eve_100 (hdvd k Q hQ hk exh_100)).mono
        (by linarith [anti (show 1 ≤ 5 by norm_num)]) fun p hp x => ?_
    have hkp : k ≤ p.1 := by
      have : s.J ≤ s.J ^ 10 := le_self_pow₀ (by linarith) (by omega)
      exact_mod_cast hk.trans (h_le_2706.trans (this.trans p.2.1))
    have hc := polynomial_point_condition.fin_three_cast_injective_1 (AlgebraicClosure (ZMod p.1)) p.1 hkp
    let D := tra_117 (M := (A.res p.1).M) hc (fun v => A.map_105 p.1 (z v)) R
      fun v => DenseRationalPlaceSystem.bounded_filtration_map_residue _ (hz v)
    have off : D.uniform_polynomial_criterion ((Q : ℤ), (1 : ℤ)) := uniform_criterion_of_nonvanishing D (fun _ => rfl) fun v h =>
      hp.2 v ((CharP.intCast_eq_zero_iff _ _ _).1 h)
    have h₁ := hp.1 D ⟨fun _ => rfl, fun _ => rfl, rfl⟩ (Q, 1) off
    have e : D.exi_113 ((Q : ℤ), (1 : ℤ)) = int_109 p.1 (prime_ideal_extension_step k) D.z Q := by
      rw [diagonal_fiber_identity p.1 hc (A.res p.1).mass D (fun v => polynomial_point_condition.translation_eq_projective_point_matrix _ v), ← D.fiber_value_eq_of_criterion off,
          Int.cast_one]
    have h₂ := dist_interpolate_int_le_sum p.1 hc D.z x Q
    have h₃ : s.inu_100 5 ≤ 1 := by simpa [Sc.inu_100] using anti (Nat.zero_le 5)
    rw [e] at h₁
    exact (dist_triangle _ _ _).trans ((add_le_add (h₁.trans h₃) h₂).trans_eq (add_comm _ _))
  · calc 2 * ((integral_tuple_of_filtration z R hf hz).H : ℝ) * (integral_tuple_of_filtration z R hf hz).arithmetic_compatibility_of_three_comparisons ≤
          s.lam * s.lam * (s.lam * s.lam ^ 2) := by
          gcongr
          exact hk
      _ = s.lam ^ 5 := by ring
