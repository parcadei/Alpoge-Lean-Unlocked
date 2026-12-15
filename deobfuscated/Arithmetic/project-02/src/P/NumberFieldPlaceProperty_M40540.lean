import P.ExistsCountableCompatibleExtension_M08416
import P.InfinitePlaceApplyLeHouse_M10255
import P.NumberFieldDegreeConditionHolds_M52525

open scoped BigOperators
noncomputable section
namespace w_arith.Flat
open Ari_102 NumberField translated_modular_norm w_arith.AllDegreesForm_1 Module
open w_arith.AllDegreesForm_1.finsupp_integer_weight_compatibility.number_ring_condition.local_coordinates_polynomial_valuation_bound (infinite_place_apply_le_house_1 house_le_of_forall_norm_le generator_bound_of_house_le)

namespace is_unramified_extension

private lemma le_exp_pos_log {x : ℝ} (hx : 0 ≤ x) : x ≤ Real.exp (Real.posLog x) := by
  rw [Real.posLog_eq_log_max_one hx, Real.exp_log (lt_max_of_lt_left one_pos)]
  exact le_max_right _ _

end is_unramified_extension

open is_unramified_extension in
theorem number_field_place_property_1 : prime_set_support_condition := by
  intro h_le_1228 F _ _ Φ _ y u N b hu hb
  have hu' : (u : F) ≠ 0 := by exact_mod_cast hu
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have analytic_polynomial_condition_of_special_linear : 0 ≤ (Fintype.card Φ : ℝ) * b := by
    rcases isEmpty_or_nonempty Φ with hΦ | ⟨⟨f⟩⟩
    · simp
    · refine mul_nonneg (Nat.cast_nonneg _) ?_
      have h0 : 0 ≤ ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.posLog (v (y f : F)) :=
        Finset.sum_nonneg fun v _ => mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg
      have h1 := hb f
      exact le_of_mul_le_mul_left (by linarith : finrank ℚ F * (0 : ℝ) ≤ finrank ℚ F * b) hd
  set A : ℝ := lie_hom_of_commutator u + Fintype.card Φ * b with h_arg_14139
  have hA : 0 ≤ A := add_nonneg (translated_modular_norm.integer_invariant_nonneg u) analytic_polynomial_condition_of_special_linear
  set s : InfinitePlace F → ℝ := fun w => ∑ f, Real.posLog (w (y f : F)) with h_arg_579
  have hs : ∀ w, 0 ≤ s w := fun w => Finset.sum_nonneg fun f _ => Real.posLog_nonneg
  set iterated_twisted_derivation : InfinitePlace F → ℝ := fun w => Real.exp (A - s w)
  set I : FractionalIdeal (nonZeroDivisors (𝓞 F)) F :=
    FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (u : F) with hI
  have hI0 : I ≠ 0 := by rw [hI, Ne, FractionalIdeal.spanSingleton_eq_zero_iff]; exact hu'
  have h_loc_2456 : (∑ w : InfinitePlace F, (w.mult : ℝ)) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have hS : ∑ w : InfinitePlace F, (w.mult : ℝ) * s w ≤ Fintype.card Φ * (finrank ℚ F * b) := by
    simp only [h_arg_579, Finset.mul_sum]
    rw [Finset.sum_comm]
    calc _ ≤ ∑ _f : Φ, finrank ℚ F * b := Finset.sum_le_sum fun f _ => hb f
      _ = _ := by simp [Finset.sum_const, Finset.card_univ]
  have hnorm : ((FractionalIdeal.absNorm I : ℚ) : ℝ) ≤ ∏ w : InfinitePlace F, iterated_twisted_derivation w ^ w.mult := by
    have e : ((FractionalIdeal.absNorm I : ℚ) : ℝ) = ∏ w : InfinitePlace F, w (u : F) ^ w.mult := by
      rw [hI, FractionalIdeal.absNorm_span_singleton, InfinitePlace.prod_eq_abs_norm]
    have parabolic_lie_automorphism_exp_of_nilpotent_ad : ∏ w : InfinitePlace F, iterated_twisted_derivation w ^ w.mult = Real.exp (∑ w : InfinitePlace F, (w.mult : ℝ) * (A - s w)) := by
      rw [Real.exp_sum]
      refine Finset.prod_congr rfl fun w _ => ?_
      rw [Real.exp_nat_mul]
    have coefficient_linear_map_3 : ∑ w : InfinitePlace F, (w.mult : ℝ) * (A - s w) =
        finrank ℚ F * A - ∑ w : InfinitePlace F, (w.mult : ℝ) * s w := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, h_loc_2456]
    rw [e, parabolic_lie_automorphism_exp_of_nilpotent_ad, coefficient_linear_map_3]
    calc ∏ w : InfinitePlace F, w (u : F) ^ w.mult ≤ ∏ w : InfinitePlace F, Real.exp (lie_hom_of_commutator u) ^ w.mult := by
          refine Finset.prod_le_prod₀ (fun w _ => pow_nonneg (AbsoluteValue.nonneg _ _) _) fun w _ => ?_
          refine pow_le_pow_left₀ (AbsoluteValue.nonneg _ _) ?_ _
          rw [lie_hom_of_commutator, Real.exp_log (lt_max_of_lt_left one_pos)]
          exact (infinite_place_apply_le_house_1 w _).trans (le_max_right _ _)
      _ = Real.exp (finrank ℚ F * lie_hom_of_commutator u) := by
          rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq, ← Real.exp_nat_mul]
      _ ≤ _ := by
          refine Real.exp_le_exp.mpr ?_
          have : finrank ℚ F * A = finrank ℚ F * lie_hom_of_commutator u + Fintype.card Φ * (finrank ℚ F * b) := by
            rw [h_arg_14139]; ring
          linarith
  obtain ⟨t, ht, h_loc_8553⟩ := h_le_1228 F I iterated_twisted_derivation hI0 (fun w => Real.exp_pos _) hnorm (mixedEmbedding F (-(N : F)))
  obtain ⟨c, rfl⟩ := (FractionalIdeal.mem_spanSingleton (nonZeroDivisors (𝓞 F))).mp ht
  set a : 𝓞 F := (N : 𝓞 F) + c * u
  have hw : ∀ w : InfinitePlace F, w (a : F) ≤ degree_exponential_bound F * iterated_twisted_derivation w := by
    intro w
    have h := h_loc_8553 w
    rw [← map_sub, mixedEmbedding.normAtPlace_apply] at h
    have e : (a : F) = -(-(N : F) - c • (u : F)) := by
      rw [Algebra.smul_def]
      change algebraMap (𝓞 F) F ((N : 𝓞 F) + c * u) =
        -(-(N : F) - algebraMap (𝓞 F) F c * algebraMap (𝓞 F) F u)
      rw [map_add, map_mul, map_intCast]
      ring
    calc w (a : F) = w (-(N : F) - c • (u : F)) := by rw [e]; exact w.1.map_neg _
      _ ≤ _ := h
  obtain ⟨-, h_le_8774, -⟩ := w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart.Data_1.number_field_degree_condition_holds_2 F
  have hμ : 0 < degree_exponential_bound F := by linarith
  have hB1 : 1 ≤ degree_exponential_bound F * Real.exp A := by
    have : 1 ≤ Real.exp A := Real.one_le_exp hA
    nlinarith
  have exh_100 : Real.log (degree_exponential_bound F * Real.exp A) ≤ lie_hom_of_commutator u + Fintype.card Φ * b + Real.log (3 * degree_exponential_bound F) := by
    rw [Real.log_mul hμ.ne' (Real.exp_pos _).ne', Real.log_exp]
    have : Real.log (degree_exponential_bound F) ≤ Real.log (3 * degree_exponential_bound F) := Real.log_le_log hμ (by linarith)
    linarith
  have h_le_1960 : ∀ w, iterated_twisted_derivation w ≤ Real.exp A := fun w => Real.exp_le_exp.mpr (by linarith [hs w])
  refine ⟨c, ?_, fun f => ?_⟩
  · refine (generator_bound_of_house_le hB1 (house_le_of_forall_norm_le fun w => ?_)).trans exh_100
    exact (hw w).trans (mul_le_mul_of_nonneg_left (h_le_1960 w) hμ.le)
  · refine (generator_bound_of_house_le hB1 (house_le_of_forall_norm_le fun w => ?_)).trans exh_100
    have e : ((a * y f : 𝓞 F) : F) = (a : F) * (y f : F) := by push_cast; ring
    rw [e, map_mul]
    have hy0 : 0 ≤ w (y f : F) := AbsoluteValue.nonneg _ _
    have finite_place_sum_of_projective_image : Real.posLog (w (y f : F)) ≤ s w :=
      Finset.single_le_sum (f := fun g => Real.posLog (w (y g : F))) (fun g _ => Real.posLog_nonneg)
        (Finset.mem_univ f)
    have h1 : iterated_twisted_derivation w * w (y f : F) ≤ Real.exp A := by
      calc iterated_twisted_derivation w * w (y f : F) ≤ Real.exp (A - Real.posLog (w (y f : F))) * Real.exp (Real.posLog (w (y f : F))) :=
            mul_le_mul (Real.exp_le_exp.mpr (by linarith)) (le_exp_pos_log hy0) hy0 (Real.exp_pos _).le
        _ = Real.exp A := by rw [← Real.exp_add]; ring_nf
    calc w (a : F) * w (y f : F) ≤ degree_exponential_bound F * iterated_twisted_derivation w * w (y f : F) :=
          mul_le_mul_of_nonneg_right (hw w) hy0
      _ = degree_exponential_bound F * (iterated_twisted_derivation w * w (y f : F)) := by ring
      _ ≤ degree_exponential_bound F * Real.exp A := mul_le_mul_of_nonneg_left h1 hμ.le

end w_arith.Flat
