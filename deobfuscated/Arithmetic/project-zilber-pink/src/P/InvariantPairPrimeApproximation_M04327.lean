module
public import P.RationalUltrascale_M24752
public import P.DistResidueMapLe_M30227
public import P.EventuallyNormSubFderivLeSecondVariabl_M23836
public import P.ConeOfNonnegativeFamily_M90789

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.MetricCone

variable (w : FlatUltrafilterModel) {sc : RationalUltrascale}

theorem FlatUltrafilterModel.cone_pairing_eq (P : Nat.Primes) (h7 : 7 ≤ (P : ℕ)) {n : ℕ} {a b : ℕ → ℝ → ℝ≥0} (ha : nonnegative_function_family_bound n a)
    (hb : nonnegative_function_family_bound n b) {E : characteristic_locus → ZMod ((P : ℕ) ^ n)} (hE : siegel_uniformization_1 E) :
    matrix_family_bilinear_form (w.con_100 P n a E) (w.con_100 P n b E) = Cone.sum_100 P n a b := by
  unfold FlatUltrafilterModel.con_100
  rw [dif_pos h7, dif_pos h7, ((w.core P).preserves_pairing_and_invariant _ _).1]
  exact Cone.bilinear_sum_filtration_increments (w.sys P h7) ha hb hE

theorem local_profile_eq_self {p : ℕ} (hW : pri_102) {lo : ℝ} (hlo : lo ≤ p) {γ : ℝ → ℝ≥0}
    (hγ : ∀ μ, γ μ ≠ 0 → 1 < μ ∧ μ < lo) : mat_100 p γ = γ := by
  funext μ
  unfold mat_100
  rw [hW.1 p]
  by_cases h : γ μ = 0
  · simp [h]
  · obtain ⟨h1, h2⟩ := hγ μ h
    exact Set.indicator_of_mem (show μ ∈ Set.Ioo (1 : ℝ) p from ⟨h1, lt_of_lt_of_le h2 hlo⟩) γ

theorem integral_real_line_eq_mellin {p : ℕ} [Fact p.Prime] {f : ℝ → ℝ} (hf : ∀ μ, f μ ≠ 0 → 1 < μ ∧ μ < p) :
    ∫ μ, f μ ∂rea_101 p = ∫ μ in Set.Ioi (0 : ℝ), f μ / μ := by
  unfold rea_101
  rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have h1 : ∫ μ in Set.Ico (1 : ℝ) p, (ENNReal.ofReal μ⁻¹).toReal • f μ =
      ∫ μ in Set.Ioo (1 : ℝ) p, f μ / μ := by
    rw [setIntegral_eq_of_subset_of_forall_diff_eq_zero measurableSet_Ico Set.Ioo_subset_Ico_self]
    · refine setIntegral_congr_fun measurableSet_Ioo fun μ hμ => ?_
      rw [ENNReal.toReal_ofReal (inv_nonneg.2 (by linarith [hμ.1])), smul_eq_mul, div_eq_inv_mul]
    · intro μ hμ
      by_cases h : f μ = 0
      · simp [h]
      · exact absurd ⟨(hf μ h).1, (hf μ h).2⟩ hμ.2
  rw [h1, ← setIntegral_eq_of_subset_of_forall_diff_eq_zero measurableSet_Ioi
    (fun μ (hμ : μ ∈ Set.Ioo (1 : ℝ) p) => (show (0 : ℝ) < μ by linarith [hμ.1]))]
  intro μ hμ
  by_cases h : f μ = 0
  · simp [h]
  · exact absurd (hf μ h) hμ.2

theorem FlatUltrafilterModel.InvariantPairApproximation.invariant_pair_prime_approximation {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (J : w.InvariantPairApproximation sc q a) {X : characteristic_locus → ZMod q}
    (hX : siegel_uniformization_1 X) (P : Nat.Primes) (hP : P ∈ sc.ω.S) :
    ∃ E : characteristic_locus → ZMod ((P : ℕ) ^ sc.n), modular_event_bound (sc.τ / 10) E (exists_uniform_adjoint_residual_bound X) := by
  obtain ⟨E, hE⟩ := exists_prime_power_coordinate_pair (m := (P : ℕ) ^ sc.n) hX
  refine ⟨E, hE.mono ?_⟩
  have h_loc_19448 : (P : ℝ) ≤ sc.Y := (sc.exists_computable_growth_exponent P hP).2
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have ten_101 : (P : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ (Nat.cast_nonneg _) h_loc_19448 _
  have hb := J.hat
  push_cast
  rw [div_le_iff₀ hq]
  linarith

theorem RationalUltrascale.ultrascale_error_lt_one (sc : RationalUltrascale) : sc.e < 1 :=
  sc.linear_count_le_log_cube.trans_lt (by rw [div_lt_one (by linarith [sc.hundred_le_thirtieth_power])]; linarith [sc.hundred_le_thirtieth_power])

theorem abs_sq_sub_sq_le_2 {x c e T : ℝ} (hx : 0 ≤ x) (hc : 0 ≤ c) (hxc : |x - c| ≤ e) (h_loc_6340 : c ≤ √T) (he : 0 < e)
    (he1 : e ≤ 1) (hT : 100 ≤ T) : |x ^ 2 - c ^ 2| ≤ 100 * e * T := by
  have hs1 : 1 ≤ √T := Real.one_le_sqrt.mpr (by linarith)
  have h_loc_23778 : √T ≤ T := by nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ T by linarith)]
  have h_le_8727 : x ≤ c + e := by linarith [le_abs_self (x - c)]
  rw [show x ^ 2 - c ^ 2 = (x - c) * (x + c) by ring, abs_mul, abs_of_nonneg (add_nonneg hx hc)]
  calc |x - c| * (x + c) ≤ e * (x + c) := mul_le_mul_of_nonneg_right hxc (add_nonneg hx hc)
    _ ≤ e * (2 * T + T) := by
        apply mul_le_mul_of_nonneg_left _ he.le
        linarith
    _ ≤ 100 * e * T := by nlinarith

theorem RationalUltrascale.ultrascale_error_le (sc : RationalUltrascale) : sc.e ≤ 1 / 100 :=
  sc.linear_count_le_log_cube.trans (one_div_le_one_div_of_le (by norm_num) sc.hundred_le_thirtieth_power)

theorem modular_event_bound.prime_power_lift_compatibility {m : ℕ} [NeZero m] {τ τ' : ℝ} {E : characteristic_locus → ZMod m} {V V' : characteristic_locus → ℤ} (h : modular_event_bound τ E V)
    (h' : thi_100 (fun ω => V ω ≠ V' ω) ≤ τ') : modular_event_bound (τ + τ') E V' := by
  refine ⟨h.1, ?_⟩
  have hsub : {ω | E ω ≠ derivation_residue_set m V' ω} ⊆ {ω | E ω ≠ derivation_residue_set m V ω} ∪ {ω | V ω ≠ V' ω} := by
    intro ω hA
    by_contra hc
    simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at hc
    exact hA (by rw [hc.1]; simp [derivation_residue_set, hc.2])
  have h2 : thi_100 (fun ω => E ω ≠ derivation_residue_set m V' ω) ≤ thi_100 (fun ω => E ω ≠ derivation_residue_set m V ω) + thi_100 (fun ω => V ω ≠ V' ω) := by
    unfold thi_100
    exact (measureReal_mono hsub).trans (measureReal_union_le _ _)
  linarith [h.2]

theorem RationalUltrascale.ultrascale_extension_estimate (sc : RationalUltrascale) :
    (sc.G + sc.G + 2000 * (3 * sc.G) * (2 * (3 * sc.G) / sc.e)) / (sc.e ^ 2 / (24 * sc.G) * sc.ω.Λ) ≤ 1 / 4 := by
  have he := sc.ramification_index_pos
  have hG : 100 ≤ sc.G := sc.hundred_le_thirtieth_power.trans sc.cubic_splitting_bound
  have hne_106 : 0 < sc.G := by linarith
  have h_le_3902 := sc.ω.lambda_pos
  have he1 := sc.ultrascale_error_le
  have hr : 10 ^ 4 ≤ sc.G / sc.e := by
    rw [le_div_iff₀ he]
    have := mul_le_mul_of_nonneg_left he1 (show (0 : ℝ) ≤ 10 ^ 4 by norm_num)
    linarith
  have h_loc_2554 : (3456192 : ℝ) ≤ (sc.G / sc.e) ^ 17 := by
    calc (3456192 : ℝ) ≤ (10 ^ 4) ^ 2 := by norm_num
      _ ≤ (sc.G / sc.e) ^ 2 := pow_le_pow_left₀ (by norm_num) hr _
      _ ≤ (sc.G / sc.e) ^ 17 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hlo_102 : 3456192 * sc.G ^ 3 ≤ sc.e ^ 3 * sc.ω.Λ := by
    calc 3456192 * sc.G ^ 3 ≤ (sc.G / sc.e) ^ 17 * sc.G ^ 3 := by gcongr
      _ = sc.e ^ 3 * (sc.G / sc.e) ^ 20 := by field_simp
      _ ≤ sc.e ^ 3 * sc.ω.Λ := by gcongr; exact sc.bound_trans_eq
  rw [div_le_iff₀ (by positivity)]
  have h1 : sc.G + sc.G + 2000 * (3 * sc.G) * (2 * (3 * sc.G) / sc.e) ≤ 36002 * sc.G ^ 2 / sc.e := by
    rw [le_div_iff₀ he]
    have h_loc_21707 : 2000 * (3 * sc.G) * (2 * (3 * sc.G) / sc.e) * sc.e = 36000 * sc.G ^ 2 := by
      field_simp
      ring
    nlinarith
  have h2 : 36002 * sc.G ^ 2 / sc.e ≤ 1 / 4 * (sc.e ^ 2 / (24 * sc.G) * sc.ω.Λ) := by
    rw [div_le_iff₀ he]
    have h_loc_20101 : 1 / 4 * (sc.e ^ 2 / (24 * sc.G) * sc.ω.Λ) * sc.e = sc.e ^ 3 * sc.ω.Λ / (96 * sc.G) := by
      field_simp
      ring
    rw [h_loc_20101, le_div_iff₀ (by positivity)]
    nlinarith
  linarith

theorem FlatUltrafilterModel.dist_le_of_residue_dist_le (sc : RationalUltrascale) {x x' : w.A.M.F} (hx : w.WeightedFiberEstimate x sc.G sc.G sc.e)
    (hx' : w.WeightedFiberEstimate x' sc.G sc.G sc.e) {ε η : ℝ} (hε : ε ≤ 1 / 2)
    (h : sc.ω.hol_101 ε fun P => dist (w.A.map_105 P x) (w.A.map_105 P x') ≤ η) : dist x x' ≤ η + 13 * sc.e := by
  have he := sc.ramification_index_pos
  have he1 := sc.ultrascale_error_le
  have hG : 100 ≤ sc.G := sc.hundred_le_thirtieth_power.trans sc.cubic_splitting_bound
  have hS : sc.G + 2 * sc.e ≤ 3 * sc.G := by linarith
  have hK0 : 0 < sc.e ^ 2 / (24 * sc.G) := by positivity
  have key := w.weighted_fiber_comparison hx hx' he hS hS hK0 sc.ω h (by linarith [sc.ultrascale_extension_estimate])
  have h_loc_9582 : √(8 * (3 * sc.G) * (sc.e ^ 2 / (24 * sc.G))) = sc.e := by
    rw [show 8 * (3 * sc.G) * (sc.e ^ 2 / (24 * sc.G)) = sc.e ^ 2 by field_simp; ring]
    exact Real.sqrt_sq he.le
  rw [h_loc_9582] at key
  linarith

theorem abs_sq_sub_sq_le {x c e s : ℝ} (hx : 0 ≤ x) (hc : 0 ≤ c) (hxc : |x - c| ≤ e) (hcs : c ≤ s)
    (he1 : e ≤ 1) : |x ^ 2 - c ^ 2| ≤ e * (2 * s + 1) := by
  have he : 0 ≤ e := (abs_nonneg _).trans hxc
  have h_le_8727 : x ≤ c + e := by linarith [le_abs_self (x - c)]
  rw [show x ^ 2 - c ^ 2 = (x - c) * (x + c) by ring, abs_mul, abs_of_nonneg (add_nonneg hx hc)]
  calc |x - c| * (x + c) ≤ e * (x + c) := mul_le_mul_of_nonneg_right hxc (add_nonneg hx hc)
    _ ≤ e * (2 * s + 1) := mul_le_mul_of_nonneg_left (by linarith) he

end com_125
