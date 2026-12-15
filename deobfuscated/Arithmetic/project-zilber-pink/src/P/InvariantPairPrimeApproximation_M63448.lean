module
public import P.InvariantPairApproximation_M30483
public import P.WeightedFiberComparison_M05796
public import P.EventuallyNormSubFderivLeSecondVariabl_M70818
public import P.ExistsDerivationOverAlgebraicExtension_M42796
public import P.ConeOfNonnegativeFamily_M90789
public import P.InvariantPairPrimeApproximation_M04327

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace com_125.Field.Quantitative_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125.Field

theorem FlatUltrafilterModel.cone_pairing_eq {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : FlatUltrafilterModel L) (P : Nat.Primes)
    (h7 : 7 ≤ (P : ℕ)) {n : ℕ} {a b : ℕ → ℝ → ℝ≥0} (ha : nonnegative_function_family_bound n a) (hb : nonnegative_function_family_bound n b)
    {E : characteristic_locus → ZMod ((P : ℕ) ^ n)} (hE : siegel_uniformization_1 E) :
    matrix_family_bilinear_form (w.exists_derivation_over_algebraic_extension.con_100 P n a E) (w.exists_derivation_over_algebraic_extension.con_100 P n b E) = Cone.sum_100 P n a b :=
  w.exists_derivation_over_algebraic_extension.cone_pairing_eq P h7 ha hb hE

theorem FlatUltrafilterModel.InvariantPairApproximation.invariant_pair_prime_approximation {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : FlatUltrafilterModel L)
    {sc : RationalUltrascale} {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (J : w.InvariantPairApproximation sc β q a)
    {X : characteristic_locus → mem_of_coordinate_extension w.D q} (hX : siegel_uniformization_1 X) (P : Nat.Primes) (hP : P ∈ sc.ω.S) :
    ∃ E : characteristic_locus → ZMod ((P : ℕ) ^ sc.n), w.prime_power_lift_condition_1 P sc.n (sc.τ / 10) E (w.conjugate_integer_family β X) := by
  have hPs : P ∈ w.GermExpressionBound := J.generated_algebra_of_ideal_bounds hP
  obtain ⟨E, hE⟩ := exists_prime_power_coordinate_pair w hPs (n := sc.n) (β := β) hX
  refine ⟨E, hE.mono ?_⟩
  have h_loc_19448 : (P : ℝ) ≤ sc.Y := (sc.exists_computable_growth_exponent P hP).2
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have ten_101 : (P : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ (Nat.cast_nonneg _) h_loc_19448 _
  have hP0 : (0 : ℝ) ≤ (P : ℝ) ^ sc.n := by positivity
  have hd : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.one_le_card_domain
  have hb := J.hat
  have h_le_7812 : sc.Y ^ sc.n ≤ (Fintype.card w.D : ℝ) * sc.Y ^ sc.n := by
    nlinarith [mul_le_mul_of_nonneg_right hd (hP0.trans ten_101)]
  push_cast
  rw [div_le_iff₀ hq]
  nlinarith

theorem FlatUltrafilterModel.prime_power_lift_condition_1.prime_power_lift_compatibility {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : FlatUltrafilterModel L} {P : Nat.Primes}
    {n : ℕ} [NeZero ((P : ℕ) ^ n)] {τ τ' : ℝ} {E : characteristic_locus → ZMod ((P : ℕ) ^ n)} {V V' : characteristic_locus → 𝓞 L}
    (h : w.prime_power_lift_condition_1 P n τ E V) (h' : thi_100 (fun o => V o ≠ V' o) ≤ τ') : w.prime_power_lift_condition_1 P n (τ + τ') E V' := by
  refine ⟨h.1, ?_⟩
  have hsub : {o | E o ≠ w.pow_100 P n (V' o)} ⊆ {o | E o ≠ w.pow_100 P n (V o)} ∪ {o | V o ≠ V' o} := by
    intro o hA
    by_contra hc
    simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at hc
    exact hA (by rw [hc.1, hc.2])
  have h2 : thi_100 (fun o => E o ≠ w.pow_100 P n (V' o)) ≤
      thi_100 (fun o => E o ≠ w.pow_100 P n (V o)) + thi_100 (fun o => V o ≠ V' o) := by
    unfold thi_100
    exact (measureReal_mono hsub).trans (measureReal_union_le _ _)
  linarith [h.2]

theorem RationalUltrascale.ultrascale_extension_estimate {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : FlatUltrafilterModel L) (sc : RationalUltrascale)
    (hc : w.extension_set_of_finset ≤ sc.T) :
    (Fintype.card w.D : ℝ) * (sc.G + sc.G + w.extension_set_of_finset * (3 * sc.G) * (2 * (3 * sc.G) / sc.e)) /
      (sc.e ^ 2 / (24 * sc.G) * sc.ω.Λ) ≤ 1 / 4 := by
  have he := sc.ramification_index_pos
  have hG : 100 ≤ sc.G := sc.hundred_le_thirtieth_power.trans sc.cubic_splitting_bound
  have hne_106 : 0 < sc.G := by linarith
  have h_le_3902 := sc.ω.lambda_pos
  have he1 := sc.ultrascale_error_le
  have exists_normalized_moment_derivative : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.one_le_card_domain
  have combine_polynomial_atlases : w.extension_set_of_finset ≤ sc.G := hc.trans sc.cubic_splitting_bound
  have h_le_3399 : (Fintype.card w.D : ℝ) ≤ sc.G := w.card_domain_le_bound.trans combine_polynomial_atlases
  have hc0 : 0 ≤ w.extension_set_of_finset := by linarith [w.card_domain_le_bound]
  have hr : 10 ^ 4 ≤ sc.G / sc.e := by
    rw [le_div_iff₀ he]
    have := mul_le_mul_of_nonneg_left he1 (show (0 : ℝ) ≤ 10 ^ 4 by norm_num)
    linarith
  have h_mem_2016 : sc.G ≤ sc.G / sc.e := by
    rw [le_div_iff₀ he]
    nlinarith
  have h_loc_3407 : (1920 : ℝ) ≤ (sc.G / sc.e) ^ 15 :=
    calc (1920 : ℝ) ≤ 10 ^ 4 := by norm_num
      _ ≤ sc.G / sc.e := hr
      _ ≤ (sc.G / sc.e) ^ 15 := le_self_pow₀ (by linarith) (by norm_num)
  have differential_eq : sc.G ^ 2 ≤ (sc.G / sc.e) ^ 2 := pow_le_pow_left₀ hne_106.le h_mem_2016 2
  have heq : (sc.G / sc.e) ^ 15 * (sc.G / sc.e) ^ 2 * sc.G ^ 3 = sc.e ^ 3 * (sc.G / sc.e) ^ 20 := by
    rw [div_pow, div_pow, div_pow]
    field_simp
  have hlo_102 : 1920 * sc.G ^ 5 ≤ sc.e ^ 3 * sc.ω.Λ := by
    calc 1920 * sc.G ^ 5 = 1920 * sc.G ^ 2 * sc.G ^ 3 := by ring
      _ ≤ (sc.G / sc.e) ^ 15 * (sc.G / sc.e) ^ 2 * sc.G ^ 3 := by gcongr
      _ = sc.e ^ 3 * (sc.G / sc.e) ^ 20 := heq
      _ ≤ sc.e ^ 3 * sc.ω.Λ := by gcongr; exact sc.bound_trans_eq
  rw [div_le_iff₀ (by positivity)]
  have h_le_5742 : sc.G + sc.G + w.extension_set_of_finset * (3 * sc.G) * (2 * (3 * sc.G) / sc.e) =
      (2 * sc.G * sc.e + 18 * w.extension_set_of_finset * sc.G ^ 2) / sc.e := by
    field_simp
    ring
  have combine_arithmetic_bounds : 2 * sc.G * sc.e + 18 * w.extension_set_of_finset * sc.G ^ 2 ≤ 2 * sc.G + 18 * sc.G ^ 3 := by
    nlinarith [mul_le_mul_of_nonneg_right combine_polynomial_atlases (sq_nonneg sc.G)]
  have hN : (Fintype.card w.D : ℝ) * (sc.G + sc.G + w.extension_set_of_finset * (3 * sc.G) * (2 * (3 * sc.G) / sc.e)) ≤
      20 * sc.G ^ 4 / sc.e := by
    rw [h_le_5742, mul_div_assoc', div_le_div_iff_of_pos_right he]
    have hpos : 0 ≤ 2 * sc.G * sc.e + 18 * w.extension_set_of_finset * sc.G ^ 2 := by positivity
    calc (Fintype.card w.D : ℝ) * (2 * sc.G * sc.e + 18 * w.extension_set_of_finset * sc.G ^ 2)
        ≤ sc.G * (2 * sc.G + 18 * sc.G ^ 3) := mul_le_mul h_le_3399 combine_arithmetic_bounds hpos hne_106.le
      _ ≤ 20 * sc.G ^ 4 := by nlinarith [pow_le_pow_right₀ (show (1 : ℝ) ≤ sc.G by linarith) (show 2 ≤ 4 by norm_num)]
  have h2 : 20 * sc.G ^ 4 / sc.e ≤ 1 / 4 * (sc.e ^ 2 / (24 * sc.G) * sc.ω.Λ) := by
    rw [div_le_iff₀ he]
    have h_loc_20101 : 1 / 4 * (sc.e ^ 2 / (24 * sc.G) * sc.ω.Λ) * sc.e = sc.e ^ 3 * sc.ω.Λ / (96 * sc.G) := by
      field_simp
      ring
    rw [h_loc_20101, le_div_iff₀ (by positivity)]
    nlinarith
  linarith

theorem FlatUltrafilterModel.dist_le_of_residue_dist_le {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : FlatUltrafilterModel L) (sc : RationalUltrascale)
    {x x' : w.W.M.F} (hx : w.WeightedFiberEstimate x sc.G sc.G sc.e) (hx' : w.WeightedFiberEstimate x' sc.G sc.G sc.e) (hω : w.GeneratedFunctionAlgebra sc.ω)
    (hc : w.extension_set_of_finset ≤ sc.T) {ε η : ℝ} (hε : ε ≤ 1 / 2)
    (h : sc.ω.hol_101 ε fun P => dist (w.dist_le_of_rare_residue_error P x) (w.dist_le_of_rare_residue_error P x') ≤ η) : dist x x' ≤ η + 13 * sc.e := by
  have he := sc.ramification_index_pos
  have he1 := sc.ultrascale_error_le
  have hG : 100 ≤ sc.G := sc.hundred_le_thirtieth_power.trans sc.cubic_splitting_bound
  have hS : sc.G + 2 * sc.e ≤ 3 * sc.G := by linarith
  have hK0 : 0 < sc.e ^ 2 / (24 * sc.G) := by positivity
  have key := w.weighted_fiber_comparison hx hx' he hS hS hK0 sc.ω hω h
    (by linarith [RationalUltrascale.ultrascale_extension_estimate w sc hc])
  have h_loc_9582 : √(8 * (3 * sc.G) * (sc.e ^ 2 / (24 * sc.G))) = sc.e := by
    rw [show 8 * (3 * sc.G) * (sc.e ^ 2 / (24 * sc.G)) = sc.e ^ 2 by field_simp; ring]
    exact Real.sqrt_sq he.le
  rw [h_loc_9582] at key
  linarith

end com_125.Field.Quantitative_1
