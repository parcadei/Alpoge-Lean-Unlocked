module
public import P.RationalFunctionIntegrality_M62703
public import Mathlib.RingTheory.Valuation.LocalSubring
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

@[expose] public section

noncomputable section
namespace w_arith.tower_pairing_criterion
open Polynomial

namespace rational_function_integrality

section h_arg_6098
variable {Ω L : Type} [Field Ω] [Field L] [Algebra Ω L] (O : ValuationSubring L)

theorem valuation_map_eq_one_of_eq_one (h_mem_2487 : ∀ c : Ω, algebraMap Ω L c ∈ O) {c : Ω} (hc : c ≠ 0) :
    O.valuation (algebraMap Ω L c) = 1 := by
  have h1 : O.valuation (algebraMap Ω L c) ≤ 1 := (O.valuation_le_one_iff _).mpr (h_mem_2487 c)
  have h2 : O.valuation (algebraMap Ω L c⁻¹) ≤ 1 := (O.valuation_le_one_iff _).mpr (h_mem_2487 c⁻¹)
  have eva_108 : algebraMap Ω L c ≠ 0 := (_root_.map_ne_zero _).mpr hc
  have hpos : 0 < O.valuation (algebraMap Ω L c) := by
    rw [zero_lt_iff]; exact (Valuation.ne_zero_iff _).mpr eva_108
  rw [map_inv₀, map_inv₀, inv_le_one₀ hpos] at h2
  exact le_antisymm h1 h2

theorem valuation_aeval_le_pow_total_degree (h_mem_2487 : ∀ c : Ω, algebraMap Ω L c ∈ O) {t : L} (ht : 1 ≤ O.valuation t) {p : Polynomial Ω}
    {n : ℕ} (hp : p.natDegree ≤ n) : O.valuation (aeval t p) ≤ O.valuation t ^ n := by
  rw [aeval_eq_sum_range' (Nat.lt_succ_of_le hp)]
  refine Valuation.map_sum_le _ fun i hi => ?_
  rw [Algebra.smul_def, map_mul, map_pow]
  have h1 : O.valuation (algebraMap Ω L (p.coeff i)) ≤ 1 := (O.valuation_le_one_iff _).mpr (h_mem_2487 _)
  calc O.valuation (algebraMap Ω L (p.coeff i)) * O.valuation t ^ i ≤ 1 * O.valuation t ^ i :=
        mul_le_mul' h1 le_rfl
    _ ≤ O.valuation t ^ n := by
        rw [one_mul]; exact pow_le_pow_right₀ ht (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))

theorem valuation_aeval_eq_pow_nat_degree_3 (h_mem_2487 : ∀ c : Ω, algebraMap Ω L c ∈ O) {t : L} (ht : 1 < O.valuation t) {p : Polynomial Ω}
    (hp : p ≠ 0) : O.valuation (aeval t p) = O.valuation t ^ p.natDegree := by
  have hc := valuation_map_eq_one_of_eq_one O h_mem_2487 (leadingCoeff_ne_zero.mpr hp)
  rcases Nat.eq_zero_or_pos p.natDegree with h0 | hpos
  · have hp' : p = C p.leadingCoeff := by
      rw [leadingCoeff, h0]; exact eq_C_of_natDegree_eq_zero h0
    rw [h0, pow_zero]
    conv_lhs => rw [hp']
    rw [aeval_C, hc]
  · conv_lhs => rw [← eraseLead_add_C_mul_X_pow p]
    have hlead : O.valuation (aeval t (C p.leadingCoeff * X ^ p.natDegree)) = O.valuation t ^ p.natDegree := by
      rw [map_mul, aeval_C, map_pow, aeval_X, map_mul, map_pow, hc, one_mul]
    have h_mem_588 : O.valuation (aeval t p.eraseLead) < O.valuation (aeval t (C p.leadingCoeff * X ^ p.natDegree)) := by
      rw [hlead]
      calc O.valuation (aeval t p.eraseLead) ≤ O.valuation t ^ (p.natDegree - 1) :=
            valuation_aeval_le_pow_total_degree O h_mem_2487 ht.le (eraseLead_natDegree_le p)
        _ < O.valuation t ^ p.natDegree := pow_lt_pow_right₀ ht (Nat.sub_lt hpos Nat.one_pos)
    rw [map_add, Valuation.map_add_eq_of_lt_right _ h_mem_588, hlead]

theorem rational_eval_of_projective_valuation (h_mem_2487 : ∀ c : Ω, algebraMap Ω L c ∈ O) {t : L} (ht : 1 < O.valuation t) {p : Polynomial Ω}
    (hp : p ≠ 0) : aeval t p ≠ 0 := by
  intro h
  have := valuation_aeval_eq_pow_nat_degree_3 O h_mem_2487 ht hp
  rw [h, map_zero] at this
  exact pow_ne_zero _ (zero_lt_one.trans ht).ne' this.symm

theorem log_deriv_aeval_bound (h_mem_2487 : ∀ c : Ω, algebraMap Ω L c ∈ O) (δ : Derivation Ω L L) {t : L} (hδ : δ t = 1)
    (ht : 1 < O.valuation t) {p : Polynomial Ω} (hp : p ≠ 0) : t * δ (aeval t p) / aeval t p ∈ O := by
  rw [← O.valuation_le_one_iff, Derivation.map_aeval, hδ, smul_eq_mul, mul_one, map_div₀,
    valuation_aeval_eq_pow_nat_degree_3 O h_mem_2487 ht hp]
  have hpos : 0 < O.valuation t ^ p.natDegree := pow_pos (zero_lt_one.trans ht) _
  rw [div_le_one₀ hpos, map_mul]
  rcases Nat.eq_zero_or_pos p.natDegree with h0 | hn
  · rw [derivative_of_natDegree_zero h0, map_zero, map_zero, mul_zero]; exact zero_le
  · calc O.valuation t * O.valuation (aeval t (derivative p))
          ≤ O.valuation t * O.valuation t ^ (p.natDegree - 1) :=
          mul_le_mul' le_rfl (valuation_aeval_le_pow_total_degree O h_mem_2487 ht.le (natDegree_derivative_le p))
      _ = O.valuation t ^ p.natDegree := by
          rw [← pow_succ', Nat.sub_add_cancel hn]

end h_arg_6098


section h_arg_10045
variable {Ω L : Type} [Field Ω] [Field L] [Algebra Ω L] [Algebra (RatFunc Ω) L] [IsScalarTower Ω (RatFunc Ω) L]

theorem algebra_map_ratfunc_eq_aeval (p : Polynomial Ω) :
    algebraMap (RatFunc Ω) L (algebraMap (Polynomial Ω) (RatFunc Ω) p) =
      aeval (algebraMap (RatFunc Ω) L RatFunc.X) p := by
  rw [aeval_algebraMap_apply, ← RatFunc.algebraMap_X, aeval_algebraMap_apply, aeval_X_left_apply]

theorem ratfunc_mem_of_pole_at_infinity (O : ValuationSubring L) (h_mem_2487 : ∀ c : Ω, algebraMap Ω L c ∈ O)
    (δ : Derivation Ω L L) (hδ : δ (algebraMap (RatFunc Ω) L RatFunc.X) = 1)
    (ht : 1 < O.valuation (algebraMap (RatFunc Ω) L RatFunc.X)) (r : RatFunc Ω) :
    algebraMap (RatFunc Ω) L RatFunc.X * δ (algebraMap (RatFunc Ω) L r) / algebraMap (RatFunc Ω) L r ∈ O := by
  set t := algebraMap (RatFunc Ω) L RatFunc.X
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  have hnum : r.num ≠ 0 := RatFunc.num_ne_zero hr
  have hP := rational_eval_of_projective_valuation O h_mem_2487 ht hnum
  have hQ := rational_eval_of_projective_valuation O h_mem_2487 ht r.denom_ne_zero
  have hsplit : algebraMap (RatFunc Ω) L r = aeval t r.num / aeval t r.denom := by
    conv_lhs => rw [← RatFunc.num_div_denom r]
    rw [map_div₀, algebra_map_ratfunc_eq_aeval, algebra_map_ratfunc_eq_aeval]
  have heq : t * δ (aeval t r.num / aeval t r.denom) / (aeval t r.num / aeval t r.denom) =
      t * δ (aeval t r.num) / aeval t r.num - t * δ (aeval t r.denom) / aeval t r.denom := by
    rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    field_simp
  rw [hsplit, heq]
  exact O.sub_mem (log_deriv_aeval_bound O h_mem_2487 δ hδ ht hnum) (log_deriv_aeval_bound O h_mem_2487 δ hδ ht r.denom_ne_zero)

end h_arg_10045

section Extension
variable {L M : Type} [Field L] [Field M] (ι : L →+* M) (O : ValuationSubring L) (A : ValuationSubring M)

theorem valuation_lt_one_of_map (hA : ∀ x ∈ O, ι x ∈ A) {x : L} (hx : A.valuation (ι x) < 1) :
    O.valuation x < 1 := by
  by_contra h
  rw [not_lt] at h
  have hx0 : x ≠ 0 := by rintro rfl; simp at h
  have hpos : 0 < O.valuation x := zero_lt_one.trans_le h
  have hinv : O.valuation x⁻¹ ≤ 1 := by rw [map_inv₀, inv_le_one₀ hpos]; exact h
  have hmem := hA _ ((O.valuation_le_one_iff _).mp hinv)
  rw [← A.valuation_le_one_iff, map_inv₀, map_inv₀] at hmem
  have h_lt_1150 : 0 < A.valuation (ι x) := by
    rw [zero_lt_iff]; exact (Valuation.ne_zero_iff _).mpr ((_root_.map_ne_zero ι).mpr hx0)
  rw [inv_le_one₀ h_lt_1150] at hmem
  exact (not_lt.mpr hmem) hx

end Extension

end rational_function_integrality

open rational_function_integrality in
theorem rational_function_integrality_holds : rational_function_integrality := by
  intro hAlg h_le_8207 Ω L _ _ _ _ _ _ _ δ hδ O h_mem_2487 hinv f hf
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap Ω L).injective
  have : CharZero (RatFunc Ω) := charZero_of_injective_algebraMap (algebraMap Ω (RatFunc Ω)).injective
  have : CharZero (AlgebraicClosure L) :=
    charZero_of_injective_algebraMap (algebraMap L (AlgebraicClosure L)).injective
  set t := algebraMap (RatFunc Ω) L RatFunc.X with h_arg_6956
  set ι := algebraMap L (AlgebraicClosure L) with h_arg_14392
  have exc_101 : t ≠ 0 := (_root_.map_ne_zero _).mpr RatFunc.X_ne_zero
  have ht : 1 < O.valuation t := by
    have hpos : 0 < O.valuation t := by rw [zero_lt_iff]; exact (Valuation.ne_zero_iff _).mpr exc_101
    rwa [map_inv₀, inv_lt_one₀ hpos] at hinv
  obtain ⟨A, hA', hloc⟩ := IsLocalRing.exists_factor_valuationRing (ι.comp O.subtype)
  have hA : ∀ x ∈ O, ι x ∈ A := fun x hx => hA' ⟨x, hx⟩
  have h_loc_3363 : A.valuation (ι t⁻¹) < 1 := by
    have hmem : t⁻¹ ∈ O := (O.valuation_le_one_iff _).mp hinv.le
    refine lt_of_le_of_ne ((A.valuation_le_one_iff _).mpr (hA _ hmem)) fun h1 => ?_
    have hu : IsUnit ((ι.comp O.subtype).codRestrict A.toSubring hA' ⟨t⁻¹, hmem⟩) :=
      (A.valuation_eq_one_iff _).mpr h1
    have hu' : IsUnit (⟨t⁻¹, hmem⟩ : O) := hloc.map_nonunit _ hu
    exact (ne_of_lt hinv) ((O.valuation_eq_one_iff _).mp hu')
  obtain ⟨D, hD⟩ := h_le_8207 L ((t • δ).restrictScalars ℚ)
  have h_loc_17104 : ∀ g : L, D (ι g) = ι (t * δ g) := fun g => hD g
  let φ : RatFunc Ω →ₐ[ℚ] AlgebraicClosure L := (ι.comp (algebraMap (RatFunc Ω) L)).toRatAlgHom
  have hq : ∀ q : ℚ, (q : AlgebraicClosure L) ∈ A := fun q => by
    have : (q : AlgebraicClosure L) = ι (algebraMap Ω L q) := by simp
    rw [this]; exact hA _ (h_mem_2487 _)
  have halg : IsAlgebraic φ.fieldRange (ι f) := by
    obtain ⟨p, hp0, hpf⟩ := Algebra.IsAlgebraic.isAlgebraic (R := RatFunc Ω) f
    let e : RatFunc Ω →+* φ.fieldRange :=
      (φ : RatFunc Ω →+* AlgebraicClosure L).codRestrict φ.fieldRange fun r => AlgHom.mem_fieldRange.mpr ⟨r, rfl⟩
    refine ⟨p.map e, (Polynomial.map_ne_zero_iff e.injective).mpr hp0, ?_⟩
    rw [aeval_def, eval₂_map]
    have hcomp : (algebraMap φ.fieldRange (AlgebraicClosure L)).comp e =
        ι.comp (algebraMap (RatFunc Ω) L) := by
      ext r; rfl
    rw [hcomp, ← Polynomial.hom_eval₂, ← aeval_def, hpf, map_zero]
  obtain ⟨Ξ, h_arg_9310, h_loc_23822⟩ := hAlg (AlgebraicClosure L) A hq φ.fieldRange (ι f) halg
  have hbound : ∀ g ∈ Ξ, w_arith.V.bombieri_lang_height_hypothesis.log_derivative_valuation_condition A False D g := by
    intro g hg
    refine ⟨?_, fun h => h.elim⟩
    obtain ⟨r, rfl⟩ := AlgHom.mem_fieldRange.mp (h_arg_9310 g hg)
    have hφ : φ r = ι (algebraMap (RatFunc Ω) L r) := rfl
    rw [hφ, h_loc_17104, ← map_div₀, A.valuation_le_one_iff]
    exact hA _ (ratfunc_mem_of_pole_at_infinity O h_mem_2487 δ hδ ht r)
  have hf' : A.valuation (D (ι f) / ι f) ≤ 1 := (h_loc_23822 False D hbound).1
  rcases eq_or_ne f 0 with rfl | eq_zero_of_rat_mul_integral
  · simp
  have hsplit : ι (δ f) = ι t⁻¹ * (D (ι f) / ι f) * ι f := by
    rw [h_loc_17104, ← map_div₀, ← map_mul, ← map_mul]
    congr 1
    field_simp
  apply valuation_lt_one_of_map ι O A hA
  rw [hsplit, map_mul, map_mul]
  calc A.valuation (ι t⁻¹) * A.valuation (D (ι f) / ι f) * A.valuation (ι f) ≤ A.valuation (ι t⁻¹) * 1 * 1 :=
        mul_le_mul' (mul_le_mul' le_rfl hf') ((A.valuation_le_one_iff _).mpr (hA _ hf))
    _ < 1 := by rw [mul_one, mul_one]; exact h_loc_3363

end w_arith.tower_pairing_criterion
