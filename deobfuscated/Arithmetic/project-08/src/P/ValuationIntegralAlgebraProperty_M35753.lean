module
public import P.EvalSectionAtPoint_M88671

@[expose] public section

noncomputable section

namespace Corollaries_1.ArithmeticHeights_1

open Corollaries_1.Curves_1

variable {k E : Type} [Field k] [Field E] [Algebra k E]

private lemma valuation_sub_constant_lt_one (s : PowerSeries k) :
    Valued.v ((s : LaurentSeries k) - HahnSeries.C (PowerSeries.constantCoeff s)) < 1 := by
  have h : Valued.v ((s - PowerSeries.C (PowerSeries.constantCoeff s) : PowerSeries k) :
      LaurentSeries k) ≤ WithZero.exp (-((1 : ℕ) : ℤ)) := by
    rw [LaurentSeries.intValuation_le_iff_coeff_lt_eq_zero]
    intro n hn
    obtain rfl : n = 0 := by omega
    simp
  rw [PowerSeries.coe_sub, PowerSeries.coe_C] at h
  exact h.trans_lt (by simp)

private def laurent_valuation (ψ : E →ₐ[k] LaurentSeries k) :
    Valuation E (WithZero (Multiplicative ℤ)) :=
  Valued.v.comap (ψ : E →+* LaurentSeries k)

private lemma induced_laurent_valuation_apply (ψ : E →ₐ[k] LaurentSeries k) (x : E) :
    laurent_valuation ψ x = Valued.v (ψ x) :=
  rfl

private lemma laurent_valuation_constant_le_one (ψ : E →ₐ[k] LaurentSeries k) (c : k) :
    laurent_valuation ψ (algebraMap k E c) ≤ 1 := by
  rw [induced_laurent_valuation_apply, ψ.commutes, LaurentSeries.algebraMap_apply, ← PowerSeries.coe_C]
  exact (LaurentSeries.val_le_one_iff_eq_coe k _).2 ⟨_, rfl⟩

private lemma valuation_sub_constant_lt_one_1 (ψ : E →ₐ[k] LaurentSeries k) {x : E}
    {s : PowerSeries k} (hs : ψ x = s) :
    laurent_valuation ψ (x - algebraMap k E (PowerSeries.constantCoeff s)) < 1 := by
  rw [induced_laurent_valuation_apply, map_sub, ψ.commutes, hs, LaurentSeries.algebraMap_apply]
  exact valuation_sub_constant_lt_one s

private lemma laurent_valuation_integral_le_one (ψ : E →ₐ[k] LaurentSeries k) {x : E}
    (hx : IsIntegral k x) : laurent_valuation ψ x ≤ 1 := by
  set w := laurent_valuation ψ
  let f : k →+* w.integer :=
    (algebraMap k E).codRestrict w.integer (laurent_valuation_constant_le_one ψ)
  obtain ⟨p, hp, hpx⟩ := hx
  refine (Valuation.integer.integers w).isIntegral_iff_v_le_one.1 ⟨p.map f, hp.map f, ?_⟩
  rwa [Polynomial.eval₂_map]

private lemma exists_constant_of_laurent_embedding (ψ : E →ₐ[k] LaurentSeries k) {x : E}
    (hx : IsAlgebraic k x) : ∃ c : k, algebraMap k E c = x := by
  obtain ⟨s, hs⟩ := (LaurentSeries.val_le_one_iff_eq_coe k (ψ x)).1
    (laurent_valuation_integral_le_one ψ hx.isIntegral)
  set z := x - algebraMap k E (PowerSeries.constantCoeff s)
  have hz : laurent_valuation ψ z < 1 := valuation_sub_constant_lt_one_1 ψ hs.symm
  refine ⟨PowerSeries.constantCoeff s, ?_⟩
  by_contra eva_108
  have h_loc_8439 : z ≠ 0 := sub_ne_zero.2 (Ne.symm eva_108)
  have hinv : laurent_valuation ψ z⁻¹ ≤ 1 :=
    laurent_valuation_integral_le_one ψ
      (hx.sub (isAlgebraic_algebraMap (PowerSeries.constantCoeff s))).inv.isIntegral
  exact (((laurent_valuation ψ).val_lt_one_iff h_loc_8439).1 hz).not_ge hinv

theorem valuation_integral_algebra_property : valuation_lt_one_sub_constant_coeff := by
  intro k E _ _ _ ψ
  have hO := Valuation.isEquiv_valuation_valuationSubring (laurent_valuation ψ)
  refine ⟨fun x hx => exists_constant_of_laurent_embedding ψ hx,
    (laurent_valuation ψ).valuationSubring,
    ⟨laurent_valuation_constant_le_one ψ, fun y hy => ?_⟩,
    fun x s hs => hO.lt_one_iff_lt_one.1 (valuation_sub_constant_lt_one_1 ψ hs)⟩
  obtain ⟨s, hs⟩ := (LaurentSeries.val_le_one_iff_eq_coe k (ψ y)).1 hy
  exact ⟨_, hO.lt_one_iff_lt_one.1 (valuation_sub_constant_lt_one_1 ψ hs.symm)⟩

end Corollaries_1.ArithmeticHeights_1
