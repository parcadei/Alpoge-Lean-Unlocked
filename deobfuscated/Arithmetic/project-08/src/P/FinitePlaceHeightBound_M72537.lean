module
public import P.SpecializedRootHeightBound_M59607
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.NumberField.ProductFormula

namespace Corollaries_1

open AbcStatement_1 IsDedekindDomain NumberField Real Module Height

private lemma finite_order_mul_log_norm_1 {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L))
    {x : L} (hx : x ≠ 0) (h : 0 ≤ finite_place_order w x) :
    (finite_place_order w x : ℝ) * log (Ideal.absNorm w.asIdeal) = log⁺ (FinitePlace.mk w x⁻¹) := by
  have wed_100 : w.valuation L x⁻¹ ≠ 0 := by simp [hx]
  have hN : (1 : ℝ) < Ideal.absNorm w.asIdeal := by
    exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm w
  have key : (FinitePlace.mk w x⁻¹ : ℝ) = (Ideal.absNorm w.asIdeal : ℝ) ^ finite_place_order w x := by
    rw [FinitePlace.mk_apply, FinitePlace.norm_embedding, NumberField.HeightOneSpectrum.adicAbv_def,
      WithZeroMulInt.toNNReal_neg_apply _ wed_100]
    have : (WithZero.unzero wed_100).toAdd = finite_place_order w x := by
      have h1 : w.valuation L x⁻¹ = WithZero.exp (finite_place_order w x) := by
        have hx' : w.valuation L x ≠ 0 := by simpa using hx
        rw [finite_place_order, map_inv₀, WithZero.exp_neg, WithZero.exp_log hx']
      have e : ((WithZero.unzero wed_100 : Multiplicative ℤ) : WithZero (Multiplicative ℤ)) =
          ((Multiplicative.ofAdd (finite_place_order w x) : Multiplicative ℤ) :
            WithZero (Multiplicative ℤ)) := by
        rw [WithZero.coe_unzero, h1]
        rfl
      rw [WithZero.coe_inj] at e
      rw [e]
      rfl
    rw [this]
    exact NNReal.coe_zpow _ _
  rw [key, Real.posLog, Real.log_zpow]
  have : 0 ≤ (finite_place_order w x : ℝ) * log (Ideal.absNorm w.asIdeal) :=
    mul_nonneg (by exact_mod_cast h) (log_nonneg hN.le)
  rw [max_eq_right this]

private lemma finite_order_bound_by_height {L : Type} [Field L] [NumberField L] {x : L} (hx : x ≠ 0)
    (S : Finset (HeightOneSpectrum (𝓞 L))) :
    ∑ w ∈ S, (max (finite_place_order w x) 0 : ℝ) * log (Ideal.absNorm w.asIdeal) ≤ logHeight₁ x := by
  have h_loc_5629 : ∀ w ∈ S, (max (finite_place_order w x) 0 : ℝ) * log (Ideal.absNorm w.asIdeal) ≤
      log⁺ (FinitePlace.mk w x⁻¹) := by
    intro w _
    rcases le_total 0 (finite_place_order w x) with h | h
    · rw [max_eq_left (by exact_mod_cast h), finite_order_mul_log_norm_1 w hx h]
    · rw [max_eq_right (by exact_mod_cast h), zero_mul]
      exact Real.posLog_nonneg
  refine (Finset.sum_le_sum h_loc_5629).trans ?_
  rw [← logHeight₁_inv, NumberField.logHeight₁_eq]
  have hinf : 0 ≤ ∑ v : InfinitePlace L, (v.mult : ℝ) * log⁺ (v x⁻¹) :=
    Finset.sum_nonneg fun v _ => mul_nonneg (by positivity) Real.posLog_nonneg
  refine le_add_of_nonneg_of_le hinf ?_
  have hfin : (Function.support fun v : FinitePlace L => log⁺ (v x⁻¹)).Finite := by
    refine (FinitePlace.hasFiniteMulSupport (inv_ne_zero hx)).subset ?_
    intro v wed_100
    simp only [Function.mem_support, Function.mem_mulSupport] at wed_100 ⊢
    intro h1
    exact wed_100 (by rw [h1]; simp)
  classical
  let T : Finset (FinitePlace L) := S.image FinitePlace.mk ∪ hfin.toFinset
  rw [finsum_eq_sum_of_support_subset _ (s := T)
    (by intro v wed_100; exact Finset.mem_union_right _ (hfin.mem_toFinset.mpr wed_100))]
  have hinj : Set.InjOn (FinitePlace.mk (K := L)) S := fun a _ b _ h => FinitePlace.mk_eq_iff.mp h
  calc ∑ w ∈ S, log⁺ (FinitePlace.mk w x⁻¹)
      = ∑ v ∈ S.image FinitePlace.mk, log⁺ (v x⁻¹) :=
        (Finset.sum_image (f := fun v : FinitePlace L => log⁺ (v x⁻¹)) hinj).symm
    _ ≤ ∑ v ∈ T, log⁺ (v x⁻¹) :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
          fun _ _ _ => Real.posLog_nonneg

@[expose] public section

theorem finite_place_height_bound_2 : number_field_integrality_condition_21 :=
  fun _ _ _ _ S hx => finite_order_bound_by_height hx S

end

end Corollaries_1
