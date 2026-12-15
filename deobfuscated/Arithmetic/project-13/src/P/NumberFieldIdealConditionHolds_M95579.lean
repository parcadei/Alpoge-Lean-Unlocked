import P.IndependentTriple_M69566

section

noncomputable section
namespace w_arith.Variants_1.height_bound_with_error.arithmetic_coordinate_condition
open w_arith.V.is_adapted_family NumberField Module AbcStatement_1
open w_arith.translated_modular_norm (lie_hom_of_commutator number_field_log_bound)

def ideal_norm_factorization_bound_condition : Prop := ∀ (F : Type) [Field F] [NumberField F] (x : F), x ≠ 0 →
  ∑ v : InfinitePlace F, v.mult * Real.log (v x) + ∑ᶠ w : FinitePlace F, Real.log (w x) = 0

def number_ring_ideal_condition : Prop := ∀ (F : Type) [Field F] [NumberField F], (∀ x : F, ht x⁻¹ = ht x) ∧
  ∀ x : F, x ≠ 0 → ∀ v : InfinitePlace F, |Real.log (v x)| ≤ finrank ℚ F * ht x

end w_arith.Variants_1.height_bound_with_error.arithmetic_coordinate_condition

end

end

section

noncomputable section
namespace w_arith.Variants_1.height_bound_with_error.arithmetic_coordinate_condition
open NumberField

namespace ideal_norm_factorization_bound_condition

theorem finite_place_ne_zero {F : Type} [Field F] [NumberField F] {x : F} (hx : x ≠ 0)
    (w : FinitePlace F) :
    w x ≠ 0 := by
  simpa using hx

theorem infinite_place_ne_zero {F : Type} [Field F] [NumberField F] {x : F} (hx : x ≠ 0)
    (v : InfinitePlace F) :
    v x ≠ 0 := by
  simpa using hx

theorem log_finprod_finite_places {F : Type} [Field F] [NumberField F] {x : F} (hx : x ≠ 0) :
    Real.log (∏ᶠ w : FinitePlace F, w x) = ∑ᶠ w : FinitePlace F, Real.log (w x) := by
  have hfin : (Function.mulSupport fun w : FinitePlace F => w x).Finite :=
      FinitePlace.hasFiniteMulSupport hx
  have hsub : Function.support (fun w : FinitePlace F => Real.log (w x)) ⊆ hfin.toFinset := by
    intro w hw
    simp only [Set.Finite.coe_toFinset, Function.mem_mulSupport]
    intro h1
    exact hw (by simp [h1])
  rw [finprod_eq_prod_of_mulSupport_subset _ (s := hfin.toFinset) (by simp),
    finsum_eq_sum_of_support_subset _ hsub,
    Real.log_prod]
  intro w _
  exact finite_place_ne_zero hx w

theorem log_product_infinite_places {F : Type} [Field F] [NumberField F] {x : F} (hx : x ≠ 0) :
    Real.log (∏ v : InfinitePlace F, v x ^ v.mult) = ∑ v : InfinitePlace F,
        v.mult * Real.log (v x) := by
  rw [Real.log_prod]
  · simp [Real.log_pow]
  · intro v _
    exact pow_ne_zero _ (infinite_place_ne_zero hx v)

end ideal_norm_factorization_bound_condition

open ideal_norm_factorization_bound_condition in
theorem ideal_norm_condition_holds : ideal_norm_factorization_bound_condition := by
  intro F _ _ x hx
  have h := congrArg Real.log (prod_abs_eq_one hx)
  rw [Real.log_mul, log_product_infinite_places hx, log_finprod_finite_places hx, Real.log_one] at h
  · exact h
  · exact Finset.prod_ne_zero_iff.mpr fun v _ => pow_ne_zero _ (infinite_place_ne_zero hx v)
  · rw [FinitePlace.prod_eq_inv_abs_norm hx]
    simpa using hx

end w_arith.Variants_1.height_bound_with_error.arithmetic_coordinate_condition

end

end

section

noncomputable section
namespace w_arith.Variants_1.height_bound_with_error.arithmetic_coordinate_condition
open w_arith.V.is_adapted_family NumberField Module AbcStatement_1

namespace number_ring_ideal_condition

variable {F : Type} [Field F] [NumberField F]

theorem log_plus_place_le_log_height (x : F) (v : InfinitePlace F) : Real.posLog (v x) ≤
    Height.logHeight₁ x := by
  rw [NumberField.logHeight₁_eq]
  have hfin : 0 ≤ ∑ᶠ w : FinitePlace F, Real.posLog (w x) :=
    finsum_nonneg fun w => Real.posLog_nonneg
  have h_loc_5629 : Real.posLog (v x) ≤ v.mult * Real.posLog (v x) :=
    le_mul_of_one_le_left Real.posLog_nonneg InfinitePlace.one_le_mult
  have hsum : (v.mult : ℝ) * Real.posLog (v x) ≤ ∑ w : InfinitePlace F,
      w.mult * Real.posLog (w x) :=
    Finset.single_le_sum (f := fun w : InfinitePlace F => (w.mult : ℝ) * Real.posLog (w x))
      (fun w _ => mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg) (Finset.mem_univ v)
  linarith

theorem abs_log_infinite_place_le_height (x : F) (v : InfinitePlace F) : |Real.log (v x)| ≤
    Height.logHeight₁ x := by
  rw [abs_le]
  constructor
  · have h := log_plus_place_le_log_height x⁻¹ v
    rw [Height.logHeight₁_inv, map_inv₀, Real.posLog_apply] at h
    rw [Real.log_inv] at h
    linarith [le_max_right 0 (-Real.log (v x))]
  · have h := log_plus_place_le_log_height x v
    rw [Real.posLog_apply] at h
    linarith [le_max_right 0 (Real.log (v x))]

theorem finrank_mul_height_eq_place_sum (x : F) : (finrank ℚ F : ℝ) * ht x = Height.logHeight₁ x := by
  have hd : (finrank ℚ F : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (finrank_pos (R := ℚ) (M := F)).ne'
  rw [ht, mul_div_cancel₀ _ hd]

end number_ring_ideal_condition

theorem number_field_ideal_condition_holds_1 : number_ring_ideal_condition := fun F _ _ =>
  ⟨fun x => by rw [ht, ht, Height.logHeight₁_inv],
   fun x _ v => (number_ring_ideal_condition.finrank_mul_height_eq_place_sum x).symm ▸ number_ring_ideal_condition.abs_log_infinite_place_le_height x v⟩

end w_arith.Variants_1.height_bound_with_error.arithmetic_coordinate_condition

end

end
