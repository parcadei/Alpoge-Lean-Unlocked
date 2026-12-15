module
public import P.PadicCoordinateEval_M99718

@[expose] public section

noncomputable section
namespace Corollaries_1.Integral
open NumberField Height Module Polynomial w_arith.V AbcStatement_1 Corollaries_1.Curves_1
private lemma finite_support_log_finite_place_2 {F : Type} [Field F] [NumberField F] {x : F} (hx : x ≠ 0) :
    (fun w : FinitePlace F => Real.log (w x)).HasFiniteSupport := by
  refine (FinitePlace.hasFiniteMulSupport hx).subset fun w hw h => hw ?_
  simp [h]

private lemma number_field_log_product_formula_1 {F : Type} [Field F] [NumberField F] {c : F} (hc : c ≠ 0) :
    ∑ v : InfinitePlace F, v.mult * Real.log (v c) + ∑ᶠ w : FinitePlace F, Real.log (w c) = 0 := by
  have hinf : ∑ v : InfinitePlace F, v.mult * Real.log (v c) =
      Real.log (∏ v : InfinitePlace F, v c ^ v.mult) := by
    rw [Real.log_prod fun v _ => (pow_pos (InfinitePlace.pos_iff.mpr hc) _).ne']
    simp [Real.log_pow]
  have hfin : ∑ᶠ w : FinitePlace F, Real.log (w c) = Real.log (∏ᶠ w : FinitePlace F, w c) :=
    (Real.log_finprod fun w => FinitePlace.pos_iff.mpr hc).symm
  have h1 := prod_abs_eq_one hc
  have hpos₁ : 0 < ∏ v : InfinitePlace F, v c ^ v.mult :=
    Finset.prod_pos fun v _ => pow_pos (InfinitePlace.pos_iff.mpr hc) _
  have hpos₂ : (∏ᶠ w : FinitePlace F, w c) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at h1
    exact zero_ne_one h1
  rw [hinf, hfin, ← Real.log_mul hpos₁.ne' hpos₂, h1, Real.log_one]

theorem finite_log_scale_identity {F : Type} [Field F] [NumberField F] {c : F} (hc : c ≠ 0)
    (a : InfinitePlace F → F) (b : FinitePlace F → F) (ha : ∀ v, a v ≠ 0) (hb : ∀ w, b w ≠ 0)
    (hfin : (Set.range b).Finite) :
    adelic_height_sum (fun v => c * a v) (fun w => c * b w) = adelic_height_sum a b := by
  have h_finite_27 : (fun w : FinitePlace F => Real.log (w (b w))).HasFiniteSupport := by
    refine (hfin.biUnion fun x hx => finite_support_log_finite_place_2 (x := x) ?_).subset ?_
    · obtain ⟨w, rfl⟩ := hx
      exact hb w
    · intro w hw
      exact Set.mem_biUnion (Set.mem_range_self w) hw
  have hinf : ∑ v : InfinitePlace F, v.mult * Real.log (v (c * a v)) =
      ∑ v : InfinitePlace F, v.mult * Real.log (v c) + ∑ v : InfinitePlace F, v.mult * Real.log (v (a v)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [map_mul, Real.log_mul (InfinitePlace.pos_iff.mpr hc).ne' (InfinitePlace.pos_iff.mpr (ha v)).ne']
    ring
  have h_loc_13710 : ∑ᶠ w : FinitePlace F, Real.log (w (c * b w)) =
      ∑ᶠ w : FinitePlace F, Real.log (w c) + ∑ᶠ w : FinitePlace F, Real.log (w (b w)) := by
    rw [← finsum_add_distrib (finite_support_log_finite_place_2 hc) h_finite_27]
    refine finsum_congr fun w => ?_
    rw [map_mul, Real.log_mul (FinitePlace.pos_iff.mpr hc).ne' (FinitePlace.pos_iff.mpr (hb w)).ne']
  have house_zero_2 := number_field_log_product_formula_1 hc
  unfold adelic_height_sum
  rw [hinf, h_loc_13710]
  congr 1
  linarith
end Corollaries_1.Integral
