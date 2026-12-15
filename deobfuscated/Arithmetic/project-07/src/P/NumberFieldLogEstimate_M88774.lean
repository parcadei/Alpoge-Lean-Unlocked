module
public import P.PolynomialExtensionConclusion_M80690

@[expose] public section

noncomputable section
namespace w_arith.quadratic_field_conjugate_height_bound.Frame.Local_1
open NumberField

theorem number_field_log_estimate : polynomial_extension_conclusion := by
  intro F _ _ x hx
  have hfin : (Function.mulSupport fun w : FinitePlace F => w x).Finite := FinitePlace.hasFiniteMulSupport hx
  have hsub : (Function.support fun w : FinitePlace F => Real.log (w x)) ⊆
      Function.mulSupport fun w : FinitePlace F => w x := by
    intro w hw h
    exact hw (by simp only at h ⊢; rw [h, Real.log_one])
  refine ⟨hfin.subset hsub, ?_⟩
  have h_loc_15643 : ∀ w : FinitePlace F, 0 < w x := fun w => w.pos_iff.2 hx
  have h_loc_14757 : ∀ v : InfinitePlace F, 0 < v x := fun v => v.pos_iff.2 hx
  have key := prod_abs_eq_one hx
  rw [finprod_eq_prod_of_mulSupport_subset _ (s := hfin.toFinset) (by simp)] at key
  rw [finsum_eq_sum_of_support_subset _ (s := hfin.toFinset) (by simpa using hsub)]
  have exh_100 := congrArg Real.log key
  rw [Real.log_one, Real.log_mul (Finset.prod_ne_zero_iff.2 fun v _ => (pow_pos (h_loc_14757 v) _).ne')
    (Finset.prod_ne_zero_iff.2 fun w _ => (h_loc_15643 w).ne'), Real.log_prod (fun v _ => (pow_pos (h_loc_14757 v) _).ne'),
    Real.log_prod (fun w _ => (h_loc_15643 w).ne')] at exh_100
  simpa only [Real.log_pow] using exh_100

end w_arith.quadratic_field_conjugate_height_bound.Frame.Local_1
