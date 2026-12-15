import P.CoefficientBoundOfAlgebraicIndependenc_M87277

namespace w_arith.IntermediateFieldIndependence_2.Height

open scoped Classical

theorem skolem_bound_holds : skolem_bound_condition := by
  intro ad mu up sg exists_extension_matrix_data L Ω F _ _ _ _ _ _ t ht hg C
  obtain ⟨h0, hh⟩ := sg L Ω F t ht hg C
  refine ⟨h0, (ad.mean L Ω t ht).valuation_extension_condition_77.nonneg _ (mu L Ω F t ht hg C).1 fun b => ?_, exists_extension_matrix_data L Ω F t ht hg C,
    fun n hn q hq h => by simpa using up L Ω F t ht hg C 0 hh n hn q hq h⟩
  refine Real.sInf_nonneg ?_
  rintro s ⟨S, M, hM, -, rfl⟩
  refine div_nonneg (Finset.sum_nonneg fun β _ => ?_) zero_le_two
  exact neg_nonneg.2 (Real.log_nonpos (NNReal.coe_nonneg _) (by exact_mod_cast (hM.par β).1.2.2))

end w_arith.IntermediateFieldIndependence_2.Height
