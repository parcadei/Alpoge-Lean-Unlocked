import P.AffineRatioCoverBounds_M31453
import P.Value_M42267
import P.ValuationSubringOfCarrierEq_M46099

namespace w_arith.UniformTestBounds

theorem generated_subspace_of_zero_set_transfer (_h : IntegralZeroSetTransfer) : GeneratedSubspace := by
  intro K L _ _ _ _ _ _ W hW
  have h1 := PolynomialValuations_2.is_alg_closed_residue_field_2 W
  have h2 := PolynomialValuations_2.char_zero_residue_field W hW
  refine ⟨h1, h2, fun V => ⟨PolynomialValuations_2.fif_100 V, PolynomialValuations_2.value_1 V, PolynomialValuations_2.translated_frame_iff_transcendental V,
    fun x hx => ⟨PolynomialValuations_2.transcendental_of_translated_frame V hx, PolynomialValuations_2.pow_dvd_of_mem_sup_span V hx⟩⟩, fun b => ?_, fun Q => PolynomialValuations_2.composite_valuation_lt_one_iff_1 Q⟩
  have := PolynomialValuations_2.fif_100 b.1
  exact PolynomialValuations_2.valuation_ring_composition_iff b

end w_arith.UniformTestBounds
