import P.DedekindExtensionCondition_M60708
import P.FgAdjoinAndIsTranscendenceBasis_M11848

namespace w_arith.E.MultiplicativeMajorantFamily
open w_arith w_arith.translated_modular_norm

theorem number_field_logarithmic_condition : dedekind_norm_condition_13 := by
  intro d ε A A' h hA F _ _ hF x h0 h1
  have h2 := hA F hF x h0 h1
  have h3 := one_le_number_field_log_bound_1 F
  unfold number_field_log_bound at h3
  have h4 := mul_le_mul_of_nonneg_right h (by linarith : 0 ≤ 1 + Real.log |(NumberField.discr F : ℝ)|)
  linarith

end w_arith.E.MultiplicativeMajorantFamily
