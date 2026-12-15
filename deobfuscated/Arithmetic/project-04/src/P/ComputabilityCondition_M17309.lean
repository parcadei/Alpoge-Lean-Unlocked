module
public import P.IsComputable_M56867
import P.AlgOfSizeMono_M82928
import P.Jump_M35996

@[expose] public section

namespace w_arith.Variants_1.residue_model_polynomial_vector_condition.MinimalPolynomial_1
open w_arith.V.EffectiveForm_1 w_arith.V.EffectiveHeightBounds

theorem computability_condition_17 : effective_reduction_condition := by
  intro A hA G' hG'
  have hlo_168 : Num_100 A := hA.1
  have hlift : Lift A G' := ⟨hlo_168, fun b => by
    have h := hlo_168.iterate_pow_le_jump (i := 1) (by norm_num) b
    rw [pow_one] at h
    exact h.trans (hG' b)⟩
  exact HeightTransfer_1.absolute_value_comparison_of_theta_locus A G' hlift (hA.2.2.1 A fun _ => le_rfl).1.1

end w_arith.Variants_1.residue_model_polynomial_vector_condition.MinimalPolynomial_1
