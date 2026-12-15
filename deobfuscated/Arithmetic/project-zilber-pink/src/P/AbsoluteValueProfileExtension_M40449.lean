import P.SplitInvariantFrameMono_M93253
import P.ArithmeticAction_M89826
import P.FiniteAlgebraAut_M38284
set_option autoImplicit false
namespace finite_scale_index.ValuationLinearAlgebra.ExtensionValuation_1
open finite_scale_index.valuation_polynomial_data_1 finite_scale_index.valuation_polynomial_data_1.CompatibleLevelOperators finite_scale_index.IntegralValuations

theorem absolute_value_profile_extension : split_invariant_frame_mono := fun T m V _ _ A A' l ⟨le, e⟩ a b => by
  have l' : m.Ari_100 A' := ⟨l.1, l.2.1, l.2.2⟩
  refine ⟨m.top_bound_le_subgroup_bound b, fun c hc s hs => subring_finite_etale_away_descent _ (fun f h => m.sum_smul_div_pow_mem.2 ((m.sum_smul_div_pow_mem.1 h).imp_left fun u g v => u g (a v))) le
    (fun x h hx => m.sum_smul_div_pow_mem.2 ⟨fun g u => hx (T.ρ g).toRingEquiv (fun y k => ⟨l'.trace_span_of_paired_scalars V (b u) k, ?_⟩) fun y k => (m.sum_smul_div_pow_mem.1 k).1 g u,
      (m.sum_smul_div_pow_mem.1 h).2⟩) s (e c hc s hs)⟩
  rw [show (T.ρ g).toRingEquiv.symm y = T.ρ g⁻¹ y from (RingEquiv.symm_apply_eq _).2 (action_inv_apply g y).symm]
  exact l'.trace_span_of_paired_scalars V (inv_mem (b u)) k

end finite_scale_index.ValuationLinearAlgebra.ExtensionValuation_1
