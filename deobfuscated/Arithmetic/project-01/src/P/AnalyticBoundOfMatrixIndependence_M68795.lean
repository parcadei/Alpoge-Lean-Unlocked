import P.FiniteRelationWitnesses_M99403
import P.ValueDirectSumGeLogCard_M10130
set_option autoImplicit false

open Filter

namespace SmoothHypersurfaces_1.EffectiveForm_1

theorem analytic_bound_of_matrix_independence : dedekind_arithmetic_condition_11 → Sized_1 := by
  intro wd ι L _ _ _ y t
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨P, Q, h0, e⟩ := card_common_zeros_le_of_not_dvd.valuation_eval_degree_bound y h
    filter_upwards [(wd ι P 0).2.1, (wd ι Q 0).2.1] with b hP hQ
    exact ⟨_, h0, ⟨Q, hQ, rfl⟩, P, hP, e⟩
  obtain ⟨q, h0, h1⟩ := card_common_zeros_le_of_not_dvd.exists_integral_polynomial_simple_root y h
  refine ⟨?_, ?_⟩
  · filter_upwards [(wd ι 0 0).2.1, (eventually_all_finset q.support).2 fun k _ => (wd ι (q.coeff k) 0).2.1,
      eventually_gt_atTop q.natDegree] with b hz hs hb
    refine ⟨_, (card_common_zeros_le_of_not_dvd.hypersurface_bound_of_jacobian y q h0 h1 hb).1, fun k => ⟨q.coeff k, ?_, rfl⟩, (card_common_zeros_le_of_not_dvd.hypersurface_bound_of_jacobian y q h0 h1 hb).2⟩
    by_cases hk : (k : ℕ) ∈ q.support
    · exact hs k hk
    · rw [Polynomial.notMem_support_iff.1 hk]; exact hz
  · intro _ D hD
    obtain ⟨R, e, f⟩ := card_common_zeros_le_of_not_dvd.opt y t q
    filter_upwards [(wd (Option ι) R 0).2.1] with b hR
    refine ⟨R, hR, e.trans h0, f ▸ h1, fun a => (card_common_zeros_le_of_not_dvd.value_direct_sum_ge_log_card y t (D a) a (hD a) R).trans ?_⟩
    rw [e, h0, map_zero]

end SmoothHypersurfaces_1.EffectiveForm_1
