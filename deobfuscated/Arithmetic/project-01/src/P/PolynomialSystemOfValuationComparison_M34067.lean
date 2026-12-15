import P.ArithmeticAction_M05916
import P.ValuationComparisonOfLinearForms_M56597

set_option autoImplicit false
namespace SmoothHypersurfaces_1
open number_field_dedekind_domain_condition_1
theorem polynomial_system_of_valuation_comparison : valuation_comparison_condition_8 → polynomial_system_over_subfield := by
  intro aev_100 k K L J _ _ _ _ _ _ _ _ _ _ p m O Z τ O' s m0 h
  choose q z c M hz hc hD hs using fun j => (h j).2.2
  obtain ⟨ρ, r, e, t, h1, h2, h3⟩ := valuation_comparison_of_linear_forms m0 O O' s q (fun i => ev k (z i.1 i.2) (z i.1 i.2)) (fun a => ev k (τ a) 1) c M
    (fun j x hx => ValuationSubring.mem_comap.1 ((h j).1.ge hx)) (fun j => (h j).2.1) hc (fun D j b => by
      obtain ⟨D', e⟩ := ((aev_100 k L).2.2 K).1 D
      simpa only [eval_eq_quadratic_remainder, e, div_one, map_div₀] using hD j D' b) hs
  exact ⟨ρ, ⟨r, fun l => z (e l).1 (e l).2, t, fun l => hz _ _, fun D a => (div_one _).symm.trans (h1 D a), h2⟩, h3⟩
end SmoothHypersurfaces_1
