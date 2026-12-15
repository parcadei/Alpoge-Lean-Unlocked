import P.ExistsColumnChoiceForDetProduct_M90629
import P.ModelLiftingPrinciples_M43019

noncomputable section

namespace w_arith.ValuedFieldExtensions_1

open w_arith.V.SchemeSetting_1

theorem number_field_extension_bound_19 : number_field_generation_condition_5 := by
  intro centre idempotent_fixed_of_congruence intermediate_field_condition_80 prime_valuation_condition_13 intermediate_field_condition_116 baseField
    L K _ _ _ _ X Δ n p m τ f hΔ
  constructor
  · rintro ⟨hp, hr, ht⟩
    refine ⟨hp, hr, fun i O hO => ?_⟩
    obtain ⟨b, q, hq, hsub⟩ := centre L K X O hO
    obtain ⟨z, ι, eventually_det_norm_controls_sum, h_le_902⟩ := ht i b q hq
    exact prime_valuation_condition_13 L K X Δ n p m b q z ι _ O hΔ.2.2.1 eventually_det_norm_controls_sum h_le_902 hsub
  · intro hF
    obtain ⟨E, τ₀, f₀, hE, -, h_loc_6163, hτ, hf⟩ := baseField L K X Δ p m τ f hF
    obtain rfl : (fun a => (τ₀ a : K)) = τ := funext hτ
    obtain rfl : (fun i => (f₀ i : K)) = f := funext hf
    obtain ⟨Y, -, hY⟩ := idempotent_fixed_of_congruence L K X E hΔ.2.1 hE
    refine ⟨hF.1, hF.2.1, fun i b q hq => ?_⟩
    obtain ⟨z, ι, eventually_det_norm_controls_sum⟩ := hΔ.2.2.2 b q hq
    exact ⟨z, ι, eventually_det_norm_controls_sum, intermediate_field_condition_80 L K X Δ n p m E Y τ₀ (f₀ i) b q z ι hΔ hY h_loc_6163
      (intermediate_field_condition_116 L K X Δ p m E Y τ₀ f₀ ⟨τ₀, h_loc_6163⟩ hF i) hq eventually_det_norm_controls_sum⟩

end w_arith.ValuedFieldExtensions_1
