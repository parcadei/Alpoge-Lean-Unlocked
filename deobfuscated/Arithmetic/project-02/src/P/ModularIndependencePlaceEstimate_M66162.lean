import P.AdmissibleSubobjectAction_M14858
import P.LieWordBoundOfInjectiveSumElim_M54676
import P.FgAdjoinAndIsTranscendenceBasis_M44677

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2.WeightedIndependence

open Module Finset
open scoped NNReal Classical

theorem modular_independence_place_estimate : modular_basis_cardinality := by
  intro hA hPa hLP h_le_986 hC L Ω F _ _ _ _ _ _ t hb hg C r d₀ d a₀ a hs b w hw hwu q hq
  obtain ⟨lift, θ, hθ, -⟩ := hPa Ω F C.X
  obtain ⟨d0, -, derivation_int_mul_1⟩ := hC L Ω t hb C.N b d₀ hs.map_of_equiv_add_smul.1 hs.map_of_equiv_add_smul.2 w hw hwu
  have hu := ((hA.mean L Ω t hb).eventually_norm_sub_fderiv_le_second_variable C.N b).1
  have wei_121 : w ≠ 0 := by
    rintro rfl
    rw [map_zero, ratio_multiplier_zero] at hwu
    exact hu.ne hwu
  have tez_100 : b.1 w < 1 := (ratio_multiplier_pos_iff ((Valuation.ne_zero_iff _).2 wei_121)).1 (hwu ▸ hu)
  have key : ∀ δ : Derivation ℤ Ω Ω, ((∀ c, b.1 (δ c) ≤ b.1 c) ∨ (C.Num_100 b ∧ (∀ c, δ (algebraMap L Ω c) = 0) ∧
      ∀ c ∈ C.N.1, b.1 c ≤ 1 → b.1 (δ c) ≤ 1)) → b.1 (θ δ ⟨q, hq⟩) ≤ C.ν 2 b q := fun δ h => by
    obtain ⟨α, ⟨hα, -⟩, -⟩ := lift δ 0
    rw [← hθ δ α hα]
    exact hLP L Ω F t hb hg C b δ α hα h q hq
  have e0 : translated_coordinate_estimate C.X a₀ q = θ d₀ ⟨q, hq⟩ := hθ d₀ a₀ hs.lift.1 ⟨q, hq⟩
  rw [e0]
  refine ⟨?_, fun i => ?_⟩
  · split_ifs with hG
    · simpa using key ((1 / d₀ w) • d₀) (.inr ⟨hG, fun c => by simp [hs.map_of_equiv_add_smul.2], fun c hc h => by
        rw [Derivation.smul_apply, smul_eq_mul, one_div, inv_mul_eq_div, map_div₀]
        exact div_le_one_of_le₀ (derivation_int_mul_1 c hc h) zero_le⟩)
    · simpa using key ((w / d₀ w) • d₀) (.inl (h_le_986 L Ω t hb b _ w (fun c => ⟨0, by simp [hs.map_of_equiv_add_smul.2]⟩) wei_121 tez_100
        (by rw [Derivation.smul_apply, smul_eq_mul, div_mul_cancel₀ _ d0])).1)
  · rw [show translated_coordinate_estimate C.X (a i) q = θ (d i) ⟨q, hq⟩ from hθ _ _ (hs.lift.2 i) ⟨q, hq⟩]
    simpa using key (d i - (d i w / d₀ w) • d₀) (.inl (h_le_986 L Ω t hb b _ w (fun c => by
      simpa [hs.map_of_equiv_add_smul.2] using (hs.exi_116 i).2 c) wei_121 tez_100 (by simp [d0])).1)

end w_arith.IntermediateFieldIndependence_2.WeightedIndependence
