import P.Bounded_M98742
import P.EventuallyPlaneIntegralEstimate_M51342

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.ValuedSubspaces

open Module IntermediateFieldIndependence_2 IntermediateField discriminant_error_bound
open scoped NNReal Classical Matrix

theorem valued_extension_transfer_holds_1 : valued_extension_transfer := by
  intro k hT hO hA hF hC hP L Ω F _ _ _ _ _ _ t hb hg ρ r E η ξ hE φ ε hφ hc hε
  have exi_136 := k.valuation_matrix_of_block_normal_form hb
  obtain ⟨a, ha0, ha⟩ := exi_136.both _ _ hφ.2 (hP L Ω F t hb hg ρ r E η ξ hE).2
  have hi : Isn_100 fun b : AbsoluteValueExtensionPoint L t => if eta_100 (b.1 a) = 0 then (0 : ℝ) else 1 :=
    exi_136.map₂ (fun u _ => if u = 0 then (0 : ℝ) else 1) _ _ (by simp) (exi_136.product a ha0).1 hφ
  set χ : AbsoluteValueExtensionPoint L t → ℝ := fun b => if eta_100 (b.1 a) = 0 then (0 : ℝ) else 1 with hχ
  have hm : 0 ≤ mul_volume_ball_le_lintegral_of_circle_average χ := exi_136.valuation_extension_condition_77.nonneg χ hi fun b => by
    simp only [hχ, Pi.zero_apply]
    split_ifs <;> norm_num
  have he : 0 < ε / (mul_volume_ball_le_lintegral_of_circle_average χ + 1) := by positivity
  have hs : Isn_100 ((ε / (mul_volume_ball_le_lintegral_of_circle_average χ + 1)) • χ) := exi_136.map₂ (fun u _ => (ε / (mul_volume_ball_le_lintegral_of_circle_average χ + 1)) * u) _ _ (by simp) hi hi
  have hy : Isn_100 (φ + (ε / (mul_volume_ball_le_lintegral_of_circle_average χ + 1)) • χ) := exi_136.map₂ (fun u v => u + v) _ _ (by simp) hφ hs
  set y := φ + (ε / (mul_volume_ball_le_lintegral_of_circle_average χ + 1)) • χ with h_loc_14963
  have good : ∀ b : AbsoluteValueExtensionPoint L t, b.1 a = 1 → ∀ n ≥ 3, ∃ d, Num_100 L t E n b.1 d (y b) := fun b h n hn => by
    obtain ⟨h0, S, M, hM, hS, hc⟩ := ha b h
    obtain ⟨G, hG⟩ := (hT L Ω F t hb hg E.X b S M hM.model ∅ hM).2.2 hS n hn
    exact hO L Ω F t hb hg ρ r E η ξ hE b S M ∅ n G _ hM hG (by simpa [h_loc_14963, hχ, h0, h, multiplier_one] using hc)
  have all : ∀ b : AbsoluteValueExtensionPoint L t, ∃ n₀, ∀ n ≥ n₀, ∃ d, Num_100 L t E n b.1 d (y b) := fun b => by
    by_cases h : b.1 a = 1
    · exact ⟨3, good b h⟩
    obtain ⟨S, M, P, hM, hc⟩ := hc b _ he
    obtain ⟨n₀, hn₀⟩ := (hT L Ω F t hb hg E.X b S M hM.model P hM).2.1
    refine ⟨n₀, fun n hn => ?_⟩
    obtain ⟨G, hG⟩ := hn₀ n hn
    have h' : eta_100 (b.1 a) ≠ 0 := fun e => h <| by
      have h0 : b.1 a ≠ 0 := by simpa using ha0
      exact le_antisymm ((multiplier_le_iff one_ne_zero h0).1 (by rw [multiplier_one, e]))
        ((multiplier_le_iff h0 one_ne_zero).1 (by rw [multiplier_one, e]))
    exact hO L Ω F t hb hg ρ r E η ξ hE b S M P n G _ hM hG (by simpa [h_loc_14963, hχ, h', submodule_dimension_bound_of_span] using hc)
  choose n₀ hn₀ using all
  obtain ⟨N₀, hN₀⟩ := hy.1
  obtain ⟨N, j, hN, hj⟩ := hA L Ω F t hb hg ρ r E η ξ hE N₀
  obtain ⟨s, hs'⟩ := exi_136.finite N (fun b => b.1 a = 1) ⟨a, ha0, fun _ h => h⟩
  refine ⟨y, max 3 (s.sup n₀), hy, ?_, fun b => ?_⟩
  · rw [h_loc_14963, exi_136.valuation_extension_condition_77.add _ _ hφ hs, exi_136.valuation_extension_condition_77.smul _ _ hi, add_le_add_iff_left, div_mul_eq_mul_div,
      div_le_iff₀ (by positivity)]
    nlinarith
  rcases hs' b with h | ⟨b', hb', h⟩
  · exact good b h _ (le_max_left _ _)
  obtain ⟨γ, hm⟩ := exi_136.conj N b b' h
  obtain ⟨d, h1, z, μ, 𝒱, h2, h3⟩ := hn₀ b' _ ((Finset.le_sup hb').trans (le_max_right 3 _))
  have hm' : b.TranslatedFrame (j γ).τ b' := fun a => by rw [hj.base, hm a]
  obtain ⟨p1, p2⟩ := hF L Ω F t hb hg ρ r E η ξ hE _ (hj.fixed γ) b b' _ d hm'
  obtain ⟨μ', submodule_sets, projection_eq_of_bracket_eq_zero, -⟩ := hC L Ω F t hb hg ρ r E η ξ hE _ (hj.fixed γ) b b' _ d μ 𝒱 z hm' h3
  have e : y b = y b' := hN₀ b b' fun a ha' => h a (hN ha')
  exact ⟨_, p1 h1, z, μ', submodule_sets, e ▸ p2 z _ h2, projection_eq_of_bracket_eq_zero⟩

end w_arith.ValuedFieldExtensions_5.ValuedSubspaces
