import P.GradedOperatorExpansion_M36065
import P.ExistsFiniteFiberOffExceptionalSet_M85140

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2.FiniteValuationWeights

open Module
open scoped NNReal Classical

theorem real_valuation_field_condition : monodromy_valuation_condition := by
  intro K h_loc_21030 h_loc_23339 hD h_loc_1176 hH h_le_350 h_loc_1323 L Ω F _ _ _ _ _ _ t hB hg X b S M hM hS ⟨β₀, n0, h0⟩
  have deg := K.degree L Ω F t hB X b S M hM.pre
  obtain ⟨E, S₁, M₁, e, new, hE, hq, h₁, R, hj⟩ := hH L Ω F t hB X b S M hM.pre (· = 0)
  obtain ⟨S₂, M₂, e', h₂, p1, p2, -⟩ := hD L Ω F t hB X b S₁ M₁ h₁ _ (h_loc_1323 L Ω F S S₁ M M₁ e E new hE R hS hq)
  refine ⟨S₂, M₂, h₂, ?_, fun j ha h i' => ?_⟩
  · have h1 := h_le_350 L S E (h_loc_21030 L Ω F t hB hg X b S M hM) hS (by omega) hE
      (((hq β₀ n0).mpr h0).elim (fun h => ⟨_, h⟩) fun h => ⟨_, h⟩) fun β hβ => (hq β (hE β hβ).1).mp (.inl hβ)
    have h2 := (h_loc_23339 L Ω F S S₁ M M₁ e E new hE R).2.1
    rw [Set.ncard_image_of_injective _ e.ι.injective] at p2
    omega
  · obtain ⟨π, ρ, h1, h2⟩ := h_loc_1176 L Ω F t hB X b S M hM.pre j ha h
    obtain ⟨i₁, hi₁⟩ := hj j ha h (e'.ι i')
    obtain ⟨k, rfl⟩ := (p1 i₁).mp (by
      rintro ⟨_, ⟨γ, rfl, hγ⟩, rfl⟩
      obtain ⟨β, rfl⟩ := ρ.surjective γ
      have n1 : ρ β ∈ S.filtration_data_of_injective_cast := hγ.elim (fun h => (hE _ h).1) fun h => S.adjoint_mem_iff.mp (hE _ h).1
      have power_growth_estimate_of_le_pow : β ∈ S.filtration_data_of_injective_cast := S.mem_moved_set_iff_1.mpr fun h => S.mem_moved_set_iff_1.mp n1 (by rw [← (h2 β).2.1, h])
      have q := (hq _ n1).mp hγ
      rw [← (h2 β).2.1, (h2 _).1, (h2 _).1, (h1 _).1, (h1 _).1] at q
      refine (p1 _).mpr ⟨i', rfl⟩ ⟨_, ⟨β, rfl, (hq β power_growth_estimate_of_le_pow).mpr q⟩, h₁.inj (Valuation.ext fun f => ?_)⟩
      rw [← hi₁, e.v, e.v, (h2 β).1, (h1 _).2])
    exact ⟨k, fun f => by rw [← e'.v, ← e'.v, hi₁]⟩

end w_arith.IntermediateFieldIndependence_2.FiniteValuationWeights
