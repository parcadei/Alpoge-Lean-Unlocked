import P.Bounded_M98742
import P.EventuallyPlaneIntegralEstimate_M51342

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.ValuedSubspaces

open Module IntermediateFieldIndependence_2 IntermediateField discriminant_error_bound
open scoped NNReal Classical Matrix

theorem integer_matrix_criterion : dedekind_condition_of_valuation_restriction := by
  intro k hA hF hC hM hS hB h_loc_24806 hP hG L Ω F _ _ _ _ _ _ t hb hg ρ r E η ξ hE y n hy hex
  have exi_136 := k.valuation_matrix_of_block_normal_form hb
  obtain ⟨⟨N₀, hN₀⟩, hy0⟩ := hy
  obtain ⟨N, j, hN, ha⟩ := hA L Ω F t hb hg ρ r E η ξ hE N₀
  refine hG L Ω t hb (ValuedLinearData Ω F ρ) N ValuedLinearData.cont_diff_at_smul_fderiv_apply (fun γ => ValuedLinearData.aeval_preserves_congruence (j γ)) (fun b d => Num_100 L t E n b.1 d (y b))
    (fun b d i => BoundedArithmeticTheta b.1 d i) (fun i => ?_) (fun γ b b' d hm h => ?_) hex (fun b d h => ?_)
    (fun b d d' h => hM L Ω F t hb hg ρ r E η ξ hE b n d d' _ h)
    (fun b d c hc h => hS L Ω F t hb hg ρ r E η ξ hE b n d _ c hc h)
    fun b₀ b₁ d d' h h' => hB L Ω F t hb hg ρ r E η ξ hE b₀ n d d' h.1 h'.1.adm
  · choose lv hlv using ha.cont
    obtain ⟨N', -, h1, h2, -⟩ := exists_projective_data_at_blowup_stage exi_136 (Finset.univ.image i.g.1 ∪ {i.g.2, i.s, i.φ}) lv N
      (insert i.c (Finset.univ.image i.e))
    refine ⟨N', fun γ γ' h => ?_⟩
    have e1 : ∀ f ∈ Finset.univ.image i.g.1 ∪ {i.g.2, i.s, i.φ}, (j γ).σ f = (j γ').σ f :=
      fun f hf => hlv f γ γ' fun a ha' => h a (h1 f hf ha')
    have e2 : ∀ a ∈ insert i.c (Finset.univ.image i.e), (j γ).τ a = (j γ').τ a :=
      fun a ha' => by rw [ha.base, ha.base, h a (h2 a ha')]
    simp only [ValuedLinearData.aeval_preserves_congruence, ValuedLinearData.mk.injEq, Prod.mk.injEq]
    exact ⟨⟨funext fun m => e1 _ (by simp), e1 _ (by simp)⟩, e1 _ (by simp), funext fun m => e2 _ (by simp),
      e2 _ (by simp), e1 _ (by simp)⟩
  · have hm' : b.TranslatedFrame (j γ).τ b' := fun a => by rw [ha.base, hm a]
    obtain ⟨h1, z, μ, 𝒱, h2, h3⟩ := h
    obtain ⟨p1, p2⟩ := hF L Ω F t hb hg ρ r E η ξ   hE _ (ha.fixed γ) b b' n d hm'
    obtain ⟨μ', submodule_sets, projection_eq_of_bracket_eq_zero, -⟩ := hC L Ω F t hb hg ρ r E η ξ hE _ (ha.fixed γ) b b' n d μ 𝒱 z hm' h3
    have e : y b = y b' := hN₀ b b' fun a ha' => by
      rw [hm a]
      exact congrArg b.1 (γ.commutes ⟨a, hN ha'⟩).symm
    exact ⟨p1 h1, z, μ', submodule_sets, e ▸ p2 z _ h2, projection_eq_of_bracket_eq_zero⟩
  · refine uniform_extension_mono (exi_136.both _ _ hy0 (exi_136.both _ _ (hP L Ω F t hb hg ρ r E η ξ hE b n d h.1)
      (h_loc_24806 L Ω F t hb hg ρ r E η ξ hE n d h.1.adm))) fun b' ⟨h0, h1, _, h2, _, h3, _⟩ => ?_
    exact ⟨h1, 0, 0, ∅, h0 ▸ h2, h3⟩

end w_arith.ValuedFieldExtensions_5.ValuedSubspaces
