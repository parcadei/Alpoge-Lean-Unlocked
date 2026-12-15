import P.SiegelGeneratorOfLift_M96865
import P.ExistsSeparatingVectorOverBase_M42386

noncomputable section
namespace w_arith.Variants_1.FieldPointFunctor.arithmetic_degree_condition_6
open w_arith.V.CoprimeSumHypotheses w_arith.V.CoprimeSumHypotheses.CoprimePolynomialSums
open Fintype (card)

theorem number_field_integrality_property : number_field_integrality_condition_12 := by
  intro h_loc_16134 F γ σ E _ _ _ _ _ _ _ _ _ s r 𝒮 c y z t₀ h_loc_18741 Ω hz h_mem_2487 h_mem_177 hlo_136
  classical
  obtain ⟨β, hβ⟩ := h_loc_16134 F E γ (Algebra.adjoin F (y : Set E)) Ω h_mem_2487 h_mem_177
  set c' : γ → E := algebraMap F E ∘ c
  let aeval_mem_span_of_quotient_span : Ω × Fin (card σ) → γ → E := fun p k => algebraMap F E (Algebra.trace F E ((p.1 : E) * z p.2 k))
  let f : Ω × Fin (card σ) → σ → E := fun p i => 𝒮.extended_substitution c' t₀ h_loc_18741 (Sum.elim (aeval_mem_span_of_quotient_span p) 0) (.inl i)
  have h_le_7000 : ∀ b, (fun i => 𝒮.extended_substitution c' t₀ h_loc_18741 (Sum.elim (z b) 0) (.inl i)) ∈
      Submodule.span E (Set.range f) := by
    intro b
    have hzb : z b = ∑ ω : Ω, β ω • aeval_mem_span_of_quotient_span (ω, b) := by
      rw [hβ (z b) fun k => Algebra.subset_adjoin (hz b k)]
      exact (Finset.sum_coe_sort Ω fun ω => β ω • fun k => algebraMap F E (Algebra.trace F E (ω * z b k))).symm
    have hsum : (fun i => 𝒮.extended_substitution c' t₀ h_loc_18741 (Sum.elim (z b) 0) (.inl i)) = ∑ ω : Ω, β ω • f (ω, b) := by
      funext i
      rw [hzb, extended_substitution_sum]
      simp [f, Finset.sum_apply]
    rw [hsum]
    exact Submodule.sum_mem _ fun ω _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨(ω, b), rfl⟩)
  obtain ⟨h_arg_816, h_arg_12660⟩ := span_option_elim_zero (S := E) (m := card σ) (by simp) f
  refine ⟨fun b => (h_arg_816 b).map fun p => ((p.1 : E), p.2), ?_, ?_⟩
  · intro b p hp
    obtain ⟨q, -, rfl⟩ := Option.map_eq_some_iff.1 hp
    exact q.1.2
  · rw [extended_substitution_span] at hlo_136 ⊢
    intro v
    refine SetLike.le_def.1 (sup_le_sup_left ?_ _) (hlo_136 v)
    refine (Submodule.span_le.2 ?_).trans (h_arg_12660.symm.trans ?_).le
    · rintro _ ⟨b, rfl⟩
      exact h_le_7000 b
    · congr 2
      funext b i
      dsimp only
      cases h_arg_816 b with
      | none =>
        simp only [Option.map_none, Option.elim_none, map_zero, Pi.zero_apply]
        exact (extended_substitution_zero 𝒮 c' t₀ h_loc_18741 _).symm
      | some p => rfl

end w_arith.Variants_1.FieldPointFunctor.arithmetic_degree_condition_6
