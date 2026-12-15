module
public import P.AffineRelationSystem_M77116

@[expose] public section

namespace Ari_102.PolynomialEliminationData
open Finset FiniteCombinatorics_1 Classical
open W (F)
noncomputable section

def padic_presentation_condition.fg_adjoin_and_is_transcendence_basis [V : Val] (f : padic_presentation_condition) (φ : ConjugateIntegralOrder → F → F) : padic_presentation_condition :=
  f.map (fun s v => s fun t => φ (.inl t) (v t)) fun c =>
    (c.1, fun a => c.2.1 (φ (.inl 0) a), fun k a => c.2.2 k (φ (.inr k) a))

lemma padic_presentation_condition.eval_aeval_sum_option [V : Val] (f : padic_presentation_condition) (φ : ConjugateIntegralOrder → F → F) (v : ConjugateIntegralOrder → F) :
    (f.fg_adjoin_and_is_transcendence_basis φ).ev v = f.ev fun t => φ t (v t) := by
  cases f <;> rfl

lemma padic_presentation_condition.exists_common_number_field {V V' : Val} (h : V.Le V') (f : @padic_presentation_condition V) :
    ∃ (f' : @padic_presentation_condition V') (r : @ConjugateIntegralOrder V' → @ConjugateIntegralOrder V), ∀ v, @padic_presentation_condition.ev V' f' (fun t => v (r t)) = @padic_presentation_condition.ev V f v := by
  rcases f with s | ⟨t, g, l⟩
  · exact ⟨.inl s, Sum.elim .inl fun _ => .inl 0, fun v => rfl⟩
  · obtain ⟨t', e, wed_100, hφ⟩ := h t
    refine ⟨.inr (t', g, Function.extend e l fun _ => id),
      Sum.elim .inl (Function.extend e .inr fun _ => .inl 0), fun v => ?_⟩
    simp only [padic_presentation_condition.ev, Sum.elim_inr, Sum.elim_inl, wed_100, hφ, e.injective.extend_apply]

lemma Val.abs_block_entry_le (V : Val) : Val.aeval_zero_of_universal_vanishing.Le V := by
  exact fun t => t.elim

end
end Ari_102.PolynomialEliminationData
