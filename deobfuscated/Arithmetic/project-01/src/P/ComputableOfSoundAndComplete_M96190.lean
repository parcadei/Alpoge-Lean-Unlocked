import P.ThetaValueTable_M75688
import P.ExistsEffectiveEmbedding_M78242

namespace NumberFieldEmbeddings_1

open Eff_100

theorem exists_primcodable_algebraic_numbers : ∃ _ : Primcodable Alg_100, algebraic_numbers_coding_condition :=
  have ⟨i, h, _⟩ := ind_102.exists_effective_embedding
  ⟨i, h.add, h.mul⟩

theorem computable_of_sound_and_complete [Primcodable Alg_100] (field : algebraic_numbers_coding_condition) {β : ℕ → ℕ} (hβ : Computable β)
    (sound : bombieri_lang_growth_condition_1) (complete : effective_subfield_condition β) (search : algebraic_coding_condition) : bounded_search_condition β := by
  obtain ⟨H, hH, complete⟩ := complete
  obtain ⟨R, hR, search⟩ := search field
  refine ⟨fun x => (List.range (β x.2 + 1)).flatMap fun g => R (x, g, H x.2), ind_102.val_166.com_100
    (ind_102.val_166.exists_preimage_of_polynomial_relation (ind_102.val_166.add (hβ.comp .snd) (.const 1))) (h := fun (x : Alg_100 × ℕ) g => R (x, g, H x.2))
    (hR.comp (Computable.fst.pair (Computable.snd.pair (hH.comp (Computable.snd.comp .fst))))),
    fun α n _ h₂ deg scaled_ball_mean_le_integral => ⟨fun x hx => ?_, fun A good => ?_⟩⟩
  · obtain ⟨g, hg, hx⟩ := List.mem_flatMap.1 hx
    obtain ⟨k, m, c, valid, compatible_presentation_of_gap_basis⟩ := (search α n g (H n)).1 x hx
    obtain ⟨A, good, h_arg_8353⟩ := sound g k m c _ n h₂ valid
    exact ⟨A, ⟨good.1.trans (Nat.lt_succ_iff.1 (List.mem_range.1 hg)), good.2⟩, compatible_presentation_of_gap_basis A h_arg_8353⟩
  · obtain ⟨k, m, c, valid, small, h_arg_8353⟩ := complete _ n A h₂ deg scaled_ball_mean_le_integral good
    obtain ⟨x, hx, compatible_presentation_of_gap_basis⟩ := (search α n _ (H n)).2 k m c valid small
    exact ⟨x, List.mem_flatMap.2 ⟨_, List.mem_range.2 (Nat.lt_succ_iff.2 good.1), hx⟩, compatible_presentation_of_gap_basis A h_arg_8353⟩

end NumberFieldEmbeddings_1
