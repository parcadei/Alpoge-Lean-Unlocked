module
public import P.HomCongruenceOfTraceNondegenerate_M87273

@[expose] public section

noncomputable section
namespace w_arith.V.number_field_polynomial_2.exponential_integrability_inequality
open MvPolynomial w_arith.V.EffectiveForm_1
open Fintype (card)

private theorem negligible_height_rename {ι κ : Type} (e : ι ≃ κ) {k Q : ℕ} {J : ℝ} {H : MvPolynomial ι ℤ}
    (h : w_arith.has_negligible_height k Q J H) : w_arith.has_negligible_height k Q J (rename e H) := by
  refine ⟨(totalDegree_rename_le _ _).trans h.1, fun d => ?_⟩
  have hd : d = Finsupp.mapDomain e (Finsupp.mapDomain e.symm d) := by
    rw [← Finsupp.mapDomain_comp, e.self_comp_symm, Finsupp.mapDomain_id]
  rw [hd, coeff_rename_mapDomain _ e.injective]
  exact h.2 _

theorem block_evaluation_bound : local_derivation_condition := by
  classical
  intro h_loc_1609 h_loc_14932 h_arg_3048 𝒢 a X L A J τ _ ω hcard hA hle_126
  obtain ⟨hsa, h_ne_zero_72, hL, hX, m, hm, hrel⟩ := hle_126
  obtain ⟨U, X', L', m', h_le_7374, h_mem_1872, h_arg_1757, ⟨ρ, hρ, het⟩, hm', hme_109⟩ :=
    h_arg_3048 𝒢.s τ a X L A m J (𝒢.z.val ∘ 𝒢.T) ω hcard hA h_ne_zero_72 hL hX hm hrel
  have hX' : 2 ≤ X' := hX.trans h_le_7374
  have h_le_1152 : card (Fin 𝒢.s) + card τ ≤ 2 ^ a := by
    rw [Fintype.card_fin]; exact hcard.trans (Nat.lt_two_pow_self).le
  obtain ⟨𝒢', ε, c, e, hc, he, hT, -⟩ :=
    h_loc_14932 ℚ ℚ 𝒢 a X' L' (Fin 𝒢.s) τ 𝒢.T U ρ ω hsa (h_ne_zero_72.trans h_mem_1872) hX' h_le_1152
      (fun k => ((h_loc_1609 ℚ 𝒢 a X' L').2.1 hX').2 k) hρ het
  have hs' : 𝒢'.s ≤ 𝒢.s + card τ := by
    have h := Fintype.card_congr e
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_coe] at h
    rw [← h]
    exact Nat.add_le_add_left (Finset.card_le_univ U) _
  have com_102 : 𝒢'.z.val ∘ 𝒢'.T = Sum.elim (𝒢.z.val ∘ 𝒢.T) (ω ∘ Subtype.val) ∘ e.symm := by
    funext k
    obtain ⟨j, rfl⟩ := e.surjective k
    simp only [Function.comp_apply, Equiv.symm_apply_apply]
    rcases j with i | u
    · rw [he, ε.coord, (ε.val _ (𝒢.mem i)).2]
      rfl
    · rw [hT]
      exact (hc u).2
  refine ⟨𝒢', ε, c, X', L' + submodule_dimension_bound_of_span a 1, h_le_7374, h_mem_1872.trans (Nat.le_add_right _ _), h_arg_1757, hs',
    fun i => (hc i), fun k hk => ?_, ?_⟩
  · obtain ⟨j, rfl⟩ := e.surjective k
    rcases j with i | u
    · exact absurd ⟨i, (he i).symm⟩ hk
    · exact ⟨u, (hT u).symm⟩
  · refine ⟨hs'.trans hcard, (h_ne_zero_72.trans h_mem_1872).trans (Nat.le_add_right _ _), by omega, hX', m', hm',
      fun H hH h_loc_11949 => ?_⟩
    rw [com_102, ← aeval_rename]
    exact hme_109 _ ((rename_injective _ e.symm.injective).ne_iff.2 (by simpa using hH)) (negligible_height_rename e.symm h_loc_11949)

end w_arith.V.number_field_polynomial_2.exponential_integrability_inequality
