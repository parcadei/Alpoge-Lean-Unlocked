module
public import Q.Finset_Fintype_M96863

@[expose] public section

namespace ring_filtration_prime_polynomial_condition
open Finset FiniteModularCombinatorics FiniteCombinatorics_1 Classical
open W (F)
open Comp (depends_on_one_coordinate)
noncomputable section
variable [Val]
variable {ι κ : Type} {s s' : ℕ} {Φ Ψ : (ι → F) → 𝕂}

def exi_111 {J : Type} [Fintype J] (S : J → Prop) (j : J) : ℕ :=
  #{i | S i ∧ Fintype.equivFin J i < Fintype.equivFin J j}
section
variable {J V : Type} [Fintype J] [Zero V] {S : J → Prop} {v : J → V} {i j : J}
lemma submodule_indices_lt (h : S j) : exi_111 S j < #{j | S j} :=
  card_lt_card <| (ssubset_iff_of_subset fun _ hk => by simp_all).2
    ⟨j, by simpa using h, by simp⟩
lemma index_eq_of_minor_eq (h : S i) (h' : S j) (e : exi_111 S i = exi_111 S j) : i = j := by
  have key : ∀ {a b}, S a → Fintype.equivFin J a < Fintype.equivFin J b → exi_111 S a < exi_111 S b :=
    fun ha hab => card_lt_card <| (ssubset_iff_of_subset fun _ hk => by
      simp at hk ⊢; exact ⟨hk.1, hk.2.trans hab⟩).2 ⟨_, by simpa using ⟨ha, hab⟩, by simp⟩
  by_contra eva_108
  rcases lt_or_gt_of_ne ((Fintype.equivFin J).injective.ne eva_108) with hl | hl
  exacts [(key h hl).ne e, (key h' hl).ne' e]
end

end
end ring_filtration_prime_polynomial_condition
