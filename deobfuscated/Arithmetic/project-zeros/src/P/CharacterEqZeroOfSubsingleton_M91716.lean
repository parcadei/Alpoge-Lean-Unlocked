module

public import P.IntCastMatrixMul_M82948
public import P.InducedFunctionCondition_M34343
public import P.ExistsSubgroupOfFiniteFamily_M00541
public import P.ExistsInvariantComplement_M38741
public import P.SumCompSurjectiveHom_M72434
public import P.ExistsNoncentralAbelianNormalSubgroup_M14865
public import P.NormalAbelianSubgroupRepresentation_M80685
public import P.CyclicGaloisExtensionCriterion_M31136

@[expose] public section

namespace ExtendedRiemannHypothesis_1

open scoped Classical

open Module

private theorem character_eq_zero_of_subsingleton {H W : Type} [Group H] [AddCommGroup W]
    [Module ℂ W] [Subsingleton W] (τ : Representation ℂ H W) :
    τ.character = fun _ => 0 := by
  funext h
  have : τ h = 0 := LinearMap.ext fun x => Subsingleton.elim _ _
  rw [Representation.character, this, map_zero]

private theorem signed_permutation_count_le (n : ℕ) : ∀ (H : Type) [Group H] [Fintype H], Nat.card H ≤ n →
    group_prime_condition H → ∀ (m : ℕ) (W : Type) [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
      (τ : Representation ℂ H W), finrank ℂ W ≤ m → finite_group_norm_condition τ.character := by
  induction n with
  | zero =>
    intro H _ _ hc
    have := Nat.card_pos (α := H)
    omega
  | succ n ihn =>
    intro H _ _ hc hH m
    induction m with
    | zero =>
      intro W _ _ _ τ hm
      have : Subsingleton W := Module.finrank_zero_iff.mp (show finrank ℂ W = 0 by omega)
      rw [character_eq_zero_of_subsingleton]
      exact finite_group_norm_zero
    | succ m h_loc_18387 =>
      intro W _ _ _ τ hm
      by_cases hW : Nontrivial W
      swap
      · have : Subsingleton W := not_nontrivial_iff_subsingleton.mp hW
        rw [character_eq_zero_of_subsingleton]
        exact finite_group_norm_zero
      by_cases hirr : representation_norm_condition τ
      swap
      · obtain ⟨W₁, W₂, _, _, _, _, _, _, τ₁, τ₂, h₁, h₂, hsum⟩ :=
          exists_representation_decomposition τ hW hirr
        have := (h_loc_18387 W₁ τ₁ (by omega)).add (h_loc_18387 W₂ τ₂ (by omega))
        convert this using 1
        funext h
        exact hsum h
      by_cases h_loc_9240 : Function.Injective τ
      swap
      · obtain ⟨Q, _, _, π, τ', hπ, hQ, rfl⟩ := representation_quotient_estimate τ h_loc_9240
        have h_loc_10099 : Nat.card Q ≤ n := by
          rw [Nat.card_eq_fintype_card] at hc ⊢
          omega
        have := ihn Q h_loc_10099 (hH.prime_norm_descends_to_quotient π hπ) (finrank ℂ W) W τ' le_rfl
        exact this.finite_group_norm_condition_comp π hπ
      by_cases hc' : ∀ a b : H, a * b = b * a
      · obtain ⟨ψ, hψ⟩ := exists_character_of_commutative_irreducible τ hirr hc'
        rw [show τ.character = fun h => (ψ h : ℂ) from funext hψ]
        exact character_norm_condition ψ
      push_neg at hc'
      obtain ⟨A, hA, h_loc_13737, hnc⟩ := exists_noncentral_abelian_normal_subgroup hH hc'
      obtain ⟨S, W', _, _, _, τ', hS, hχ⟩ := normal_abelian_subgroup_representation τ hirr h_loc_9240 A hA h_loc_13737 hnc
      have hSn : Nat.card S ≤ n := by
        have h1 : Nat.card S ≤ Nat.card H := Subgroup.card_le_card_group S
        have h2 : Nat.card S ≠ Nat.card H := fun h => hS (Subgroup.card_eq_iff_eq_top S |>.mp h)
        omega
      have := ihn S hSn (hH.exists_subgroup_of_finite_family S) (finrank ℂ W') W' τ' le_rfl
      rw [show τ.character = induced_function_condition S τ'.character from funext hχ]
      exact this.induced_function_condition S

theorem character_group_norm {H : Type} [Group H] [Fintype H] (hH : group_prime_condition H)
    {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (τ : Representation ℂ H W) : finite_group_norm_condition τ.character :=
  signed_permutation_count_le _ H le_rfl hH _ W τ le_rfl

end ExtendedRiemannHypothesis_1
