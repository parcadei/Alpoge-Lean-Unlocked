import P.EquivariantCoordinateAlgebra_M95339

namespace int_106.LocalFieldValuations

variable {p : ℕ} [Fact p.Prime]

instance algebraic_numbers_is_alg_closure : IsAlgClosure ℚ Alg_100 := by
  convert AlgebraicClosure.instIsAlgClosure ℚ
  all_goals first | rfl | exact Subsingleton.elim _ _

instance algebraic_numbers_is_galois : IsGalois ℚ Alg_100 := IsAlgClosure.isGalois ℚ Alg_100

noncomputable def algebraic_number_action_1 : RingAut Alg_100 →* (Alg_100 ≃ₐ[ℚ] Alg_100) where
  toFun g := { g with commutes' := fun q => by simp }
  map_one' := rfl
  map_mul' _ _ := rfl

theorem exists_subquotient_order_hom (S : Finset Alg_100) : ∃ (L : Equ_100) (_ : FiniteDimensional ℚ L)
    (r : RingAut Alg_100 →* (L ≃ₐ[ℚ] L)), (∀ a ∈ S, a ∈ L) ∧ ∀ g (y : L), (r g y : Alg_100) = g y := by
  let L := FiniteGaloisIntermediateField.adjoin ℚ (S : Set Alg_100)
  have : Normal ℚ L.toIntermediateField := L.isGalois.to_normal
  exact ⟨L.toIntermediateField, inferInstance, (AlgEquiv.restrictNormalHom L).comp algebraic_number_action_1,
    fun a ha => FiniteGaloisIntermediateField.subset_adjoin ℚ (S : Set Alg_100) ha,
    fun g y => AlgEquiv.restrictNormalHom_apply _ _ y⟩

theorem exists_aut_pow_fixes_finset (S : Finset Alg_100) (g : RingAut Alg_100) :
    ∃ n ≠ 0, ∀ a ∈ S, (g ^ n) a = a := by
  obtain ⟨L, _, r, hS, hr⟩ := exists_subquotient_order_hom S
  refine ⟨Nat.card (L ≃ₐ[ℚ] L), Nat.card_pos.ne', fun a ha => ?_⟩
  have := hr (g ^ Nat.card (L ≃ₐ[ℚ] L)) ⟨a, hS a ha⟩
  rw [map_pow, pow_card_eq_one'] at this
  exact this.symm

end int_106.LocalFieldValuations
