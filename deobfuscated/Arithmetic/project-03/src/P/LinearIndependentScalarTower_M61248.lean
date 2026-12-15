module
public import P.EquivariantVectorCovectorFamily_M40813
public import P.ExistsBasisOfAlgebraicAdjoin_M33533

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.Neron_1
open NumberField Module
open scoped TensorProduct

private theorem linear_independent_scalar_tower {K L E E' : Type} [Field K] [Field L] [Field E] [Field E'] [Algebra K L]
    [Algebra K E] [Algebra L E'] [Algebra K E'] [Algebra E E'] [IsScalarTower K L E'] [IsScalarTower K E E']
    (hli : ∀ (n : ℕ) (x : Fin n → E), LinearIndependent K x → LinearIndependent L (algebraMap E E' ∘ x)) :
    Function.Injective (Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom K E E')
      (IsScalarTower.toAlgHom K L E')) := by
  classical
  set relation_factorial_bound := Module.Basis.ofVectorSpace K E
  have hind : LinearIndependent L (algebraMap E E' ∘ relation_factorial_bound) := by
    rw [linearIndependent_iff_finset_linearIndependent]
    intro s
    have := hli s.card (relation_factorial_bound ∘ Subtype.val ∘ s.equivFin.symm)
      ((relation_factorial_bound.linearIndependent.comp _ Subtype.val_injective).comp _ s.equivFin.symm.injective)
    exact (linearIndependent_equiv s.equivFin.symm).mp this
  set eq := TensorProduct.equivFinsuppOfBasisLeft (N := L) relation_factorial_bound
  have h_loc_6107 : ∀ i (n : L), eq.symm (Finsupp.single i n) = relation_factorial_bound i ⊗ₜ n := by
    intro i n
    rw [LinearEquiv.symm_apply_eq]
    simp [eq]
  have key : ∀ f, Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom K E E')
      (IsScalarTower.toAlgHom K L E') (eq.symm f) = Finsupp.linearCombination L (algebraMap E E' ∘ relation_factorial_bound) f := by
    intro f
    induction f using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg => rw [map_add, map_add, hf, hg, map_add]
    | single i n =>
      rw [h_loc_6107, Algebra.TensorProduct.productMap_apply_tmul, Finsupp.linearCombination_single,
        Algebra.smul_def, mul_comm]
      rfl
  intro x y h
  apply eq.injective
  apply hind
  rw [← key, ← key, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply, h]

private theorem scalar_tower_coordinate_comparison {K L E E' : Type} [Field K] [Field L] [CharZero L] [Field E] [Field E']
    [Algebra K E] [Algebra L E'] [Algebra E E'] {a : K →+* L}
    (hc : IsCompositum_1 a (algebraMap K E) (algebraMap L E') (algebraMap E E')) {g : ℕ} (x : Fin g → E)
    (hx : IsTranscendenceBasis K x) : finrank E' Ω[E'⁄L] = g := by
  letI : Algebra K L := a.toAlgebra
  letI : Algebra K E' := ((algebraMap L E').comp a).toAlgebra
  haveI : IsScalarTower K L E' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower K E E' := IsScalarTower.of_algebraMap_eq fun r => (RingHom.congr_fun hc.1 r).symm
  have e₁ : (algebraMap K E).toAlgebra = ‹Algebra K E› := Algebra.algebra_ext _ _ fun _ => rfl
  have e₂ : (algebraMap L E').toAlgebra = ‹Algebra L E'› := Algebra.algebra_ext _ _ fun _ => rfl
  have hli := hc.2.1
  rw [e₁, e₂] at hli
  have htop : IntermediateField.adjoin L (Set.range (algebraMap E E')) = ⊤ := by
    have hle : Subfield.closure (Set.range (algebraMap L E') ∪ Set.range (algebraMap E E')) ≤
        (IntermediateField.adjoin L (Set.range (algebraMap E E'))).toSubfield :=
      Subfield.closure_le.mpr (Set.union_subset (by rintro _ ⟨l, rfl⟩; exact IntermediateField.algebraMap_mem _ l)
        (IntermediateField.subset_adjoin L _))
    rw [hc.2.2] at hle
    exact eq_top_iff.mpr fun y _ => hle (Subfield.mem_top y)
  have hT := prime_abs_value_condition.transcendence_basis_base_change x hx (linear_independent_scalar_tower hli) htop
  obtain ⟨B, -⟩ := prime_abs_value_condition.exists_basis_of_algebraic_adjoin _ hT.1
    (IntermediateField.isAlgebraic_adjoin_iff_top.mpr hT.isAlgebraic)
  rw [finrank_eq_card_basis B, Fintype.card_fin]

public theorem dedekind_intermediate_field_criterion : arithmetic_order_condition := by
  intro exists_scalar_transform_of_homogeneous C hS n K _ A hA S h_mem_2392 m hm
  obtain ⟨L₁, _, _, a, H⟩ := hS n K A hA S h_mem_2392 m hm
  refine ⟨L₁, _, ‹_›, a, fun L' _ _ b A' _ hc 𝒩 h_arg_9084 => ?_⟩
  haveI : IsLocalization (⊥ : Submonoid (𝓞 L')) (𝓞 L') := IsLocalization.self bot_le
  have hg := scalar_tower_coordinate_comparison hc _ m.isTranscendenceBasis
  rw [exists_scalar_transform_of_homogeneous L' (𝓞 L') ⊥ A' 𝒩 h_arg_9084 _ hg]
  exact H L' A'.coordinate_field_of_two_families b hc

end w_arith.AbelianHeights_1.Neron_1
