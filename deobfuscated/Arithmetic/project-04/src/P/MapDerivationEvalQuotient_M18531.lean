import P.ModelLiftingPrinciples_M96061

namespace w_arith.dyadic_derivation_condition

namespace ValuationTower_6

variable {k A B : Type} [Field k] [Field A] [Field B] [Algebra k A] [Algebra k B] [Algebra A B]
  [IsScalarTower k A B]

theorem map_derivation_eval_quotient (x : A) :
    KaehlerDifferential.map k k A B (derivation_eval_quotient k x) = derivation_eval_quotient k (algebraMap A B x) := by
  rw [derivation_eval_quotient, derivation_eval_quotient, LinearMap.map_smul, KaehlerDifferential.map_D, ← map_inv₀, algebraMap_smul]

theorem differential_mem_of_generators (O : ValuationSubring A) {S T : Set A} {ω : Ω[A⁄k]}
    (hω : ω ∈ dis_101 k O S) (h : ∀ s ∈ S, derivation_eval_quotient k s ∈ dis_101 k O T) : ω ∈ dis_101 k O T :=
  Submodule.span_le.2 (by rintro _ ⟨s, hs, rfl⟩; exact h s hs) hω

theorem map_differential_mem (O : ValuationSubring B) (S : Set A) {ω : Ω[A⁄k]}
    (hω : ω ∈ dis_101 k (O.comap (algebraMap A B)) S) :
    KaehlerDifferential.map k k A B ω ∈ dis_101 k O (algebraMap A B '' S) := by
  induction hω using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨s, hs, rfl⟩ := hx
    rw [map_derivation_eval_quotient]
    exact Submodule.subset_span ⟨_, ⟨s, hs, rfl⟩, rfl⟩
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx =>
    have hc : algebraMap A B c ∈ O := ValuationSubring.mem_comap.1 c.2
    have h1 : c • x = (c : A) • x := (algebraMap_smul A c x).symm
    have h2 : ∀ η : Ω[B⁄k], (⟨algebraMap A B c, hc⟩ : O) • η = algebraMap A B c • η :=
      fun η => (algebraMap_smul B (⟨algebraMap A B c, hc⟩ : O) η).symm
    rw [h1, LinearMap.map_smul, ← algebraMap_smul B, ← h2]
    exact Submodule.smul_mem _ _ hx

end ValuationTower_6

open ValuationTower_6 IntermediateField in
theorem valuation_extension_reduction_holds : valuation_extension_reduction_1 := by
  intro h_mem_1416 hinv k L _ _ _ _ _ O E y hk hy
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  set p := minpoly E y
  set F : IntermediateField E L := adjoin E (p.rootSet L)
  have : Polynomial.IsSplittingField E F p := adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)
  have : FiniteDimensional E F := Polynomial.IsSplittingField.finiteDimensional F p
  have : IsGalois E F :=
    IsGalois.of_separable_splitting_field (p := p) (minpoly.irreducible hy.isIntegral).separable
  have definable_irreducible_chart_criterion : y ∈ F := subset_adjoin _ _
    (Polynomial.mem_rootSet.2 ⟨minpoly.ne_zero hy.isIntegral, minpoly.aeval E y⟩)
  have : IsScalarTower k F L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  set h_loc_10933 := O.comap (algebraMap F L)
  have h_loc_4649 : ∀ a : k, algebraMap k F a ∈ h_loc_10933 := fun a => by
    rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply]
    exact hk a
  let D : Subgroup (F ≃ₐ[E] F) :=
    { carrier := {σ | ∀ x, σ x ∈ h_loc_10933 ↔ x ∈ h_loc_10933}
      mul_mem' := fun {σ τ} hσ hτ x => (hσ (τ x)).trans (hτ x)
      one_mem' := fun _ => Iff.rfl
      inv_mem' := fun {σ} hσ x => by
        rw [← hσ (σ⁻¹ x)]
        simp }
  set Z : IntermediateField E F := fixedField D
  have : IsScalarTower k Z F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hpres : ∀ (σ : F ≃ₐ[Z] F) x, σ x ∈ h_loc_10933 ↔ x ∈ h_loc_10933 := by
    intro σ
    have hmem : σ.restrictScalars E ∈ Z.fixingSubgroup :=
      (mem_fixingSubgroup_iff _ _).2 fun z hz => σ.commutes ⟨z, hz⟩
    rw [fixingSubgroup_fixedField] at hmem
    exact hmem
  have h1 := hinv k Z F h_loc_10933 h_loc_4649 hpres ⟨y, definable_irreducible_chart_criterion⟩
  have h2 := differential_mem_of_generators h_loc_10933 h1 (T := Set.range (algebraMap E F)) (by
    rintro _ ⟨z, rfl⟩
    exact h_mem_1416 k E F h_loc_10933 h_loc_4649 _ fun σ hσ => (mem_fixedField_iff D _).1 z.2 σ hσ)
  have h3 := map_differential_mem O _ h2
  rw [map_derivation_eval_quotient] at h3
  refine Submodule.span_mono (Set.image_mono ?_) h3
  rintro _ ⟨_, ⟨e, rfl⟩, rfl⟩
  exact e.2

end w_arith.dyadic_derivation_condition
