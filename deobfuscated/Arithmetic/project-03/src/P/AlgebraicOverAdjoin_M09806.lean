module
public import P.AlgebraicIndependenceTransfer_M88073

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.intermediate_field_valuation_condition_39.independent_triple_of_composition

private theorem is_algebraic_of_injective_base_change {R₁ R₂ A : Type} [CommRing R₁] [CommRing R₂] [CommRing A] [Algebra R₁ A]
    [Algebra R₂ A] (φ : R₁ →+* R₂) (hφ : Function.Injective φ) (hc : ∀ r, algebraMap R₂ A (φ r) = algebraMap R₁ A r)
    {x : A} (h : IsAlgebraic R₁ x) : IsAlgebraic R₂ x := by
  obtain ⟨p, hp, hx⟩ := h
  refine ⟨p.map φ, (Polynomial.map_ne_zero_iff hφ).mpr hp, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  rw [Polynomial.aeval_def] at hx
  convert hx using 2
  ext r
  exact hc r

private theorem encard_range_le_iterate {κ : Type} {g : ℕ} (U : Fin g → κ) : (Set.range U).encard ≤ g := by
  classical
  have hr : Set.range U = ↑(Finset.univ.image U) := by simp
  rw [hr, Set.encard_coe_eq_coe_finsetCard]
  exact_mod_cast Finset.card_image_le.trans (by simp)

private theorem encard_range_fin_of_injective {κ : Type} {g : ℕ} (U : Fin g → κ) (hU : Function.Injective U) :
    (Set.range U).encard = g := by
  classical
  have hr : Set.range U = ↑(Finset.univ.image U) := by simp
  rw [hr, Set.encard_coe_eq_coe_finsetCard, Finset.card_image_of_injective _ hU]
  simp

private theorem algebraic_over_adjoin {κ : Type} [Field κ] (K : Subfield κ) (s : Set κ) (R : Type) [CommRing R] [Algebra R κ]
    (hinj : Function.Injective (algebraMap R κ)) (hR : ∀ r, algebraMap R κ r ∈ IntermediateField.adjoin K s)
    {x : κ} (hx : IsAlgebraic R x) : x ∈ (AlgebraicIndependent.matroid K κ).closure s := by
  classical
  let transform_compatible := AlgebraicIndependent.matroid K κ
  obtain ⟨S, hS, h_loc_17931⟩ := AlgebraicIndependent.matroid_isFlat_iff.mp (transform_compatible.isFlat_closure (X := s))
  have hC : ∀ y, y ∈ S ↔ y ∈ transform_compatible.closure s := fun y => by rw [← hS]; rfl
  have inv_mem : ∀ y ∈ S, y⁻¹ ∈ S := fun y hy =>
    (hC _).2 (h_loc_17931 _ (IsAlgebraic.inv_iff.mpr (isAlgebraic_algebraMap (⟨y, hy⟩ : S))))
  let L : IntermediateField K κ := { S with inv_mem' := fun y hy => inv_mem y hy }
  have hsL : s ⊆ L := fun y hy => (hC y).2 (transform_compatible.subset_closure s (by simp [transform_compatible]) hy)
  have hle : IntermediateField.adjoin K s ≤ L := IntermediateField.adjoin_le_iff.mpr hsL
  let φ : R →+* S := (algebraMap R κ).codRestrict S (fun r => hle (hR r))
  exact h_loc_17931 x (is_algebraic_of_injective_base_change φ (fun a b e => hinj (congrArg Subtype.val e)) (fun _ => rfl) hx)

public theorem intermediate_field_integer_condition_1 : algebraic_independence_transfer_1 := by
  intro κ _ K K' g T U h_le_7632 hU hT halg
  classical
  let transform_compatible := AlgebraicIndependent.matroid K κ
  let tensor_stabilizer_condition_1 := AlgebraicIndependent.matroid K' κ
  have h_loc_24473 : transform_compatible.Indep (Set.range U) := AlgebraicIndependent.matroid_indep_iff.mpr hU.to_subtype_range
  have hUT : Set.range U ⊆ transform_compatible.closure (Set.range T) := by
    rintro _ ⟨j, rfl⟩
    exact algebraic_over_adjoin K _ _ (algebraMap (IntermediateField.adjoin K (Set.range T)) κ).injective (fun r => r.2)
      (halg j)
  have hTU : Set.range T ⊆ transform_compatible.closure (Set.range U) := by
    rintro _ ⟨i, rfl⟩
    by_contra hi
    have hnot : T i ∉ Set.range U := fun h => hi (transform_compatible.subset_closure _ (by simp [transform_compatible]) h)
    have hind : transform_compatible.Indep (insert (T i) (Set.range U)) :=
      (h_loc_24473.insert_indep_iff_of_notMem hnot).mpr ⟨by simp [transform_compatible], hi⟩
    have hsub : insert (T i) (Set.range U) ⊆ transform_compatible.closure (Set.range T) :=
      Set.insert_subset (transform_compatible.subset_closure _ (by simp [transform_compatible]) ⟨i, rfl⟩) hUT
    have h1 := transform_compatible.eRk_mono hsub
    rw [hind.eRk_eq_encard, Set.encard_insert_of_notMem hnot, encard_range_fin_of_injective U hU.injective,
      Matroid.eRk_closure_eq] at h1
    have h2 : ((g + 1 : ℕ) : ℕ∞) ≤ g := by
      exact_mod_cast h1.trans ((transform_compatible.eRk_le_encard (Set.range T)).trans (encard_range_le_iterate T))
    exact absurd (by exact_mod_cast h2 : g + 1 ≤ g) (by omega)
  have h_subset_113 : Set.range T ⊆ tensor_stabilizer_condition_1.closure (Set.range U) := by
    rintro _ ⟨i, rfl⟩
    have hx : IsAlgebraic (Algebra.adjoin K (Set.range U)) (T i) := by
      have h := hTU ⟨i, rfl⟩
      rw [AlgebraicIndependent.matroid_closure_eq, SetLike.mem_coe, Subalgebra.mem_algebraicClosure] at h
      exact h
    refine algebraic_over_adjoin K' _ _ Subtype.val_injective (fun r => ?_) hx
    have hr : (r : κ) ∈ (Algebra.adjoin K (Set.range U)).toSubring := r.2
    rw [Algebra.adjoin_eq_ring_closure] at hr
    refine (Subring.closure_le (t := (IntermediateField.adjoin K' (Set.range U)).toSubalgebra.toSubring)).mpr
      ?_ hr
    rintro _ (⟨k, rfl⟩ | hy)
    · exact IntermediateField.algebraMap_mem (IntermediateField.adjoin K' (Set.range U)) (⟨k.1, h_le_7632 k.2⟩ : K')
    · exact IntermediateField.subset_adjoin _ _ hy
  have hTi : tensor_stabilizer_condition_1.Indep (Set.range T) := AlgebraicIndependent.matroid_indep_iff.mpr hT.to_subtype_range
  have h1 := tensor_stabilizer_condition_1.eRk_mono h_subset_113
  rw [hTi.eRk_eq_encard, encard_range_fin_of_injective T hT.injective, Matroid.eRk_closure_eq] at h1
  have hind : tensor_stabilizer_condition_1.Indep (Set.range U) := by
    rw [Matroid.indep_iff_eRk_eq_encard_of_finite (Set.finite_range U), encard_range_fin_of_injective U hU.injective]
    exact le_antisymm ((tensor_stabilizer_condition_1.eRk_le_encard _).trans (encard_range_le_iterate U)) h1
  exact (algebraicIndependent_subtype_range hU.injective).mp (AlgebraicIndependent.matroid_indep_iff.mp hind)

end w_arith.AbelianHeights_1.intermediate_field_valuation_condition_39.independent_triple_of_composition
