import P.ExistsBasisOfAlgebraicIndependent_M35148

namespace w_arith.dyadic_derivation_condition.IntermediateFieldMembership

open w_arith.V IntermediateField

theorem algebraic_family_intermediate_field_bound {k K : Type} [Field k] [NumberField k] [Field K] [Algebra k K] [CharZero K] {p : ℕ}
    (τ : Fin p → K) (f : Fin (p + 1) → K) (hf : ∀ i, IsAlgebraic (adjoin k (Set.range τ)) (f i))
    (L : IntermediateField ℚ K) (hL : ∀ i, τ i ∈ L) :
    (∀ a : k, IsAlgebraic L (algebraMap k K a)) ∧ ∀ i, IsAlgebraic L (f i) := by
  have hk : ∀ a : k, IsAlgebraic L (algebraMap k K a) := fun a =>
    ((Algebra.IsAlgebraic.isAlgebraic (R := ℚ) a).algHom (IsScalarTower.toAlgHom ℚ k K)).tower_top L
  refine ⟨hk, fun i => ?_⟩
  let C := algebraicClosure L K
  let fin_succ_index : IntermediateField k K :=
    { C.toSubfield with algebraMap_mem' := fun a => mem_algebraicClosure_iff.mpr (hk a) }
  have hle : adjoin k (Set.range τ) ≤ fin_succ_index := adjoin_le_iff.mpr <| by
    rintro _ ⟨j, rfl⟩
    exact mem_algebraicClosure_iff.mpr (isAlgebraic_algebraMap (⟨τ j, hL j⟩ : L))
  let _ : Algebra (adjoin k (Set.range τ)) C := RingHom.toAlgebra
    { toFun := fun a => ⟨a, hle a.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
      map_zero' := rfl, map_add' := fun _ _ => rfl }
  have : IsScalarTower (adjoin k (Set.range τ)) C K := .of_algebraMap_eq fun _ => rfl
  exact ((hf i).extendScalars (S := C) (algebraMap (adjoin k (Set.range τ)) C).injective).restrictScalars (R := L)

theorem algebraic_dependence_over_adjoin (h_le_8086 : global_valuation_condition) {k K : Type} [Field k] [NumberField k] [Field K] [Algebra k K] {p : ℕ}
    (τ : Fin p → K) (f : Fin (p + 1) → K) (hτ : AlgebraicIndependent k τ)
    (hf : ∀ i, IsAlgebraic (IntermediateField.adjoin k (Set.range τ)) (f i)) (eq_zero_of_rat_mul_integral : ∀ i, f i ≠ 0) :
    ∃ P ι h τ₀ f₀, TrivialPolynomialReduction (k := k) τ f P ι h τ₀ f₀ := by
  classical
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  let bilinear_operation_bound := Module.finBasis ℚ k
  let S : Finset K := (Finset.univ.image fun j => algebraMap k K (bilinear_operation_bound j)) ∪ Finset.univ.image τ ∪
    Finset.univ.image f
  let F := adjoin ℚ (S : Set K)
  let x' : Fin (S.card + 1) → K := Fin.cons 1 fun i => (S.equivFin.symm i : K)
  have h_loc_10725 : ∀ i, x' i = 1 ∨ x' i ∈ S := Fin.cases (Or.inl rfl) fun i => Or.inr (S.equivFin.symm i).2
  have h_mem_130 : ∀ y ∈ S, y ∈ F := fun y hy => subset_adjoin ℚ _ hy
  have hxF : ∀ i, x' i ∈ F := fun i => (h_loc_10725 i).elim (fun h => h ▸ F.one_mem) (h_mem_130 _)
  have h_mem_1138 : ∀ i, τ i ∈ S := by simp [S]
  have bracket_cartan_lowering : ∀ i, f i ∈ S := by simp [S]
  have h_mem_802 : ∀ j, algebraMap k K (bilinear_operation_bound j) ∈ S := by simp [S]
  let x : Fin (S.card + 1) → F := fun i => ⟨x' i, hxF i⟩
  let τ₀ : Fin p → F := fun i => ⟨τ i, h_mem_130 _ (h_mem_1138 i)⟩
  let f₀ : Fin (p + 1) → F := fun i => ⟨f i, h_mem_130 _ (bracket_cartan_lowering i)⟩
  have h_loc_4649 : ∀ a : k, algebraMap k K a ∈ F := by
    intro a
    rw [← bilinear_operation_bound.sum_repr a, map_sum]
    refine F.sum_mem fun j _ => ?_
    rw [map_rat_smul (algebraMap k K)]
    exact F.smul_mem (h_mem_130 _ (h_mem_802 j))
  have hadj : adjoin ℚ (Set.range x) = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨z, hz⟩ -
    have is_unit_of_matrix_base_change : F ≤ (adjoin ℚ (Set.range x)).map F.val := by
      rw [adjoin_map]
      refine adjoin_le_iff.mpr fun y hy => subset_adjoin _ _ ?_
      exact ⟨x (Fin.succ (S.equivFin ⟨y, hy⟩)), ⟨_, rfl⟩, by simp [x, x']⟩
    obtain ⟨w, hw, hwz⟩ := is_unit_of_matrix_base_change hz
    exact (Subtype.ext hwz : w = ⟨z, hz⟩) ▸ hw
  have hE : ∀ b, IsAlgebraic (adjoin ℚ (Set.range τ₀)) (x b) := by
    intro b
    let e := (adjoin ℚ (Set.range τ₀)).equivMap F.val
    have hL : ∀ i, τ i ∈ (adjoin ℚ (Set.range τ₀)).map F.val :=
      fun i => ⟨τ₀ i, subset_adjoin _ _ ⟨i, rfl⟩, rfl⟩
    refine (isAlgebraic_ringHom_iff_of_comp_eq e F.val Subtype.val_injective (by ext; rfl)).mp ?_
    obtain ⟨hk, period_pairing_add_left_1⟩ := algebraic_family_intermediate_field_bound τ f hf _ hL
    change IsAlgebraic _ (x' b)
    rcases h_loc_10725 b with h | h
    · rw [h]; exact isAlgebraic_one
    · simp only [S, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at h
      rcases h with (⟨j, hj⟩ | ⟨j, hj⟩) | ⟨j, hj⟩ <;> rw [← hj]
      · exact hk _
      · exact isAlgebraic_algebraMap (⟨τ j, hL j⟩ : (adjoin ℚ (Set.range τ₀)).map F.val)
      · exact period_pairing_add_left_1 j
  have hAlg : Algebra.IsAlgebraic (adjoin ℚ (Set.range τ₀)) F := by
    have htop : (algebraicClosure (adjoin ℚ (Set.range τ₀)) F).restrictScalars ℚ = ⊤ := by
      rw [eq_top_iff, ← hadj, adjoin_le_iff]
      rintro _ ⟨b, rfl⟩
      exact mem_algebraicClosure_iff.mpr (hE b)
    refine ⟨fun y => mem_algebraicClosure_iff.mp ?_⟩
    have hy : y ∈ (algebraicClosure (adjoin ℚ (Set.range τ₀)) F).restrictScalars ℚ := htop ▸ trivial
    exact hy
  have hind : AlgebraicIndependent ℚ τ₀ :=
    AlgebraicIndependent.of_comp F.val (hτ.restrictScalars (algebraMap ℚ k).injective)
  have adj_101 : IsTranscendenceBasis ℚ τ₀ :=
    isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic.mpr ⟨hind, isAlgebraic_adjoin_iff_top.mp hAlg⟩
  have hT : @IsTranscendenceBasis (Fin p) ℚ F _ _ DivisionRing.toRatAlgebra τ₀ := by convert adj_101
  obtain ⟨b, hb⟩ := exists_basis_of_algebraic_independent h_le_8086 τ₀ hT
  have eva_108 : ∀ i, x i ≠ 0 := by
    intro i h
    have h' : x' i = 0 := congrArg Subtype.val h
    rcases h_loc_10725 i with h1 | h1
    · exact one_ne_zero (h1 ▸ h')
    · simp only [S, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at h1
      rcases h1 with (⟨j, hj⟩ | ⟨j, hj⟩) | ⟨j, hj⟩ <;> rw [← hj] at h'
      · exact (bilinear_operation_bound.ne_zero j) ((map_eq_zero_iff _ (algebraMap k K).injective).mp h')
      · exact hτ.ne_zero j h'
      · exact eq_zero_of_rat_mul_integral j h'
  let P : AbcStatement_1.Pair :=
    { K := F
      M := S.card
      x := x
      x_zero := Subtype.ext rfl
      x_ne := eva_108
      integral_comparison_eq := by convert hadj
      n := p
      aev_100 := b
      r := 1
      g := fun _ => 1
      deg := fun _ => 0
      homogeneous := fun _ => MvPolynomial.isHomogeneous_one _ _
      proper := ⟨0, by simp⟩ }
  exact ⟨P, F.val.toRingHom, rfl, τ₀, f₀, fun a => ⟨⟨_, h_loc_4649 a⟩, rfl⟩, fun i => rfl, fun i => rfl, hT, hb⟩

end w_arith.dyadic_derivation_condition.IntermediateFieldMembership
