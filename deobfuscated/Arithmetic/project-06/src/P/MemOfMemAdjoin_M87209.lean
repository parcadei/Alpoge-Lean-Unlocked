module
public import P.NumberFieldValuationHypothesis_M79652
public import P.ExistsAnalyticInverseAdd_M62924
public import P.DerivationMvPolynomialAeval_M95559

@[expose] public section

noncomputable section
namespace w_arith.MonotoneChainCompleteness
open AlgebraicGeometry NumberField Module w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.SchemeSetting_1 ProperIntegralVariety

namespace arithmetic_valuation_condition_1

private theorem algebraic_independent_of_independent_derivs {k K : Type} [Field k] [CharZero k]
    [Field K] [CharZero K] [Algebra k K] {n : ℕ} (x : Fin n → K)
    (hx : LinearIndependent K fun l ↦ KaehlerDifferential.D k K (x l)) :
    AlgebraicIndependent ℚ x := by
  classical
  set v : Fin n → Ω[K⁄k] := fun l ↦ KaehlerDifferential.D k K (x l)
  have hs := hx.linearIndepOn_id
  let b := Basis.extend hs
  have hmem : ∀ l, v l ∈ hs.extend (Set.subset_univ _) := fun l ↦ Basis.subset_extend hs ⟨l, rfl⟩
  let E : Fin n → Derivation k K K := fun l ↦
    (b.coord ⟨v l, hmem l⟩).compDer (KaehlerDifferential.D k K)
  refine w_arith.V.AffineRatioCover.algebraic_independent_of_dual_derivations x
    (fun l ↦ (E l).restrictScalars ℚ) fun j i ↦ ?_
  have hb : b ⟨v j, hmem j⟩ = v j := Basis.extend_apply_self hs _
  change b.coord ⟨v i, hmem i⟩ (v j) = _
  rw [← hb, Basis.coord_apply, Basis.repr_self, Finsupp.single_apply]
  simp only [Subtype.mk.injEq, hx.injective.eq_iff]

private theorem mem_of_mem_adjoin {k K : Type} [Field k] [Field K] [CharZero K] [Algebra k K]
    (L : IntermediateField ℚ K) (hk : ∀ a : k, algebraMap k K a ∈ L) {S : Set K}
    (hS : S ⊆ L) {f : K} (hf : f ∈ Algebra.adjoin k S) : f ∈ L :=
  Algebra.adjoin_induction (fun _ h ↦ hS h) hk (fun _ _ _ _ ↦ L.add_mem)
    (fun _ _ _ _ ↦ L.mul_mem) hf

private theorem exists_common_affine_regular_neighborhood {k : Type} [Field k] (V : ProperIntegralVariety k) {ι : Type} [Finite ι]
    (D : ι → V.CartierDivisor) (x : V.X) :
    ∃ U : V.X.affineOpens, x ∈ U.1 ∧ ∀ a, (D a).regular_on_affine U ((D a).eqn x) := by
  choose O h_loc_13692 hO using fun a ↦ (D a).locally x
  have hopen : IsOpen (⋂ a, (O a : Set V.X)) := isOpen_iInter_of_finite fun a ↦ (O a).isOpen
  have hx : x ∈ ⋂ a, (O a : Set V.X) := Set.mem_iInter.2 h_loc_13692
  obtain ⟨_, ⟨W, hW, rfl⟩, hxW, h_mem_566⟩ :=
    V.X.isBasis_affineOpens.exists_subset_of_mem_open hx hopen
  exact ⟨⟨W, hW⟩, hxW, fun a y hy ↦ hO a y (Set.mem_iInter.1 (h_mem_566 hy) a)⟩

end arithmetic_valuation_condition_1

open arithmetic_valuation_condition_1 in
theorem arithmetic_valuation_condition_holds_4 : arithmetic_valuation_condition_1 := by
  intro hprim h_loc_18213 h_loc_19293 hbasis k _ _ V ι _ D
  classical
  obtain ⟨θ, h_ne_zero_1249, hθ⟩ := hprim k
  have h_le_7363 : (θ : k) ≠ 0 := fun h ↦ h_ne_zero_1249 (by exact_mod_cast h)
  set c : V.K := algebraMap k V.K (θ : k) with hc
  have hc0 : c ≠ 0 := by
    rw [hc]
    exact (map_ne_zero_iff _ (algebraMap k V.K).injective).2 h_le_7363
  choose W hxW h_loc_15393 using exists_common_affine_regular_neighborhood V D
  have : CompactSpace V.X := QuasiCompact.compactSpace_of_compactSpace V.toBase
  obtain ⟨T, hT⟩ := isCompact_univ.elim_finite_subcover (fun x ↦ ((W x).1 : Set V.X))
    (fun x ↦ (W x).1.isOpen) (fun x _ ↦ Set.mem_iUnion.2 ⟨x, hxW x⟩)
  set q := T.card
  let pt : Fin (q + 1) → V.X := Fin.cons (genericPoint V.X) fun i ↦ (T.equivFin.symm i : V.X)
  let U : Fin (q + 1) → V.X.affineOpens := fun i ↦ W (pt i)
  have eva_108 : ∀ i, ∃ x, x ∈ (U i).1 := fun i ↦ ⟨pt i, hxW _⟩
  choose h_loc_6023 combined_coordinate_index h_mem_796 using fun i ↦ h_loc_18213 k V (U i) (eva_108 i)
  set S := Finset.univ.sup h_loc_6023
  have h_mem_2399 : ∀ i, h_loc_6023 i ≤ S := fun i ↦ Finset.le_sup (Finset.mem_univ i)
  let t : Fin (q + 1) → Fin (S + 1) → V.K := fun i j ↦
    if h : (j : ℕ) < h_loc_6023 i then (if combined_coordinate_index i ⟨j, h⟩ = 0 then 1 else combined_coordinate_index i ⟨j, h⟩) else c
  have hadj : ∀ i, Algebra.adjoin k (Set.range (t i)) = Algebra.adjoin k (Set.range (combined_coordinate_index i)) := by
    intro i
    apply le_antisymm
    · rw [Algebra.adjoin_le_iff]
      rintro _ ⟨j, rfl⟩
      simp only [t]
      split_ifs
      · exact one_mem _
      · exact Algebra.subset_adjoin ⟨_, rfl⟩
      · exact Subalgebra.algebraMap_mem _ _
    · rw [Algebra.adjoin_le_iff]
      rintro _ ⟨j, rfl⟩
      by_cases h0 : combined_coordinate_index i j = 0
      · rw [h0]
        exact zero_mem _
      · have hj : (j : ℕ) < S + 1 := Nat.lt_succ_of_le ((Nat.le_of_lt j.2).trans (h_mem_2399 i))
        refine Algebra.subset_adjoin ⟨⟨j, hj⟩, ?_⟩
        simp [t, j.2, h0]
  have h_loc_4054 : ∀ i, HomogeneousVanishingPoint (U i) (t i) := fun i f ↦ (h_mem_796 i f).trans (by rw [hadj])
  obtain ⟨I, hI, -⟩ := hbasis k V (U 0) (S + 1) (t 0) (pt 0) (h_loc_4054 0) (hxW _)
  refine ⟨q, S + 1,
    { U := U, t := t, base := I, covers := ?_, exists_derivation_test_family := h_loc_4054, ne_zero := ?_,
      local_ratio_and_ne_zero := ?_, independent := algebraic_independent_of_independent_derivs _ hI },
    eva_108, fun a i ↦ ⟨(D a).eqn (pt i), h_loc_15393 _ a⟩⟩
  · intro x
    obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.1 (hT (Set.mem_univ x))
    refine ⟨(T.equivFin ⟨y, hy⟩).succ, ?_⟩
    simpa [U, pt] using hxy
  · intro i j
    simp only [t]
    split_ifs with h1 h2
    · exact one_ne_zero
    · exact h2
    · exact hc0
  · set L := IntermediateField.adjoin ℚ (Set.range (t 0))
    have extension_size_le : c ∈ L := by
      refine IntermediateField.subset_adjoin ℚ _ ⟨⟨S, Nat.lt_succ_self S⟩, ?_⟩
      have : ¬ S < h_loc_6023 0 := not_lt.2 (h_mem_2399 0)
      simp [t, this]
    have h_le_3510 : ∀ a : k, algebraMap k V.K a ∈ L := by
      let φ : k →ₐ[ℚ] V.K := IsScalarTower.toAlgHom ℚ k V.K
      have hle : IntermediateField.adjoin ℚ {(θ : k)} ≤ L.comap φ :=
        IntermediateField.adjoin_simple_le_iff.2 extension_size_le
      intro a
      exact hle (hθ ▸ IntermediateField.mem_top)
    change L = ⊤
    refine eq_top_iff.2 fun f _ ↦ ?_
    obtain ⟨a, b, hab, hb, hbf⟩ := h_loc_19293 k V (U 0) (genericPoint V.X) f
      (generic_point_mem_open_of_mem (hxW (pt 0))) (formal_relation_generic_point f)
    have hmem : ∀ g : V.K, (∀ y ∈ (U 0).1, formal_series_relation y g) → g ∈ L := fun g hg ↦
      mem_of_mem_adjoin L h_le_3510
        (by rintro _ ⟨j, rfl⟩; exact IntermediateField.subset_adjoin ℚ _ ⟨j, rfl⟩)
        ((h_loc_4054 0 g).1 hg)
    have hfab : f = a / b := eq_div_of_mul_eq hb.1 (by rw [mul_comm]; exact hbf)
    rw [hfab]
    exact L.div_mem (hmem a fun y hy ↦ (hab y hy).1) (hmem b fun y hy ↦ (hab y hy).2)

end w_arith.MonotoneChainCompleteness
