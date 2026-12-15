module

public import P.SquareCornerBounds_M08298
public import P.SumCharacterSplit_M03621
public import P.AlgebraicIndependentOfAdjoinEqTop_M62551
public import P.PrimePowerLiftConditionReindex_M74183

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.ModularAverages

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData

variable {w : com_125.FlatUltrafilterModel} {σ : Type} [Fintype σ] [DecidableEq σ]

theorem weighted_product_sum_type {Q : σ ⊕ σ → ℕ} [∀ s, NeZero (Q s)] (F : ∀ s, Inv_100 w (ZMod (Q s)))
    (X : characteristic_locus → ∀ s, ZMod (Q s)) (hX : siegel_uniformization_1 X) :
    (Inv_100.box (Inv_100.wei_100 fun i => F (Sum.inl i)) (Inv_100.wei_100 fun i => F (Sum.inr i))).Y
        (fun o => (Equiv.sumPiEquivProdPi fun s => ZMod (Q s)) (X o)) = (Inv_100.wei_100 F).Y X := by
  have hZ' := (joint_iff_marginals_and_independence (E := fun s o => X o s)).1 hX
  obtain ⟨K, hK, hmem, -⟩ := exists_pairing_cone_subset_polar (W := w.A.toNormalizedMeasureAction) hZ'.2
    (x := fun s => (F s).Y fun o => X o s)
    (fun s => ⟨mem_polar_cone_of_eq_zero w.A.prod ((F s).mean _ (hZ'.1 s)), (F s).fix _ (hZ'.1 s)⟩)
  have hsplit := sum_character_split hK hmem
  have hL : (Inv_100.box (Inv_100.wei_100 fun i => F (Sum.inl i)) (Inv_100.wei_100 fun i => F (Sum.inr i))).Y
        (fun o => (Equiv.sumPiEquivProdPi fun s => ZMod (Q s)) (X o)) =
      prime_power_fiber_scaling_finset_sum Finset.univ (fun i => (F (Sum.inl i)).Y fun o => X o (Sum.inl i)) ⊞₂
        prime_power_fiber_scaling_finset_sum Finset.univ (fun i => (F (Sum.inr i)).Y fun o => X o (Sum.inr i)) := rfl
  have hR : (Inv_100.wei_100 F).Y X = prime_power_fiber_scaling_finset_sum Finset.univ (fun s => (F s).Y fun o => X o s) := rfl
  rw [hL, hR, hsplit]

theorem combine_residue_coordinates_bijective_2 {Q q : σ ⊕ σ → ℕ} [∀ s, NeZero (Q s)] [∀ s, NeZero (q s)] :
    padic_coefficient_condition (fun z : (∀ s, ZMod (Q s)) × (∀ s, ZMod (q s)) => combine_residue_families_1 z.1 z.2) := by
  intro c
  have e : {z : (∀ s, ZMod (Q s)) × (∀ s, ZMod (q s)) // combine_residue_families_1 z.1 z.2 = c} ≃ (∀ s, ZMod (q s)) :=
    { toFun := fun z => z.1.2
      invFun := fun b => ⟨(fun s => c s - ((b s).val : ZMod (Q s)), b), by
        funext s; simp [combine_residue_families_1]⟩
      left_inv := by
        rintro ⟨⟨W, b⟩, h⟩
        subst h
        apply Subtype.ext
        simp only [Prod.mk.injEq, and_true]
        funext s; simp [combine_residue_families_1]
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod, mul_comm]

instance ne_zero_sum_elim_1 {q q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] (s : σ ⊕ σ) :
    NeZero (Sum.elim q q' s) := by
  cases s <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> infer_instance

theorem combine_invariant_residue_families {w : com_125.FlatUltrafilterModel} {σ : Type} [Fintype σ] [DecidableEq σ]
    {q q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] {Q : σ ⊕ σ → ℕ} [∀ s, NeZero (Q s)]
    (F : ∀ s, Inv_100 w (ZMod (Q s))) (y : Inv_100 w ((∀ α, ZMod (q α)) × (∀ α, ZMod (q' α)))) {δ : ℝ}
    (h : Le (fun (b : (∀ α, ZMod (Q (Sum.inl α))) × (∀ α, ZMod (Q (Sum.inr α))))
        (d : (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) => (combine_residue_families_1 b.1 d.1, combine_residue_families_1 b.2 d.2))
      (Inv_100.box (Inv_100.wei_100 fun α => F (Sum.inl α)) (Inv_100.wei_100 fun α => F (Sum.inr α))) y δ) :
    Le combine_residue_families_1 (Inv_100.wei_100 F)
      (exi_108 (Equiv.sumPiEquivProdPi fun s => ZMod (Sum.elim q q' s)) (PrimeLocalAnalysis.uniform_fibers_of_equiv _) y) δ := by
  obtain ⟨-, hle⟩ := h
  refine ⟨fun d => ?_, fun A X h_le_5470 => ?_⟩
  · have e : (fun a : (∀ s, ZMod (Q s)) => combine_residue_families_1 a d) =
        ⇑(Equiv.addRight (fun s => ((d s).val : ZMod (Q s)))) := by
      funext a; rfl
    exact e ▸ Equiv.bijective _
  · have hU : siegel_uniformization_1 (fun o => ((Equiv.sumPiEquivProdPi fun s => ZMod (Q s)) (A o),
        (Equiv.sumPiEquivProdPi fun s => ZMod (Sum.elim q q' s)) (X o))) :=
      uniformization_comp_1 (FiniteIndexData.uniform_fibers_of_equiv (Equiv.prodCongr (Equiv.sumPiEquivProdPi fun s => ZMod (Q s))
        (Equiv.sumPiEquivProdPi fun s => ZMod (Sum.elim q q' s)))) _ h_le_5470
    have key := hle (fun o => (Equiv.sumPiEquivProdPi fun s => ZMod (Q s)) (A o))
      (fun o => (Equiv.sumPiEquivProdPi fun s => ZMod (Sum.elim q q' s)) (X o)) hU
    have hA : siegel_uniformization_1 A := uniformization_comp_1 FiniteIndexData.fst_satisfies_prime_condition _ h_le_5470
    have hA' : siegel_uniformization_1 (fun o => combine_residue_families_1 (A o) (X o)) :=
      uniformization_comp_1 (combine_residue_coordinates_bijective_2 (Q := Q) (q := Sum.elim q q')) _ h_le_5470
    rw [← weighted_product_sum_type F A hA, ← weighted_product_sum_type F (fun o => combine_residue_families_1 (A o) (X o)) hA']
    exact key

end ExtendedRiemannHypothesis_1.ModularAverages
