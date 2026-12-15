module

public import P.Eval2PderivSumSmulMap_M00513
public import P.NegMulErrorBound_M48366
public import P.SiegelUniformizationFstOfProd_M67785

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.complex_period_condition.ModularDistribution_5

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.Filter ExtendedRiemannHypothesis_1.FiniteIndexData

variable {w : com_125.FlatUltrafilterModel}

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {a b c d : Φ × Fin (r + 1) → ℕ}
  [∀ α, NeZero (a α)] [∀ α, NeZero (b α)] [∀ α, NeZero (c α)] [∀ α, NeZero (d α)]

theorem translated_fiber_coefficient_condition (v : marked_geometric_fiber) :
    padic_coefficient_condition (fun p : (∀ α, ZMod (a α)) × (∀ α, ZMod (b α)) => residue_translate p.2 (fiber_weight_transform v (lift p.1))) := by
  intro x
  have e : {p : (∀ α, ZMod (a α)) × (∀ α, ZMod (b α)) // residue_translate p.2 (fiber_weight_transform v (lift p.1)) = x} ≃
      (∀ α, ZMod (a α)) :=
    { toFun := fun p => p.1.1
      invFun := fun Z => ⟨(Z, fun α => x α - ((fiber_weight_transform v (lift Z) α : ℤ) : ZMod (b α))), by
        funext α; simp [residue_translate]⟩
      left_inv := by
        rintro ⟨⟨Z, A⟩, hp⟩
        apply Subtype.ext
        refine Prod.ext rfl ?_
        funext α
        have h1 := congrFun hp α
        simp only [residue_translate] at h1
        simp [← h1]
      right_inv := fun Z => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod]

theorem uniform_residue_translate_1 (v : marked_geometric_fiber) (P : characteristic_locus → (∀ α, ZMod (a α)) × (∀ α, ZMod (b α)))
    (R : characteristic_locus → (∀ α, ZMod (c α)) × (∀ α, ZMod (d α))) (hPR : siegel_uniformization_1 fun o => (P o, R o)) :
    siegel_uniformization_1 fun o => (residue_translate (P o).2 (fiber_weight_transform v (lift (P o).1)), residue_translate (R o).2 (fiber_weight_transform v (lift (R o).1))) := by
  have hg : ∀ {a' b' : Φ × Fin (r + 1) → ℕ} [∀ α, NeZero (a' α)] [∀ α, NeZero (b' α)],
      padic_coefficient_condition (fun p : (∀ α, ZMod (a' α)) × (∀ α, ZMod (b' α)) => residue_translate p.2 (fiber_weight_transform v (lift p.1))) :=
    fun {a' b'} _ _ => translated_fiber_coefficient_condition (a := a') (b := b') v
  have height_bound_prod : padic_coefficient_condition (fun exists_coordinate_slice_degree_lt_three : ((∀ α, ZMod (a α)) × (∀ α, ZMod (b α))) × ((∀ α, ZMod (c α)) × (∀ α, ZMod (d α))) =>
      (residue_translate exists_coordinate_slice_degree_lt_three.1.2 (fiber_weight_transform v (lift exists_coordinate_slice_degree_lt_three.1.1)), residue_translate exists_coordinate_slice_degree_lt_three.2.2 (fiber_weight_transform v (lift exists_coordinate_slice_degree_lt_three.2.1)))) := by
    rintro ⟨x, y⟩
    have e : {exists_coordinate_slice_degree_lt_three : ((∀ α, ZMod (a α)) × (∀ α, ZMod (b α))) × ((∀ α, ZMod (c α)) × (∀ α, ZMod (d α))) //
        (residue_translate exists_coordinate_slice_degree_lt_three.1.2 (fiber_weight_transform v (lift exists_coordinate_slice_degree_lt_three.1.1)), residue_translate exists_coordinate_slice_degree_lt_three.2.2 (fiber_weight_transform v (lift exists_coordinate_slice_degree_lt_three.2.1))) = (x, y)} ≃
        {p : (∀ α, ZMod (a α)) × (∀ α, ZMod (b α)) // residue_translate p.2 (fiber_weight_transform v (lift p.1)) = x} ×
        {p : (∀ α, ZMod (c α)) × (∀ α, ZMod (d α)) // residue_translate p.2 (fiber_weight_transform v (lift p.1)) = y} :=
      { toFun := fun exists_coordinate_slice_degree_lt_three => (⟨exists_coordinate_slice_degree_lt_three.1.1, congrArg Prod.fst exists_coordinate_slice_degree_lt_three.2⟩, ⟨exists_coordinate_slice_degree_lt_three.1.2, congrArg Prod.snd exists_coordinate_slice_degree_lt_three.2⟩)
        invFun := fun st => ⟨(st.1.1, st.2.1), Prod.ext st.1.2 st.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have h1 := hg (a' := a) (b' := b) x
    have h2 := hg (a' := c) (b' := d) y
    simp only [Fintype.card_prod] at h1 h2 ⊢
    rw [Nat.card_congr e, Nat.card_prod, ← h1, ← h2]
    ring
  exact uniformization_comp_1 height_bound_prod (fun o => (P o, R o)) hPR

end ExtendedRiemannHypothesis_1.complex_period_condition.ModularDistribution_5
