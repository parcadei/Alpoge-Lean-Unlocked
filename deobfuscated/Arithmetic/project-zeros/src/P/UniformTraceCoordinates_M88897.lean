module

public import P.ExistsUniformTraceBound_M27058
public import P.UniformizationOfEncodingBounds_M64431

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.DiscreteScaleBounds

open Ari_102 Ari_102.PrimeLocalAnalysis

theorem uniform_trace_coordinates {ι Θ D : Type} [Fintype ι] [DecidableEq ι] [Fintype Θ] [Fintype D] [DecidableEq D]
    {q m : ℕ} [NeZero q] [NeZero m] (hm : m ≤ q) {X : ι → characteristic_locus → D → ZMod q} {T : characteristic_locus → Θ}
    (hU : siegel_uniformization_1 (exi_114 (fun o x => X x o) T)) :
    ∃ (F₀ : ι → characteristic_locus → D → ZMod m) (Q : ι → characteristic_locus → D → Fin (q / m)),
      siegel_uniformization_1 (exi_114 (exi_114 (fun o x => F₀ x o) fun o x => Q x o) T) ∧
      ∀ x j, thi_100 (fun o => (((X x o j).val : ℕ) : ℤ) ≠ (((F₀ x o j).val : ℕ) : ℤ) + (m : ℤ) * ((Q x o j : ℕ) : ℤ)) ≤
        (m : ℝ) / q := by
  classical
  obtain ⟨hX, hT, h_loc_732⟩ := uniform_pair_iff.1 hU
  have hX' : siegel_uniformization_1 fun o (α : ι × D) => X α.1 o α.2 :=
    FiniteMeasureModels.siegel_uniformization_comp_equiv hX (Equiv.curry ι D (ZMod q)).symm
  have h_loc_7792 : Indep (fun o (α : ι × D) => X α.1 o α.2) T :=
    h_loc_732.mono (fun o o' h => by
      funext α
      exact congrFun (congrFun h α.1) α.2) (FiniteMeasureModels.random_variable_relation_refl T)
  obtain ⟨E, indexed_auxiliary_polynomial_1, h_le_784, hind, hb⟩ := com_125.uniformization_of_indep_local (σ := ι × D) (q := fun _ => q)
    (X := fun α o => X α.1 o α.2) hX' hT.1 h_loc_7792 (m := m) (fun _ => hm)
  let e : ((ι × D) → ZMod m × Fin (q / m)) ≃ (ι → D → ZMod m) × (ι → D → Fin (q / m)) :=
    { toFun := fun g => (fun x j => (g (x, j)).1, fun x j => (g (x, j)).2)
      invFun := fun p α => (p.1 α.1 α.2, p.2 α.1 α.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h_loc_3372 : siegel_uniformization_1 (exi_114 (fun o x j => E (x, j) o) fun o x j => indexed_auxiliary_polynomial_1 (x, j) o) :=
    FiniteMeasureModels.siegel_uniformization_comp_equiv h_le_784 e
  have h_loc_6114 : Indep (exi_114 (fun o x j => E (x, j) o) fun o x j => indexed_auxiliary_polynomial_1 (x, j) o) T := by
    refine hind.mono (fun o o' h => ?_) (FiniteMeasureModels.random_variable_relation_refl T)
    have h1 : (fun α => E α o) = fun α => E α o' := congrArg (fun p => p.2.1) h
    have h2 : (fun α => indexed_auxiliary_polynomial_1 α o) = fun α => indexed_auxiliary_polynomial_1 α o' := congrArg (fun p => p.2.2) h
    simp only [exi_114, Prod.mk.injEq]
    exact ⟨funext fun x => funext fun j => congrFun h1 (x, j), funext fun x => funext fun j => congrFun h2 (x, j)⟩
  refine ⟨fun x o j => E (x, j) o, fun x o j => indexed_auxiliary_polynomial_1 (x, j) o, uniform_pair_iff.2 ⟨h_loc_3372, hT, h_loc_6114⟩, fun x j => ?_⟩
  exact hb (x, j)

end ExtendedRiemannHypothesis_1.DiscreteScaleBounds
