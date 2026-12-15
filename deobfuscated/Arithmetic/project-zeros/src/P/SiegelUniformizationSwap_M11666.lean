module

public import P.PadicCoefficientBound_M63279
public import P.SiegelUniformizationFstOfProd_M67785

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.CutOutInWeight_1.ModularFiberCounts

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.CutOutInWeight_1.field_extension_and_tuple_algebraicity

private theorem joint_uniformization_map_right {Γ Δ Δ' : Type} [Fintype Γ] [Fintype Δ] [Fintype Δ'] {A : characteristic_locus → Γ}
    {X : characteristic_locus → Δ'} (f : Δ' → Δ) (h : siegel_uniformization_1 (exi_114 A X)) (hf : siegel_uniformization_1 fun o => f (X o)) :
    siegel_uniformization_1 (exi_114 A fun o => f (X o)) := by
  rw [uniform_pair_iff] at h ⊢
  exact ⟨h.1, hf, h.2.2.mono (fun _ _ e => e) (fun _ _ e => by rw [e])⟩

private theorem siegel_uniformization_swap {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {A : characteristic_locus → Γ} {B : characteristic_locus → Δ}
    (h : siegel_uniformization_1 (exi_114 A B)) : siegel_uniformization_1 (exi_114 B A) := by
  rw [uniform_pair_iff] at h ⊢
  exact ⟨h.2.1, h.1, h.2.2.symm⟩

private theorem siegel_uniformization_map {w : FlatUltrafilterModel} {Γ Δ Δ' : Type} [Fintype Γ] [Fintype Δ] [Fintype Δ']
    {act : Γ → Δ → Γ} {ξ : Inv_100 w Γ} {y : Inv_100 w Δ} {δ : ℝ} (h : Le act ξ y δ) (f : Δ' → Δ)
    (hf : ∀ X : characteristic_locus → Δ', siegel_uniformization_1 X → siegel_uniformization_1 fun o => f (X o)) (y' : Inv_100 w Δ')
    (hy : ∀ X : characteristic_locus → Δ', siegel_uniformization_1 X → y'.Y X = y.Y fun o => f (X o)) :
    Le (fun a d => act a (f d)) ξ y' δ := by
  refine ⟨fun d => h.1 (f d), fun A X h_le_5470 => ?_⟩
  have hX : siegel_uniformization_1 X := (uniform_pair_iff.mp h_le_5470).2.1
  rw [hy X hX]
  exact h.2 A (fun o => f (X o)) (joint_uniformization_map_right f h_le_5470 (hf X hX))

private theorem observable_prod_swap {w : FlatUltrafilterModel} {Γ Δ : Type} [Fintype Γ] [Fintype Δ] (y : Inv_100 w (Γ × Δ))
    (X : characteristic_locus → Δ) :
    (Inv_100.proj y).Y X = (push (FiniteIndexData.exi_108 (Equiv.prodComm Δ Γ) (Ari_102.PrimeLocalAnalysis.uniform_fibers_of_equiv _) y)).Y X := by
  by_cases hU : ∃ U : characteristic_locus → Γ, siegel_uniformization_1 (exi_114 X U)
  · rw [Inv_100.proj_coordinate_eq y hU.choose X (siegel_uniformization_swap hU.choose_spec)]
    show _ = siegel_family_projection _ X
    unfold siegel_family_projection
    rw [dite_eq_left hU]
    rfl
  · show Inv_100.evaluate_invariant_family y X = siegel_family_projection _ X
    unfold Inv_100.evaluate_invariant_family siegel_family_projection
    have hC : ¬∃ C : characteristic_locus → Γ, siegel_uniformization_1 (exi_114 C X) := fun ⟨C, hC⟩ => hU ⟨C, siegel_uniformization_swap hC⟩
    rw [dite_eq_right hU, dite_eq_right hC]

theorem sum_index_residue_bound {w : FlatUltrafilterModel} {σ₁ σ₀ : Type} [Fintype σ₁] [DecidableEq σ₁] [Fintype σ₀]
    [DecidableEq σ₀] (N : ℕ) (q : σ₁ ⊕ σ₀ → ℕ) (q' : σ₀ → ℕ) (bounded_range_condition : σ₁ ⊕ σ₀ → ℕ) [∀ α, NeZero (q α)]
    [∀ i, NeZero (q' i)] [∀ α, NeZero (bounded_range_condition α)] (y : Inv_100 w (∀ k : (σ₁ ⊕ σ₀) × Fin N, ZMod (q k.1))) (ρ : ℝ≥0)
    {Q : σ₁ × Fin N → ℕ} [∀ k, NeZero (Q k)] (ξ : Inv_100 w (∀ k, ZMod (Q k))) (δ : ℝ) (h : Le combine_residue_blocks ξ y δ) :
    Le combine_residue_blocks ξ (lift_residue_family N (sum_index_finset σ₁ σ₀) q (update_right_exponents q q') bounded_range_condition y ρ) δ := by
  have hk : ∀ k : σ₁ × Fin N, ((Sum.inl k.1, k.2) : (σ₁ ⊕ σ₀) × Fin N).1 ∉ sum_index_finset σ₁ σ₀ := by
    intro k; simp [sum_index_finset]
  have key : ∀ (C : prime_measure_space_1 N (sum_index_finset σ₁ σ₀) q bounded_range_condition) (K : measure_coordinate N (sum_index_finset σ₁ σ₀) q (update_right_exponents q q'))
      (k : σ₁ × Fin N), lift_residue_coordinates N (sum_index_finset σ₁ σ₀) q (update_right_exponents q q') bounded_range_condition (C, K) (Sum.inl k.1, k.2) =
        K.2 ⟨(Sum.inl k.1, k.2), hk k⟩ := by
    intro C K k
    unfold lift_residue_coordinates
    rw [dite_eq_right (hk k)]
  have h1 := siegel_uniformization_map h (lift_residue_coordinates N (sum_index_finset σ₁ σ₀) q (update_right_exponents q q') bounded_range_condition)
    (uniformization_residue_transform N (sum_index_finset σ₁ σ₀) q (update_right_exponents q q') bounded_range_condition)
    (y.exi_108 (lift_residue_coordinates N (sum_index_finset σ₁ σ₀) q (update_right_exponents q q') bounded_range_condition) (uniformization_residue_transform N _ q _ bounded_range_condition)) (fun _ _ => rfl)
  have h2 := le_add_right_1 h1 ((Inv_100.differential_height_data_of_coordinates_2 (Γ := prime_measure_space_1 N (sum_index_finset σ₁ σ₀) q bounded_range_condition) ρ).exi_108 Prod.fst
    (siegel_uniformization_fst_2 N (sum_index_finset σ₁ σ₀) q (update_right_exponents q q') bounded_range_condition))
  have h3 := action_le_reindex h2 (Ari_102.PrimeLocalAnalysis.uniform_fibers_of_equiv
    (Equiv.prodComm (measure_coordinate N (sum_index_finset σ₁ σ₀) q (update_right_exponents q q')) (prime_measure_space_1 N (sum_index_finset σ₁ σ₀) q bounded_range_condition)))
  have h4 := le_push_of_le
    (h_loc_16278 := fun (a : ∀ k, ZMod (Q k)) (K : measure_coordinate N (sum_index_finset σ₁ σ₀) q (update_right_exponents q q')) (k : σ₁ × Fin N) =>
      a k + ((K.2 ⟨(Sum.inl k.1, k.2), hk k⟩).val : ZMod (Q k)))
    (fun a p => by
      funext k
      simp only [combine_residue_blocks, Equiv.prodComm_apply]
      rw [show p.swap = (p.2, p.1) from rfl, key]) h3
  have h5 := siegel_uniformization_map h4 (assemble_residue_box N (sum_index_finset σ₁ σ₀) q (update_right_exponents q q'))
    (siegel_uniformization_residue_box N (sum_index_finset σ₁ σ₀) q (update_right_exponents q q')) (lift_residue_family N (sum_index_finset σ₁ σ₀) q (update_right_exponents q q') bounded_range_condition y ρ)
    (fun X _ => observable_prod_swap _ _)
  convert h5 using 1
  funext a d k
  simp only [combine_residue_blocks, assemble_residue_box]
  congr 2
  rw [ZMod.val_natCast_of_lt]
  have hl := ZMod.val_lt (d (Sum.inl k.1, k.2))
  simpa [complex_region, sum_index_finset] using hl

end ExtendedRiemannHypothesis_1.CutOutInWeight_1.ModularFiberCounts
