module

public import P.RationalUltrascale_M24752
public import P.NumberFieldCoordinateConditions_M81766
public import P.FrameMatrixMulApplyMono_M48652

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.OppositeUnipotentFactorization.ResidueProbability

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Ari_102.PrimeLocalAnalysis.FiniteMeasureModels

theorem exists_uniform_translate_counts {Γ : Type} [Fintype Γ] {q d s : ℕ} [NeZero q] [NeZero d] [NeZero s] (hdi_100 : d ≤ q)
    (hs : s = q / d) {B : characteristic_locus → Γ} {X : characteristic_locus → ZMod q} (hBX : siegel_uniformization_1 (exi_114 B X)) :
    ∃ X' : characteristic_locus → ZMod (d * s), siegel_uniformization_1 (exi_114 B X') ∧ thi_100 (fun o => exists_uniform_adjoint_residual_bound X o ≠ exists_uniform_adjoint_residual_bound X' o) ≤ (d : ℝ) / q := by
  classical
  have h_loc_12723 : d * s ≤ q := by rw [hs]; exact Nat.mul_div_le q d
  have h_loc_874 : q - d * s ≤ d := by
    rw [hs]
    have h1 := Nat.div_add_mod q d
    have h2 := Nat.mod_lt q (Nat.pos_of_ne_zero (NeZero.ne d))
    have h3 : d * (q / d) ≤ q := Nat.mul_div_le q d
    omega
  let φ : ZMod q × ZMod (d * s) → ZMod (d * s) × ZMod q := fun p =>
    if p.1.val < d * s then (((p.1.val : ℕ) : ZMod (d * s)), ((p.2.val : ℕ) : ZMod q)) else (p.2, p.1)
  have hinj : Function.Injective φ := by
    rintro ⟨x1, e1⟩ ⟨deformed_anticommutator, e2⟩ h
    have he1 : e1.val < q := lt_of_lt_of_le (ZMod.val_lt e1) h_loc_12723
    have intertwine_transformed_operator : e2.val < q := lt_of_lt_of_le (ZMod.val_lt e2) h_loc_12723
    simp only [φ] at h
    split_ifs at h with h1 h2 h2
    · obtain ⟨ha, hb⟩ := Prod.mk.inj h
      have ha' := congrArg ZMod.val ha
      have hb' := congrArg ZMod.val hb
      rw [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at ha'
      rw [ZMod.val_natCast_of_lt he1, ZMod.val_natCast_of_lt intertwine_transformed_operator] at hb'
      exact Prod.ext (ZMod.val_injective q ha') (ZMod.val_injective _ hb')
    · obtain ⟨-, hb⟩ := Prod.mk.inj h
      have hb' := congrArg ZMod.val hb
      rw [ZMod.val_natCast_of_lt he1] at hb'
      have := ZMod.val_lt e1
      omega
    · obtain ⟨-, hb⟩ := Prod.mk.inj h
      have hb' := congrArg ZMod.val hb
      rw [ZMod.val_natCast_of_lt intertwine_transformed_operator] at hb'
      have := ZMod.val_lt e2
      omega
    · obtain ⟨ha, hb⟩ := Prod.mk.inj h
      exact Prod.ext hb ha
  have hcard : Fintype.card (ZMod q × ZMod (d * s)) = Fintype.card (ZMod (d * s) × ZMod q) := by
    simp only [Fintype.card_prod, ZMod.card, mul_comm]
  let h_loc_24077 := Equiv.ofBijective φ ((Fintype.bijective_iff_injective_and_card φ).2 ⟨hinj, hcard⟩)
  obtain ⟨E, hE, h_loc_24041⟩ := exists_independent_subset_rank_bound (ZMod (d * s)) (Z := exi_114 B X) hBX.1
  have h_loc_369 : siegel_uniformization_1 (exi_114 (exi_114 B X) E) := uniform_pair_iff.2 ⟨hBX, hE, h_loc_24041.symm⟩
  let Ψ : (Γ × ZMod q) × ZMod (d * s) ≃ (Γ × ZMod (d * s)) × ZMod q :=
    ((Equiv.prodAssoc Γ (ZMod q) (ZMod (d * s))).trans (Equiv.prodCongr (Equiv.refl Γ) h_loc_24077)).trans
      (Equiv.prodAssoc Γ (ZMod (d * s)) (ZMod q)).symm
  have hΨ := siegel_uniformization_comp_equiv h_loc_369 Ψ
  refine ⟨fun o => (φ (X o, E o)).1, ?_, ?_⟩
  · have h2 : siegel_uniformization_1 (exi_114 (exi_114 B fun o => (φ (X o, E o)).1) fun o => (φ (X o, E o)).2) := by
      have heq : (exi_114 (exi_114 B fun o => (φ (X o, E o)).1) fun o => (φ (X o, E o)).2) =
          fun ω => Ψ (exi_114 (exi_114 B X) E ω) := by
        funext ω
        first | rfl | simp [pair, Ψ, h_loc_24077]
      rw [heq]; exact hΨ
    exact siegel_uniformization_fst_of_prod_1 h2
  · have himp : ∀ o, exists_uniform_adjoint_residual_bound X o ≠ exists_uniform_adjoint_residual_bound (fun o => (φ (X o, E o)).1) o → d * s ≤ (X o).val := by
      intro o h
      by_contra hlt
      push_neg at hlt
      apply h
      simp only [exists_uniform_adjoint_residual_bound, φ, if_pos hlt]
      rw [ZMod.val_natCast_of_lt hlt]
    refine le_trans (com_125.frame_matrix_mul_apply_mono himp) ?_
    have h_loc_20584 := uniformization_right hBX
    have hc := com_125.ModularIntegration.probability_le_card_div h_loc_20584 (fun x : ZMod q => d * s ≤ x.val) d (by
      intro _
      calc (Finset.univ.filter fun x : ZMod q => d * s ≤ x.val).card
          ≤ (Finset.Ico (d * s) q).card := by
            refine Finset.card_le_card_of_injOn ZMod.val (fun b hb => ?_)
              (fun b _ b' _ h => ZMod.val_injective q h)
            have hb' := (Finset.mem_filter.1 hb).2
            have hlt := ZMod.val_lt b
            simp only [Finset.coe_Ico, Set.mem_Ico]
            omega
        _ = q - d * s := Nat.card_Ico _ _
        _ ≤ d := h_loc_874)
    rwa [ZMod.card] at hc

end ExtendedRiemannHypothesis_1.OppositeUnipotentFactorization.ResidueProbability
