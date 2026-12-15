module

public import P.PeriodUniformization_M53389

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped NNReal
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone weighted_atlas_transform

theorem independent_residue_shift {σ Γ : Type} [Fintype σ] [DecidableEq σ] {Z : characteristic_locus → Γ} (int_109 : Loc Z) {N m : ℕ} [NeZero N]
    [NeZero m] (hm : m ≤ N) {X : characteristic_locus → ZMod N} (hX : siegel_uniformization_1 X) (hXZ : Indep X Z) {V : σ → characteristic_locus → ℤ}
    (hV : ∀ β, observable_relation (V β) Z) {E : σ → characteristic_locus → ZMod m} (hE : siegel_uniformization_1 (fun ω β => E β ω)) :
    ∃ E' : Option σ → characteristic_locus → ZMod m, siegel_uniformization_1 (fun ω α => E' α ω) ∧
      (∀ β, thi_100 (fun ω => E' (some β) ω ≠ derivation_residue_set m (V β) ω) ≤ thi_100 (fun ω => E β ω ≠ derivation_residue_set m (V β) ω)) ∧
      thi_100 (fun ω => E' none ω ≠ derivation_residue_set m (exists_uniform_adjoint_residual_bound X) ω) ≤ m / N := by
  classical
  set SplitInvariantFrame : characteristic_locus → (σ → ZMod m) := fun ω β => E β ω with h_mem_1411
  obtain ⟨I, h_loc_18991, hXI⟩ := FiniteMeasureModels.exists_common_finite_support_1 int_109 hX.1
  have hci : characteristic_locus_compatibility_1 Z SplitInvariantFrame Z := by
    refine ⟨int_109, hE.1, int_109, fun c z e => ?_⟩
    by_cases hce : c = e
    · subst hce
      have h1 : thi_100 (fun ω => Z ω = c ∧ SplitInvariantFrame ω = z ∧ Z ω = c) = thi_100 (fun ω => SplitInvariantFrame ω = z ∧ Z ω = c) :=
        FiniteMeasureModels.frame_matrix_congr fun ω => ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, h.2⟩⟩
      have h2 : thi_100 (fun ω => Z ω = c ∧ Z ω = c) = thi_100 (fun ω => Z ω = c) :=
        FiniteMeasureModels.frame_matrix_congr fun ω => ⟨fun h => h.1, fun h => ⟨h, h⟩⟩
      rw [h1, h2, mul_comm]
    · have h1 : thi_100 (fun ω => Z ω = c ∧ SplitInvariantFrame ω = z ∧ Z ω = e) = 0 :=
        FiniteMeasureModels.measure_eq_zero_of_forall_not fun ω h => hce (h.1.symm.trans h.2.2)
      have h2 : thi_100 (fun ω => Z ω = c ∧ Z ω = e) = 0 :=
        FiniteMeasureModels.measure_eq_zero_of_forall_not fun ω h => hce (h.1.symm.trans h.2)
      rw [h1, h2, zero_mul, zero_mul]
  obtain ⟨g, I₁, hd, h_lt_599, h_loc_2252⟩ := hci.exists_disjoint_reindexing (fun _ _ h => h) h_loc_18991
  set E₁ : characteristic_locus → (σ → ZMod m) := prime_power_lift_condition_reindex g SplitInvariantFrame with h_loc_9427
  have hT : Indep (fin_110 I₁) (exi_114 X Z) :=
    indep_of_disjoint_supports (FiniteMeasureModels.finite_coordinate_projection_depends_on I₁)
      (by simpa using FiniteMeasureModels.depends_on_pair_union hXI h_loc_18991) hd.symm
  have h_loc_732 : Indep X (exi_114 (fin_110 I₁) Z) := (Indep.indep_pair_reassoc hT hXZ).2
  have h_loc_6111 : Indep X E₁ :=
    h_loc_732.mono (FiniteMeasureModels.random_variable_relation_refl X) fun ω ω' h => h_loc_2252 ω ω' (by
      simp only [Prod.mk.injEq] at h ⊢
      exact ⟨h.2, h.1⟩)
  have h_loc_12499 : siegel_uniformization_1 E₁ := hE.prime_power_lift_condition_reindex g
  have hgV : ∀ β, prime_power_lift_condition_reindex g (V β) = V β := fun β => funext fun ω =>
    hV β _ _ (congrFun h_lt_599 ω)
  obtain ⟨determinant_product_equations, Q, h_le_784, h_arg_14802, hsplit⟩ := exists_uniform_indep_residue_pair hm hX h_loc_6111
  have h_loc_24798 : siegel_uniformization_1 determinant_product_equations := FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 h_le_784
  have h_loc_25048 : Indep determinant_product_equations E₁ := h_arg_14802.mono (FiniteMeasureModels.observable_relation_prime_power_zero_one determinant_product_equations Q) (FiniteMeasureModels.random_variable_relation_refl E₁)
  have h_loc_7251 : siegel_uniformization_1 (exi_114 determinant_product_equations E₁) := uniform_pair_iff.2 ⟨h_loc_24798, h_loc_12499, h_loc_25048⟩
  refine ⟨fun α ω => Option.elim α (determinant_product_equations ω) (fun β => E₁ ω β), ?_, fun β => ?_, ?_⟩
  · have h := FiniteMeasureModels.siegel_uniformization_comp_equiv h_loc_7251 (Equiv.piOptionEquivProd (β := fun _ => ZMod m)).symm
    convert h using 2 with ω
    funext α
    cases α <;> rfl
  ·
    have hloc : Loc (fun ω => E β ω ≠ derivation_residue_set m (V β) ω) :=
      (Loc.exi_114 (hE.1.comp fun t => t β) (int_109.smooth_curve_pair_function (hV β))).comp fun p : ZMod m × ℤ => p.1 ≠ (p.2 : ZMod m)
    have : (fun ω => (Option.elim (some β) (determinant_product_equations ω) fun β => E₁ ω β) ≠ derivation_residue_set m (V β) ω) =
        prime_power_lift_condition_reindex g (fun ω => E β ω ≠ derivation_residue_set m (V β) ω) := by
      funext ω
      simp only [Option.elim_some, h_loc_9427, prime_power_lift_condition_reindex, Function.comp_apply, derivation_residue_set, h_mem_1411]
      rw [show V β (g.1.symm ω) = V β ω from congrFun (hgV β) ω]
    rw [this, frame_matrix_reindex_eq g hloc]
  ·
    refine le_trans (MeasureTheory.measureReal_mono fun ω (hω : determinant_product_equations ω ≠ derivation_residue_set m (exists_uniform_adjoint_residual_bound X) ω) => ?_) hsplit
    intro h
    apply hω
    simp only [derivation_residue_set, exists_uniform_adjoint_residual_bound] at h ⊢
    rw [h]
    push_cast
    simp

end com_125
