module
public import P.RealLinearOfComplexMatrix_M91282
public import P.IndependentResidueShift_M21077
public import P.ExistsUnitBasisImage_M90820

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped BigOperators
namespace com_125.Field
open Ari_102 PrimeLocalAnalysis

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D]

theorem exists_reindex_indep_pair {Γ Δ Θ : Type} [Fintype Γ] {X : characteristic_locus → Γ} (hX : siegel_uniformization_1 X) {Z : characteristic_locus → Δ} (int_109 : Loc Z)
    (hXZ : Indep X Z) {E : characteristic_locus → Θ} (hE : Loc E) :
    ∃ g : residue_coordinate_space, prime_power_lift_condition_reindex g Z = Z ∧ Indep X (exi_114 Z (prime_power_lift_condition_reindex g E)) := by
  classical
  obtain ⟨I, h_loc_18991, hXI⟩ := FiniteMeasureModels.exists_common_finite_support_1 int_109 hX.1
  have hci : characteristic_locus_compatibility_1 Z E Z := by
    refine ⟨int_109, hE, int_109, fun c z e => ?_⟩
    by_cases hce : c = e
    · subst hce
      have h1 : thi_100 (fun ω => Z ω = c ∧ E ω = z ∧ Z ω = c) = thi_100 (fun ω => E ω = z ∧ Z ω = c) :=
        FiniteMeasureModels.frame_matrix_congr fun ω => ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, h.2⟩⟩
      have h2 : thi_100 (fun ω => Z ω = c ∧ Z ω = c) = thi_100 (fun ω => Z ω = c) :=
        FiniteMeasureModels.frame_matrix_congr fun ω => ⟨fun h => h.1, fun h => ⟨h, h⟩⟩
      rw [h1, h2, mul_comm]
    · have h1 : thi_100 (fun ω => Z ω = c ∧ E ω = z ∧ Z ω = e) = 0 :=
        FiniteMeasureModels.measure_eq_zero_of_forall_not fun ω h => hce (h.1.symm.trans h.2.2)
      have h2 : thi_100 (fun ω => Z ω = c ∧ Z ω = e) = 0 :=
        FiniteMeasureModels.measure_eq_zero_of_forall_not fun ω h => hce (h.1.symm.trans h.2)
      rw [h1, h2, zero_mul, zero_mul]
  obtain ⟨g, I₁, hd, h_lt_599, h_loc_2252⟩ := hci.exists_disjoint_reindexing (fun _ _ h => h) h_loc_18991
  have hT : Indep (fin_110 I₁) (exi_114 X Z) :=
    indep_of_disjoint_supports (FiniteMeasureModels.finite_coordinate_projection_depends_on I₁)
      (by simpa using FiniteMeasureModels.depends_on_pair_union hXI h_loc_18991) hd.symm
  have h_loc_732 : Indep X (exi_114 (fin_110 I₁) Z) := (Indep.indep_pair_reassoc hT hXZ).2
  refine ⟨g, h_lt_599, h_loc_732.mono (FiniteMeasureModels.random_variable_relation_refl X) fun ω ω' h => ?_⟩
  simp only [exi_114, Prod.mk.injEq] at h ⊢
  exact ⟨h.2, h_loc_2252 ω ω' (by simp only [exi_114, Prod.mk.injEq]; exact ⟨h.2, h.1⟩)⟩

theorem basis_residue_independence {σ Γ T : Type} [Fintype σ] [DecidableEq σ] [Fintype T] [DecidableEq T] {Z : characteristic_locus → Γ}
    (int_109 : Loc Z) {N m : ℕ} [NeZero N] [NeZero m] (hm : m ≤ N) (b : Module.Basis D ℤ O)
    (ρ : T → O →+* ZMod m) (height_bihomogeneous_le : Function.Bijective (real_linear_of_complex_matrix b ρ)) {X : characteristic_locus → mem_of_coordinate_extension D N} (hX : siegel_uniformization_1 X)
    (hXZ : Indep X Z) {t : σ → characteristic_locus → ZMod m} (ht : ∀ β, observable_relation (t β) Z) {E : σ → characteristic_locus → ZMod m}
    (hE : siegel_uniformization_1 (fun ω β => E β ω)) :
    ∃ E' : σ ⊕ T → characteristic_locus → ZMod m, siegel_uniformization_1 (fun ω α => E' α ω) ∧
      (∀ β, thi_100 (fun ω => E' (Sum.inl β) ω ≠ t β ω) ≤ thi_100 (fun ω => E β ω ≠ t β ω)) ∧
      thi_100 (fun ω => ∃ τ, E' (Sum.inr τ) ω ≠ ρ τ (exists_uniform_adjoint_residual_bound b (X ω))) ≤ Fintype.card D * (m : ℝ) / N := by
  classical
  set SplitInvariantFrame : characteristic_locus → (σ → ZMod m) := fun ω β => E β ω with h_mem_1411
  obtain ⟨g, h_lt_599, h_loc_9987⟩ := exists_reindex_indep_pair hX int_109 hXZ hE.1
  set E₁ : characteristic_locus → (σ → ZMod m) := prime_power_lift_condition_reindex g SplitInvariantFrame with h_loc_9427
  have h_loc_12499 : siegel_uniformization_1 E₁ := hE.prime_power_lift_condition_reindex g
  have h_loc_16244 : Loc (exi_114 Z E₁) := Loc.exi_114 int_109 h_loc_12499.1
  have h_le_5808 : siegel_uniformization_1 fun o (_ : Unit) => X o := by
    exact FiniteMeasureModels.siegel_uniformization_comp_equiv hX
      { toFun := fun x (_ : Unit) => x, invFun := fun f => f (), left_inv := fun _ => rfl,
        right_inv := fun f => funext fun u => by cases u; rfl }
  have h_loc_13975 : Indep (fun o (_ : Unit) => X o) (exi_114 Z E₁) :=
    h_loc_9987.mono (fun ω ω' h => by simp only [h]) (FiniteMeasureModels.random_variable_relation_refl _)
  obtain ⟨F, Q, h_loc_3372, hind, hlo_101⟩ :=
    residue_uniformization_estimate (σ := Unit) (q := fun _ => N) (fun _ => b) h_le_5808 h_loc_16244 h_loc_13975 (fun _ => hm)
  have h_loc_13735 : siegel_uniformization_1 (exi_114 (F ()) (Q ())) := by
    exact FiniteMeasureModels.siegel_uniformization_comp_equiv h_loc_3372
      { toFun := fun f => f (), invFun := fun x (_ : Unit) => x, left_inv := fun f => funext fun u => by cases u; rfl,
        right_inv := fun _ => rfl }
  have h_mem_1520 : siegel_uniformization_1 (F ()) := FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 h_loc_13735
  have h_loc_10590 : siegel_uniformization_1 fun ω => real_linear_of_complex_matrix b ρ (F () ω) :=
    FiniteMeasureModels.siegel_uniformization_comp_equiv h_mem_1520 (Equiv.ofBijective _ height_bihomogeneous_le)
  have h_loc_18909 : Indep (fun ω => real_linear_of_complex_matrix b ρ (F () ω)) E₁ :=
    hind.mono (fun ω ω' h => by
      have h' : F () ω = F () ω' := congrFun (congrArg (fun p => p.2.1) h) ()
      simp only [h']) fun ω ω' h => by
        simp only [exi_114, Prod.mk.injEq] at h
        exact h.2
  have h_loc_7251 : siegel_uniformization_1 (exi_114 E₁ fun ω => real_linear_of_complex_matrix b ρ (F () ω)) := uniform_pair_iff.2 ⟨h_loc_12499, h_loc_10590, h_loc_18909.symm⟩
  have hgt : ∀ β, prime_power_lift_condition_reindex g (t β) = t β := fun β => funext fun ω => ht β _ _ (congrFun h_lt_599 ω)
  refine ⟨fun α ω => Sum.elim (fun β => E₁ ω β) (fun τ => real_linear_of_complex_matrix b ρ (F () ω) τ) α, ?_, fun β => ?_, ?_⟩
  · have h := FiniteMeasureModels.siegel_uniformization_comp_equiv h_loc_7251 (Equiv.sumArrowEquivProdArrow σ T (ZMod m)).symm
    convert h using 2 with ω
    funext α
    cases α <;> rfl
  · have hloc : Loc (fun ω => E β ω ≠ t β ω) :=
      (Loc.exi_114 (hE.1.comp fun s => s β) (int_109.smooth_curve_pair_function (ht β))).comp fun p : ZMod m × ZMod m => p.1 ≠ p.2
    have : (fun ω => (Sum.elim (fun β => E₁ ω β) (fun τ => real_linear_of_complex_matrix b ρ (F () ω) τ) (Sum.inl β)) ≠ t β ω) =
        prime_power_lift_condition_reindex g (fun ω => E β ω ≠ t β ω) := by
      funext ω
      simp only [Sum.elim_inl, h_loc_9427, prime_power_lift_condition_reindex, Function.comp_apply, h_mem_1411]
      rw [show t β (g.1.symm ω) = t β ω from congrFun (hgt β) ω]
    rw [this, frame_matrix_reindex_eq g hloc]
  · refine le_trans (MeasureTheory.measureReal_mono fun ω
      (hω : ∃ τ, real_linear_of_complex_matrix b ρ (F () ω) τ ≠ ρ τ (exists_uniform_adjoint_residual_bound b (X ω))) => ?_) (hlo_101 ())
    show exists_uniform_adjoint_residual_bound b (X ω) ≠ exists_uniform_adjoint_residual_bound b (F () ω) + (m : ℤ) • ∑ j, ((Q () ω j : ℕ) : ℤ) • b j
    intro h
    obtain ⟨τ, hτ⟩ := hω
    apply hτ
    rw [h, map_add, map_zsmul, zsmul_eq_mul, map_adjoint_residual_eq_sum]
    simp [real_linear_of_complex_matrix, ZMod.natCast_zmod_val]

end com_125.Field
