module
public import P.ResidueDigitFamily_M61790
public import P.MatrixFactorZero_M50049
public import P.EventuallyNormSubFderivLeSecondVariabl_M94378

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.PrimeMeasureTheory.ResidueAverages
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Had_100 weighted_atlas_transform

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} {r n : ℕ}

omit [W.IsDense] in
private theorem local_mean_bounded {γ : ℝ → ℝ≥0} (hγ : measurable_bounded_on_fundamental_interval p γ) : measurable_bounded_on_fundamental_interval p (com_125.mat_100 p γ) := by
  have h_loc_18809 : MeasurableSet (ima_100 p) :=
    (measurable_indicator_const_iff (1 : ℝ≥0)).1 (inseparable_residue_comparison (p := p)).1.1
  obtain ⟨B, hB⟩ := hγ.2
  refine ⟨hγ.1.indicator h_loc_18809, ⟨B, ?_⟩⟩
  rintro _ ⟨μ, hμ, rfl⟩
  exact (Set.indicator_le_self _ _ μ).trans (hB ⟨μ, hμ, rfl⟩)

omit [W.IsDense] in
private theorem finset_sum_mem_cone {𝒦 : Set W.M.F} (h : AdditivePairingCone 𝒦) {σ : Type} (s : Finset σ) (u : σ → W.M.F)
    (hu : ∀ i ∈ s, u i ∈ 𝒦) : prime_power_fiber_scaling_finset_sum s u ∈ 𝒦 := by
  unfold prime_power_fiber_scaling_finset_sum
  have hl : ∀ i ∈ s.toList, u i ∈ 𝒦 := fun i hi => hu i (Finset.mem_toList.mp hi)
  generalize s.toList = l at hl ⊢
  induction l with
  | nil => exact h.zero
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons]
    exact h.box _ (hl a (by simp)) _ (ih fun i hi => hl i (by simp [hi]))

private theorem exists_indicator_cone {Γ σ : Type} [Fintype Γ] [Fintype σ] [DecidableEq σ] {X : characteristic_locus → Γ}
    (hX : siegel_uniformization_1 X) (T : Γ ≃ (σ → ZMod p)) :
    ∃ 𝒦 : Set W.M.F, AdditivePairingCone 𝒦 ∧ (∀ γ α, measurable_bounded_on_fundamental_interval p γ → D.indicator_transform_at_six γ (fun ω => T (X ω) α) ∈ 𝒦) ∧
      ∀ x ∈ 𝒦, mem_polar_cone_1 x ∧ bou_100 X x := by
  have hU : siegel_uniformization_1 fun ω => T (X ω) := FiniteMeasureModels.siegel_uniformization_comp_equiv hX T
  obtain ⟨𝒦, exists_chain_preimage, h_loc_19966, hfix, -⟩ := D.flat (E := fun α ω => T (X ω) α) hU
  refine ⟨𝒦, exists_chain_preimage, fun γ α hγ => h_loc_19966 γ α hγ, fun x hx => ⟨(hfix x hx).1, (hfix x hx).2.mono ?_⟩⟩
  intro ω ω' h
  funext α
  show T (X ω) α = T (X ω') α
  rw [h]

private theorem lift_neg_lift {R : Type*} [CommRing R] (s : R) (y : Fin (r + 1) → R) : exists_unique_power_series_lift (-s) (exists_unique_power_series_lift s y) = y := by
  unfold exists_unique_power_series_lift
  rw [Matrix.mulVec_mulVec, matrix_family_mul, neg_add_cancel, matrix_factor_zero, Matrix.one_mulVec]

private theorem lift_neg_cancel {R : Type*} [CommRing R] (s : R) (y : Fin (r + 1) → R) : exists_unique_power_series_lift s (exists_unique_power_series_lift (-s) y) = y := by
  simpa using lift_neg_lift (-s) y

private def residue_shift_equiv_1 {R : Type*} [CommRing R] (r : ℕ) (s : R) : (Fin (r + 1) → R) ≃ (Fin (r + 1) → R) where
  toFun y := exists_unique_power_series_lift s y
  invFun y := exists_unique_power_series_lift (-s) y
  left_inv y := lift_neg_lift s y
  right_inv y := lift_neg_cancel s y

private def residue_array_equiv (r n : ℕ) (s : ZMod p) :
    (Fin (r + 1) × Fin n → ZMod p) ≃ (Fin (r + 1) × Fin n → ZMod p) where
  toFun x a := exists_unique_power_series_lift s (fun α => x (α, a.2)) a.1
  invFun x a := exists_unique_power_series_lift (-s) (fun α => x (α, a.2)) a.1
  left_inv x := by
    funext a
    exact congrFun (lift_neg_lift s fun α => x (α, a.2)) a.1
  right_inv x := by
    funext a
    exact congrFun (lift_neg_cancel s fun α => x (α, a.2)) a.1

theorem exists_marked_fiber_set {Z : characteristic_locus → Fin (r + 1) → ZMod (p ^ n)} (int_109 : siegel_uniformization_1 Z) (w : marked_geometric_fiber) :
    ∃ 𝒦 : Set W.M.F, AdditivePairingCone 𝒦 ∧
      (∀ γ : Fin (r + 1) → ℝ → ℝ≥0, (∀ i, measurable_bounded_on_fundamental_interval p (γ i)) → ∀ j < n, marked_fiber_transform D γ (residue_digit_family_1 Z j) w ∈ 𝒦) ∧
      ∀ x ∈ 𝒦, mem_polar_cone_1 x ∧ bou_100 Z x := by
  have hG : siegel_uniformization_1 fun ω (a : Fin (r + 1) × Fin n) => admissible_ray_of_local_bounds p a.2 (Z ω a.1) :=
    Ari_102.PrimeLocalAnalysis.siegel_uniformization_digits (E := fun α ω => Z ω α) int_109
  have h_loc_24996 : observable_relation (fun ω (a : Fin (r + 1) × Fin n) => admissible_ray_of_local_bounds p a.2 (Z ω a.1)) Z := by
    intro ω ω' h
    funext a
    show admissible_ray_of_local_bounds p a.2 (Z ω a.1) = admissible_ray_of_local_bounds p a.2 (Z ω' a.1)
    rw [h]
  cases w with
  | none =>
    obtain ⟨𝒦, exists_chain_preimage, h_loc_19966, hfix⟩ := exists_indicator_cone (D := D) hG (Equiv.refl _)
    refine ⟨𝒦, exists_chain_preimage, fun γ hγ j hj => ?_, fun x hx => ⟨(hfix x hx).1, (hfix x hx).2.mono h_loc_24996⟩⟩
    exact finset_sum_mem_cone exists_chain_preimage _ _ fun i _ => h_loc_19966 _ (i, ⟨j, hj⟩) (local_mean_bounded (hγ _))
  | some u =>
    obtain ⟨𝒦, exists_chain_preimage, h_loc_19966, hfix⟩ := exists_indicator_cone (D := D) hG (residue_array_equiv r n (u : ZMod p))
    refine ⟨𝒦, exists_chain_preimage, fun γ hγ j hj => ?_, fun x hx => ⟨(hfix x hx).1, (hfix x hx).2.mono h_loc_24996⟩⟩
    exact finset_sum_mem_cone exists_chain_preimage _ _ fun i _ => h_loc_19966 _ (i, ⟨j, hj⟩) (local_mean_bounded (hγ _))

theorem marked_fiber_transform_bounded {e : characteristic_locus → Fin (r + 1) → ZMod p} (he : siegel_uniformization_1 e) {γ : Fin (r + 1) → ℝ → ℝ≥0}
    (hγ : ∀ i, measurable_bounded_on_fundamental_interval p (γ i)) (w : marked_geometric_fiber) : mem_polar_cone_1 (marked_fiber_transform D γ e w) ∧ bou_100 e (marked_fiber_transform D γ e w) := by
  cases w with
  | none =>
    obtain ⟨𝒦, exists_chain_preimage, h_loc_19966, hfix⟩ := exists_indicator_cone (D := D) he (Equiv.refl _)
    exact hfix _ (finset_sum_mem_cone exists_chain_preimage _ _ fun i _ => h_loc_19966 _ i (local_mean_bounded (hγ _)))
  | some u =>
    obtain ⟨𝒦, exists_chain_preimage, h_loc_19966, hfix⟩ := exists_indicator_cone (D := D) he (residue_shift_equiv_1 r (u : ZMod p))
    exact hfix _ (finset_sum_mem_cone exists_chain_preimage _ _ fun i _ => h_loc_19966 _ i (local_mean_bounded (hγ _)))

end ExtendedRiemannHypothesis_1.PrimeMeasureTheory.ResidueAverages
