module

public import P.SquareCornerBounds_M67794

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace ExtendedRiemannHypothesis_1.DiscreteScaleBounds.MatrixMeasure_9

open com_125 com_125.Field com_125.Field.Quantitative_1 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def residue_coordinate_map (w : FlatUltrafilterModel L) {κ : Type} {r : ℕ} (q₂ m q₃ : ℕ) (v : ℤ) (Z : κ × Fin (r + 1) → characteristic_locus → mem_of_coordinate_extension w.D q₂)
    (U : κ × Fin (r + 1) → characteristic_locus → mem_of_coordinate_extension w.D m) : κ × Fin (r + 1) × w.D → characteristic_locus → ZMod q₃ :=
  fun ν o => PrimeMeasureTheory.exists_unique_power_series_lift (v : ZMod q₃)
    (fun l => ((((Z (ν.1, l) o ν.2.2).val + q₂ * (U (ν.1, l) o ν.2.2).val : ℕ)) : ZMod q₃)) ν.2.1

theorem coordinate_extension_vector_estimate (w : FlatUltrafilterModel L) {κ : Type} [Fintype κ] [DecidableEq κ] {r : ℕ} {q₂ m q₃ : ℕ} [NeZero q₂]
    [NeZero m] [NeZero q₃] (h_ne_zero_406 : q₃ = q₂ * m) (v : ℤ) (Z : κ × Fin (r + 1) → characteristic_locus → mem_of_coordinate_extension w.D q₂)
    (U : κ × Fin (r + 1) → characteristic_locus → mem_of_coordinate_extension w.D m) (hZU : siegel_uniformization_1 (exi_114 (fun o ν => Z ν o) fun o ν => U ν o)) :
    siegel_uniformization_1 fun o ν => residue_coordinate_map w q₂ m q₃ v Z U ν o := by
  classical
  subst h_ne_zero_406
  have rat_norm_inv_two_le_one : 0 < q₂ := Nat.pos_of_ne_zero (NeZero.ne q₂)
  have h_loc_10909 : Function.Injective fun norm_bound_operator_action : ZMod q₂ × ZMod m =>
      (((norm_bound_operator_action.1.val + q₂ * norm_bound_operator_action.2.val : ℕ)) : ZMod (q₂ * m)) := by
    rintro ⟨a, b⟩ ⟨a', b'⟩ h
    simp only at h
    have ha := ZMod.val_lt a
    have hb := ZMod.val_lt b
    have ha' := ZMod.val_lt a'
    have hb' := ZMod.val_lt b'
    have hlt : a.val + q₂ * b.val < q₂ * m := by nlinarith
    have hlt' : a'.val + q₂ * b'.val < q₂ * m := by nlinarith
    have h2 := congrArg ZMod.val h
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hlt'] at h2
    have e1 : a.val = a'.val := by
      have h3 := congrArg (· % q₂) h2
      simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt ha'] at h3
      exact h3
    have e2 : b.val = b'.val := by
      rw [e1] at h2
      exact Nat.eq_of_mul_eq_mul_left rat_norm_inv_two_le_one (Nat.add_left_cancel h2)
    exact Prod.ext (ZMod.val_injective _ e1) (ZMod.val_injective _ e2)
  have h_loc_8952 : Function.Injective (PrimeMeasureTheory.exists_unique_power_series_lift (r := r) ((v : ℤ) : ZMod (q₂ * m))) := by
    have dif_105 : (PrimeMeasureTheory.scalar_step_matrix r ((v : ℤ) : ZMod (q₂ * m))).det = 1 := by
      rw [Matrix.det_of_upperTriangular]
      · simp [PrimeMeasureTheory.scalar_step_matrix]
      · intro i j hij
        simp [PrimeMeasureTheory.scalar_step_matrix, Nat.choose_eq_zero_of_lt (show (j : ℕ) < i from hij)]
    intro x y hxy
    unfold PrimeMeasureTheory.exists_unique_power_series_lift at hxy
    have hinv : (PrimeMeasureTheory.scalar_step_matrix r ((v : ℤ) : ZMod (q₂ * m)))⁻¹ * PrimeMeasureTheory.scalar_step_matrix r ((v : ℤ) : ZMod (q₂ * m)) = 1 :=
      Matrix.nonsing_inv_mul _ (by rw [dif_105]; exact isUnit_one)
    calc x = ((PrimeMeasureTheory.scalar_step_matrix r ((v : ℤ) : ZMod (q₂ * m)))⁻¹ * PrimeMeasureTheory.scalar_step_matrix r ((v : ℤ) : ZMod (q₂ * m))).mulVec x := by
          rw [hinv, Matrix.one_mulVec]
      _ = ((PrimeMeasureTheory.scalar_step_matrix r ((v : ℤ) : ZMod (q₂ * m)))⁻¹ * PrimeMeasureTheory.scalar_step_matrix r ((v : ℤ) : ZMod (q₂ * m))).mulVec y := by
          rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hxy]
      _ = y := by rw [hinv, Matrix.one_mulVec]
  let Φ : ((κ × Fin (r + 1) → mem_of_coordinate_extension w.D q₂) × (κ × Fin (r + 1) → mem_of_coordinate_extension w.D m)) →
      (κ × Fin (r + 1) × w.D → ZMod (q₂ * m)) := fun graded_coordinate_value ν =>
    PrimeMeasureTheory.exists_unique_power_series_lift ((v : ℤ) : ZMod (q₂ * m))
      (fun l => (((graded_coordinate_value.1 (ν.1, l) ν.2.2).val + q₂ * (graded_coordinate_value.2 (ν.1, l) ν.2.2).val : ℕ) : ZMod (q₂ * m))) ν.2.1
  have hΦ : Function.Injective Φ := by
    rintro ⟨z, u⟩ ⟨z', u'⟩ h
    have key : ∀ β ι l, z (β, l) ι = z' (β, l) ι ∧ u (β, l) ι = u' (β, l) ι := by
      intro β ι l
      have h1 := h_loc_8952 (a₁ := fun l => (((z (β, l) ι).val + q₂ * (u (β, l) ι).val : ℕ) : ZMod (q₂ * m)))
        (a₂ := fun l => (((z' (β, l) ι).val + q₂ * (u' (β, l) ι).val : ℕ) : ZMod (q₂ * m)))
        (funext fun i => congrFun h (β, i, ι))
      have h2 := h_loc_10909 (a₁ := (z (β, l) ι, u (β, l) ι)) (a₂ := (z' (β, l) ι, u' (β, l) ι)) (congrFun h1 l)
      exact ⟨(Prod.ext_iff.mp h2).1, (Prod.ext_iff.mp h2).2⟩
    simp only [Prod.mk.injEq]
    exact ⟨funext fun ν => funext fun ι => (key ν.1 ι ν.2).1, funext fun ν => funext fun ι => (key ν.1 ι ν.2).2⟩
  have hcard : Fintype.card ((κ × Fin (r + 1) → mem_of_coordinate_extension w.D q₂) × (κ × Fin (r + 1) → mem_of_coordinate_extension w.D m)) =
      Fintype.card (κ × Fin (r + 1) × w.D → ZMod (q₂ * m)) := by
    simp only [Fintype.card_prod, Fintype.card_pi, Finset.prod_const, Finset.card_univ, ZMod.card,
      Fintype.card_fin]
    rw [← pow_mul, ← pow_mul, ← mul_pow]
    ring
  have hbij := (Fintype.bijective_iff_injective_and_card Φ).mpr ⟨hΦ, hcard⟩
  have h := FiniteMeasureModels.siegel_uniformization_comp_equiv hZU (Equiv.ofBijective Φ hbij)
  exact ⟨h.1, fun c => (h.2 c).trans (by congr!)⟩

end ExtendedRiemannHypothesis_1.DiscreteScaleBounds.MatrixMeasure_9
