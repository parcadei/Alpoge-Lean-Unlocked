module

public import P.SmallRangeSequence_M22798
public import P.ExistsUniformAffineRelationBound_M42479
public import P.PrimePowerLiftConditionReindex_M74183
public import P.ObservableRelationPrimePowerZeroOne_M72875

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.ArithmeticFamilyChoice
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125 com_125.Field com_125.Field.Quantitative_1

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem uniform_coordinate_extension_bound (w : FlatUltrafilterModel L) {κ : Type} [Fintype κ] [DecidableEq κ] {q q' N : ℕ} [NeZero q] [NeZero q']
    [NeZero (N * (q / N))] (h_loc_21562 : N ≤ q) (X : characteristic_locus → mem_of_coordinate_extension w.D q') (h_loc_24608 : κ → characteristic_locus → mem_of_coordinate_extension w.D q)
    (hU : siegel_uniformization_1 (exi_114 X fun o k => h_loc_24608 k o)) :
    ∃ h_arg_13168 : κ → characteristic_locus → mem_of_coordinate_extension w.D (N * (q / N)), siegel_uniformization_1 (exi_114 X fun o k => h_arg_13168 k o) ∧
      thi_100 (fun o => ∃ k j, ((h_arg_13168 k o j).val : ℕ) ≠ (h_loc_24608 k o j).val) ≤
        Fintype.card κ * Fintype.card w.D * (N : ℝ) / q := by
  classical
  have lie_103 : N ≠ 0 := fun h => NeZero.ne (N * (q / N)) (by simp [h])
  have tangent_size_one_of_height_axioms : N * (q / N) ≤ q := Nat.mul_div_le q N
  obtain ⟨Θ, hΘ, eva_108, f, hf⟩ := EquivariantArithmeticFamily.coordinate_residue_estimate (D := κ × w.D) tangent_size_one_of_height_axioms
  let Y : characteristic_locus → mem_of_coordinate_extension (κ × w.D) q := fun o p => h_loc_24608 p.1 o p.2
  let ScaledDerivationConditions : characteristic_locus → mem_of_coordinate_extension w.D q' × mem_of_coordinate_extension (κ × w.D) q := fun o => (X o, Y o)
  have h_diff : siegel_uniformization_1 ScaledDerivationConditions :=
    FiniteMeasureModels.siegel_uniformization_comp_equiv hU (Equiv.prodCongr (Equiv.refl _) (Equiv.curry κ w.D (ZMod q)).symm)
  obtain ⟨W, hW, h_integrable_60⟩ := EquivariantArithmeticFamily.exists_independent_uniformization (σ := Unit) (fun _ => ScaledDerivationConditions) (fun _ => h_diff.1) Θ
  have hE : siegel_uniformization_1 (fun o (_ : Unit) => ScaledDerivationConditions o) :=
    FiniteMeasureModels.siegel_uniformization_comp_equiv h_diff (Equiv.funUnique Unit (mem_of_coordinate_extension w.D q' × mem_of_coordinate_extension (κ × w.D) q)).symm
  have h_loc_14366 := Ari_102.PrimeLocalAnalysis.ModularMeasure_3.uniformization_of_pair_transform hE hW h_integrable_60
  let e2 : (Unit → mem_of_coordinate_extension w.D q' × mem_of_coordinate_extension (κ × w.D) q) × Θ ≃ (mem_of_coordinate_extension (κ × w.D) q × Θ) × mem_of_coordinate_extension w.D q' :=
    { toFun := fun a => (((a.1 ()).2, a.2), (a.1 ()).1)
      invFun := fun b => (fun _ => (b.2, b.1.1), b.1.2)
      left_inv := fun a => Prod.ext (funext fun u => by cases u; rfl) rfl
      right_inv := fun b => rfl }
  have hYW : siegel_uniformization_1 (exi_114 (exi_114 Y W) X) := FiniteMeasureModels.siegel_uniformization_comp_equiv h_loc_14366 e2
  obtain ⟨hu, hpr⟩ := hf Y W X hYW
  refine ⟨fun k o j => f (Y o) (W o) (k, j), ?_, ?_⟩
  · exact FiniteMeasureModels.siegel_uniformization_comp_equiv hu ((Equiv.prodComm _ _).trans
      (Equiv.prodCongr (Equiv.refl _) (Equiv.curry κ w.D (ZMod (N * (q / N))))))
  · have exi_115 : (fun o => ∃ k j, ((f (Y o) (W o) (k, j)).val : ℕ) ≠ (h_loc_24608 k o j).val) =
        (fun o => ∃ p : κ × w.D, (f (Y o) (W o) p).val ≠ (Y o p).val) := by
      funext o
      exact propext ⟨fun ⟨k, j, h⟩ => ⟨(k, j), h⟩, fun ⟨p, h⟩ => ⟨p.1, p.2, h⟩⟩
    rw [exi_115]
    refine hpr.trans ?_
    rw [Fintype.card_prod]
    have h_mem_1226 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
    have orbit_height : (q : ℝ) - (N : ℝ) * ((q / N : ℕ) : ℝ) ≤ N := by
      have h1 : q % N + N * (q / N) = q := Nat.mod_add_div q N
      have h2 : q % N < N := Nat.mod_lt q (Nat.pos_of_ne_zero lie_103)
      have h3 : ((q % N : ℕ) : ℝ) + (N : ℝ) * ((q / N : ℕ) : ℝ) = q := by exact_mod_cast h1
      have h4 : ((q % N : ℕ) : ℝ) ≤ N := by exact_mod_cast h2.le
      linarith
    push_cast
    refine div_le_div_of_nonneg_right ?_ h_mem_1226.le
    exact mul_le_mul_of_nonneg_left orbit_height (by positivity)

end ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.ArithmeticFamilyChoice
