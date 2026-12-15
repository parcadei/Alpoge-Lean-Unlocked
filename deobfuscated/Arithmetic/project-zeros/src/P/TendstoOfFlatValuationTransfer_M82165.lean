module
public import P.BasisCoordinatesMod_M45971

@[expose] public section

noncomputable section
open scoped NumberField
namespace com_125.Field.Quantitative_1
open Ari_102 Ari_102.PrimeLocalAnalysis com_125.Field

namespace FieldDensity

def tendsto_of_flat_valuation_transfer {M : ℕ} (M₀ : ℕ) (p : ZMod M × ZMod M₀) : ZMod M₀ :=
  if p.1.val < M₀ then (p.1.val : ZMod M₀) else p.2

def map {D : Type} {M : ℕ} (M₀ : ℕ) (p : mem_of_coordinate_extension D M × mem_of_coordinate_extension D M₀) : mem_of_coordinate_extension D M₀ :=
  fun j => tendsto_of_flat_valuation_transfer M₀ (p.1 j, p.2 j)

def ideal_norm_fiber_equiv {M M₀ : ℕ} [NeZero M] [NeZero M₀] (h : M₀ ≤ M) (c : ZMod M₀) :
    {p : ZMod M × ZMod M₀ // tendsto_of_flat_valuation_transfer M₀ p = c} ≃ ZMod M where
  toFun p := if p.1.1.val < M₀ then (p.1.2.val : ZMod M) else p.1.1
  invFun z := if hz : z.val < M₀ then
      ⟨((c.val : ZMod M), (z.val : ZMod M₀)), by
        have hc : (c.val : ZMod M).val = c.val := ZMod.val_cast_of_lt ((ZMod.val_lt c).trans_le h)
        simp only [tendsto_of_flat_valuation_transfer, hc, ZMod.val_lt c, if_true, ZMod.natCast_zmod_val]⟩
    else ⟨(z, c), by simp only [tendsto_of_flat_valuation_transfer, hz, if_false]⟩
  left_inv p := by
    rcases p with ⟨⟨x, y⟩, hp⟩
    simp only [tendsto_of_flat_valuation_transfer] at hp
    by_cases hx : x.val < M₀
    · rw [if_pos hx] at hp
      have hy : (y.val : ZMod M).val = y.val := ZMod.val_cast_of_lt ((ZMod.val_lt y).trans_le h)
      have hcx : c.val = x.val := by rw [← hp, ZMod.val_cast_of_lt hx]
      simp only [hx, if_true, hy, ZMod.val_lt y, dif_pos, hcx, ZMod.natCast_zmod_val]
    · rw [if_neg hx] at hp
      simp only [hx, if_false, dif_neg, not_false_eq_true, hp]
  right_inv z := by
    by_cases hz : z.val < M₀
    · have hc : (c.val : ZMod M).val = c.val := ZMod.val_cast_of_lt ((ZMod.val_lt c).trans_le h)
      have hz' : ((z.val : ZMod M₀)).val = z.val := ZMod.val_cast_of_lt hz
      simp only [hz, dif_pos, hc, ZMod.val_lt c, if_true, hz', ZMod.natCast_zmod_val]
    · simp only [hz, dif_neg, not_false_eq_true, if_false]

def residue_fiber_pi_equiv {D : Type} {M M₀ : ℕ} (c : mem_of_coordinate_extension D M₀) :
    {p : mem_of_coordinate_extension D M × mem_of_coordinate_extension D M₀ // map M₀ p = c} ≃ ∀ j, {p : ZMod M × ZMod M₀ // tendsto_of_flat_valuation_transfer M₀ p = c j} where
  toFun p j := ⟨(p.1.1 j, p.1.2 j), congrFun p.2 j⟩
  invFun f := ⟨(fun j => (f j).1.1, fun j => (f j).1.2), funext fun j => (f j).2⟩
  left_inv p := rfl
  right_inv f := rfl

theorem padic_coefficient_condition_map {D : Type} [Fintype D] [DecidableEq D] {M M₀ : ℕ} [NeZero M] [NeZero M₀] (h : M₀ ≤ M) :
    padic_coefficient_condition (map (D := D) (M := M) M₀) := by
  classical
  intro c
  rw [Nat.card_eq_fintype_card, Fintype.card_congr (residue_fiber_pi_equiv c), Fintype.card_pi,
    Finset.prod_congr rfl fun j _ => Fintype.card_congr (ideal_norm_fiber_equiv h (c j))]
  simp [Fintype.card_prod, Fintype.card_fun, ZMod.card, Finset.prod_const]

theorem card_zmod_val_ge {M M₀ : ℕ} [NeZero M] (h : M₀ ≤ M) :
    (Finset.univ.filter fun z : ZMod M => M₀ ≤ z.val).card = M - M₀ := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne M)
  have h1 : (Finset.univ.filter fun z : Fin (n + 1) => (z : ℕ) < M₀).card = M₀ := by
    rw [Fin.card_filter_val_lt]
    omega
  have h2 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (n + 1))))
    (fun z : Fin (n + 1) => (z : ℕ) < M₀)
  simp only [Finset.card_univ, Fintype.card_fin, not_lt] at h2
  show (Finset.univ.filter fun z : Fin (n + 1) => M₀ ≤ (z : ℕ)).card = _
  omega

theorem card_filter_val_ge {M M₀ : ℕ} [NeZero M] (h : M₀ ≤ M) [DecidablePred fun z : ZMod M => M₀ ≤ z.val] :
    (Finset.univ.filter fun z : ZMod M => M₀ ≤ z.val).card = M - M₀ := by
  convert card_zmod_val_ge h

end FieldDensity

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]

theorem coordinate_lift_disagreement (b : Module.Basis D ℤ (𝓞 L)) {M M₀ : ℕ} [NeZero M] [NeZero M₀] (h : M₀ ≤ M) (X : characteristic_locus → mem_of_coordinate_extension D M)
    (hX : siegel_uniformization_1 X) :
    ∃ X' : characteristic_locus → mem_of_coordinate_extension D M₀, siegel_uniformization_1 X' ∧
      thi_100 (fun o => exists_uniform_adjoint_residual_bound b (X o) ≠ exists_uniform_adjoint_residual_bound b (X' o)) ≤ (Fintype.card D : ℝ) * ((M : ℝ) - M₀) / M := by
  classical
  obtain ⟨Y, hY, hYX⟩ := Ari_102.PrimeLocalAnalysis.exists_independent_subset_rank_bound (mem_of_coordinate_extension D M₀) hX.1
  have hP : siegel_uniformization_1 (exi_114 X Y) := Ari_102.PrimeLocalAnalysis.uniform_pair_iff.2 ⟨hX, hY, hYX.symm⟩
  have hU : siegel_uniformization_1 (fun o => FieldDensity.map M₀ (X o, Y o)) := siegel_uniformization_1.comp hP (FieldDensity.padic_coefficient_condition_map h)
  refine ⟨fun o => FieldDensity.map M₀ (X o, Y o), hU, ?_⟩
  have hsub : ∀ o, exists_uniform_adjoint_residual_bound b (X o) ≠ exists_uniform_adjoint_residual_bound b (FieldDensity.map M₀ (X o, Y o)) → ∃ j ∈ (Finset.univ : Finset D),
      M₀ ≤ (X o j).val := by
    intro o eva_108
    by_contra szp_100
    push_neg at szp_100
    apply eva_108
    unfold com_125.Field.exists_uniform_adjoint_residual_bound
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj := szp_100 j (Finset.mem_univ j)
    simp only [FieldDensity.map, FieldDensity.tendsto_of_flat_valuation_transfer, if_pos hj, ZMod.val_cast_of_lt hj]
  have h_loc_18213 : ∀ j, thi_100 (fun o => M₀ ≤ (X o j).val) = ((M : ℝ) - M₀) / M := by
    intro j
    have h_loc_10274 : siegel_uniformization_1 (fun o => X o j) :=
      siegel_uniformization_1.comp hX (prime_condition_of_surjective (Pi.evalAddMonoidHom (fun _ : D => ZMod M) j) fun z => ⟨fun _ => z, rfl⟩)
    rw [Ari_102.PrimeLocalAnalysis.ResidueSums.event_measure_eq_average h_loc_10274 (fun z : ZMod M => M₀ ≤ z.val), Finset.expect_eq_sum_div_card]
    simp only [Finset.card_univ, ZMod.card]
    congr 1
    have hs : (∑ i : ZMod M, if M₀ ≤ i.val then (1 : ℝ) else 0) = (M : ℝ) - M₀ := by
      rw [Finset.sum_boole, FieldDensity.card_filter_val_ge h, Nat.cast_sub h]
    convert hs
  calc thi_100 (fun o => exists_uniform_adjoint_residual_bound b (X o) ≠ exists_uniform_adjoint_residual_bound b (FieldDensity.map M₀ (X o, Y o)))
      ≤ thi_100 (fun o => ∃ j ∈ (Finset.univ : Finset D), M₀ ≤ (X o j).val) := Ari_102.PrimeLocalAnalysis.ResidueSums.event_functional_mono hsub
    _ ≤ ∑ j ∈ (Finset.univ : Finset D), thi_100 (fun o => M₀ ≤ (X o j).val) := by
        unfold Ari_102.PrimeLocalAnalysis.thi_100
        have h_loc_4613 : {ω : characteristic_locus | ∃ j ∈ (Finset.univ : Finset D), M₀ ≤ (X ω j).val} =
            ⋃ j ∈ (Finset.univ : Finset D), {ω | M₀ ≤ (X ω j).val} := by
          ext ω
          simp
        rw [h_loc_4613]
        exact MeasureTheory.measureReal_biUnion_finset_le _ _
    _ = (Fintype.card D : ℝ) * ((M : ℝ) - M₀) / M := by
        simp only [h_loc_18213, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

end com_125.Field.Quantitative_1
