module

public import P.UltrascaleParameterBounds_M71440
public import P.ResidueDerivationData_M92805
public import P.UltrascalePowerBounds_M06661
public import P.GaloisFieldMeasure_M55327
public import P.NumberFieldApproximationData_M04769
public import P.CubicSplittingHeightData_M71756
public import P.SquareCornerBoundsMap_M16091
public import P.InverseScaleErrorBounds_M05341

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.ResidueWeights_2.FiniteResidueChoice

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility ExtendedRiemannHypothesis_1.matrix_sequence_bound_1

abbrev residue_tuple_type (σ : Type) (q q₂ q₁ q₁' q₃ : ℕ) : Type :=
  ((Box fun _ : σ => q) × (Box fun _ : σ => q₂)) ×
    ((Box fun _ : σ => q₁) × (Box fun _ : σ => q₁')) × (Box fun _ : σ => q₃)

theorem val_add_nat_of_lt {n m : ℕ} (x : ZMod n) (hm : m < n) (h : x.val + m < n) :
    (x + (m : ZMod n)).val = x.val + m := by
  have hc : ((m : ZMod n)).val = m := ZMod.val_cast_of_lt hm
  rw [ZMod.val_add_of_lt (by rw [hc]; exact h), hc]

theorem residue_shift_ne {σ : Type} {q q₂ q₁ q₁' q₃ : ℕ} [NeZero q] [NeZero q₂] [NeZero q₁] [NeZero q₁'] [NeZero q₃]
    (h : q₃ ≤ q₁') (p : residue_tuple_type σ q q₂ q₁ q₁' q₃)
    (hp : prime_power_residue_family_condition.residue_box_pair_transform (split_box_pair p.1 p.2.2) p.2.1 ≠ prime_power_residue_family_condition.residue_box_pair_transform p.1 (p.2.1.1, combine_residue_families_1 p.2.1.2 p.2.2)) :
    ∃ α, q₁' ≤ (p.2.1.2 α).val + (p.2.2 α).val := by
  obtain ⟨⟨a₁, a₂⟩, ⟨d₁, d₂⟩, c⟩ := p
  by_contra eva_108
  push_neg at eva_108
  apply hp
  refine Prod.ext rfl (funext fun α => ?_)
  have h_loc_20484 : (c α).val < q₁' := lt_of_lt_of_le (ZMod.val_lt (c α : ZMod q₃)) h
  have key : ((d₂ α : ZMod q₁') + (((c α).val : ℕ) : ZMod q₁')).val = (d₂ α).val + (c α).val :=
    val_add_nat_of_lt (d₂ α : ZMod q₁') h_loc_20484 (eva_108 α)
  simp only [prime_power_residue_family_condition.residue_box_pair_transform, split_box_pair, combine_residue_families_1] at key ⊢
  rw [key, Nat.cast_add]
  ring

def coordinate_residue_set {σ : Type} [Fintype σ] [DecidableEq σ] (q q₂ q₁ q₁' q₃ : ℕ) [NeZero q] [NeZero q₂] [NeZero q₁] [NeZero q₁'] [NeZero q₃]
    (α : σ) : Finset (residue_tuple_type σ q q₂ q₁ q₁' q₃) :=
  Finset.univ.filter fun p => q₁' ≤ (p.2.1.2 α).val + (p.2.2 α).val

theorem card_bad_coordinates_mul_le {σ : Type} [Fintype σ] [DecidableEq σ] {q q₂ q₁ q₁' q₃ : ℕ} [NeZero q] [NeZero q₂]
    [NeZero q₁] [NeZero q₁'] [NeZero q₃] (α : σ) :
    (coordinate_residue_set q q₂ q₁ q₁' q₃ α).card * q₁' ≤ Fintype.card (residue_tuple_type σ q q₂ q₁ q₁' q₃) * q₃ := by
  let f : residue_tuple_type σ q q₂ q₁ q₁' q₃ × ZMod q₁' → residue_tuple_type σ q q₂ q₁ q₁' q₃ × ℕ := fun x =>
    ((x.1.1, (x.1.2.1.1, Function.update x.1.2.1.2 α ((x.1.2.1.2 α : ZMod q₁') + x.2)), x.1.2.2),
      (x.1.2.1.2 α : ZMod q₁').val + (x.1.2.2 α : ZMod q₃).val - q₁')
  have hle := Finset.card_le_card_of_injOn
    (s := coordinate_residue_set q q₂ q₁ q₁' q₃ α ×ˢ (Finset.univ : Finset (ZMod q₁')))
    (t := (Finset.univ : Finset (residue_tuple_type σ q q₂ q₁ q₁' q₃)) ×ˢ Finset.range q₃) f ?_ ?_
  · simp only [Finset.card_product, Finset.card_univ, ZMod.card, Finset.card_range] at hle
    exact hle
  · intro x hx
    obtain ⟨⟨⟨a₁, a₂⟩, ⟨d₁, d₂⟩, c⟩, k⟩ := x
    have hx' : q₁' ≤ (d₂ α : ZMod q₁').val + (c α : ZMod q₃).val := by
      simpa [coordinate_residue_set] using hx
    have h1 : (d₂ α : ZMod q₁').val < q₁' := ZMod.val_lt _
    have h2 : (c α : ZMod q₃).val < q₃ := ZMod.val_lt _
    have h3 : (d₂ α : ZMod q₁').val + (c α : ZMod q₃).val - q₁' < q₃ := by omega
    simpa [f] using h3
  · intro x hx y hy hxy
    obtain ⟨⟨⟨a₁, a₂⟩, ⟨d₁, d₂⟩, c⟩, k⟩ := x
    obtain ⟨⟨⟨a₁', a₂'⟩, ⟨d₁', d₂'⟩, c'⟩, k'⟩ := y
    have hx' : q₁' ≤ (d₂ α : ZMod q₁').val + (c α : ZMod q₃).val := by
      simpa [coordinate_residue_set] using hx
    have hy' : q₁' ≤ (d₂' α : ZMod q₁').val + (c' α : ZMod q₃).val := by
      simpa [coordinate_residue_set] using hy
    simp only [f, Prod.mk.injEq] at hxy
    obtain ⟨⟨⟨rfl, rfl⟩, ⟨rfl, hu⟩, rfl⟩, hn⟩ := hxy
    have hn' : (d₂ α : ZMod q₁').val + (c α : ZMod q₃).val - q₁' =
        (d₂' α : ZMod q₁').val + (c α : ZMod q₃).val - q₁' := hn
    have wed_100 : (d₂ α : ZMod q₁') = d₂' α := ZMod.val_injective _ (by omega)
    have hk : k = k' := by
      have hα := congrFun hu α
      simp only [Function.update_self] at hα
      rw [wed_100] at hα
      exact add_left_cancel hα
    have hd : d₂ = d₂' := by
      funext β
      by_cases hβ : β = α
      · subst hβ
        exact wed_100
      · have hβ' := congrFun hu β
        simp only [Function.update_of_ne hβ] at hβ'
        exact hβ'
    subst hd hk
    rfl

theorem residue_shift_assoc_exception_card {σ : Type} [Fintype σ] [DecidableEq σ] (q q₂ q₁ q₁' q₃ : ℕ) [NeZero q] [NeZero q₂] [NeZero q₁]
    [NeZero q₁'] [NeZero q₃] (h : q₃ ≤ q₁') :
    ((Finset.univ.filter fun p : ((Box fun _ : σ => q) × (Box fun _ : σ => q₂)) ×
        ((Box fun _ : σ => q₁) × (Box fun _ : σ => q₁')) × (Box fun _ : σ => q₃) =>
        prime_power_residue_family_condition.residue_box_pair_transform (split_box_pair p.1 p.2.2) p.2.1 ≠ prime_power_residue_family_condition.residue_box_pair_transform p.1 (p.2.1.1, combine_residue_families_1 p.2.1.2 p.2.2)).card : ℝ) ≤
      ((Fintype.card σ : ℝ) * q₃ / q₁') *
        (Fintype.card ((Box fun _ : σ => q) × (Box fun _ : σ => q₂)) *
          Fintype.card ((Box fun _ : σ => q₁) × (Box fun _ : σ => q₁')) * Fintype.card (Box fun _ : σ => q₃)) := by
  have hq : (0 : ℝ) < q₁' := Nat.cast_pos.mpr (NeZero.pos q₁')
  refine le_trans (Nat.cast_le.mpr (Finset.card_le_card
    (t := Finset.univ.biUnion fun α : σ => coordinate_residue_set q q₂ q₁ q₁' q₃ α) ?_)) ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    obtain ⟨α, hα⟩ := residue_shift_ne h p hp
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, coordinate_residue_set, Finset.mem_filter]
    exact ⟨α, hα⟩
  refine le_trans (Nat.cast_le.mpr Finset.card_biUnion_le) ?_
  have hα : ∀ α : σ, ((coordinate_residue_set q q₂ q₁ q₁' q₃ α).card : ℝ) ≤
      Fintype.card (residue_tuple_type σ q q₂ q₁ q₁' q₃) * q₃ / q₁' := by
    intro α
    rw [le_div_iff₀ hq]
    exact_mod_cast card_bad_coordinates_mul_le α
  push_cast
  refine le_trans (Finset.sum_le_sum fun α _ => hα α) (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  simp only [residue_tuple_type, Fintype.card_prod, Nat.cast_mul]
  ring

end ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.ResidueWeights_2.FiniteResidueChoice
