module
public import P.ReindexCoordinateFamily_M63944
public import P.ExtendResidueCoordinatesVal_M98836

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace com_125.Field.Quantitative_1.subspace_bound_condition.PlaceMeasure_11
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125 com_125.Field com_125.Field.Quantitative_1 com_125.Field.Quantitative_1.subspace_bound_condition com_125.Field.Quantitative_1.subspace_bound_condition.AdelicVolumes

variable {D : Type} [Fintype D] [DecidableEq D]

private theorem pos_of_dvd_ne_zero_1 {s M : ℕ} [NeZero M] (hs : s ∣ M) : 0 < s :=
  Nat.pos_of_ne_zero fun h => NeZero.ne M (Nat.eq_zero_of_zero_dvd (h ▸ hs))

private theorem extend_residue_coordinates_val {s N N₁ : ℕ} [NeZero N₁] [NeZero (N₁ / s)] (hs₁ : s ∣ N₁) (x : mem_of_coordinate_extension D N)
    (r : mem_of_coordinate_extension D (N₁ / s)) (j : D) : (extend_residue_coordinates s x r j).val = (x j).val % s + s * (r j).val := by
  have hs0 : 0 < s := pos_of_dvd_ne_zero_1 hs₁
  have hr : (r j).val + 1 ≤ N₁ / s := (r j).val_lt
  have h1 : s * (r j).val + s ≤ N₁ := by
    calc s * (r j).val + s = s * ((r j).val + 1) := by ring
      _ ≤ s * (N₁ / s) := Nat.mul_le_mul_left _ hr
      _ = N₁ := Nat.mul_div_cancel' hs₁
  have h2 := Nat.mod_lt (x j).val hs0
  exact ZMod.val_natCast_of_lt (by omega)

private theorem residue_coordinate_exchange_bijective {s N N₁ : ℕ} [NeZero N] [NeZero N₁] [NeZero (N / s)]
    [NeZero (N₁ / s)] (hs : s ∣ N) (hs₁ : s ∣ N₁) :
    Function.Bijective fun p : mem_of_coordinate_extension D N × mem_of_coordinate_extension D (N₁ / s) => (extend_residue_coordinates s p.1 p.2, quotient_scale_coordinate s p.1 p.2) := by
  have hs0 : 0 < s := pos_of_dvd_ne_zero_1 hs
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨?_, ?_⟩
  · rintro ⟨x, r⟩ ⟨x', r'⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have em : ∀ j, (x j).val % s = (x' j).val % s := by
      intro j
      have e1 := congrArg (fun y => (y j).val % s) h1
      simpa only [extend_residue_coordinates_val hs₁, Nat.add_mul_mod_self_left, Nat.mod_mod] using e1
    have hr : ∀ j, r j = r' j := by
      intro j
      have e1 := congrArg (fun y => (y j).val) h1
      simp only [extend_residue_coordinates_val hs₁, em j] at e1
      exact ZMod.val_injective _ (Nat.eq_of_mul_eq_mul_left hs0 (Nat.add_left_cancel e1))
    have h_loc_5812 : r = r' := funext hr
    subst h_loc_5812
    have hx : ∀ j, x j = x' j := by
      intro j
      have e2 := congrFun h2 j
      simp only [quotient_scale_coordinate, sub_left_inj] at e2
      have hb : ∀ y : mem_of_coordinate_extension D N, (y j).val / s < N / s := fun y =>
        (Nat.div_lt_iff_lt_mul hs0).2 (by rw [Nat.div_mul_cancel hs]; exact (y j).val_lt)
      have exists_valuation_witnesses := congrArg ZMod.val e2
      rw [ZMod.val_natCast_of_lt (hb x), ZMod.val_natCast_of_lt (hb x')] at exists_valuation_witnesses
      apply ZMod.val_injective
      rw [← Nat.mod_add_div (x j).val s, ← Nat.mod_add_div (x' j).val s, em j, exists_valuation_witnesses]
    exact Prod.ext (funext hx) rfl
  · have key : N * (N₁ / s) = N₁ * (N / s) := by
      rw [← Nat.mul_div_assoc _ hs₁, ← Nat.mul_div_assoc _ hs, mul_comm]
    simp only [mem_of_coordinate_extension, Fintype.card_prod, Fintype.card_fun, ZMod.card]
    rw [← mul_pow, ← mul_pow, key]

private theorem indexed_residue_exchange_bijective {ι : Type} [Fintype ι] [DecidableEq ι] (s : ℕ) (N N₁ : ι → ℕ)
    [∀ i, NeZero (N i)] [∀ i, NeZero (N₁ i)] [∀ i, NeZero (N i / s)] [∀ i, NeZero (N₁ i / s)]
    (hs : ∀ i, s ∣ N i ∧ s ∣ N₁ i) :
    Function.Bijective fun p : (∀ i, mem_of_coordinate_extension D (N i)) × (∀ i, mem_of_coordinate_extension D (N₁ i / s)) =>
      ((fun i => (extend_residue_coordinates s (p.1 i) (p.2 i) : mem_of_coordinate_extension D (N₁ i))),
        (fun i => (quotient_scale_coordinate s (p.1 i) (p.2 i) : mem_of_coordinate_extension D (N i / s)))) := by
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨?_, ?_⟩
  · rintro ⟨t, r⟩ ⟨t', r'⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have hi : ∀ i, (t i, r i) = (t' i, r' i) := fun i =>
      (residue_coordinate_exchange_bijective (D := D) (hs i).1 (hs i).2).1
        (Prod.ext (congrFun h1 i) (congrFun h2 i))
    exact Prod.ext (funext fun i => (Prod.mk.inj (hi i)).1) (funext fun i => (Prod.mk.inj (hi i)).2)
  · have hc : ∀ i, Fintype.card (mem_of_coordinate_extension D (N i)) * Fintype.card (mem_of_coordinate_extension D (N₁ i / s)) =
        Fintype.card (mem_of_coordinate_extension D (N₁ i)) * Fintype.card (mem_of_coordinate_extension D (N i / s)) := fun i => by
      rw [← Fintype.card_prod, ← Fintype.card_prod]
      exact Fintype.card_of_bijective (residue_coordinate_exchange_bijective (D := D) (hs i).1 (hs i).2)
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_pi, Fintype.card_pi, Fintype.card_pi,
      Fintype.card_pi, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => hc i

theorem coordinate_extension_product {ι : Type} [Fintype ι] [DecidableEq ι] (s : ℕ) (N N₁ : ι → ℕ) [∀ i, NeZero (N i)]
    [∀ i, NeZero (N₁ i)] [∀ i, NeZero (N i / s)] [∀ i, NeZero (N₁ i / s)] (hs : ∀ i, s ∣ N i ∧ s ∣ N₁ i)
    {T : ∀ i, characteristic_locus → mem_of_coordinate_extension D (N i)} {R : ∀ i, characteristic_locus → mem_of_coordinate_extension D (N₁ i / s)}
    (h : siegel_uniformization_1 (exi_114 (fun o i => T i o) (fun o i => R i o))) :
    siegel_uniformization_1 (exi_114 (fun o i => (extend_residue_coordinates s (T i o) (R i o) : mem_of_coordinate_extension D (N₁ i)))
      (fun o i => (quotient_scale_coordinate s (T i o) (R i o) : mem_of_coordinate_extension D (N i / s)))) := by
  exact FiniteMeasureModels.siegel_uniformization_comp_equiv h (Equiv.ofBijective _ (indexed_residue_exchange_bijective (D := D) s N N₁ hs))

theorem coordinate_extension_reindex {ι : Type} [Fintype ι] [DecidableEq ι] (s : ℕ) (N N₁ : ι → ℕ) [∀ i, NeZero (N i)]
    [∀ i, NeZero (N₁ i)] [∀ i, NeZero (N i / s)] [∀ i, NeZero (N₁ i / s)] (hs : ∀ i, s ∣ N i ∧ s ∣ N₁ i)
    {T : ∀ i, characteristic_locus → mem_of_coordinate_extension D (N i)} {R : ∀ i, characteristic_locus → mem_of_coordinate_extension D (N₁ i / s)} {Θ : Type} [Fintype Θ] (V : characteristic_locus → Θ)
    (h : siegel_uniformization_1 (exi_114 V (exi_114 (fun o i => T i o) (fun o i => R i o)))) :
    siegel_uniformization_1 (exi_114 V (exi_114 (fun o i => (extend_residue_coordinates s (T i o) (R i o) : mem_of_coordinate_extension D (N₁ i)))
      (fun o i => (quotient_scale_coordinate s (T i o) (R i o) : mem_of_coordinate_extension D (N i / s))))) := by
  exact FiniteMeasureModels.siegel_uniformization_comp_equiv h
    (Equiv.prodCongr (Equiv.refl Θ) (Equiv.ofBijective _ (indexed_residue_exchange_bijective (D := D) s N N₁ hs)))

end com_125.Field.Quantitative_1.subspace_bound_condition.PlaceMeasure_11
