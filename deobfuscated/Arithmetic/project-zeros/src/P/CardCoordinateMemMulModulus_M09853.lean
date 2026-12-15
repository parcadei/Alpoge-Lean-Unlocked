module

public import P.FiniteMeasureScaleBounds_M03453

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.CutOutInWeight_1.ResidueSetBounds

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.PrimeMeasureTheory

theorem card_coordinate_mem_mul_modulus {σ : Type} [Fintype σ] [DecidableEq σ] {n : ℕ} [NeZero n] (i : σ) (s : Finset (ZMod n)) :
    (Finset.univ.filter fun a : σ → ZMod n => a i ∈ s).card * n = s.card * Fintype.card (σ → ZMod n) := by
  have h1 : (Finset.univ.filter fun a : σ → ZMod n => a i ∈ s).card =
      s.card * Fintype.card ({j // j ≠ i} → ZMod n) := by
    rw [← Fintype.card_subtype,
      Fintype.card_congr ((Equiv.funSplitAt i (ZMod n)).subtypeEquiv (p := fun a => a i ∈ s)
        (q := fun p => p.1 ∈ s) (fun a => Iff.rfl)),
      Fintype.card_congr (Equiv.prodSubtypeFstEquivSubtypeProd (p := fun x => x ∈ s)), Fintype.card_prod]
    simp
  have h2 : Fintype.card (σ → ZMod n) = n * Fintype.card ({j // j ≠ i} → ZMod n) := by
    rw [Fintype.card_congr (Equiv.funSplitAt i (ZMod n)), Fintype.card_prod, ZMod.card]
  rw [h1, h2]
  ring

theorem card_wraparound_le {n : ℕ} [NeZero n] (v : ℕ) :
    (Finset.univ.filter fun x : ZMod n => n ≤ x.val + v).card ≤ v := by
  calc (Finset.univ.filter fun x : ZMod n => n ≤ x.val + v).card ≤ (Finset.Ico (n - v) n).card := by
        apply Finset.card_le_card_of_injOn (fun x : ZMod n => x.val)
        · intro x hx
          simp only [Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_coe] at hx
          have := ZMod.val_lt x
          simp only [Finset.coe_Ico, Set.mem_Ico, Finset.mem_Ico, Finset.mem_coe]
          omega
        · intro x _ y _ h
          exact ZMod.val_injective n h
    _ = n - (n - v) := Nat.card_Ico _ _
    _ ≤ v := by omega

theorem combine_residue_assoc {σ : Type} {Q measure_index_size q₂ : ℕ} [NeZero Q] [NeZero measure_index_size] [NeZero q₂]
    (x : σ → ZMod Q) (a : σ → ZMod measure_index_size) (b : σ → ZMod q₂) (h : ∀ i, (a i).val + (b i).val < measure_index_size) :
    combine_residue_families_1 (combine_residue_families_1 x a) b = combine_residue_families_1 x (combine_residue_families_1 a b) := by
  funext i
  have hi := h i
  have hbv : (((b i).val : ℕ) : ZMod measure_index_size).val = (b i).val := ZMod.val_cast_of_lt (by omega)
  simp only [combine_residue_families_1]
  rw [ZMod.val_add, hbv, Nat.mod_eq_of_lt hi]
  push_cast
  ring

theorem card_box_pairs_bound {σ : Type} [Fintype σ] [DecidableEq σ] {Q measure_index_size q₂ : ℕ} [NeZero Q] [NeZero measure_index_size] [NeZero q₂] {t : ℝ}
    (ht : (q₂ : ℝ) ≤ t * measure_index_size) :
    ((Finset.univ.filter fun p : (ScaledFiltrationCompatibility.Box fun _ : σ => Q) × (ScaledFiltrationCompatibility.Box fun _ : σ => measure_index_size) ×
        (ScaledFiltrationCompatibility.Box fun _ : σ => q₂) => combine_residue_families_1 (combine_residue_families_1 p.1 p.2.1) p.2.2 ≠ combine_residue_families_1 p.1 (combine_residue_families_1 p.2.1 p.2.2)).card : ℝ) ≤
      (Fintype.card σ * t) * (Fintype.card (ScaledFiltrationCompatibility.Box fun _ : σ => Q) * Fintype.card (ScaledFiltrationCompatibility.Box fun _ : σ => measure_index_size) *
        Fintype.card (ScaledFiltrationCompatibility.Box fun _ : σ => q₂)) := by
  set global_valuation_condition_19 := Fintype.card (ScaledFiltrationCompatibility.Box fun _ : σ => Q)
  set AnalyticDifferentiation_6 := Fintype.card (ScaledFiltrationCompatibility.Box fun _ : σ => measure_index_size)
  set N2 := Fintype.card (ScaledFiltrationCompatibility.Box fun _ : σ => q₂)
  have h_integrable_60 : ∀ i : σ, (Finset.univ.filter fun p : (ScaledFiltrationCompatibility.Box fun _ : σ => Q) × (ScaledFiltrationCompatibility.Box fun _ : σ => measure_index_size) ×
      (ScaledFiltrationCompatibility.Box fun _ : σ => q₂) => measure_index_size ≤ (p.2.1 i).val + (p.2.2 i).val).card * measure_index_size ≤ q₂ * (global_valuation_condition_19 * AnalyticDifferentiation_6 * N2) := by
    intro i
    have hinner : ∀ b : ScaledFiltrationCompatibility.Box fun _ : σ => q₂,
        (Finset.univ.filter fun a : ScaledFiltrationCompatibility.Box (fun _ : σ => measure_index_size) => measure_index_size ≤ (a i).val + (b i).val).card * measure_index_size ≤
          q₂ * AnalyticDifferentiation_6 := by
      intro b
      have hs := card_wraparound_le (n := measure_index_size) (b i).val
      have hb : (b i).val < q₂ := ZMod.val_lt _
      have h1 := card_coordinate_mem_mul_modulus (σ := σ) (n := measure_index_size) i (Finset.univ.filter fun x : ZMod measure_index_size => measure_index_size ≤ x.val + (b i).val)
      have heq : (Finset.univ.filter fun a : ScaledFiltrationCompatibility.Box (fun _ : σ => measure_index_size) => measure_index_size ≤ (a i).val + (b i).val) =
          Finset.univ.filter fun a : σ → ZMod measure_index_size =>
            a i ∈ Finset.univ.filter fun x : ZMod measure_index_size => measure_index_size ≤ x.val + (b i).val := by
        ext a
        simp
      rw [heq, h1]
      exact Nat.mul_le_mul_right _ (hs.trans hb.le)
    have height_bound_prod : (Finset.univ.filter fun p : (ScaledFiltrationCompatibility.Box fun _ : σ => Q) × (ScaledFiltrationCompatibility.Box fun _ : σ => measure_index_size) ×
        (ScaledFiltrationCompatibility.Box fun _ : σ => q₂) => measure_index_size ≤ (p.2.1 i).val + (p.2.2 i).val) =
        (Finset.univ : Finset (ScaledFiltrationCompatibility.Box fun _ : σ => Q)) ×ˢ
          (Finset.univ.filter fun r : (ScaledFiltrationCompatibility.Box fun _ : σ => measure_index_size) × (ScaledFiltrationCompatibility.Box fun _ : σ => q₂) =>
            measure_index_size ≤ (r.1 i).val + (r.2 i).val) := by
      ext p
      simp
    have hsum : (Finset.univ.filter fun r : (ScaledFiltrationCompatibility.Box fun _ : σ => measure_index_size) × (ScaledFiltrationCompatibility.Box fun _ : σ => q₂) =>
        measure_index_size ≤ (r.1 i).val + (r.2 i).val).card =
        ∑ b : ScaledFiltrationCompatibility.Box (fun _ : σ => q₂),
          (Finset.univ.filter fun a : ScaledFiltrationCompatibility.Box (fun _ : σ => measure_index_size) => measure_index_size ≤ (a i).val + (b i).val).card := by
      rw [Finset.card_filter, Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.card_filter]
    rw [height_bound_prod, Finset.card_product, Finset.card_univ, hsum, mul_assoc, Finset.sum_mul]
    calc global_valuation_condition_19 * ∑ b : ScaledFiltrationCompatibility.Box (fun _ : σ => q₂),
          (Finset.univ.filter fun a : ScaledFiltrationCompatibility.Box (fun _ : σ => measure_index_size) => measure_index_size ≤ (a i).val + (b i).val).card * measure_index_size ≤
        global_valuation_condition_19 * ∑ _b : ScaledFiltrationCompatibility.Box (fun _ : σ => q₂), q₂ * AnalyticDifferentiation_6 :=
          Nat.mul_le_mul_left _ (Finset.sum_le_sum fun b _ => hinner b)
      _ = q₂ * (global_valuation_condition_19 * AnalyticDifferentiation_6 * N2) := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
        ring
  have hsub : (Finset.univ.filter fun p : (ScaledFiltrationCompatibility.Box fun _ : σ => Q) × (ScaledFiltrationCompatibility.Box fun _ : σ => measure_index_size) ×
      (ScaledFiltrationCompatibility.Box fun _ : σ => q₂) => combine_residue_families_1 (combine_residue_families_1 p.1 p.2.1) p.2.2 ≠ combine_residue_families_1 p.1 (combine_residue_families_1 p.2.1 p.2.2)) ⊆
      Finset.univ.biUnion fun i : σ => Finset.univ.filter fun p : (ScaledFiltrationCompatibility.Box fun _ : σ => Q) ×
        (ScaledFiltrationCompatibility.Box fun _ : σ => measure_index_size) × (ScaledFiltrationCompatibility.Box fun _ : σ => q₂) => measure_index_size ≤ (p.2.1 i).val + (p.2.2 i).val := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
    by_contra eva_108
    push_neg at eva_108
    exact hp (combine_residue_assoc p.1 p.2.1 p.2.2 eva_108)
  have h_loc_22326 : (0 : ℝ) < measure_index_size := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne measure_index_size)
  have hN : (0 : ℝ) ≤ (global_valuation_condition_19 * AnalyticDifferentiation_6 * N2 : ℕ) := Nat.cast_nonneg _
  have hWr : ∀ i : σ, ((Finset.univ.filter fun p : (ScaledFiltrationCompatibility.Box fun _ : σ => Q) × (ScaledFiltrationCompatibility.Box fun _ : σ => measure_index_size) ×
      (ScaledFiltrationCompatibility.Box fun _ : σ => q₂) => measure_index_size ≤ (p.2.1 i).val + (p.2.2 i).val).card : ℝ) ≤
        t * (global_valuation_condition_19 * AnalyticDifferentiation_6 * N2 : ℕ) := by
    intro i
    have h := h_integrable_60 i
    have hr : (((Finset.univ.filter fun p : (ScaledFiltrationCompatibility.Box fun _ : σ => Q) × (ScaledFiltrationCompatibility.Box fun _ : σ => measure_index_size) ×
        (ScaledFiltrationCompatibility.Box fun _ : σ => q₂) => measure_index_size ≤ (p.2.1 i).val + (p.2.2 i).val).card : ℕ) : ℝ) * measure_index_size ≤
          (q₂ : ℝ) * (global_valuation_condition_19 * AnalyticDifferentiation_6 * N2 : ℕ) := by exact_mod_cast h
    refine le_of_mul_le_mul_right ?_ h_loc_22326
    calc _ ≤ (q₂ : ℝ) * (global_valuation_condition_19 * AnalyticDifferentiation_6 * N2 : ℕ) := hr
      _ ≤ (t * measure_index_size) * (global_valuation_condition_19 * AnalyticDifferentiation_6 * N2 : ℕ) := mul_le_mul_of_nonneg_right ht hN
      _ = t * (global_valuation_condition_19 * AnalyticDifferentiation_6 * N2 : ℕ) * measure_index_size := by ring
  calc ((Finset.univ.filter fun p : (ScaledFiltrationCompatibility.Box fun _ : σ => Q) × (ScaledFiltrationCompatibility.Box fun _ : σ => measure_index_size) ×
        (ScaledFiltrationCompatibility.Box fun _ : σ => q₂) => combine_residue_families_1 (combine_residue_families_1 p.1 p.2.1) p.2.2 ≠ combine_residue_families_1 p.1 (combine_residue_families_1 p.2.1 p.2.2)).card : ℝ)
      ≤ ((∑ i : σ, (Finset.univ.filter fun p : (ScaledFiltrationCompatibility.Box fun _ : σ => Q) × (ScaledFiltrationCompatibility.Box fun _ : σ => measure_index_size) ×
          (ScaledFiltrationCompatibility.Box fun _ : σ => q₂) => measure_index_size ≤ (p.2.1 i).val + (p.2.2 i).val).card : ℕ) : ℝ) := by
        exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    _ ≤ ∑ _i : σ, t * (global_valuation_condition_19 * AnalyticDifferentiation_6 * N2 : ℕ) := by
        push_cast
        exact Finset.sum_le_sum fun i _ => by exact_mod_cast hWr i
    _ = (Fintype.card σ * t) * (global_valuation_condition_19 * AnalyticDifferentiation_6 * N2) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        push_cast
        ring

end ExtendedRiemannHypothesis_1.CutOutInWeight_1.ResidueSetBounds
