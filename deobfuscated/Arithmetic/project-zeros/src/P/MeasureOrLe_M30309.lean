module
public import P.RationalMatrixAlgebraConditions_M09698
public import P.UniformizationCoord_M01095

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.PrimeResidueMeasure_3

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.Filter

theorem frame_matrix_mul_apply_mono_1 {A B : characteristic_locus → Prop} (h : ∀ o, A o → B o) : thi_100 A ≤ thi_100 B := by
  unfold thi_100
  exact measureReal_mono (fun o ho => h o ho)

theorem measure_or_le (A B : characteristic_locus → Prop) : thi_100 (fun o => A o ∨ B o) ≤ thi_100 A + thi_100 B := by
  unfold thi_100
  rw [show {o | A o ∨ B o} = {o | A o} ∪ {o | B o} from Set.ofPred_or]
  exact measureReal_union_le _ _

theorem finite_union_le_sum {ι : Type} [Fintype ι] (A : ι → characteristic_locus → Prop) :
    thi_100 (fun o => ∃ i, A i o) ≤ ∑ i, thi_100 (A i) := by
  unfold thi_100
  rw [show {o | ∃ i, A i o} = ⋃ i, {o | A i o} by ext; simp]
  exact measureReal_iUnion_fintype_le _

theorem event_measure_le_card_div {n : ℕ} [NeZero n] {P : ZMod n → Prop} (s : Finset ℕ)
    (h : ∀ y, P y → y.val ∈ s) : complex_function_condition_2.thi_100 P ≤ (s.card : ℝ) / n := by
  classical
  unfold complex_function_condition_2.thi_100
  rw [ZMod.card]
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  apply div_le_div_of_nonneg_right _ hn.le
  exact_mod_cast Finset.card_le_card_of_injOn (fun y : ZMod n => y.val)
    (fun y hy => h y (Finset.mem_filter.mp hy).2)
    (fun y _ z _ hyz => ZMod.val_injective n hyz)

theorem residue_boundary_probability_le {q : ℕ} [NeZero q] {X : characteristic_locus → ZMod q} (hX : siegel_uniformization_1 X) {D : ℝ} (hD : 0 ≤ D) :
    thi_100 (fun o => ((X o).val : ℝ) < D ∨ (q : ℝ) - D ≤ (X o).val) ≤ 2 * (D + 1) / q := by
  classical
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  set c : ℕ := ⌈D⌉₊ with hc
  have h_ne_zero_817 : (c : ℝ) < D + 1 := Nat.ceil_lt_add_one hD
  have h_loc_1476 : D ≤ c := Nat.le_ceil D
  rw [FiniteMeasureModels.uniform_event_pullback_eq hX (fun y => (y.val : ℝ) < D ∨ (q : ℝ) - D ≤ y.val)]
  refine le_trans (event_measure_le_card_div (Finset.range c ∪ Finset.Ico (q - c) q) ?_) ?_
  · intro y hy
    rcases hy with hy | hy
    · exact Finset.mem_union_left _ (Finset.mem_range.mpr (by exact_mod_cast hy.trans_le h_loc_1476))
    · refine Finset.mem_union_right _ (Finset.mem_Ico.mpr ⟨?_, ZMod.val_lt y⟩)
      have : (q : ℝ) ≤ y.val + c := by linarith
      have : q ≤ y.val + c := by exact_mod_cast this
      omega
  · have hcard : ((Finset.range c ∪ Finset.Ico (q - c) q).card : ℝ) ≤ 2 * c := by
      have h1 := Finset.card_union_le (Finset.range c) (Finset.Ico (q - c) q)
      rw [Finset.card_range, Nat.card_Ico] at h1
      have h2 : c + (q - (q - c)) ≤ 2 * c := by omega
      exact_mod_cast h1.trans h2
    calc ((Finset.range c ∪ Finset.Ico (q - c) q).card : ℝ) / q ≤ 2 * c / q :=
          div_le_div_of_nonneg_right hcard hq.le
      _ ≤ 2 * (D + 1) / q := by gcongr

def scaled_valuation_coordinate {κ m : ℕ} {Q : Fin (m + 1) → ℕ} (b : ℤ) (X : has_bounded_valuation_representation (κ := κ) Q) (k : Fin κ) (i : Fin (m + 1)) : ℤ :=
  ∑ l ∈ Finset.univ.filter (fun l : Fin (m + 1) => i < l), ((l : ℕ).choose i : ℤ) * b ^ ((l : ℕ) - i) *
    ((X (k, l)).val : ℤ)

theorem bounded_shift_growth {κ m : ℕ} {Q : Fin (m + 1) → ℕ} [∀ i, NeZero (Q i)] {K : ℝ} (hK : 0 ≤ K)
    (hF : denominator_growth_condition K Q) {b : ℤ} (hb : |b| ≤ 2) (X : has_bounded_valuation_representation (κ := κ) Q) (k : Fin κ) (i : Fin (m + 1)) :
    K * |((scaled_valuation_coordinate b X k i : ℤ) : ℝ)| ≤ Q i := by
  have hb' : |(b : ℝ)| ≤ 3 := by
    have : ((|b| : ℤ) : ℝ) ≤ 2 := by exact_mod_cast hb
    rw [← Int.cast_abs]; linarith
  have habs : |((scaled_valuation_coordinate b X k i : ℤ) : ℝ)| ≤ ∑ l ∈ Finset.univ.filter (fun l : Fin (m + 1) => i < l),
      ((l : ℕ).choose i : ℝ) * 3 ^ ((l : ℕ) - i) * Q l := by
    unfold scaled_valuation_coordinate
    push_cast
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)
    rw [abs_mul, abs_mul, abs_pow, Nat.abs_cast, Nat.abs_cast]
    have wed_100 : (((X (k, l)).val : ℕ) : ℝ) ≤ Q l := by exact_mod_cast (ZMod.val_lt (X (k, l))).le
    have hp : |(b : ℝ)| ^ ((l : ℕ) - i) ≤ 3 ^ ((l : ℕ) - i) := pow_le_pow_left₀ (abs_nonneg _) hb' _
    gcongr
  calc K * |((scaled_valuation_coordinate b X k i : ℤ) : ℝ)|
      ≤ K * ∑ l ∈ Finset.univ.filter (fun l : Fin (m + 1) => i < l),
          ((l : ℕ).choose i : ℝ) * 3 ^ ((l : ℕ) - i) * Q l := mul_le_mul_of_nonneg_left habs hK
    _ = ∑ l ∈ Finset.univ.filter (fun l : Fin (m + 1) => i < l),
          ((l : ℕ).choose i : ℝ) * 3 ^ ((l : ℕ) - i) * Q l * K := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
    _ ≤ Q i := hF i

theorem bounded_valuation_shift {κ m : ℕ} {Q : Fin (m + 1) → ℕ} [∀ i, NeZero (Q i)] (b : ℤ) (X : has_bounded_valuation_representation (κ := κ) Q)
    (k : Fin κ) (i : Fin (m + 1)) :
    exists_unique_controlled_labelling b X (k, i) = ((((X (k, i)).val : ℤ) + scaled_valuation_coordinate b X k i : ℤ) : ZMod (Q i)) := by
  simp only [exists_unique_controlled_labelling, scaled_valuation_coordinate]
  push_cast
  simp

theorem residue_shift_apply {κ m : ℕ} {Q : Fin (m + 1) → ℕ} [∀ i, NeZero (Q i)] (b : ℤ) (X : has_bounded_valuation_representation (κ := κ) Q)
    (k : Fin κ) (i : Fin (m + 1)) (h0 : 0 ≤ ((X (k, i)).val : ℤ) + scaled_valuation_coordinate b X k i)
    (h1 : ((X (k, i)).val : ℤ) + scaled_valuation_coordinate b X k i < Q i) :
    ((exists_unique_controlled_labelling b X (k, i)).val : ℤ) = ((X (k, i)).val : ℤ) + scaled_valuation_coordinate b X k i := by
  rw [bounded_valuation_shift, ZMod.val_intCast, Int.emod_eq_of_lt h0 (by exact_mod_cast h1)]

theorem bounded_shift_error {κ m : ℕ} {Q : Fin (m + 1) → ℕ} [∀ i, NeZero (Q i)] {K : ℝ} (hK : 0 < K)
    (hF : denominator_growth_condition K Q) {b : ℤ} (hb : |b| ≤ 2) {B : characteristic_locus → has_bounded_valuation_representation (κ := κ) Q} (hB : siegel_uniformization_1 B) (k : Fin κ)
    (i : Fin (m + 1)) :
    thi_100 (fun o => ¬ (0 ≤ ((B o (k, i)).val : ℤ) + scaled_valuation_coordinate b (B o) k i ∧
      ((B o (k, i)).val : ℤ) + scaled_valuation_coordinate b (B o) k i < Q i)) ≤ 2 / K + 2 / Q i := by
  have hQ : (0 : ℝ) < Q i := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Q i))
  have hBc : siegel_uniformization_1 fun o => B o (k, i) := (joint_iff_marginals_and_independence.1 hB).1 (k, i)
  have hD : 0 ≤ (Q i : ℝ) / K := div_nonneg hQ.le hK.le
  calc _ ≤ thi_100 (fun o => (((B o (k, i)).val : ℕ) : ℝ) < (Q i : ℝ) / K ∨
        (Q i : ℝ) - (Q i : ℝ) / K ≤ (((B o (k, i)).val : ℕ) : ℝ)) := by
        refine frame_matrix_mul_apply_mono_1 fun o ho => ?_
        have hs := bounded_shift_growth hK.le hF hb (B o) k i
        have hs' : |((scaled_valuation_coordinate b (B o) k i : ℤ) : ℝ)| ≤ (Q i : ℝ) / K := by
          rw [le_div_iff₀ hK]; linarith
        have hab := abs_le.mp hs'
        by_contra hc
        push Not at hc
        apply ho
        constructor
        · have : (0 : ℝ) ≤ (((B o (k, i)).val : ℕ) : ℝ) + ((scaled_valuation_coordinate b (B o) k i : ℤ) : ℝ) := by linarith
          exact_mod_cast this
        · have : (((B o (k, i)).val : ℕ) : ℝ) + ((scaled_valuation_coordinate b (B o) k i : ℤ) : ℝ) < Q i := by linarith
          exact_mod_cast this
    _ ≤ 2 * ((Q i : ℝ) / K + 1) / Q i := residue_boundary_probability_le hBc hD
    _ = 2 / K + 2 / Q i := by field_simp

theorem bounded_shift_probability {κ m : ℕ} {Q : Fin (m + 1) → ℕ} [∀ i, NeZero (Q i)] {K : ℝ} (hK : 0 < K)
    (hF : denominator_growth_condition K Q) {b : ℤ} (hb : |b| ≤ 2) {B : characteristic_locus → has_bounded_valuation_representation (κ := κ) Q} (hB : siegel_uniformization_1 B) {M : ℕ} [NeZero M]
    {τ : ℝ} {E : NormalizedWeightCoordinates κ m → characteristic_locus → ZMod M} (hE : prime_power_residue_condition_1 τ E (fun α o => ((B o α).val : ℤ))) (k : Fin κ)
    (i : Fin (m + 1)) :
    thi_100 (fun o => exists_unique_controlled_labelling (κ := κ) (Q := fun _ : Fin (m + 1) => M) b (fun β => E β o) (k, i) ≠
             derivation_residue_set M (exists_uniform_adjoint_residual_bound fun o => exists_unique_controlled_labelling b (B o) (k, i)) o) ≤ (m + 1) * τ + (2 / K + 2 / Q i) := by
  classical
  calc _ ≤ thi_100 (fun o => (∃ l : Fin (m + 1), E (k, l) o ≠ derivation_residue_set M (fun o => ((B o (k, l)).val : ℤ)) o) ∨
        ¬ (0 ≤ ((B o (k, i)).val : ℤ) + scaled_valuation_coordinate b (B o) k i ∧
          ((B o (k, i)).val : ℤ) + scaled_valuation_coordinate b (B o) k i < Q i)) := by
        refine frame_matrix_mul_apply_mono_1 fun o ho => ?_
        by_contra hc
        push Not at hc
        obtain ⟨hl, h0, h1⟩ := hc
        apply ho
        simp only [derivation_residue_set] at hl
        simp only [derivation_residue_set, exists_uniform_adjoint_residual_bound]
        rw [residue_shift_apply b (B o) k i h0 h1, bounded_valuation_shift (κ := κ) (Q := fun _ : Fin (m + 1) => M) b (fun β => E β o) k i]
        simp only [scaled_valuation_coordinate]
        push_cast
        simp [hl]
    _ ≤ thi_100 (fun o => ∃ l : Fin (m + 1), E (k, l) o ≠ derivation_residue_set M (fun o => ((B o (k, l)).val : ℤ)) o) +
        thi_100 (fun o => ¬ (0 ≤ ((B o (k, i)).val : ℤ) + scaled_valuation_coordinate b (B o) k i ∧
          ((B o (k, i)).val : ℤ) + scaled_valuation_coordinate b (B o) k i < Q i)) := measure_or_le _ _
    _ ≤ (m + 1) * τ + (2 / K + 2 / Q i) := by
        gcongr
        · refine (finite_union_le_sum _).trans ?_
          calc ∑ l : Fin (m + 1), thi_100 (fun o => E (k, l) o ≠ derivation_residue_set M (fun o => ((B o (k, l)).val : ℤ)) o)
              ≤ ∑ _l : Fin (m + 1), τ := Finset.sum_le_sum fun l _ => hE.2 (k, l)
            _ = (m + 1) * τ := by simp
        · exact bounded_shift_error hK hF hb hB k i

end ExtendedRiemannHypothesis_1.PrimeResidueMeasure_3
