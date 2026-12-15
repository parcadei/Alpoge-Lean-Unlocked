module
public import P.FlatUltrafilterModel_M04735

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace com_125.ResidueMeasures_2
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.PrimeLocalAnalysis.FiniteMeasureModels

theorem event_measure_mono_of_imp {A B : characteristic_locus → Prop} (h : ∀ ω, A ω → B ω) : thi_100 A ≤ thi_100 B :=
  measureReal_mono fun ω hω => h ω hω

theorem measure_or_le_add (A B : characteristic_locus → Prop) : thi_100 (fun ω => A ω ∨ B ω) ≤ thi_100 A + thi_100 B :=
  measureReal_union_le {ω | A ω} {ω | B ω}

theorem local_weight_disjoint_union {A B : characteristic_locus → Prop} (hB : Loc B) (h : ∀ ω, A ω → ¬ B ω) :
    thi_100 (fun ω => A ω ∨ B ω) = thi_100 A + thi_100 B :=
  measureReal_union (Set.disjoint_left.2 fun ω ha hb => h ω ha hb) (measurable_set_of_local hB)

theorem card_filter_zmod_val {r : ℕ} [NeZero r] (P : ℕ → Prop) [DecidablePred P] :
    (Finset.univ.filter fun x : ZMod r => P x.val).card = ((Finset.range r).filter P).card := by
  refine Finset.card_bij (fun x _ => x.val) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    simp [Finset.mem_filter, ZMod.val_lt, hx]
  · intro x _ y _ h
    exact ZMod.val_injective r h
  · intro v wed_100
    simp only [Finset.mem_filter, Finset.mem_range] at wed_100
    exact ⟨(v : ZMod r), by simp [ZMod.val_cast_of_lt wed_100.1, wed_100.2], ZMod.val_cast_of_lt wed_100.1⟩

theorem expect_shift_eq_interval_average {r : ℕ} [NeZero r] {X : characteristic_locus → ZMod r} (hX : siegel_uniformization_1 X) (P : ℕ → Prop) [DecidablePred P] :
    thi_100 (fun ω => P (X ω).val) = ((Finset.range r).filter P).card / r := by
  rw [uniform_event_pullback_eq hX (fun x => P x.val), complex_function_condition_2.thi_100, ZMod.card]
  congr 2
  convert card_filter_zmod_val (r := r) P using 2
  ext x
  simp

theorem uniform_val_lt_measure {r t : ℕ} [NeZero r] {X : characteristic_locus → ZMod r} (hX : siegel_uniformization_1 X) (ht : t ≤ r) :
    thi_100 (fun ω => (X ω).val < t) = t / r := by
  rw [expect_shift_eq_interval_average hX (· < t)]
  congr 2
  rw [show (Finset.range r).filter (· < t) = Finset.range t by ext v; simp; omega, Finset.card_range]

theorem uniform_tail_probability {r t : ℕ} [NeZero r] {X : characteristic_locus → ZMod r} (hX : siegel_uniformization_1 X) (ht : t ≤ r) :
    thi_100 (fun ω => t ≤ (X ω).val) = (r - t : ℕ) / r := by
  rw [expect_shift_eq_interval_average hX (t ≤ ·)]
  congr 2
  rw [show (Finset.range r).filter (t ≤ ·) = Finset.Ico t r by ext v; simp; omega, Nat.card_Ico]

theorem card_filter_mod_range {s u v₀ : ℕ} (hv₀ : v₀ < s) :
    ((Finset.range (s * u)).filter fun v => v % s = v₀).card = u := by
  have key : (Finset.range u).card = ((Finset.range (s * u)).filter fun v => v % s = v₀).card := by
    refine Finset.card_bij (fun i _ => v₀ + s * i) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_range] at hi
      have h2 : s * (i + 1) ≤ s * u := Nat.mul_le_mul_left s hi
      simp only [Finset.mem_filter, Finset.mem_range, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hv₀, and_true]
      linarith [Nat.mul_succ s i]
    · intro i _ j _ h
      exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < s) (Nat.add_left_cancel h)
    · intro v wed_100
      simp only [Finset.mem_filter, Finset.mem_range] at wed_100
      refine ⟨v / s, Finset.mem_range.2 (Nat.div_lt_of_lt_mul wed_100.1), ?_⟩
      rw [← wed_100.2]
      exact Nat.mod_add_div v s
  rw [← key, Finset.card_range]

theorem cast_div_le_of_mul_le {x y m b : ℕ} (hy : 0 < y) (hb : 0 < b) (h : x * b ≤ m * y) :
    (x : ℝ) / y ≤ m / b := by
  rw [div_le_div_iff₀ (by exact_mod_cast hy) (by exact_mod_cast hb)]
  exact_mod_cast h

end com_125.ResidueMeasures_2
