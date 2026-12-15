module
public import P.FlatUltrafilterModel_M04735
public import P.EventuallyAndOfFieldExtensions_M51302

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

private theorem sum_bi_union_le {ι α : Type} [DecidableEq ι] [DecidableEq α] (s : Finset ι)
    (t : ι → Finset α) (f : α → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hi]
    have h := Finset.sum_union_inter (s₁ := t i) (s₂ := s.biUnion t) (f := f)
    have h0 : 0 ≤ ∑ x ∈ t i ∩ s.biUnion t, f x := Finset.sum_nonneg fun x _ => hf x
    linarith

private theorem sum_log_primes_le_log_abs (T : Finset Nat.Primes) {m : ℕ} (hm : m ≠ 0)
    (hT : ∀ P ∈ T, (P : ℕ) ∣ m) : ∑ P ∈ T, Real.log (P : ℕ) ≤ Real.log m := by
  classical
  have height_bound_prod : ∏ P ∈ T, (P : ℕ) ∣ m := by
    have h := Finset.prod_primes_dvd (s := T.map ⟨Subtype.val, Subtype.val_injective⟩) m
      (fun a ha => by
        obtain ⟨P, -, rfl⟩ := Finset.mem_map.1 ha
        exact P.2.prime)
      (fun a ha => by
        obtain ⟨P, hP, rfl⟩ := Finset.mem_map.1 ha
        exact hT P hP)
    calc ∏ P ∈ T, (P : ℕ) = ∏ p ∈ T.map ⟨Subtype.val, Subtype.val_injective⟩, p :=
          (Finset.prod_map T ⟨Subtype.val, Subtype.val_injective⟩ fun x => x).symm
      _ ∣ m := h
  have hle : ∏ P ∈ T, (P : ℕ) ≤ m := Nat.le_of_dvd (Nat.pos_of_ne_zero hm) height_bound_prod
  have hpos : ∀ P ∈ T, ((P : ℕ) : ℝ) ≠ 0 := fun P _ => by
    exact_mod_cast P.2.ne_zero
  rw [← Real.log_prod hpos]
  apply Real.log_le_log
  · exact Finset.prod_pos fun P _ => by exact_mod_cast P.2.pos
  · exact_mod_cast hle

theorem inj_on_outside_small_exception (ω : indexed_polynomial_family_parameter_condition) {N : Finset ℤ} {s : ℤ} {Hn : ℝ} (h_le_6175 : 1 ≤ Hn)
    (hN : ∀ v ∈ N, |(v : ℝ)| ≤ Hn) (hs : s ∉ N) (h_le_8393 : |(s : ℝ)| ≤ Hn) :
    ω.hol_101 (((N.card : ℝ) + 1) ^ 2 * Real.log (2 * Hn) / ω.Λ) fun P =>
      Set.InjOn (fun v : ℤ => (v : ZMod (P : ℕ))) (insert s N : Finset ℤ) := by
  classical
  set M : Finset ℤ := insert s N with hM
  have hMb : ∀ v ∈ M, |(v : ℝ)| ≤ Hn := by
    intro v wed_100
    rw [hM, Finset.mem_insert] at wed_100
    rcases wed_100 with rfl | wed_100
    exacts [h_le_8393, hN v wed_100]
  have h_le_1342 : (M.card : ℝ) = N.card + 1 := by
    rw [hM, Finset.card_insert_of_notMem hs]
    push_cast
    ring
  let reduction_of_canonical_height_hypotheses : ℤ × ℤ → Finset Nat.Primes := fun p => ω.S.filter fun P => (P : ℕ) ∣ (p.1 - p.2).natAbs
  have h_loc_7251 : ∀ p ∈ M.offDiag, ∑ P ∈ reduction_of_canonical_height_hypotheses p, ω.w P ≤ Real.log (2 * Hn) / ω.Λ := by
    intro p hp
    obtain ⟨h1, h2, eva_108⟩ := Finset.mem_offDiag.1 hp
    have hm : (p.1 - p.2).natAbs ≠ 0 := by
      rw [Int.natAbs_ne_zero]
      exact sub_ne_zero.2 eva_108
    have h_loc_23855 : (((p.1 - p.2).natAbs : ℕ) : ℝ) ≤ 2 * Hn := by
      rw [Nat.cast_natAbs]
      push_cast
      have := abs_sub (p.1 : ℝ) (p.2 : ℝ)
      have := hMb _ h1
      have := hMb _ h2
      linarith
    have exh_100 := sum_log_primes_le_log_abs (reduction_of_canonical_height_hypotheses p) hm fun P hP => (Finset.mem_filter.1 hP).2
    calc ∑ P ∈ reduction_of_canonical_height_hypotheses p, ω.w P ≤ ∑ P ∈ reduction_of_canonical_height_hypotheses p, Real.log (P : ℕ) / ω.Λ :=
          Finset.sum_le_sum fun P hP => ω.weighted_value_le_log_bound P (Finset.mem_filter.1 hP).1
      _ = (∑ P ∈ reduction_of_canonical_height_hypotheses p, Real.log (P : ℕ)) / ω.Λ := by rw [Finset.sum_div]
      _ ≤ Real.log (2 * Hn) / ω.Λ := by
          apply div_le_div_of_nonneg_right _ ω.lambda_pos.le
          refine exh_100.trans (Real.log_le_log ?_ h_loc_23855)
          exact_mod_cast Nat.pos_of_ne_zero hm
  have hcard : (M.offDiag.card : ℝ) ≤ ((N.card : ℝ) + 1) ^ 2 := by
    rw [← h_le_1342, sq]
    exact_mod_cast (Finset.offDiag_card M).le.trans (Nat.sub_le _ _)
  have hL : 0 ≤ Real.log (2 * Hn) / ω.Λ :=
    div_nonneg (Real.log_nonneg (by linarith)) ω.lambda_pos.le
  unfold indexed_polynomial_family_parameter_condition.hol_101
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (t := M.offDiag.biUnion reduction_of_canonical_height_hypotheses) ?_
    fun P _ _ => ω.nonneg P) ?_
  · intro P hP
    simp only [Finset.mem_filter, Set.InjOn, not_forall] at hP
    obtain ⟨h_loc_14536, a, ha, b, hb, hab, eva_108⟩ := hP
    rw [Finset.mem_biUnion]
    refine ⟨(a, b), Finset.mem_offDiag.2 ⟨ha, hb, eva_108⟩, Finset.mem_filter.2 ⟨h_loc_14536, ?_⟩⟩
    have h := (ZMod.intCast_eq_intCast_iff_dvd_sub b a (P : ℕ)).1 hab.symm
    exact Int.natCast_dvd.1 h
  · calc ∑ P ∈ M.offDiag.biUnion reduction_of_canonical_height_hypotheses, ω.w P ≤ ∑ p ∈ M.offDiag, ∑ P ∈ reduction_of_canonical_height_hypotheses p, ω.w P :=
          sum_bi_union_le _ _ _ ω.nonneg
      _ ≤ ∑ p ∈ M.offDiag, Real.log (2 * Hn) / ω.Λ := Finset.sum_le_sum h_loc_7251
      _ = (M.offDiag.card : ℝ) * (Real.log (2 * Hn) / ω.Λ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((N.card : ℝ) + 1) ^ 2 * (Real.log (2 * Hn) / ω.Λ) := mul_le_mul_of_nonneg_right hcard hL
      _ = ((N.card : ℝ) + 1) ^ 2 * Real.log (2 * Hn) / ω.Λ := by ring

end com_125
