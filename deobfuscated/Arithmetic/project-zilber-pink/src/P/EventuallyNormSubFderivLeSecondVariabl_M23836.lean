module
public import P.FlatUltrafilterModel_M04735

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.PrimeLocalAnalysis.FiniteMeasureModels

variable {m : ℕ} [NeZero m]

theorem modular_event_bound.mono {τ τ' : ℝ} {E : characteristic_locus → ZMod m} {V : characteristic_locus → ℤ} (h : modular_event_bound τ E V) (hτ : τ ≤ τ') : modular_event_bound τ' E V :=
  ⟨h.1, h.2.trans hτ⟩

theorem modular_event_bound.eventually_norm_sub_fderiv_le_second_variable {τ : ℝ} {E : characteristic_locus → ZMod m} {V : characteristic_locus → ℤ} (h : modular_event_bound τ E V) : siegel_uniformization_1 E :=
  h.1

theorem modular_event_bound.approximation_disagreement_bound {τ τ' : ℝ} {E E' : characteristic_locus → ZMod m} {V : characteristic_locus → ℤ} (h : modular_event_bound τ E V) (h' : modular_event_bound τ' E' V) :
    thi_100 (fun ω => E ω ≠ E' ω) ≤ τ + τ' := by
  have hsub : {ω | E ω ≠ E' ω} ⊆ {ω | E ω ≠ derivation_residue_set m V ω} ∪ {ω | E' ω ≠ derivation_residue_set m V ω} := by
    intro ω hω
    by_contra hc
    simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at hc
    exact hω (hc.1.trans hc.2.symm)
  calc thi_100 (fun ω => E ω ≠ E' ω) = IntegralFieldRealization.real {ω | E ω ≠ E' ω} := rfl
    _ ≤ IntegralFieldRealization.real ({ω | E ω ≠ derivation_residue_set m V ω} ∪ {ω | E' ω ≠ derivation_residue_set m V ω}) := measureReal_mono hsub
    _ ≤ IntegralFieldRealization.real {ω | E ω ≠ derivation_residue_set m V ω} + IntegralFieldRealization.real {ω | E' ω ≠ derivation_residue_set m V ω} := measureReal_union_le _ _
    _ ≤ τ + τ' := add_le_add h.2 h'.2

theorem exists_prime_power_coordinate_pair {q : ℕ} [NeZero q] {X : characteristic_locus → ZMod q} (hX : siegel_uniformization_1 X) :
    ∃ E : characteristic_locus → ZMod m, modular_event_bound ((m : ℝ) / q) E (exists_uniform_adjoint_residual_bound X) := by
  classical
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  obtain ⟨Z, int_109, h_loc_11117⟩ := exists_independent_subset_rank_bound (ZMod m) hX.1
  have hXZ : Indep X Z := h_loc_11117.symm
  set k := q / m with hk
  have global_bound_of_local_estimates_1 : k * m ≤ q := Nat.div_mul_le_self q m
  have hrm : q - k * m < m := by
    have h1 : m * k + q % m = q := Nat.div_add_mod q m
    have h2 : q % m < m := Nat.mod_lt _ hm
    rw [mul_comm] at h1
    generalize k * m = t at *
    omega
  let B : ZMod q → Prop := fun x => k * m ≤ x.val
  let E : characteristic_locus → ZMod m := fun ω => if B (X ω) then Z ω else ((X ω).val : ZMod m)
  have h_loc_9729 : (Finset.univ.filter B).card = q - k * m := by
    rw [← Nat.card_Ico (k * m) q]
    refine Finset.card_bij (fun x _ => x.val) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, B] at hx
      exact Finset.mem_Ico.2 ⟨hx, ZMod.val_lt x⟩
    · intro a _ b _ h
      exact ZMod.val_injective q h
    · intro n hn
      rw [Finset.mem_Ico] at hn
      refine ⟨(n : ZMod q), ?_, ZMod.val_cast_of_lt hn.2⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, B, ZMod.val_cast_of_lt hn.2]
      exact hn.1
  have h_loc_18314 : ∀ c : ZMod m, (Finset.univ.filter fun x : ZMod q => ¬ B x ∧ ((x.val : ZMod m) = c)).card = k := by
    intro c
    have hc : ((Finset.range (k * m)).filter fun n => n ≡ c.val [MOD m]).card = k := by
      have h0 := Nat.count_modEq_card (k * m) hm c.val
      rw [Nat.count_eq_card_filter_range] at h0
      rw [h0, Nat.mul_div_cancel _ hm, Nat.mul_mod_left]
      simp
    refine Eq.trans ?_ hc
    refine Finset.card_bij (fun x _ => x.val) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, B, not_le] at hx
      refine Finset.mem_filter.2 ⟨Finset.mem_range.2 hx.1, ?_⟩
      exact (ZMod.natCast_eq_natCast_iff _ _ _).1 (hx.2.trans (ZMod.natCast_zmod_val c).symm)
    · intro a _ b _ h
      exact ZMod.val_injective q h
    · intro n hn
      rw [Finset.mem_filter, Finset.mem_range] at hn
      have hnq : n < q := lt_of_lt_of_le hn.1 global_bound_of_local_estimates_1
      refine ⟨(n : ZMod q), ?_, ZMod.val_cast_of_lt hnq⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, B, not_le, ZMod.val_cast_of_lt hnq]
      exact ⟨hn.1, ((ZMod.natCast_eq_natCast_iff _ _ _).2 hn.2).trans (ZMod.natCast_zmod_val c)⟩
  have h_loc_16472 : thi_100 (fun ω => B (X ω)) = ((q - k * m : ℕ) : ℝ) / q := by
    rw [uniform_event_pullback_eq hX B, complex_function_condition_2.thi_100, ZMod.card]
    congr 2
    convert h_loc_9729
  have h_loc_24612 : ∀ c : ZMod m, thi_100 (fun ω => ¬ B (X ω) ∧ ((X ω).val : ZMod m) = c) = (k : ℝ) / q := by
    intro c
    rw [uniform_event_pullback_eq hX (fun x => ¬ B x ∧ ((x.val : ZMod m) = c)), complex_function_condition_2.thi_100, ZMod.card]
    congr 2
    convert h_loc_18314 c
  have hloc : Loc E := (hX.1.exi_114 int_109.1).smooth_curve_pair_function fun ω ω' h => by
    simp only [Prod.mk.injEq] at h
    simp only [E, h.1, h.2]
  refine ⟨E, ⟨hloc, fun c => ?_⟩, ?_⟩
  · have hsplit : {ω | E ω = c} = {ω | B (X ω) ∧ Z ω = c} ∪ {ω | ¬ B (X ω) ∧ ((X ω).val : ZMod m) = c} := by
      ext ω
      simp only [E, Set.mem_setOf_eq, Set.mem_union]
      by_cases hb : B (X ω) <;> simp [hb]
    have hdisj : Disjoint {ω | B (X ω) ∧ Z ω = c} {ω | ¬ B (X ω) ∧ ((X ω).val : ZMod m) = c} := by
      rw [Set.disjoint_left]
      intro ω h1 h2
      exact h2.1 h1.1
    have hmeas : MeasurableSet {ω | ¬ B (X ω) ∧ ((X ω).val : ZMod m) = c} :=
      measurable_set_of_local (hX.1.smooth_curve_pair_function (observable_relation_comp_1 X fun x => ¬ B x ∧ ((x.val : ZMod m) = c)))
    have hind := independent_expectation_mul hXZ B (fun z => z = c)
    have hZc := int_109.2 c
    calc thi_100 (fun ω => E ω = c) = IntegralFieldRealization.real {ω | E ω = c} := rfl
      _ = IntegralFieldRealization.real {ω | B (X ω) ∧ Z ω = c} + IntegralFieldRealization.real {ω | ¬ B (X ω) ∧ ((X ω).val : ZMod m) = c} := by
        rw [hsplit, measureReal_union hdisj hmeas]
      _ = thi_100 (fun ω => B (X ω)) * thi_100 (fun ω => Z ω = c) +
          thi_100 (fun ω => ¬ B (X ω) ∧ ((X ω).val : ZMod m) = c) := by
        rw [← hind]; rfl
      _ = 1 / Fintype.card (ZMod m) := by
        rw [h_loc_16472, hZc, h_loc_24612 c, ZMod.card, Nat.cast_sub global_bound_of_local_estimates_1, Nat.cast_mul]
        have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
        have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
        field_simp
        ring
  · have hsub : {ω | E ω ≠ derivation_residue_set m (exists_uniform_adjoint_residual_bound X) ω} ⊆ {ω | B (X ω)} := by
      intro ω hω
      by_contra hb
      apply hω
      have hb' : ¬ B (X ω) := hb
      simp only [E, if_neg hb', derivation_residue_set, exists_uniform_adjoint_residual_bound, Int.cast_natCast]
    calc thi_100 (fun ω => E ω ≠ derivation_residue_set m (exists_uniform_adjoint_residual_bound X) ω) = IntegralFieldRealization.real {ω | E ω ≠ derivation_residue_set m (exists_uniform_adjoint_residual_bound X) ω} := rfl
      _ ≤ IntegralFieldRealization.real {ω | B (X ω)} := measureReal_mono hsub
      _ = ((q - k * m : ℕ) : ℝ) / q := h_loc_16472
      _ ≤ (m : ℝ) / q := by
        apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg q)
        exact_mod_cast hrm.le

end com_125
