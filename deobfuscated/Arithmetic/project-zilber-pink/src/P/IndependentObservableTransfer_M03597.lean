module
public import P.ArithmeticFunctionFamily_M65123

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace com_125.Field.Quantitative_1.FiniteMeasureComparison
open Ari_102 Ari_102.PrimeLocalAnalysis

theorem independent_observable_transfer {Γ Δ Θ ρ : Type} [Fintype Γ] [Fintype Δ] [Fintype ρ] [Nonempty ρ] [DecidableEq ρ]
    {W : characteristic_locus → Γ} {X : characteristic_locus → Δ} {Z : characteristic_locus → Θ} (hW : Loc W) (hX : siegel_uniformization_1 X) (hi : Indep X W) (int_109 : observable_relation Z W)
    (G : Γ → Δ → ρ) {τ : ℝ}
    (hG : ∀ (w : Γ) (S : Finset ρ), ((Finset.univ.filter fun x => G w x ∈ S).card : ℝ) / Fintype.card Δ ≤
      (S.card : ℝ) / Fintype.card ρ + τ) :
    ∃ E : characteristic_locus → ρ, siegel_uniformization_1 E ∧ Indep E Z ∧ thi_100 (fun o => E o ≠ G (W o) (X o)) ≤ τ := by
  classical
  have h_loc_18142 : Loc Z := by
    obtain ⟨I, hI⟩ := hW
    exact ⟨I, fun x y h => int_109 x y (hI h)⟩
  have hV : Loc fun o => G (W o) (X o) := ResidueSums.loc_map_two hW hX.1 G
  refine ResidueSums.exists_exceptional_set_of_average_bound h_loc_18142 hV fun A => ?_
  have key : ∀ w : Γ, thi_100 (fun o => (Z o, G (W o) (X o)) ∈ A ∧ W o = w) ≤
      (𝔼 c : ρ, thi_100 fun o => (Z o, c) ∈ A ∧ W o = w) + τ * thi_100 (fun o => W o = w) := by
    intro w
    by_cases hw : ∃ o, W o = w
    · obtain ⟨h_loc_18639, h_loc_21922⟩ := hw
      set S : Finset ρ := Finset.univ.filter fun r => (Z h_loc_18639, r) ∈ A with hS
      have hz : ∀ o, W o = w → Z o = Z h_loc_18639 := fun o ho => int_109 o h_loc_18639 (ho.trans h_loc_21922.symm)
      have h1 : thi_100 (fun o => (Z o, G (W o) (X o)) ∈ A ∧ W o = w) =
          thi_100 (fun o => G w (X o) ∈ S ∧ W o = w) := by
        apply ResidueSums.frame_matrix_congr
        intro o
        constructor
        · rintro ⟨h, h'⟩
          refine ⟨?_, h'⟩
          simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [← hz o h', ← h']
          exact h
        · rintro ⟨h, h'⟩
          refine ⟨?_, h'⟩
          simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and] at h
          rw [hz o h', h']
          exact h
      have h2 : thi_100 (fun o => G w (X o) ∈ S ∧ W o = w) =
          thi_100 (fun o => G w (X o) ∈ S) * thi_100 (fun o => W o = w) :=
        ResidueSums.independent_event_factorization hi (fun x => G w x ∈ S) w
      have h3 : thi_100 (fun o => G w (X o) ∈ S) =
          ((Finset.univ.filter fun x => G w x ∈ S).card : ℝ) / Fintype.card Δ := by
        rw [ResidueSums.event_measure_eq_average hX (fun x => G w x ∈ S), Fintype.expect_eq_sum_div_card]
        congr 1
        convert Finset.sum_boole (R := ℝ) (fun i => G w i ∈ S) Finset.univ using 1
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases h : G w i ∈ S <;> simp [h]
      have h4 : ∀ c : ρ, thi_100 (fun o => (Z o, c) ∈ A ∧ W o = w) =
          if c ∈ S then thi_100 (fun o => W o = w) else 0 := by
        intro c
        by_cases hc : c ∈ S
        · simp only [hc, ↓reduceIte]
          apply ResidueSums.frame_matrix_congr
          intro o
          simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and] at hc
          constructor
          · exact fun h => h.2
          · intro h
            exact ⟨by rw [hz o h]; exact hc, h⟩
        · simp only [hc, ↓reduceIte]
          apply ResidueSums.measure_eq_zero_of_forall_not_1
          rintro o ⟨h, h'⟩
          apply hc
          simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [← hz o h']
          exact h
      have h5 : (𝔼 c : ρ, thi_100 fun o => (Z o, c) ∈ A ∧ W o = w) =
          (S.card : ℝ) / Fintype.card ρ * thi_100 (fun o => W o = w) := by
        simp_rw [h4]
        rw [Fintype.expect_eq_sum_div_card, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
          nsmul_eq_mul]
        ring
      rw [h1, h2, h3, h5]
      have hp := ResidueSums.frame_weight_nonneg (fun o => W o = w)
      calc ((Finset.univ.filter fun x => G w x ∈ S).card : ℝ) / Fintype.card Δ * thi_100 (fun o => W o = w)
          ≤ ((S.card : ℝ) / Fintype.card ρ + τ) * thi_100 (fun o => W o = w) :=
            mul_le_mul_of_nonneg_right (hG w S) hp
        _ = (S.card : ℝ) / Fintype.card ρ * thi_100 (fun o => W o = w) + τ * thi_100 (fun o => W o = w) := by ring
    · push Not at hw
      have e1 : thi_100 (fun o => (Z o, G (W o) (X o)) ∈ A ∧ W o = w) = 0 :=
        ResidueSums.measure_eq_zero_of_forall_not_1 fun o h => hw o h.2
      have e2 : ∀ c : ρ, thi_100 (fun o => (Z o, c) ∈ A ∧ W o = w) = 0 := fun c =>
        ResidueSums.measure_eq_zero_of_forall_not_1 fun o h => hw o h.2
      have spe_100 : thi_100 (fun o => W o = w) = 0 := ResidueSums.measure_eq_zero_of_forall_not_1 hw
      simp [e1, e2, spe_100]
  have h_loc_11739 : Loc fun o => (Z o, G (W o) (X o)) ∈ A := ResidueSums.loc_map_two h_loc_18142 hV fun a b => (a, b) ∈ A
  have h_loc_1817 : ∀ c : ρ, Loc fun o => (Z o, c) ∈ A := fun c =>
    ResidueSums.loc_map_two h_loc_18142 (ResidueSums.loc_const c) fun a b => (a, b) ∈ A
  rw [ResidueSums.sum_over_fibers_2 h_loc_11739 hW (s := Finset.univ) (fun _ => Finset.mem_univ _)]
  have hC : ∀ c : ρ, thi_100 (fun o => (Z o, c) ∈ A) = ∑ w, thi_100 (fun o => (Z o, c) ∈ A ∧ W o = w) := fun c =>
    ResidueSums.sum_over_fibers_2 (h_loc_1817 c) hW (fun _ => Finset.mem_univ _)
  have bounded_field_representation_one : ∑ w, thi_100 (fun o => W o = w) = 1 := by
    have h := ResidueSums.sum_over_fibers_2 (A := fun _ => True) (ResidueSums.loc_const True) hW (s := Finset.univ)
      (fun _ => Finset.mem_univ _)
    rw [ResidueSums.uniform_probability_true] at h
    rw [h]
    apply Finset.sum_congr rfl
    intro w _
    apply ResidueSums.frame_matrix_congr
    intro o
    simp
  calc ∑ w, thi_100 (fun o => (Z o, G (W o) (X o)) ∈ A ∧ W o = w)
      ≤ ∑ w, ((𝔼 c : ρ, thi_100 fun o => (Z o, c) ∈ A ∧ W o = w) + τ * thi_100 (fun o => W o = w)) :=
        Finset.sum_le_sum fun w _ => key w
    _ = (𝔼 c : ρ, thi_100 fun o => (Z o, c) ∈ A) + τ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, bounded_field_representation_one, mul_one]
        congr 1
        simp_rw [hC]
        rw [Finset.expect_sum_comm]

end com_125.Field.Quantitative_1.FiniteMeasureComparison
