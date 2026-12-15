module

public import P.Value_M32970
public import P.ExpansionSumOverChoices_M22577
public import P.MarkedResiduePairRelation_M04763
public import P.ExistsUniformValuationBoundOfIsAlgebra_M72789
import P.SumAbsLeCardPowMul_M17755
import P.WeightedSumOnCountFibre_M99455
import P.BiquadraticExpansionSmul_M13801

@[expose] public section

open Finset Filter Topology

namespace Ari_102

namespace finite_index_family_2

def bounded_embedding_set (u J : ℕ) (D : (MarkedLabel → Fin (2 ^ u)) → ℚ) : Prop :=
  ∃ R : Fin J → (MarkedLabel → Fin (2 ^ u)) → ℚ, D = ∑ j, R j ∧ ∀ j, ∃ p ≤ u,
    BasedComparisonFamily (R j) (eval_section_eq_edge_sum marked_label fun i => Fin (2 ^ ![p, p, u - p, u - p] i))

theorem exists_tensor_power_bound_of_monotone (h : ¬ finite_set_bound_condition) {δ : ℝ} (hδ : δ ∈ Set.Ioc (0 : ℝ) 1) (C₀ : ℕ) :
    ∀ᶠ u : ℕ in atTop, ∃ (L : Fin 3 → (MarkedLabel → Fin (2 ^ u)) → ℚ) (J : ℕ), 0 < J ∧
      (J : ℝ) ≤ 2 ^ (δ * u) ∧
      bounded_embedding_set u J (L 0) ∧ MatrixSplittingConditions L (1 / 2 ^ (C₀ * u)) (2 ^ (8 * u)) := by
  filter_upwards [not_frequently.1 fun H => h (finite_set_size_condition.rational_bound_monotone ⟨δ, C₀ + 5, hδ.1, H⟩),
    eventually_ge_atTop 2] with u hu hu2
  push_neg at hu
  obtain ⟨J, blo_104, hR⟩ := hu
  have h_loc_3793 : (J : ℝ) ≤ 2 ^ u := blo_104.trans <| by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two (mul_le_of_le_one_left u.cast_nonneg hδ.2)
  obtain ⟨L, t, h_lt_325, hS⟩ := binary_sign_table_expansion hu2 h_loc_3793 hR
  rcases Nat.eq_zero_or_pos J with rfl | h_loc_16021
  · exact ⟨L, 1, one_pos,
      by exact_mod_cast Real.one_le_rpow one_le_two (mul_nonneg hδ.1.le u.cast_nonneg),
      ⟨fun _ => 0, by simpa using h_lt_325, fun _ => ⟨0, u.zero_le, permutation_statistic_condition.exists_bounded_local_ideal_expansion.exists_residue_specialization⟩⟩, hS⟩
  · exact ⟨L, J, h_loc_16021, blo_104, ⟨_, h_lt_325, fun j => ⟨(t j).p, (t j).hp,
      (BasedComparisonFamily.smul _ _).trans (marked_label_block_equiv (t j)).exists_residue_specialization⟩⟩, hS⟩

private theorem tensor_comparison_of_dvd {Q : Type} [Fintype Q] {a q : ℕ} (h : a ∣ q) (T : (MarkedLabel → Q) → ℚ) :
    tensor_comparison ((q : ℚ) • T) ((a : ℚ) • T) := by
  obtain ⟨c, rfl⟩ := h
  simpa [smul_smul, mul_comm] using tensor_comparison.tensor_comparison_int_smul (c : ℤ) ((a : ℚ) • T)

theorem exists_uniform_marked_label_bound {u J : ℕ} (blo_104 : 0 < J) (L : Fin 3 → (MarkedLabel → Fin (2 ^ u)) → ℚ)
    (hL : bounded_embedding_set u J (L 0)) :
    ∃ H : ℝ, 1 ≤ H ∧ ∀ (k : ℕ) (τ : Fin 3 → ℕ), τ 0 ≤ k →
      ∃ (R : Fin (u * k + 1) → (MarkedLabel → Fin k → Fin (2 ^ u)) → ℚ) (sz : Fin (u * k + 1) → Fin 4 → ℕ),
        prime_bound_finset_combination L k τ = ∑ P, R P ∧ ∀ P, (∀ i, 0 < sz P i) ∧
          rational_family_comparison (H ^ k) (R P) (eval_section_eq_edge_sum marked_label fun i => Fin (sz P i)) ∧
          ∑ z, |(R P z : ℝ)| ≤ H ^ k ∧
          ∑ i, Real.log (sz P i) ≤
            (2 * u * k + 2 * u * (k - τ 0) + 3 * k) * Real.log 2 + 3 * k * Real.log J := by
  obtain ⟨R₀, hR₀, hp⟩ := hL
  choose p hpu h_loc_5310 using hp
  choose H a ha0 h_mem_2390 h_mem_970 using fun j => (h_loc_5310 j).exists_rational_comparison
  choose b analytic_polynomial_condition_of_special_linear hb using fun c => exists_bounded_integral_multiplier (L c)
  obtain ⟨q, hqa, hqb, tan_101⟩ : ∃ q : ℕ, (∀ j, a j ∣ q) ∧ (∀ c, b c ∣ q) ∧ 0 < q :=
    ⟨_, fun j => (dvd_prod_of_mem a (mem_univ j)).mul_right _,
      fun c => (dvd_prod_of_mem b (mem_univ c)).mul_left _,
      Nat.mul_pos (prod_pos fun j _ => ha0 j) (prod_pos fun c _ => analytic_polynomial_condition_of_special_linear c)⟩
  set B : ℝ := ∑ o, ∑ c, ∑ z, |(weighted_sum_on_count_fibre L R₀ c o z : ℝ)|
  have hB0 : 0 ≤ B := by positivity
  refine ⟨q + B, le_add_of_le_of_nonneg (by exact_mod_cast tan_101) hB0, fun k τ hτ =>
    ⟨fun P => ∑ ν : Fin k → Option (Fin J),
      if ∑ i, (ν i).elim 0 p = (P : ℕ) then uniform_bound_of_galois_measure L R₀ τ ν else 0,
    fun P i => ((J + 1) ^ k) ^ ![1, 1, 1, 0] i * 2 ^ (![min (P : ℕ) (u * τ 0),
      min (P : ℕ) (u * τ 0), u * τ 0 - P, u * τ 0 - P] i + u * (k - τ 0) * ![1, 1, 2, 0] i),
    ?_, fun P => ⟨fun i => by positivity,
      ⟨q ^ k, pow_pos tan_101 k, by push_cast; gcongr; linarith, ?_⟩, ?_, sum_log_block_bounds_le blo_104 hτ P⟩⟩⟩
  · rw [combination_eq_sum_measures hR₀ τ, sum_comm]
    refine sum_congr rfl fun ν _ => ?_
    rw [Fintype.sum_eq_single ⟨∑ i, (ν i).elim 0 p, (sum_le_card_nsmul _ _ u
      fun i _ => by cases ν i <;> simp [hpu]).trans_lt (by simp [mul_comm])⟩ fun P hP =>
      ite_eq_right_iff.2 fun h => (hP (Fin.ext h.symm)).elim]
    simp
  · push_cast
    simpa only [measure_term_smul, smul_sum, smul_ite, smul_zero] using permutation_statistic_sum (k := k)
      (L := (q : ℚ) • L) (R := (q : ℚ) • R₀) (Fintype.card_fin _)
      (fun c => (tensor_comparison_of_dvd (hqb c) (L c)).finite_monomial_family_bound (hb c)) hpu
      (fun j => (tensor_comparison_of_dvd (hqa j) (R₀ j)).trans (h_mem_970 j)) τ P
  · refine (sum_le_sum fun z _ => ?_).trans (sum_comm.trans_le ((sum_abs_measure_le_pow τ).trans
      (pow_le_pow_left₀ hB0 (by linarith) k)))
    simp only [Finset.sum_apply, Rat.cast_sum]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun ν _ => by split_ifs <;> simp)

theorem rational_family_estimate {g : ℕ} {Q Λ : Type} [Fintype Q] [DecidableEq Q] [Nonempty Q] [Fintype Λ]
    [DecidableEq Λ] (R : EquivariantResidueModel g → (MarkedLabel → Q) → ℚ) (sz : EquivariantResidueModel g → Fin 4 → ℕ) (log_height_le_of_size_bound : ∀ s i, 0 < sz s i)
    {H : ℝ} (hR : ∀ s, rational_family_comparison H (R s) (eval_section_eq_edge_sum marked_label fun i => Fin (sz s i))) (π : PairedFrameCondition g → Λ)
    (hm : Moc_101 g → Λ) :
    rational_family_comparison (H ^ g ^ 2) (push hm (exists_biquadratic_expansion R))
      (eval_section_eq_edge_sum (E := EquivariantResidueModel g × Fin 4 ⊕ Moc_101 g)
        (Sum.elim (fun w b => π (marked_residue_condition w.1 (marked_label w.2 b))) fun e b => cond b (hm e) (π (measure_condition_of_local_transfer e)))
        fun w => Fin (Sum.elim (fun w => sz w.1 w.2) (fun _ => Fintype.card Q) w)) := by
  choose q tan_101 h_mem_18 hq using hR
  refine ⟨∏ s, q s, prod_pos fun s _ => tan_101 s, ?_, ?_⟩ <;> push_cast
  · exact (prod_le_prod₀ (fun s _ => by positivity) fun s _ => h_mem_18 s).trans_eq (by simp)
  · have hz := tensor_comparison_size_bound marked_label (fun s => (q s : ℚ) • R s) sz log_height_le_of_size_bound hq π hm
    simp only [biquadratic_expansion_smul] at hz
    exact hz

end finite_index_family_2

end Ari_102
