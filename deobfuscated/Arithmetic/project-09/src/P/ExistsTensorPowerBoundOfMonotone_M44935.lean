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
    ∀ᶠ u : ℕ in atTop, ∃ (L : Fin 3 → (MarkedLabel → Fin (2 ^ u)) → ℚ) (J : ℕ), 0 < J ∧ (J : ℝ) ≤ 2 ^ (δ * u) ∧
      bounded_embedding_set u J (L 0) ∧ MatrixSplittingConditions L (1 / 2 ^ (C₀ * u)) (2 ^ (8 * u)) := by
  have exi_115 : ∀ᶠ u : ℕ in atTop, ∃ J : ℕ, (J : ℝ) ≤ 2 ^ (δ * u) ∧ finite_approximation_condition_1 u J (1 / 2) (1 / 2 ^ ((C₀ + 5) * u)) := by
    by_contra hc
    refine h (finite_set_size_condition.rational_bound_monotone ⟨δ, C₀ + 5, hδ.1, (not_eventually.1 hc).mono fun u hu J blo_104 hI => ?_⟩)
    exact hu ⟨J, blo_104, hI⟩
  filter_upwards [exi_115, eventually_ge_atTop 2]
  rintro u ⟨J, blo_104, hI⟩ hu
  have hJ' : (J : ℝ) ≤ 2 ^ u := by
    rw [← Real.rpow_natCast]
    exact blo_104.trans (Real.rpow_le_rpow_of_exponent_le one_le_two (mul_le_of_le_one_left u.cast_nonneg hδ.2))
  obtain ⟨L, t, hL, hsplit⟩ := binary_sign_table_expansion hu hJ' hI
  rcases J.eq_zero_or_pos with rfl | h_loc_16021
  ·
    refine ⟨L, 1, one_pos, ?_, ⟨fun _ => 0, by simpa using hL, fun _ => ⟨0, u.zero_le, permutation_statistic_condition.exists_bounded_local_ideal_expansion.exists_residue_specialization⟩⟩, hsplit⟩
    exact_mod_cast Real.one_le_rpow one_le_two (mul_nonneg hδ.1.le u.cast_nonneg)
  · exact ⟨L, J, h_loc_16021, blo_104, ⟨_, hL, fun j => ⟨_, (t j).hp, (BasedComparisonFamily.smul _ _).trans (marked_label_block_equiv (t j)).exists_residue_specialization⟩⟩, hsplit⟩

private theorem tensor_comparison_of_dvd {Q : Type} [Fintype Q] {a q : ℕ} (h : a ∣ q) (T : (MarkedLabel → Q) → ℚ) :
    tensor_comparison ((q : ℚ) • T) ((a : ℚ) • T) := by
  obtain ⟨c, rfl⟩ := h
  simpa [smul_smul, mul_comm] using tensor_comparison.tensor_comparison_int_smul c ((a : ℚ) • T)

theorem exists_uniform_marked_label_bound {u J : ℕ} (blo_104 : 0 < J) (L : Fin 3 → (MarkedLabel → Fin (2 ^ u)) → ℚ) (hL : bounded_embedding_set u J (L 0)) :
    ∃ H : ℝ, 1 ≤ H ∧ ∀ (k : ℕ) (τ : Fin 3 → ℕ), τ 0 ≤ k →
      ∃ (R : Fin (u * k + 1) → (MarkedLabel → Fin k → Fin (2 ^ u)) → ℚ) (sz : Fin (u * k + 1) → Fin 4 → ℕ),
        prime_bound_finset_combination L k τ = ∑ P, R P ∧ ∀ P, (∀ i, 0 < sz P i) ∧ rational_family_comparison (H ^ k) (R P) (eval_section_eq_edge_sum marked_label fun i => Fin (sz P i)) ∧
          ∑ z, |(R P z : ℝ)| ≤ H ^ k ∧
          ∑ i, Real.log (sz P i) ≤ (2 * u * k + 2 * u * (k - τ 0) + 3 * k) * Real.log 2 + 3 * k * Real.log J := by
  obtain ⟨R, hR, hres⟩ := hL
  choose p hp hres using hres
  choose a ha hres using fun j => (hres j).exists_rational_comparison.choose_spec.imp fun _ h => And.intro h.1 h.2.2
  choose b hb hint using fun c => exists_bounded_integral_multiplier (L c)
  set q := (∏ j, a j) * ∏ c, b c with hq
  have tan_101 : 0 < q := Nat.mul_pos (prod_pos fun j _ => ha j) (prod_pos fun c _ => hb c)
  have tangent_size_one_of_height_axioms : (1 : ℝ) ≤ q := Nat.one_le_cast.2 tan_101
  have hL' : ∀ c, Integral (((q : ℚ) • L) c) := fun c =>
    (tensor_comparison_of_dvd ((dvd_prod_of_mem b (mem_univ c)).mul_left _) _).finite_monomial_family_bound (hint c)
  have hR' : ∀ j, permutation_statistic_condition marked_label (((q : ℚ) • R) j) fun e => 2 ^ ![p j, p j, u - p j, u - p j] e := fun j =>
    (tensor_comparison_of_dvd ((dvd_prod_of_mem a (mem_univ j)).mul_right _) _).trans (hres j)
  set B : ℝ := ∑ o, ∑ c, ∑ z, |(weighted_sum_on_count_fibre L R c o z : ℝ)| with hB
  have hB0 : 0 ≤ B := by positivity
  refine ⟨q + B, by linarith, fun k τ hτ => ⟨fun P => ∑ ν, if ∑ i, (ν i).elim 0 p = P.1 then uniform_bound_of_galois_measure L R τ ν else 0,
    fun P e => _, ?_, fun P => ⟨fun _ => ?_, ⟨q ^ k, pow_pos tan_101 k, ?_, ?_⟩, ?_, sum_log_block_bounds_le blo_104 hτ P⟩⟩⟩
  · rw [combination_eq_sum_measures hR, sum_comm]
    refine sum_congr rfl fun ν _ => ?_
    have : ∑ i, (ν i).elim 0 p ≤ u * k := by
      refine (sum_le_card_nsmul _ _ u fun i _ => ?_).trans_eq (by simp [mul_comm])
      cases ν i <;> simp [hp]
    rw [Fintype.sum_eq_single (⟨_, Nat.lt_succ_of_le this⟩ : Fin (u * k + 1)), ite_eq_left rfl]
    exact fun P hP => ite_eq_right fun h => hP (Fin.ext h.symm)
  · positivity
  · rw [Nat.cast_pow]
    exact pow_le_pow_left₀ (by positivity) (by linarith) k
  · simpa [measure_term_smul, smul_sum] using permutation_statistic_sum (k := k) (Fintype.card_fin _) hL' hp hR' τ P
  · refine le_trans ?_ ((sum_abs_measure_le_pow τ).trans (pow_le_pow_left₀ hB0 (by linarith) k))
    rw [sum_comm]
    refine sum_le_sum fun z _ => ?_
    simp only [Finset.sum_apply, Rat.cast_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun ν _ => ?_)
    split_ifs <;> simp

theorem rational_family_estimate {g : ℕ} {Q Λ : Type} [Fintype Q] [DecidableEq Q] [Nonempty Q] [Fintype Λ] [DecidableEq Λ]
    (R : EquivariantResidueModel g → (MarkedLabel → Q) → ℚ) (sz : EquivariantResidueModel g → Fin 4 → ℕ) (log_height_le_of_size_bound : ∀ s i, 0 < sz s i) {H : ℝ}
    (hR : ∀ s, rational_family_comparison H (R s) (eval_section_eq_edge_sum marked_label fun i => Fin (sz s i))) (π : PairedFrameCondition g → Λ) (hm : Moc_101 g → Λ) :
    rational_family_comparison (H ^ g ^ 2) (push hm (exists_biquadratic_expansion R))
      (eval_section_eq_edge_sum (E := EquivariantResidueModel g × Fin 4 ⊕ Moc_101 g)
        (Sum.elim (fun w b => π (marked_residue_condition w.1 (marked_label w.2 b))) fun e b => cond b (hm e) (π (measure_condition_of_local_transfer e)))
        fun w => Fin (Sum.elim (fun w => sz w.1 w.2) (fun _ => Fintype.card Q) w)) := by
  choose q hq h_mem_18 hR using hR
  refine ⟨∏ s, q s, prod_pos fun s _ => hq s, ?_, ?_⟩
  · rw [Nat.cast_prod]
    exact (prod_le_prod₀ (fun s _ => (q s).cast_nonneg) fun s _ => h_mem_18 s).trans_eq (by simp)
  · have := tensor_comparison_size_bound marked_label _ sz log_height_le_of_size_bound hR π hm
    rw [biquadratic_expansion_smul] at this
    rw [Nat.cast_prod]
    exact this

end finite_index_family_2

end Ari_102
