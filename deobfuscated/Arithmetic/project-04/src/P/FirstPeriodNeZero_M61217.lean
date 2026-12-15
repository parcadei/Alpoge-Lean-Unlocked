module
public import P.ResiduePair_M46644

@[expose] public section

namespace Corollaries_1.zilber_pink_conjecture_1.ResidueLinearAlgebra_1

open AbcStatement_1 Real Module Matrix Complex
open scoped Classical

namespace period_matrix_independence_criterion

theorem first_period_ne_zero_2 (Λ : PeriodPair) : Λ.ω₁ ≠ 0 := by
  simpa using Λ.indep.ne_zero 0

theorem sum_norm_disjoint_torsion_values_le (h_loc_24266 : independence_mod_prime) {p : ℕ} [Fact p.Prime] {Λ : PeriodPair}
    {ι : Type} [Fintype ι] (T : ι → Finset (Fin 2 → ZMod p)) (h_loc_10644 : WeightedLatticeBasis Λ)
    (h0 : ∀ j, 0 ∉ T j) (hdisj : ∀ j k, j ≠ k → Disjoint (T j) (T k)) :
    ∑ j, ‖torsion_subset_value Λ (T j)‖ ≤ 180 * p ^ 4 / ‖Λ.ω₁‖ ^ 4 := by
  have hU : (0 : Fin 2 → ZMod p) ∉ Finset.univ.biUnion T := by
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, not_exists]
    exact h0
  have h_loc_7251 : (↑(Finset.univ : Finset ι) : Set ι).PairwiseDisjoint T :=
    fun j _ k _ hjk => hdisj j k hjk
  calc ∑ j, ‖torsion_subset_value Λ (T j)‖
      ≤ ∑ j, ∑ a ∈ T j, ‖6 * Λ.weierstrassP (scaled_period_vector Λ a) ^ 2 - Λ.g₂ / 2‖ :=
        Finset.sum_le_sum fun j _ => norm_sum_le _ _
    _ = ∑ a ∈ Finset.univ.biUnion T, ‖6 * Λ.weierstrassP (scaled_period_vector Λ a) ^ 2 - Λ.g₂ / 2‖ :=
        (Finset.sum_biUnion h_loc_7251).symm
    _ ≤ 180 * p ^ 4 / ‖Λ.ω₁‖ ^ 4 := h_loc_24266 p Λ _ h_loc_10644 hU

theorem sum_sq_le_sq_of_sum_le {ι : Type} [Fintype ι] (f : ι → ℝ) (B : ℝ) (hf : ∀ j, 0 ≤ f j)
    (hB : ∑ j, f j ≤ B) : ∑ j, f j ^ 2 ≤ B ^ 2 := by
  have hB0 : 0 ≤ B := (Finset.sum_nonneg fun j _ => hf j).trans hB
  calc ∑ j, f j ^ 2 ≤ ∑ j, B * f j := by
        refine Finset.sum_le_sum fun j _ => ?_
        have : f j ≤ B := (Finset.single_le_sum (fun k _ => hf k) (Finset.mem_univ j)).trans hB
        nlinarith [hf j]
    _ = B * ∑ j, f j := by rw [Finset.mul_sum]
    _ ≤ B * B := mul_le_mul_of_nonneg_left hB hB0
    _ = B ^ 2 := by ring

theorem bound_of_rank_and_norm {c s n d B P : ℝ} (hc : 0 ≤ c) (hn : 0 ≤ n)
    (hB : 0 < B) (hP : 0 < P) (hrank : c ^ 2 * d ≤ s * (c * B ^ 2)) (h_loc_15676 : P * B ^ 2 ≤ 10 ^ 4 * c * n * d) :
    P ≤ 10 ^ 4 * s * n := by
  have submodule_independence : 0 < B ^ 2 := by positivity
  rcases hc.eq_or_lt with h | h
  · subst h
    have : P * B ^ 2 ≤ 0 := by simpa using h_loc_15676
    nlinarith [mul_pos hP submodule_independence]
  · have hcd : c * d ≤ s * B ^ 2 := by
      have : c * (c * d) ≤ c * (s * B ^ 2) := by nlinarith
      exact le_of_mul_le_mul_left this h
    have : P * B ^ 2 ≤ (10 ^ 4 * s * n) * B ^ 2 := by
      calc P * B ^ 2 ≤ 10 ^ 4 * c * n * d := h_loc_15676
        _ = 10 ^ 4 * n * (c * d) := by ring
        _ ≤ 10 ^ 4 * n * (s * B ^ 2) := by gcongr
        _ = (10 ^ 4 * s * n) * B ^ 2 := by ring
    exact le_of_mul_le_mul_right this submodule_independence

end period_matrix_independence_criterion

open period_matrix_independence_criterion in
theorem prime_linear_independence_bound : prime_basis_condition := by
  intro h_loc_10636 h_loc_24266 p _ Λ A ι _ S x δ h_loc_10644 h0 log_height_add_le_of_finrank_le hmul hdisj hdiag h_loc_15676
  set B : ℝ := 180 * p ^ 4 / ‖Λ.ω₁‖ ^ 4
  obtain ⟨s, hli, trace_bound_of_entry_bounds⟩ :=
    h_loc_10636 ι (Matrix (Fin 2) (Fin 2) (ZMod p)) (fun i m => torsion_subset_value Λ (S i m)) x
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hB : 0 < B := by
    have : 0 < ‖Λ.ω₁‖ := norm_pos_iff.mpr (first_period_ne_zero_2 Λ)
    positivity
  have height_bihomogeneous_le : ∀ i, ∑ j, ‖torsion_subset_value Λ (S i (x j))‖ ^ 2 ≤ B ^ 2 := fun i =>
    sum_sq_le_sq_of_sum_le _ _ (fun _ => norm_nonneg _)
      (sum_norm_disjoint_torsion_values_le h_loc_24266 (fun j => S i (x j)) h_loc_10644 (fun j => h0 i _) (hdisj i))
  have htrace : ∑ i, torsion_subset_value Λ (S i (x i)) = (Fintype.card ι : ℂ) * δ := by
    simp [hdiag]
  have hrank : ((Fintype.card ι : ℝ)) ^ 2 * ‖δ‖ ^ 2 ≤ s.card * (Fintype.card ι * B ^ 2) := by
    have h1 : ‖∑ i, torsion_subset_value Λ (S i (x i))‖ ^ 2 = (Fintype.card ι : ℝ) ^ 2 * ‖δ‖ ^ 2 := by
      rw [htrace, norm_mul, Complex.norm_natCast, mul_pow]
    have h2 : ∑ i, ∑ j, ‖torsion_subset_value Λ (S i (x j))‖ ^ 2 ≤ Fintype.card ι * B ^ 2 := by
      calc ∑ i, ∑ j, ‖torsion_subset_value Λ (S i (x j))‖ ^ 2 ≤ ∑ _i : ι, B ^ 2 :=
            Finset.sum_le_sum fun i _ => height_bihomogeneous_le i
        _ = Fintype.card ι * B ^ 2 := by simp
    rw [← h1]
    exact trace_bound_of_entry_bounds.trans (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _))
  have h_loc_18314 : (p : ℝ) ^ 4 ≤ 10 ^ 4 * s.card * A.ncard :=
    bound_of_rank_and_norm (Nat.cast_nonneg _) (Nat.cast_nonneg _) hB
      (by positivity) hrank h_loc_15676
  refine ⟨s.card, fun k => S (s.equivFin.symm k), by exact_mod_cast h_loc_18314, fun k m => h0 _ m,
    fun k m a ha => log_height_add_le_of_finrank_le _ m a ha, fun k m g hg hu => hmul _ m g hg hu, ?_⟩
  exact hli.comp _ s.equivFin.symm.injective

end Corollaries_1.zilber_pink_conjecture_1.ResidueLinearAlgebra_1
