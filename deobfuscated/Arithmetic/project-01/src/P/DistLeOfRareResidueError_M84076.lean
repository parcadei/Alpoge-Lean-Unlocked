import Mathlib
import P.EvalPeriodCoordinateSubEqZero_M10237

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace residue_matrix_condition_6.WeierstrassPolynomials_1.PowerSeriesIdeal

open MvPowerSeries residue_matrix_condition_6.WeierstrassPolynomials_1 residue_matrix_condition_6.WeierstrassPolynomials_1.Z residue_matrix_condition_6.WeierstrassPolynomials_1.MatrixSubspaces_2 residue_matrix_condition_6.WeierstrassPolynomials_1.PolynomialDifferentiation

noncomputable section

def generated_degree_bound_1 (i : Fin 4) (k : ℕ) : GeneratedDegreeBound :=
  if k % 2 = 0 then definable_exists_coordinates i ^ (k / 2) else definable_exists_coordinates i ^ ((k - 3) / 2) * integer_constraint_entry i

def dist_le_of_rare_residue_error (J : Finset (Fin 4)) (K : ℕ) (n : ↥J → Fin (K + 1)) : GeneratedDegreeBound := ∏ i : ↥J, generated_degree_bound_1 i (n i)

theorem weighted_index_image (J : Finset (Fin 4)) (K : ℕ) (a b : Fin 4 → ℕ) (h : exponent_pair_condition J K a b)
    (hb : ∀ i, b i ≤ 1) :
    compare_compatible_matrix_images a b = dist_le_of_rare_residue_error J K (fun i => ⟨2 * a i + 3 * b i, Nat.lt_succ_of_le (h.2 i)⟩) := by
  rw [compare_compatible_matrix_images, dist_le_of_rare_residue_error, Finset.prod_coe_sort J (fun i => generated_degree_bound_1 i (2 * a i + 3 * b i))]
  symm
  rw [Finset.prod_subset (Finset.subset_univ J)]
  · refine Finset.prod_congr rfl fun i _ => ?_
    rw [generated_degree_bound_1]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hb i) with h0 | h1
    · rw [h0]
      have : (2 * a i + 3 * 0) % 2 = 0 := by omega
      rw [if_pos this, show (2 * a i + 3 * 0) / 2 = a i by omega]
      simp
    · rw [h1]
      have : ¬ (2 * a i + 3 * 1) % 2 = 0 := by omega
      rw [if_neg this, show (2 * a i + 3 * 1 - 3) / 2 = a i by omega, pow_one]
  · intro i _ hi
    rw [(h.1 i hi).1, (h.1 i hi).2]
    simp [generated_degree_bound_1]

theorem period_polynomial_degree_lt_four {l : ℂ} (Λ : PeriodPairCorrespondence l) (i : Fin 4) : (Λ.trace_mul_nilpotent_eq_zero i).natDegree < 4 := by
  have := nat_degree_cubic_le (Λ.eval_sum_elim_eq_algebra_map_mul i) (exists_adjoin_generator_smul_sq l)
  rw [PeriodPairCorrespondence.trace_mul_nilpotent_eq_zero]
  omega

theorem reduce {l : ℂ} (Λ : PeriodPairCorrespondence l) (J : Finset (Fin 4)) (K : ℕ) {V : Type} [AddCommGroup V]
    [Module ℂ V] (Ψ : GeneratedDegreeBound →ₗ[ℂ] V)
    (hΨ : ∀ q, ∀ i ∈ J, Ψ (q * (integer_constraint_entry i ^ 2 - Polynomial.aeval (definable_exists_coordinates i) (Λ.trace_mul_nilpotent_eq_zero i))) = 0) :
    ∀ a b, exponent_pair_condition J K a b → Ψ (compare_compatible_matrix_images a b) ∈ Submodule.span ℂ (Set.range fun n => Ψ (dist_le_of_rare_residue_error J K n)) := by
  classical
  have main : ∀ N, ∀ a b, ∑ i, b i = N → exponent_pair_condition J K a b →
      Ψ (compare_compatible_matrix_images a b) ∈ Submodule.span ℂ (Set.range fun n => Ψ (dist_le_of_rare_residue_error J K n)) := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
      intro a b hN h
      by_cases hb : ∀ i, b i ≤ 1
      · rw [weighted_index_image J K a b h hb]
        exact Submodule.subset_span ⟨_, rfl⟩
      · push Not at hb
        obtain ⟨i, hi⟩ := hb
        have h_loc_702 : i ∈ J := by
          by_contra hn
          have := (h.1 i hn).2
          omega
        set b' : Fin 4 → ℕ := Function.update b i (b i - 2) with hb'
        have h_ne_zero_1195 : b = b' + Pi.single i 2 := by
          funext j
          by_cases hj : j = i
          · subst hj
            simp [hb']
            omega
          · simp [hb', hj]
        have hsum : ∑ j, b j = ∑ j, b' j + 2 := by
          rw [h_ne_zero_1195]
          simp only [Pi.add_apply]
          rw [Finset.sum_add_distrib]
          simp
        have h_monic_17 : compare_compatible_matrix_images a b = compare_compatible_matrix_images a b' * integer_constraint_entry i ^ 2 := by
          rw [h_ne_zero_1195, show a = a + 0 by simp, matrix_character_add, ← Pi.single_zero i, mixed_monomial_single]
          simp
        have uniform_intermediate_valuation_condition_1 : ∀ k : ℕ, k ≤ 3 → Ψ (compare_compatible_matrix_images (a + Pi.single i k) b') ∈
            Submodule.span ℂ (Set.range fun n => Ψ (dist_le_of_rare_residue_error J K n)) := by
          intro k hk
          refine ih (∑ j, b' j) (by omega) _ _ rfl ⟨fun j hj => ?_, fun j => ?_⟩
          · have hji : j ≠ i := fun e => hj (e ▸ h_loc_702)
            simp [hb', hji, (h.1 j hj).1, (h.1 j hj).2]
          · have := h.2 j
            by_cases hj : j = i
            · subst hj
              simp [hb']
              omega
            · simp [hb', hj]
              omega
        have h_loc_11649 := hΨ (compare_compatible_matrix_images a b') i h_loc_702
        rw [mul_sub, map_sub, sub_eq_zero] at h_loc_11649
        rw [h_monic_17, h_loc_11649, Polynomial.aeval_eq_sum_range' (period_polynomial_degree_lt_four Λ i), Finset.mul_sum,
          map_sum]
        refine Submodule.sum_mem _ fun k hk => ?_
        have prime_measure_eq_4 : k ≤ 3 := by
          have := Finset.mem_range.mp hk
          omega
        rw [mul_smul_comm, map_smul]
        refine Submodule.smul_mem _ _ ?_
        have : compare_compatible_matrix_images a b' * definable_exists_coordinates i ^ k = compare_compatible_matrix_images (a + Pi.single i k) b' := by
          rw [show b' = b' + 0 by simp, matrix_character_add, ← Pi.single_zero i, mixed_monomial_single]
          simp
        rw [this]
        exact uniform_intermediate_valuation_condition_1 k prime_measure_eq_4
  intro a b h
  exact main _ a b rfl h

theorem finrank_span_polynomial_images_le (J : Finset (Fin 4)) (K : ℕ) {V : Type} [AddCommGroup V] [Module ℂ V]
    (Ψ : GeneratedDegreeBound →ₗ[ℂ] V) :
    Module.finrank ℂ (Submodule.span ℂ (Set.range fun n => Ψ (dist_le_of_rare_residue_error J K n))) ≤ (K + 1) ^ J.card := by
  have := finrank_range_le_card (R := ℂ) (fun n : ↥J → Fin (K + 1) => Ψ (dist_le_of_rare_residue_error J K n))
  rw [Set.finrank] at this
  simpa [Fintype.card_fun, Fintype.card_coe, Fintype.card_fin] using this

def nat_value_at_fin_index (σ T' k : ℕ) {m : ℕ} (j : Fin m) : ℕ := if (j : ℕ) < σ then k * T' else k

def bounded_multi_index {m : ℕ} (a : Fin m → ℕ) (ν : (j : Fin m) → Fin (a j)) : Fin m →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun j => (ν j : ℕ)

theorem fin_choice_apply {m : ℕ} (a : Fin m → ℕ) (ν : (j : Fin m) → Fin (a j)) (j : Fin m) :
    bounded_multi_index a ν j = ν j := rfl

theorem multi_index_injective {m : ℕ} (a : Fin m → ℕ) : Function.Injective (bounded_multi_index a) := by
  intro ν ν' h
  funext j
  exact Fin.ext (by rw [← fin_choice_apply, ← fin_choice_apply, h])

theorem weight_multi_index_lt (σ T' k : ℕ) {m : ℕ} (hm : m ≤ 4) (hk : 1 ≤ k) (hT : 1 ≤ T')
    (ν : (j : Fin m) → Fin (nat_value_at_fin_index σ T' k j)) :
    Finsupp.weight (wt σ T') (bounded_multi_index (nat_value_at_fin_index σ T' k) ν) < 4 * k * T' := by
  rw [weight_of_column_sums]
  have h_loc_5629 : ∀ j : Fin m, bounded_multi_index (nat_value_at_fin_index σ T' k) ν j * wt σ T' j ≤ k * T' - 1 := by
    intro j
    rw [fin_choice_apply]
    have hν := (ν j).isLt
    unfold nat_value_at_fin_index at hν
    unfold wt
    split_ifs at hν ⊢ with h
    · omega
    · have : (ν j : ℕ) ≤ k - 1 := by omega
      calc (ν j : ℕ) * T' ≤ (k - 1) * T' := Nat.mul_le_mul_right _ this
        _ = k * T' - T' := by rw [Nat.sub_mul, one_mul]
        _ ≤ k * T' - 1 := by omega
  have hs := Finset.sum_le_card_nsmul Finset.univ _ _ (fun j _ => h_loc_5629 j)
  rw [Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hs
  have h_mem_1543 : 1 ≤ k * T' := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have : m * (k * T' - 1) ≤ 4 * (k * T' - 1) := Nat.mul_le_mul_right _ hm
  have e : 4 * k * T' = 4 * (k * T') := by ring
  rw [e]
  omega

theorem card_index_box (σ T' k : ℕ) {m : ℕ} (hσ : σ ≤ m) :
    Fintype.card ((j : Fin m) → Fin (nat_value_at_fin_index σ T' k j)) = k ^ m * T' ^ σ := by
  rw [Fintype.card_pi]
  simp only [Fintype.card_fin]
  show ∏ i : Fin m, (if (i : ℕ) < σ then k * T' else k) = _
  rw [Fin.prod_univ_eq_prod_range (fun j => if j < σ then k * T' else k) m]
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hσ
  rw [Finset.prod_range_add]
  have h1 : ∏ x ∈ Finset.range σ, (if x < σ then k * T' else k) = (k * T') ^ σ := by
    rw [Finset.prod_congr rfl fun x hx => if_pos (Finset.mem_range.mp hx), Finset.prod_const,
      Finset.card_range]
  have h2 : ∏ x ∈ Finset.range r, (if σ + x < σ then k * T' else k) = k ^ r := by
    rw [Finset.prod_congr rfl fun x _ => if_neg (by omega), Finset.prod_const, Finset.card_range]
  rw [h1, h2, mul_pow, pow_add]
  ring

end

end residue_matrix_condition_6.WeierstrassPolynomials_1.PowerSeriesIdeal
