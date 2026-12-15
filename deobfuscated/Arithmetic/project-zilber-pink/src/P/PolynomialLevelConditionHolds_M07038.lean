module
public import P.PairedMonomialIndex_M74252

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

variable {g M : ℕ}

private lemma derivation_index_cast (hM : 0 < M) {m : (Der_100 g M ⊕ Der_100 g M) →₀ ℕ}
    (n : paired_monomial_index m → Fin g → ℤ) (s : paired_monomial_index m) (j : Fin g) :
    (M : ℚ) * rational_lattice_coordinate n s j =
      (((M : ℤ) * n s j + (((underlying_derivation_index s).1 j : ℕ) : ℤ) : ℤ) : ℚ) := by
  have hM' : (M : ℚ) ≠ 0 := by exact_mod_cast hM.ne'
  simp only [rational_lattice_coordinate]
  push_cast
  field_simp

private lemma derivation_index_sum_identity (hM : 0 < M) {m : (Der_100 g M ⊕ Der_100 g M) →₀ ℕ}
    (n : paired_monomial_index m → Fin g → ℤ) :
    paired_monomial_phase n = complex_level_coefficient M 1 ^ (∑ s, ∑ j,
      ((M : ℤ) * n s j + (((underlying_derivation_index s).1 j : ℕ) : ℤ)) *
        (((underlying_derivation_index s).2 j : ℕ) : ℤ)) := by
  have hM' : (M : ℚ) ≠ 0 := by exact_mod_cast hM.ne'
  have hq : (∑ s, ∑ j, rational_lattice_coordinate n s j * (((underlying_derivation_index s).2 j : ℕ) : ℚ) / M : ℚ) =
      ((∑ s, ∑ j, ((M : ℤ) * n s j + (((underlying_derivation_index s).1 j : ℕ) : ℤ)) *
        (((underlying_derivation_index s).2 j : ℕ) : ℤ) : ℤ) : ℚ) / ((M ^ 2 : ℕ) : ℚ) := by
    rw [eq_div_iff (by positivity), Finset.sum_mul]
    push_cast
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h := derivation_index_cast hM n s j
    push_cast at h
    rw [← h]
    field_simp
  rw [paired_monomial_phase, hq, complex_level_coefficient, ← Complex.exp_int_mul]
  congr 1
  push_cast
  ring

private lemma paired_coefficient_mem_coefficient_field (hM : 0 < M) {m : (Der_100 g M ⊕ Der_100 g M) →₀ ℕ}
    (n : paired_monomial_index m → Fin g → ℤ) : paired_monomial_phase n ∈ coefficient_field M := by
  rw [derivation_index_sum_identity hM]
  exact Subfield.zpow_mem (coefficient_field M)
    (Subfield.subset_closure (Set.mem_singleton (complex_level_coefficient M 1))) _

private lemma rational_matrix_of_vectors_symmetric {m : (Der_100 g M ⊕ Der_100 g M) →₀ ℕ}
    (n : paired_monomial_index m → Fin g → ℤ) : (rational_matrix_of_vectors n).IsSymm := by
  ext j k
  simp [rational_matrix_of_vectors, Matrix.sum_apply, mul_comm]

private lemma level_sq_mul_matrix_entry_den_eq_one (hM : 0 < M)
    {m : (Der_100 g M ⊕ Der_100 g M) →₀ ℕ} (n : paired_monomial_index m → Fin g → ℤ)
    (j k : Fin g) : (((M ^ 2 : ℕ) : ℚ) * rational_matrix_of_vectors n j k).den = 1 := by
  have h : ((M ^ 2 : ℕ) : ℚ) * rational_matrix_of_vectors n j k =
      ((∑ s, ((M : ℤ) * n s j + (((underlying_derivation_index s).1 j : ℕ) : ℤ)) *
        ((M : ℤ) * n s k + (((underlying_derivation_index s).1 k : ℕ) : ℤ)) : ℤ) : ℚ) := by
    simp only [rational_matrix_of_vectors, Matrix.sum_apply, Matrix.of_apply, Finset.mul_sum]
    push_cast
    refine Finset.sum_congr rfl fun s _ => ?_
    have hj := derivation_index_cast hM n s j
    have hk := derivation_index_cast hM n s k
    push_cast at hj hk
    rw [← hj, ← hk]
    ring
  rw [h]
  exact Rat.den_intCast _

private lemma level_sq_mul_theta_frequency_den_eq_one (hM : 0 < M)
    {m : (Der_100 g M ⊕ Der_100 g M) →₀ ℕ} (n : paired_monomial_index m → Fin g → ℤ)
    (j : Fin g) : (((M ^ 2 : ℕ) : ℚ) * theta_frequency n j).den = 1 := by
  have h : ((M ^ 2 : ℕ) : ℚ) * theta_frequency n j =
      ((∑ s : paired_monomial_index m, if s.1.isRight then
        (M : ℤ) * ((M : ℤ) * n s j + (((underlying_derivation_index s).1 j : ℕ) : ℤ)) else 0 : ℤ) : ℚ) := by
    simp only [theta_frequency, Finset.sum_apply, Finset.mul_sum]
    push_cast
    refine Finset.sum_congr rfl fun s _ => ?_
    have hj := derivation_index_cast hM n s j
    push_cast at hj
    split_ifs
    · rw [← hj]
      ring
    · simp
  rw [h]
  exact Rat.den_intCast _

theorem polynomial_level_condition_holds_1 : nat_pair_condition_1 g M := by
  intro hfin hM m A v
  have hsub : Set.Finite
      {n : paired_monomial_index m → Fin g → ℤ | rational_matrix_of_vectors n = A ∧ theta_frequency n = v} :=
    (hfin hM m A).subset fun n hn => hn.1
  have : Finite {n : paired_monomial_index m → Fin g → ℤ //
      rational_matrix_of_vectors n = A ∧ theta_frequency n = v} := hsub.to_subtype
  let _ := Fintype.ofFinite {n : paired_monomial_index m → Fin g → ℤ //
      rational_matrix_of_vectors n = A ∧ theta_frequency n = v}
  refine ⟨?_, fun eva_108 => ?_⟩
  · rw [paired_monomial_value, tsum_fintype]
    exact Subfield.sum_mem _ fun n _ => paired_coefficient_mem_coefficient_field hM n.1
  · obtain ⟨n, hA, wed_100⟩ : ∃ n : paired_monomial_index m → Fin g → ℤ,
        rational_matrix_of_vectors n = A ∧ theta_frequency n = v := by
      by_contra h
      apply eva_108
      have : IsEmpty {n : paired_monomial_index m → Fin g → ℤ //
          rational_matrix_of_vectors n = A ∧ theta_frequency n = v} := ⟨fun n => h ⟨n.1, n.2⟩⟩
      rw [paired_monomial_value, tsum_empty]
    subst hA wed_100
    exact ⟨rational_matrix_of_vectors_symmetric n, level_sq_mul_matrix_entry_den_eq_one hM n,
      level_sq_mul_theta_frequency_den_eq_one hM n⟩

end w_arith.AbelianHeights_1
