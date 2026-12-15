module
public import P.LevelCoordinateSpace_M89264

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

variable {g M : ℕ}

private theorem phase_mem_coefficient_field (hM : 0 < M) {m : level_coordinate_space g M →₀ ℕ}
    (n : monomial_index_type m → Fin g → ℤ) : theta_monomial_term n ∈ coefficient_field M := by
  have hM' : (M : ℚ) ≠ 0 := by exact_mod_cast hM.ne'
  have hq : (∑ s, ∑ j, rational_lattice_shift n s j *
        (((to_rank_index s.1).2 j : ℕ) : ℚ) / M : ℚ) =
      ((∑ s, ∑ j, (n s j * M + ((to_rank_index s.1).1 j : ℕ)) *
        ((to_rank_index s.1).2 j : ℕ) : ℤ) : ℚ) / ((M ^ 2 : ℕ) : ℚ) := by
    push_cast
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [rational_lattice_shift]
    field_simp
  rw [theta_monomial_term, hq]
  set r : ℤ := ∑ s, ∑ j, (n s j * M + ((to_rank_index s.1).1 j : ℕ)) *
    ((to_rank_index s.1).2 j : ℕ)
  have h_mem_363 : Complex.exp (2 * Real.pi * Complex.I * (((r : ℚ) / ((M ^ 2 : ℕ) : ℚ) : ℚ) : ℂ)) =
      complex_level_coefficient M 1 ^ r := by
    rw [complex_level_coefficient, ← Complex.exp_int_mul]
    congr 1
    push_cast
    ring
  rw [h_mem_363]
  exact Subfield.zpow_mem _ (Subfield.subset_closure (Set.mem_singleton _)) r

private theorem finite_gram_fiber_1 (hM : 0 < M) (m : level_coordinate_space g M →₀ ℕ)
    (A : Matrix (Fin g) (Fin g) ℚ) :
    Set.Finite {n : monomial_index_type m → Fin g → ℤ | rational_gram_matrix n = A} := by
  refine (Set.Finite.pi (t := fun _ : monomial_index_type m => Set.pi Set.univ
      fun j : Fin g => Set.Icc (-(⌈A j j⌉ + 2)) (⌈A j j⌉ + 2))
    fun _ => Set.Finite.pi fun j => Set.finite_Icc _ _).subset ?_
  intro n hn
  simp only [Set.mem_ofPred_eq] at hn
  simp only [Set.mem_pi, Set.mem_univ, forall_const, Set.mem_Icc]
  intro s j
  have hsq : rational_lattice_shift n s j * rational_lattice_shift n s j ≤ A j j := by
    rw [← hn, rational_gram_matrix, Matrix.sum_apply]
    simp only [Matrix.of_apply]
    exact Finset.single_le_sum (f := fun s => rational_lattice_shift n s j * rational_lattice_shift n s j)
      (fun s _ => mul_self_nonneg _) (Finset.mem_univ s)
  have ha0 : (0 : ℚ) ≤ (((to_rank_index s.1).1 j : ℕ) : ℚ) / M := by positivity
  have harnack_imaginary_part : (((to_rank_index s.1).1 j : ℕ) : ℚ) / M < 1 := by
    rw [div_lt_one (by exact_mod_cast hM)]
    exact_mod_cast ((to_rank_index s.1).1 j).isLt
  have hu : rational_lattice_shift n s j =
      n s j + (((to_rank_index s.1).1 j : ℕ) : ℚ) / M := rfl
  have hc := Int.le_ceil (A j j)
  have habs : |rational_lattice_shift n s j| ≤ A j j + 1 := by
    nlinarith [abs_mul_abs_self (rational_lattice_shift n s j), abs_nonneg (rational_lattice_shift n s j),
      sq_nonneg (|rational_lattice_shift n s j| - 1)]
  have h1 := le_abs_self (rational_lattice_shift n s j)
  have h2 := neg_abs_le (rational_lattice_shift n s j)
  constructor
  · have : ((-(⌈A j j⌉ + 2) : ℤ) : ℚ) ≤ n s j := by push_cast; linarith
    exact_mod_cast this
  · have : (n s j : ℚ) ≤ ((⌈A j j⌉ + 2 : ℤ) : ℚ) := by push_cast; linarith
    exact_mod_cast this

private theorem gram_is_symm {m : level_coordinate_space g M →₀ ℕ}
    (n : monomial_index_type m → Fin g → ℤ) : (rational_gram_matrix n).IsSymm :=
  Matrix.IsSymm.ext fun i j => by
    simp only [rational_gram_matrix, Matrix.sum_apply, Matrix.of_apply]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

private theorem den_scaled_gram_eq_one (hM : 0 < M) {m : level_coordinate_space g M →₀ ℕ}
    (n : monomial_index_type m → Fin g → ℤ) (j k : Fin g) :
    (((M ^ 2 : ℕ) : ℚ) * rational_gram_matrix n j k).den = 1 := by
  have hM' : (M : ℚ) ≠ 0 := by exact_mod_cast hM.ne'
  have h : ((M ^ 2 : ℕ) : ℚ) * rational_gram_matrix n j k =
      ((∑ s, (n s j * M + ((to_rank_index s.1).1 j : ℕ)) *
        (n s k * M + ((to_rank_index s.1).1 k : ℕ)) : ℤ) : ℚ) := by
    simp only [rational_gram_matrix, Matrix.sum_apply, Matrix.of_apply, rational_lattice_shift]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    field_simp
  rw [h]
  exact Rat.den_intCast _

private theorem den_scaled_vector_eq_one (hM : 0 < M) {m : level_coordinate_space g M →₀ ℕ}
    (n : monomial_index_type m → Fin g → ℤ) (j : Fin g) :
    (((M ^ 2 : ℕ) : ℚ) * monomial_frequency n j).den = 1 := by
  have hM' : (M : ℚ) ≠ 0 := by exact_mod_cast hM.ne'
  have h : ((M ^ 2 : ℕ) : ℚ) * monomial_frequency n j =
      ((∑ s, if level_coordinate_flag s.1 then
        (M : ℤ) * (n s j * M + ((to_rank_index s.1).1 j : ℕ)) else 0 : ℤ) : ℚ) := by
    simp only [monomial_frequency, Finset.sum_apply]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    split_ifs
    · simp only [rational_lattice_shift]
      field_simp
    · simp
  rw [h]
  exact Rat.den_intCast _

theorem matrix_level_property (g M : ℕ) : polynomial_size_condition g M := by
  intro hM m A v
  have hfin : Set.Finite {n : monomial_index_type m → Fin g → ℤ |
      rational_gram_matrix n = A ∧ monomial_frequency n = v} :=
    (finite_gram_fiber_1 hM m A).subset fun n hn => hn.1
  refine ⟨?_, fun eva_108 => ?_⟩
  · have : Finite {n : monomial_index_type m → Fin g → ℤ //
        rational_gram_matrix n = A ∧ monomial_frequency n = v} := hfin
    have := Fintype.ofFinite {n : monomial_index_type m → Fin g → ℤ //
        rational_gram_matrix n = A ∧ monomial_frequency n = v}
    rw [theta_monomial_value, tsum_fintype]
    refine Subfield.sum_mem _ fun n _ => Subfield.mul_mem _ ?_ (phase_mem_coefficient_field hM n.1)
    exact SubfieldClass.ratCast_mem _ _
  · obtain ⟨⟨n, hA, wed_100⟩⟩ : Nonempty {n : monomial_index_type m → Fin g → ℤ //
        rational_gram_matrix n = A ∧ monomial_frequency n = v} := by
      by_contra h
      rw [not_nonempty_iff] at h
      exact eva_108 (by rw [theta_monomial_value, tsum_empty])
    subst hA wed_100
    exact ⟨gram_is_symm n, den_scaled_gram_eq_one hM n,
      den_scaled_vector_eq_one hM n⟩

end w_arith.AbelianHeights_1
