module
public import P.PairedMonomialIndex_M74252

@[expose] public section

namespace w_arith.AbelianHeights_1

variable {g M : ℕ}

private lemma rational_matrix_diag {m : (Der_100 g M ⊕ Der_100 g M) →₀ ℕ}
    (n : paired_monomial_index m → Fin g → ℤ) (j : Fin g) :
    rational_matrix_of_vectors n j j = ∑ s, rational_lattice_coordinate n s j ^ 2 := by
  simp [rational_matrix_of_vectors, Matrix.sum_apply, sq]

private lemma coordinate_sq_le_trace {m : (Der_100 g M ⊕ Der_100 g M) →₀ ℕ}
    (n : paired_monomial_index m → Fin g → ℤ) (s : paired_monomial_index m) (j : Fin g) :
    rational_lattice_coordinate n s j ^ 2 ≤ ∑ i, rational_matrix_of_vectors n i i := by
  have diag_nonneg : ∀ i, 0 ≤ rational_matrix_of_vectors n i i := fun i => by
    rw [rational_matrix_diag]
    exact Finset.sum_nonneg fun t _ => sq_nonneg _
  calc rational_lattice_coordinate n s j ^ 2 ≤ ∑ t, rational_lattice_coordinate n t j ^ 2 :=
        Finset.single_le_sum (f := fun t => rational_lattice_coordinate n t j ^ 2)
          (fun t _ => sq_nonneg _) (Finset.mem_univ s)
    _ = rational_matrix_of_vectors n j j := (rational_matrix_diag n j).symm
    _ ≤ ∑ i, rational_matrix_of_vectors n i i :=
        Finset.single_le_sum (f := fun i => rational_matrix_of_vectors n i i)
          (fun i _ => diag_nonneg i) (Finset.mem_univ j)

private lemma abs_le_max_of_sq_le {x T : ℚ} (h : x ^ 2 ≤ T) : |x| ≤ max 1 T := by
  rcases le_or_gt |x| 1 with hx | hx
  · exact hx.trans (le_max_left _ _)
  · have : |x| ≤ x ^ 2 := by
      rw [← sq_abs, sq]
      nlinarith [abs_nonneg x]
    exact (this.trans h).trans (le_max_right _ _)

private lemma weierstrass_iterate_norm_bound {m : (Der_100 g M ⊕ Der_100 g M) →₀ ℕ} (hM : 0 < M)
    (n : paired_monomial_index m → Fin g → ℤ) (s : paired_monomial_index m) (j : Fin g) :
    |(n s j : ℚ)| ≤ |rational_lattice_coordinate n s j| + 1 := by
  have hM' : (0 : ℚ) < M := by exact_mod_cast hM
  set a : ℚ := (((underlying_derivation_index s).1 j : ℕ) : ℚ) with ha
  have ha0 : 0 ≤ a / M := div_nonneg (by positivity) hM'.le
  have harnack_imaginary_part : a / M < 1 := by
    rw [div_lt_one hM', ha]
    exact_mod_cast ((underlying_derivation_index s).1 j).isLt
  have hu : rational_lattice_coordinate n s j = (n s j : ℚ) + a / M := rfl
  rw [abs_le]
  constructor
  · have := neg_abs_le (rational_lattice_coordinate n s j)
    linarith
  · have := le_abs_self (rational_lattice_coordinate n s j)
    linarith

theorem bounded_polynomial_condition_holds : bounded_polynomial_condition_1 g M := by
  intro hM m A
  set T : ℚ := ∑ i, A i i
  set B : ℤ := ⌈max 1 T⌉ + 1
  refine (Set.Finite.pi (t := fun _ : paired_monomial_index m => Set.pi Set.univ
    fun _ : Fin g => Set.Icc (-B) B) fun _ => Set.Finite.pi fun _ => Set.finite_Icc _ _).subset ?_
  intro n hn
  replace hn : rational_matrix_of_vectors n = A := hn
  simp only [Set.mem_pi, Set.mem_univ, Set.mem_Icc, forall_const]
  intro s j
  have hsq : rational_lattice_coordinate n s j ^ 2 ≤ T := by
    have := coordinate_sq_le_trace n s j
    rwa [hn] at this
  have h1 := abs_le_max_of_sq_le hsq
  have h2 := weierstrass_iterate_norm_bound hM n s j
  have h3 : |(n s j : ℚ)| ≤ (B : ℚ) := by
    have := Int.le_ceil (max 1 T)
    push_cast [B]
    linarith
  have h4 : |n s j| ≤ B := by exact_mod_cast h3
  exact abs_le.mp h4

end w_arith.AbelianHeights_1
