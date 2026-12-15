module
public import P.PairedMonomialIndex_M74252

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open MvPolynomial

variable {g M : ℕ}

private def reassociate_height_indices (σ : Der_100 g M ≃ Der_100 g M)
    (m : (Der_100 g M ⊕ Der_100 g M) →₀ ℕ) :
    paired_monomial_index m ≃ paired_monomial_index (m.mapDomain (Sum.map σ σ)) :=
  Equiv.sigmaCongr (Equiv.sumCongr σ σ) fun x =>
    finCongr (Finsupp.mapDomain_apply_of_injective
      (Sum.map_injective.2 ⟨σ.injective, σ.injective⟩) m x).symm

private theorem underlying_derivation_index_reindex (σ : Der_100 g M ≃ Der_100 g M)
    (m : (Der_100 g M ⊕ Der_100 g M) →₀ ℕ) (s : paired_monomial_index m) :
    underlying_derivation_index (reassociate_height_indices σ m s) = σ (underlying_derivation_index s) := by
  obtain ⟨x, i⟩ := s
  cases x <;> rfl

private theorem paired_reindex_preserves_side (σ : Der_100 g M ≃ Der_100 g M)
    (m : (Der_100 g M ⊕ Der_100 g M) →₀ ℕ) (s : paired_monomial_index m) :
    (reassociate_height_indices σ m s).1.isRight = s.1.isRight := by
  obtain ⟨x, i⟩ := s
  cases x <;> rfl

private theorem rational_coordinate_reindex (σ : Der_100 g M ≃ Der_100 g M)
    (hσ : ∀ c, (σ c).1 = c.1) (m : (Der_100 g M ⊕ Der_100 g M) →₀ ℕ)
    (n : paired_monomial_index m → Fin g → ℤ) (s : paired_monomial_index m) :
    rational_lattice_coordinate (n ∘ (reassociate_height_indices σ m).symm) (reassociate_height_indices σ m s) = rational_lattice_coordinate n s := by
  funext j
  simp [rational_lattice_coordinate, underlying_derivation_index_reindex, hσ]

private theorem rational_matrix_reindex (σ : Der_100 g M ≃ Der_100 g M)
    (hσ : ∀ c, (σ c).1 = c.1) (m : (Der_100 g M ⊕ Der_100 g M) →₀ ℕ)
    (n : paired_monomial_index m → Fin g → ℤ) :
    rational_matrix_of_vectors (n ∘ (reassociate_height_indices σ m).symm) = rational_matrix_of_vectors n := by
  unfold rational_matrix_of_vectors
  exact (Fintype.sum_equiv (reassociate_height_indices σ m) _ _ fun s => by
    rw [rational_coordinate_reindex σ hσ]).symm

private theorem theta_frequency_reindex (σ : Der_100 g M ≃ Der_100 g M)
    (hσ : ∀ c, (σ c).1 = c.1) (m : (Der_100 g M ⊕ Der_100 g M) →₀ ℕ)
    (n : paired_monomial_index m → Fin g → ℤ) :
    theta_frequency (n ∘ (reassociate_height_indices σ m).symm) = theta_frequency n := by
  unfold theta_frequency
  exact (Fintype.sum_equiv (reassociate_height_indices σ m) _ _ fun s => by
    rw [rational_coordinate_reindex σ hσ, paired_reindex_preserves_side]).symm

private theorem derivation_index_sum_identity (hM : 0 < M)
    {m : (Der_100 g M ⊕ Der_100 g M) →₀ ℕ} (n : paired_monomial_index m → Fin g → ℤ) :
    paired_monomial_phase n = complex_level_coefficient M 1 ^ (∑ s, ∑ j, ((M : ℤ) * n s j +
      (((underlying_derivation_index s).1 j : ℕ) : ℤ)) * (((underlying_derivation_index s).2 j : ℕ) : ℤ)) := by
  have first_period_eq : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  rw [paired_monomial_phase, complex_level_coefficient, ← Complex.exp_int_mul]
  congr 1
  simp only [rational_lattice_coordinate, Rat.cast_sum, Rat.cast_mul, Rat.cast_div, Rat.cast_add, Rat.cast_intCast,
    Rat.cast_natCast, Int.cast_sum, Int.cast_mul, Int.cast_add, Int.cast_natCast]
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  push_cast
  field_simp

private theorem automorphism_exp_integer_multiple (φ : ℂ ≃+* ℂ) (k : ℕ)
    (hφ : φ (complex_level_coefficient M 1) = complex_level_coefficient M k) (t : ℤ) :
    φ (complex_level_coefficient M 1 ^ t) =
      Complex.exp (t * (2 * Real.pi * Complex.I * k / ((M ^ 2 : ℕ) : ℂ))) := by
  rw [map_zpow₀, hφ, complex_level_coefficient, Complex.exp_int_mul]

private theorem expand_theta_phase (M k a b r d : ℕ) (t : ℤ) (first_period_eq : (M : ℂ) ≠ 0)
    (h : r + M * d = k * b) :
    ((M : ℂ) * t + a) * b * (2 * Real.pi * Complex.I * k / ((M ^ 2 : ℕ) : ℂ)) =
      2 * Real.pi * Complex.I * ((a : ℂ) * d / M) +
        2 * Real.pi * Complex.I * (((t : ℂ) + (a : ℂ) / M) * r / M) +
          (t * d : ℂ) * (2 * Real.pi * Complex.I) := by
  have h' : (r : ℂ) = k * b - M * d := by
    rw [eq_sub_iff_add_eq]
    exact_mod_cast h
  rw [h']
  push_cast
  field_simp
  ring

private theorem automorphism_theta_coefficient (hM : 0 < M) (φ : ℂ ≃+* ℂ) (k : ℕ)
    (hφ : φ (complex_level_coefficient M 1) = complex_level_coefficient M k)
    {m : (Der_100 g M ⊕ Der_100 g M) →₀ ℕ} (n : paired_monomial_index m → Fin g → ℤ) :
    φ (paired_monomial_phase n) = (∏ s : paired_monomial_index m, rank_condition_coefficient M k (underlying_derivation_index s)) *
      Complex.exp (2 * Real.pi * Complex.I * ((∑ s, ∑ j, rational_lattice_coordinate n s j *
        ((k * ((underlying_derivation_index s).2 j : ℕ) % M : ℕ) : ℚ) / M : ℚ) : ℂ)) := by
  have first_period_eq : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  rw [derivation_index_sum_identity hM, automorphism_exp_integer_multiple φ k hφ]
  simp only [rank_condition_coefficient, ← Complex.exp_sum, ← Complex.exp_add]
  rw [Complex.exp_eq_exp_iff_exists_int]
  refine ⟨∑ s, ∑ j, n s j * ((k * ((underlying_derivation_index s).2 j : ℕ) / M : ℕ) : ℤ), ?_⟩
  simp only [rational_lattice_coordinate, Rat.cast_sum, Rat.cast_mul, Rat.cast_div, Rat.cast_add, Rat.cast_intCast,
    Rat.cast_natCast, Int.cast_sum, Int.cast_mul, Int.cast_add, Int.cast_natCast,
    Finset.mul_sum, Finset.sum_mul]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact expand_theta_phase M k _ _ _ _ _ first_period_eq (Nat.mod_add_div _ _)

private theorem product_rank_coefficients (k : ℕ)
    (m : (Der_100 g M ⊕ Der_100 g M) →₀ ℕ) :
    ∏ x ∈ m.support, Sum.elim (rank_condition_coefficient M k) (rank_condition_coefficient M k) x ^ m x =
      ∏ s : paired_monomial_index m, rank_condition_coefficient M k (underlying_derivation_index s) := by
  rw [Fintype.prod_sigma]
  simp only [underlying_derivation_index, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  refine Finset.prod_subset (Finset.subset_univ _) (fun x _ hx => ?_) |>.trans ?_
  · rw [Finsupp.notMem_support_iff.1 hx, pow_zero]
  · refine Finset.prod_congr rfl fun x _ => ?_
    cases x <;> rfl

theorem matrix_bound_of_level_pos (g M : ℕ) (hM : 0 < M) : positive_level_polynomial_condition g M hM := by
  intro hfin φ k _ hφ σ hσ m A v
  have hσ1 : ∀ c, (σ c).1 = c.1 := fun c => by rw [hσ]; rfl
  let e := reassociate_height_indices σ m
  let E : (paired_monomial_index m → Fin g → ℤ) ≃
      (paired_monomial_index (m.mapDomain (Sum.map σ σ)) → Fin g → ℤ) :=
    Equiv.arrowCongr e (Equiv.refl _)
  have hE : ∀ n, E n = n ∘ e.symm := fun n => rfl
  have h_finite_8 : Finite {n : paired_monomial_index m → Fin g → ℤ //
      rational_matrix_of_vectors n = A ∧ theta_frequency n = v} :=
    Set.Finite.to_subtype ((hfin hM m A).subset fun n hn => hn.1)
  let _ := Fintype.ofFinite {n : paired_monomial_index m → Fin g → ℤ //
      rational_matrix_of_vectors n = A ∧ theta_frequency n = v}
  have hcoeff : paired_monomial_value (m.mapDomain (Sum.map σ σ)) A v =
      ∑' n : {n : paired_monomial_index m → Fin g → ℤ // rational_matrix_of_vectors n = A ∧ theta_frequency n = v},
        paired_monomial_phase (E n.1) := by
    have key : ∀ n, (rational_matrix_of_vectors n = A ∧ theta_frequency n = v) ↔
        (rational_matrix_of_vectors (E n) = A ∧ theta_frequency (E n) = v) := fun n => by
      rw [hE, rational_matrix_reindex σ hσ1, theta_frequency_reindex σ hσ1]
    exact (Equiv.tsum_eq (E.subtypeEquiv key) fun n' : {n' : paired_monomial_index
      (m.mapDomain (Sum.map σ σ)) → Fin g → ℤ // rational_matrix_of_vectors n' = A ∧
        theta_frequency n' = v} => paired_monomial_phase n'.1).symm
  rw [hcoeff, paired_monomial_value, tsum_fintype, tsum_fintype, map_sum, Finset.mul_sum,
    product_rank_coefficients]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [automorphism_theta_coefficient hM φ k hφ, hE, paired_monomial_phase]
  congr 4
  refine Fintype.sum_equiv e _ _ fun s => ?_
  simp only [e, rational_coordinate_reindex σ hσ1, underlying_derivation_index_reindex, hσ, shift_derivation_index]

end w_arith.AbelianHeights_1
