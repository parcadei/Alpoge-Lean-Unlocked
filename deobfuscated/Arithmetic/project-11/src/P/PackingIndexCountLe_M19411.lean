import P.IntegralMatrixRelation_M97191
import P.TotalDegreeXLeOne_M32123
section

noncomputable section
namespace ExplicitBounds_1.EffectiveSubspace_1
open w_arith w_arith.Roth_1 w_arith.Roth_1.Subspace_1
open MvPolynomial _root_.NumberField

section
variable {R : Type} [CommRing R] {N q d r₁ : ℕ}

theorem matrix_polynomial_entry (B : Fin q → Matrix (Fin N) (Fin N) R) (f : Fin q) (i : Fin N)
    (b : Fin (N - 1)) : (indexed_auxiliary_polynomial_2 (d := d) (r₁ := r₁) R B f i b).totalDegree ≤ 1 :=
  totalDegree_finsetSum_le fun j _ => (totalDegree_mul _ _).trans (by
    rw [totalDegree_C, zero_add]; exact total_degree_x_le_one _)

theorem indexed_coordinate_poly_degree (j : Fin N) :
    (indexed_coordinate_poly (q := q) (d := d) (r₁ := r₁) R j).totalDegree ≤ N - 1 := by
  refine (totalDegree_mul _ _).trans ?_
  have h1 : ((-1 : MvPolynomial (polynomial_index_family_1 N q d r₁) R) ^ (j : ℕ)).totalDegree = 0 := by
    refine Nat.eq_zero_of_le_zero ((totalDegree_pow _ _).trans ?_)
    rw [totalDegree_neg, totalDegree_one, mul_zero]
  rw [h1, zero_add, Matrix.det_apply']
  refine totalDegree_finsetSum_le fun σ _ => (totalDegree_mul _ _).trans ?_
  rw [total_degree_int_cast, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  calc _ ≤ ∑ _i : Fin (N - 1), 1 := Finset.sum_le_sum fun i _ => total_degree_x_le_one _
    _ = N - 1 := by simp

theorem total_degree_prod_pow_le {G : fin_prod_bounded_multiindex N q r₁ → ℕ} {ConvexEquivariantParametrization : ℕ} (hG : ∀ g, G g ≤ ConvexEquivariantParametrization)
    (s : Finset (fin_prod_bounded_multiindex N q r₁)) :
    (∏ g ∈ s, (X (polynomial_index_family_1.u g) : MvPolynomial (polynomial_index_family_1 N q d r₁) R) ^ G g).totalDegree ≤
      Fintype.card (fin_prod_bounded_multiindex N q r₁) * ConvexEquivariantParametrization := by
  refine (totalDegree_finsetProd _ _).trans ?_
  calc _ ≤ ∑ g ∈ s, G g := Finset.sum_le_sum fun g _ =>
        (totalDegree_pow _ _).trans ((Nat.mul_le_mul_left _ (total_degree_x_le_one _)).trans (by
            rw [mul_one]))
    _ ≤ ∑ g : fin_prod_bounded_multiindex N q r₁, G g := Finset.sum_le_sum_of_subset (Finset.subset_univ s)
    _ ≤ ∑ _g : fin_prod_bounded_multiindex N q r₁, ConvexEquivariantParametrization := Finset.sum_le_sum fun g _ => hG g
    _ = Fintype.card (fin_prod_bounded_multiindex N q r₁) * ConvexEquivariantParametrization := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]

theorem matrix_constraint_polynomials_bound (B : Fin q → Matrix (Fin N) (Fin N) R) (h_loc_13883 : Fin d → Fin q) (M M₀ : ℤ)
    (sec_103 : ℕ) (j₁ j₂ : Fin N) (e : ℕ) (G : fin_prod_bounded_multiindex N q r₁ → ℕ) (IndependentResidueFamily ConvexEquivariantParametrization : ℕ) (hG : ∀ g, G g ≤ ConvexEquivariantParametrization)
    (x : polynomial_entry_index N q d r₁) :
    (matrix_constraint_polynomials R B h_loc_13883 M M₀ sec_103 j₁ j₂ e G IndependentResidueFamily x).totalDegree ≤
      Fintype.card (fin_prod_bounded_multiindex N q r₁) * ConvexEquivariantParametrization + e + r₁ + N + 3 := by
  have hX : ∀ l : polynomial_index_family_1 N q d r₁, (X l : MvPolynomial (polynomial_index_family_1 N q d r₁) R).totalDegree ≤ 1 :=
    total_degree_x_le_one
  have h_loc_12064 : ∀ l l' : polynomial_index_family_1 N q d r₁, (X l * X l' : MvPolynomial (polynomial_index_family_1 N q d r₁)
      R).totalDegree ≤ 2 :=
    fun l l' => (totalDegree_mul _ _).trans (by have := hX l; have := hX l'; omega)
  have hC : ∀ a : R, (C a : MvPolynomial (polynomial_index_family_1 N q d r₁) R).totalDegree = 0 := fun a =>
      totalDegree_C a
  have h_loc_5678 : ∀ (a : R) (n : ℕ), ((C a) ^ n : MvPolynomial (polynomial_index_family_1 N q d r₁) R).totalDegree = 0 :=
    fun a n => by rw [← map_pow, totalDegree_C]
  have hxi : ∀ j : Fin N, (indexed_coordinate_poly (q := q) (d := d) (r₁ := r₁) R j).totalDegree ≤ N - 1 :=
    indexed_coordinate_poly_degree
  have hP := total_degree_prod_pow_le (R := R) (d := d) hG
  rcases x with ⟨ρ, i, b⟩ | ρ | k | ⟨g, i, b⟩ | k
  · refine (totalDegree_sub _ _).trans (max_le ((hX _).trans (by omega)) ?_)
    refine (totalDegree_mul _ _).trans ?_
    have := hX (polynomial_index_family_1.f670928 ρ); have := matrix_polynomial_entry (d := d) (r₁ := r₁) B (h_loc_13883 ρ) i b; omega
  · exact (totalDegree_sub _ _).trans (max_le ((hX _).trans (by omega)) ((h_loc_12064 _ _).trans (by
      omega)))
  · fin_cases k
    · refine (totalDegree_sub _ _).trans (max_le ((hX _).trans (by omega)) ?_)
      refine (totalDegree_mul _ _).trans ?_
      have hs : (∑ ρ : Fin d, (X (polynomial_index_family_1.f670928 ρ) : MvPolynomial (polynomial_index_family_1 N q d r₁) R)).totalDegree ≤ 1 :=
        totalDegree_finsetSum_le fun ρ _ => hX _
      have hp := (totalDegree_pow (∑ ρ : Fin d, (X (polynomial_index_family_1.f670928 ρ) : MvPolynomial (polynomial_index_family_1 N q d r₁) R))
          e).trans
        (Nat.mul_le_mul_left e hs)
      have := hX polynomial_index_family_1.exists_rational_intertwiner_of_weight_vanishing
      omega
    · refine (totalDegree_sub _ _).trans (max_le ((hX _).trans (by omega)) ?_)
      refine (totalDegree_mul _ _).trans ?_
      have := hP Finset.univ
      have := hX polynomial_index_family_1.exists_bounded_degree_map
      omega
  · have hgi : (g.2 i : ℕ) ≤ r₁ := Nat.lt_succ_iff.1 (g.2 i).isLt
    refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
    · refine (totalDegree_mul _ _).trans ?_
      have := h_loc_5678 (M : R) r₁
      have := matrix_polynomial_entry (d := d) (r₁ := r₁) B g.1 i b; omega
    · refine (totalDegree_mul _ _).trans ?_
      have hp := (totalDegree_pow (X (polynomial_index_family_1.u g) : MvPolynomial (polynomial_index_family_1 N q d r₁) R) (g.2 i : ℕ)).trans
        (Nat.mul_le_mul_left (g.2 i : ℕ) (hX _))
      have := hX (polynomial_index_family_1.y' g i b); omega
  · fin_cases k
    · refine (totalDegree_sub _ _).trans (max_le ?_ (by rw [h_loc_5678]; omega))
      refine totalDegree_finsetSum_le fun g _ => (totalDegree_mul _ _).trans ?_
      have := hX (polynomial_index_family_1.A g)
      have hw : (indexed_mv_polynomial (d := d) R G g).totalDegree ≤ Fintype.card (fin_prod_bounded_multiindex N q r₁) * ConvexEquivariantParametrization := hP _
      omega
    · refine (totalDegree_sub _ _).trans (max_le ?_ ((h_loc_12064 _ _).trans (by omega)))
      refine (totalDegree_mul _ _).trans ?_
      have := hxi j₁; rw [hC]; omega
    · refine (totalDegree_sub _ _).trans (max_le ?_ ((h_loc_12064 _ _).trans (by omega)))
      refine (totalDegree_mul _ _).trans ?_
      rw [hC, zero_add]
      refine (totalDegree_add _ _).trans (max_le ((hxi j₂).trans (by omega)) ?_)
      refine (totalDegree_mul _ _).trans ?_
      have := hxi j₁; rw [hC]; omega
    · refine (totalDegree_sub _ _).trans (max_le ?_ (by rw [hC]; omega))
      exact (totalDegree_add _ _).trans (max_le ((h_loc_12064 _ _).trans (by omega)) ((h_loc_12064 _ _).trans (by
          omega)))

end

theorem packing_index_count_le (N q t : ℕ) (g : fin_prod_bounded_multiindex N q (kappa5_1 N t)) : packing_index_count N q t g ≤ kappa15_1 N q t := by
  have hs : ∑ i, (g.2 i : ℕ) ≤ N * kappa5_1 N t :=
    calc ∑ i, (g.2 i : ℕ) ≤ ∑ _i : Fin N, kappa5_1 N t :=
          Finset.sum_le_sum fun i _ => Nat.lt_succ_iff.1 (g.2 i).isLt
      _ = N * kappa5_1 N t := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  unfold packing_index_count kappa15_1
  calc kappa9_1 N q t * (∑ i, (g.2 i : ℕ) - 1) - kappa8_1 N q ≤ kappa9_1 N q t * (∑ i, (g.2 i : ℕ) -
         1) := Nat.sub_le _ _
    _ ≤ kappa9_1 N q t * (N * kappa5_1 N t) := Nat.mul_le_mul_left _ (by omega)
    _ = kappa9_1 N q t * N * kappa5_1 N t := by rw [mul_assoc]

theorem recursive_packing_bound_monotone (N q d t u : ℕ) : Monotone (recursive_packing_bound N q d t u) := by
  refine monotone_nat_of_le_succ fun j => ?_
  rcases j with _ | j
  · simp [recursive_packing_bound]
  · show recursive_packing_bound N q d t u (j + 1) ≤ recursive_packing_bound N q d t u (j + 1) + kappa16_1 N q d t +
      (d - 1) * (4 * (recursive_packing_bound N q d t u (j + 1) + kappa16_1 N q d t) + 2 + kappa17_1 N q d t u)
    omega

theorem packing_constants_le (N q d t u : ℕ) : ∃ S : ℕ, kappa22_1 N q d t u = S ^ 8 ∧ 10 ≤ S ∧ N ≤ S ∧ q ≤ S ∧ d ≤
    S ∧
    kappa10_1 N q t ≤ S ∧ kappa5_1 N t ≤ S ∧ kappa12_1 N q d t ≤ S ∧ kappa13_1 N q d t ≤ S ∧ kappa15_1 N q t ≤ S ∧
    kappa20_1 N q t ≤ S ∧ kappa19_1 N q d t u (d + 1) ≤ S :=
  ⟨_, rfl, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by
      omega, by omega,
    by omega⟩

theorem matrix_entry_polynomial_total_degree_le : matrix_entry_polynomial_total_degree_bound := by
  intro N q d t u _ _
  obtain ⟨S, hk, hS, hN, hq, hd, hm, hr, ht, he, hG, hT, hg⟩ := packing_constants_le N q d t u
  have h1 : S ≤ S ^ 3 := Nat.le_self_pow (by norm_num) S
  have h2 : S * S ≤ S ^ 3 := by
    calc S * S = S * S * 1 := by ring
      _ ≤ S * S * S := Nat.mul_le_mul_left _ (by omega)
      _ = S ^ 3 := by ring
  have hN1 : N - 1 ≤ S := by omega
  have hNN : (N - 1) * N ≤ S ^ 3 := (Nat.mul_le_mul hN1 hN).trans h2
  have hNN' : N * (N - 1) ≤ S * S := Nat.mul_le_mul hN hN1
  have h_le_2391 : d * (N * (N - 1)) ≤ S ^ 3 := (Nat.mul_le_mul hd hNN').trans (by rw [pow_three])
  have h_le_886 : kappa20_1 N q t * (N * (N - 1)) ≤ S ^ 3 := (Nat.mul_le_mul hT hNN').trans (by
      rw [pow_three])
  have hcard : Fintype.card (fin_prod_bounded_multiindex N q (kappa5_1 N t)) = kappa20_1 N q t := by
    simp [fin_prod_bounded_multiindex, kappa20_1]
  have hL : Fintype.card (polynomial_index_family_1 N q d (kappa5_1 N t)) = (N - 1) * N + d + d * (N * (N - 1)) + d +
      kappa20_1 N q t + kappa20_1 N q t * (N * (N - 1)) + kappa20_1 N q t + 8 := by
    simp only [polynomial_index_family_1, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, hcard]
    ring
  have hR : Fintype.card (polynomial_entry_index N q d (kappa5_1 N t)) = d * (N * (N - 1)) + d + 2 +
      kappa20_1 N q t * (N * (N - 1)) + 4 := by
    simp only [polynomial_entry_index, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, hcard]
    ring
  rw [hk]
  refine ⟨le_eighth_pow_of_le_nine_mul_cube hS ?_, le_eighth_pow_of_le_nine_mul_cube hS ?_, le_eighth_pow_of_le_nine_mul_cube hS (by omega),
    le_eighth_pow_of_le_nine_mul_cube hS (by omega), fun j hj => le_eighth_pow_of_le_nine_mul_cube hS ?_, ?_⟩
  · rw [hL]; omega
  · rw [hR]; omega
  · rcases j with _ | j
    · simp only [recursive_kappa_bound]; omega
    · have hj' : recursive_packing_bound N q d t u (j + 1) ≤ recursive_packing_bound N q d t u d := recursive_packing_bound_monotone N q d t u (by omega)
      have : recursive_kappa_bound N q d t u (j + 1) ≤ kappa19_1 N q d t u (d + 1) := by
        simp only [recursive_kappa_bound, kappa19_1, Nat.add_sub_cancel, show j + 2 - 1 = j + 1 by omega]; omega
      omega
  · intro R _ B h_loc_13883 M M₀ sec_103 j₁ j₂ x
    refine (matrix_constraint_polynomials_bound B h_loc_13883 M M₀ sec_103 j₁ j₂ _ _ _ _ (packing_index_count_le N q t) x).trans
      (le_eighth_pow_of_le_nine_mul_cube hS ?_)
    have hle_120 : kappa20_1 N q t * kappa15_1 N q t ≤ S ^ 3 := (Nat.mul_le_mul hT hG).trans h2
    rw [hcard]
    omega

theorem multivariate_height_condition_holds : log_discr_le_packing_height_condition := by
  intro F _ _ q N B
  have hD : 0 ≤ Real.log |(discr F : ℝ)| := by
    apply Real.log_nonneg
    have h : (1 : ℤ) ≤ |discr F| := Int.one_le_abs (discr_ne_zero F)
    rw [← Int.cast_abs]
    exact_mod_cast h
  have hB : 0 ≤ Real.log (integral_matrix_family_height B) := Real.log_nonneg (le_max_left _ _)
  refine ⟨hD, ?_⟩
  unfold packing_matrix_height
  linarith

end ExplicitBounds_1.EffectiveSubspace_1
