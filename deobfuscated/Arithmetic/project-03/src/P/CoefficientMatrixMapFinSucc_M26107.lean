module
public import P.CoeffTruncatedFamily_M69221
public import P.PolynomialIdentityOfDegreeBounds_M41095

@[expose] public section

noncomputable section

namespace w_arith.number_field_absolute_value_condition_33

open MvPolynomial Matrix Polynomial Fintype

variable {k : Type} [Field k] {n : ℕ} {ι : Type}

def assemble_polynomial_family (D : ℕ) (z : ι × Fin D → MvPolynomial (Fin n) k) : ι → MvPolynomial (Fin (n + 1)) k :=
  fun i => (finSuccEquiv k n).symm (polynomials_of_indexed_coefficients D z i)

theorem fin_succ_equiv_assemble (D : ℕ) (z : ι × Fin D → MvPolynomial (Fin n) k) (i : ι) :
    finSuccEquiv k n (assemble_polynomial_family D z i) = polynomials_of_indexed_coefficients D z i := by
  simp [assemble_polynomial_family]

theorem assemble_zero (D : ℕ) : assemble_polynomial_family D (0 : ι × Fin D → MvPolynomial (Fin n) k) = 0 := by
  funext i
  simp [assemble_polynomial_family, coefficient_polynomials_zero]

theorem assemble_polynomial_family_add (D : ℕ) (z w : ι × Fin D → MvPolynomial (Fin n) k) :
    assemble_polynomial_family D (z + w) = assemble_polynomial_family D z + assemble_polynomial_family D w := by
  funext i
  simp [assemble_polynomial_family, coefficient_polynomials_add]

theorem assemble_polynomial_family_smul (D : ℕ) (ρ : MvPolynomial (Fin n) k) (z : ι × Fin D → MvPolynomial (Fin n) k) :
    assemble_polynomial_family D (ρ • z) = (finSuccEquiv k n).symm (Polynomial.C ρ) • assemble_polynomial_family D z := by
  funext i
  simp [assemble_polynomial_family, coefficient_polynomials_smul]

theorem total_degree_assemble_le {D B : ℕ} {z : ι × Fin D → MvPolynomial (Fin n) k}
    (hz : ∀ p, (z p).totalDegree ≤ B) (i : ι) : (assemble_polynomial_family D z i).totalDegree ≤ D + B := by
  refine (total_degree_fin_succ_equiv_symm_le _ B fun s => ?_).trans
    (Nat.add_le_add_right (Polynomial.natDegree_le_of_degree_le (degree_coefficient_polynomials_lt D z i).le) B)
  rw [coeff_truncated_family]
  split_ifs
  · exact hz _
  · simp

theorem assemble_indexed_coefficients {D : ℕ} {y : ι → MvPolynomial (Fin (n + 1)) k}
    (hy : ∀ i, (finSuccEquiv k n (y i)).degree < D) :
    assemble_polynomial_family D (indexed_coefficients D fun i => finSuccEquiv k n (y i)) = y := by
  funext i
  simp only [assemble_polynomial_family]
  rw [reconstruct_indexed_coefficients_1 hy]
  simp

variable [Fintype ι]

theorem fin_succ_equiv_mul_vec {μ : Type} (c : Matrix μ ι (MvPolynomial (Fin (n + 1)) k))
    (u : ι → MvPolynomial (Fin (n + 1)) k) (m : μ) :
    finSuccEquiv k n ((c *ᵥ u) m) = (c.map (finSuccEquiv k n) *ᵥ fun i => finSuccEquiv k n (u i)) m := by
  simp [Matrix.mulVec, dotProduct, map_sum, map_mul]

omit [Fintype ι] in
theorem nat_degree_mapped_entry_le {μ : Type} {c : Matrix μ ι (MvPolynomial (Fin (n + 1)) k)} {E : ℕ}
    (hc : ∀ m i, (c m i).totalDegree ≤ E) (m : μ) (i : ι) : (c.map (finSuccEquiv k n) m i).natDegree ≤ E := by
  rw [Matrix.map_apply, natDegree_finSuccEquiv]
  exact (degreeOf_le_totalDegree _ _).trans (hc m i)

theorem mul_vec_assemble_family {μ : Type} {c : Matrix μ ι (MvPolynomial (Fin (n + 1)) k)} {D E : ℕ}
    (hc : ∀ m i, (c m i).totalDegree ≤ E) (z : ι × Fin D → MvPolynomial (Fin n) k) :
    c *ᵥ assemble_polynomial_family D z = assemble_polynomial_family (D + E) (monomial_coeff_matrix D E (c.map (finSuccEquiv k n)) *ᵥ z) := by
  funext m
  apply (finSuccEquiv k n).injective
  rw [fin_succ_equiv_mul_vec, fin_succ_equiv_assemble]
  simp only [fin_succ_equiv_assemble]
  rw [mul_vec_reconstruct_coefficients (nat_degree_mapped_entry_le hc)]

theorem coefficient_matrix_map_fin_succ {μ : Type} {c : Matrix μ ι (MvPolynomial (Fin (n + 1)) k)}
    {D E : ℕ} (hc : ∀ m i, (c m i).totalDegree ≤ E) {y : ι → MvPolynomial (Fin (n + 1)) k}
    (hy : ∀ i, (finSuccEquiv k n (y i)).degree < D) :
    monomial_coeff_matrix D E (c.map (finSuccEquiv k n)) *ᵥ indexed_coefficients D (fun i => finSuccEquiv k n (y i)) =
      indexed_coefficients (D + E) (fun m => finSuccEquiv k n ((c *ᵥ y) m)) := by
  rw [monomial_coeff_matrix_mul_vec (nat_degree_mapped_entry_le hc) hy]
  congr 1
  funext m
  rw [fin_succ_equiv_mul_vec]

omit [Fintype ι] in
theorem total_degree_monomial_coeff_matrix_le {μ : Type} {c : Matrix μ ι (MvPolynomial (Fin (n + 1)) k)} {D E : ℕ}
    (hc : ∀ m i, (c m i).totalDegree ≤ E) (p : μ × Fin (D + E)) (q : ι × Fin D) :
    (monomial_coeff_matrix D E (c.map (finSuccEquiv k n)) p q).totalDegree ≤ E := by
  unfold monomial_coeff_matrix
  split_ifs
  · exact (total_degree_fin_succ_coeff_le _ _).trans (hc _ _)
  · simp

theorem weighted_square_sum_le_cubic {t s g : ℕ} (ht : t ≤ g) (hs : s ≤ g) :
    t * (g ^ 2 + g ^ 2) + s * g ^ 2 ≤ 10 * (g + 1) ^ 3 := by
  have h1 : t * (g ^ 2 + g ^ 2) ≤ g * (g ^ 2 + g ^ 2) := Nat.mul_le_mul_right _ ht
  have h2 : s * g ^ 2 ≤ g * g ^ 2 := Nat.mul_le_mul_right _ hs
  have h3 : g ^ 3 ≤ (g + 1) ^ 3 := Nat.pow_le_pow_left (Nat.le_succ g) 3
  have h4 : g * (g ^ 2 + g ^ 2) + g * g ^ 2 = 3 * g ^ 3 := by ring
  omega

theorem double_square_le_cubic (g : ℕ) : g ^ 2 + g ^ 2 ≤ 10 * (g + 1) ^ 3 := by
  have h1 : g ^ 2 ≤ (g + 1) ^ 2 := Nat.pow_le_pow_left (Nat.le_succ g) 2
  have h2 : (g + 1) ^ 2 ≤ (g + 1) ^ 3 := Nat.pow_le_pow_right (Nat.succ_pos g) (by norm_num)
  omega

theorem polynomial_matrix_degree_induction (height_ratio_le : polynomial_identity_condition_11) {β : ℕ → ℕ} (hβ : sequence_index_condition n β) [Infinite k] {μ : Type}
    [Fintype μ] [DecidableEq ι] {g : ℕ} (A : Matrix μ ι (MvPolynomial (Fin (n + 1)) k))
    (hι : card ι ≤ g) (T : Finset ι) (Δ : MvPolynomial (Fin (n + 1)) k)
    (a : Matrix T μ (MvPolynomial (Fin (n + 1)) k))
    (hΔ : Δ.coeff (Finsupp.single 0 Δ.totalDegree) ≠ 0) (h_le_6955 : Δ.totalDegree ≤ g ^ 2)
    (ha : ∀ i m, (a i m).totalDegree ≤ g ^ 2) (hc : ∀ i j, ((a * A) i j).totalDegree ≤ g ^ 2)
    (hdiag : ∀ i j : T, (a * A) i j = if i = j then Δ else 0)
    (exists_det_difference_representation : ∀ x, (a * A) *ᵥ x = 0 → A *ᵥ x = 0) :
    polynomial_matrix_degree_bound_2 A (β (10 * (g + 1) ^ 3) + 10 * (g + 1) ^ 3) := by
  classical
  have hG := double_square_le_cubic g
  have hcard : card (T × Fin (g ^ 2 + g ^ 2)) + card (ι × Fin (g ^ 2)) ≤ 10 * (g + 1) ^ 3 := by
    simp only [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin]
    exact weighted_square_sum_le_cubic ((Finset.card_le_univ T).trans hι) hι
  have hme_100 := hβ (10 * (g + 1) ^ 3) k (T × Fin (g ^ 2 + g ^ 2)) (ι × Fin (g ^ 2))
    (monomial_coeff_matrix (g ^ 2) (g ^ 2) ((a * A).map (finSuccEquiv k n))) hcard
    (fun p q => (total_degree_monomial_coeff_matrix_le hc p q).trans (by omega))
  constructor
  · intro x hx
    have hcx : (a * A) *ᵥ x = 0 := by rw [← Matrix.mulVec_mulVec, hx, Matrix.mulVec_zero]
    obtain ⟨y, hy, h_arg_12640, hlo_136⟩ := polynomial_identity_of_degree_bounds height_ratio_le hΔ hdiag h_le_6955 hc x 0 (fun i => by simp) hcx
    have hy0 : monomial_coeff_matrix (g ^ 2) (g ^ 2) ((a * A).map (finSuccEquiv k n)) *ᵥ
        indexed_coefficients (g ^ 2) (fun i => finSuccEquiv k n (y i)) = 0 := by
      rw [coefficient_matrix_map_fin_succ hc h_arg_12640, hy]
      funext p
      simp [indexed_coefficients]
    have hmem := hme_100.1 _ hy0
    have hsub : {v | (a * A) *ᵥ v = 0 ∧ ∀ i, (v i).totalDegree ≤ g ^ 2} ⊆
        {v | A *ᵥ v = 0 ∧ ∀ i, (v i).totalDegree ≤ β (10 * (g + 1) ^ 3) + 10 * (g + 1) ^ 3} :=
      fun v wed_100 => ⟨exists_det_difference_representation v wed_100.1, fun i => (wed_100.2 i).trans (by omega)⟩
    rw [← sub_add_cancel x y]
    refine add_mem (Submodule.span_mono hsub hlo_136) ?_
    rw [← assemble_indexed_coefficients h_arg_12640]
    generalize indexed_coefficients (g ^ 2) (fun i => finSuccEquiv k n (y i)) = w at hmem ⊢
    induction hmem using Submodule.span_induction with
    | mem w hw =>
      refine Submodule.subset_span ⟨exists_det_difference_representation _ ?_, fun i => (total_degree_assemble_le hw.2 i).trans (by omega)⟩
      rw [mul_vec_assemble_family hc, hw.1, assemble_zero]
    | zero => rw [assemble_zero]; exact Submodule.zero_mem _
    | add w w' _ _ h h' => rw [assemble_polynomial_family_add]; exact add_mem h h'
    | smul ρ w _ h => rw [assemble_polynomial_family_smul]; exact Submodule.smul_mem _ _ h
  · intro x e hxe
    have hab : ∀ i, ((a *ᵥ (A *ᵥ x)) i).totalDegree ≤ e + g ^ 2 := by
      intro i
      show (∑ m, a i m * (A *ᵥ x) m).totalDegree ≤ e + g ^ 2
      refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m _ => (totalDegree_mul _ _).trans ?_)
      have := ha i m
      have := hxe m
      omega
    have h_loc_16767 : ∀ i : T, ∃ q r, (a *ᵥ (A *ᵥ x)) i = Δ * q + r ∧
        q.totalDegree ≤ ((a *ᵥ (A *ᵥ x)) i).totalDegree ∧ r.totalDegree ≤ ((a *ᵥ (A *ᵥ x)) i).totalDegree ∧
        (r = 0 ∨ r.degreeOf 0 < Δ.totalDegree) := fun i => height_ratio_le k n Δ _ hΔ
    choose q r hqr hq hr hr0 using h_loc_16767
    set Q : ι → MvPolynomial (Fin (n + 1)) k := fun j => if h : j ∈ T then q ⟨j, h⟩ else 0 with hQ
    have h_loc_16318 : (a * A) *ᵥ Q = fun i => Δ * q i := by
      funext i
      rw [mul_vec_eq_diagonal_add_complement hdiag,
        Finset.sum_eq_zero fun j hj => by simp [hQ, (Finset.mem_filter.mp hj).2], add_zero]
      simp [hQ]
    have hcx : (a * A) *ᵥ x = a *ᵥ (A *ᵥ x) := (Matrix.mulVec_mulVec x a A).symm
    have h_loc_22048 : (a * A) *ᵥ (x - Q) = r := by
      rw [Matrix.mulVec_sub, hcx, h_loc_16318]
      funext i
      simp only [Pi.sub_apply]
      rw [hqr i]
      ring
    obtain ⟨y, hy, h_arg_12640, -⟩ := polynomial_identity_of_degree_bounds height_ratio_le hΔ hdiag h_le_6955 hc (x - Q) r
      (fun i => degree_fin_succ_lt (hr0 i)) h_loc_22048
    have hrhs : ∀ p, ((monomial_coeff_matrix (g ^ 2) (g ^ 2) ((a * A).map (finSuccEquiv k n)) *ᵥ
        indexed_coefficients (g ^ 2) (fun i => finSuccEquiv k n (y i))) p).totalDegree ≤ e + g ^ 2 := by
      intro p
      rw [coefficient_matrix_map_fin_succ hc h_arg_12640, hy]
      simp only [indexed_coefficients]
      exact (total_degree_fin_succ_coeff_le _ _).trans ((hr p.1).trans (hab p.1))
    obtain ⟨z, hz, h_lt_877⟩ := hme_100.2 _ (e + g ^ 2) hrhs
    have extension_size_le : (a * A) *ᵥ assemble_polynomial_family (g ^ 2) z = r := by
      rw [mul_vec_assemble_family hc, hz, coefficient_matrix_map_fin_succ hc h_arg_12640, hy]
      refine assemble_indexed_coefficients fun i => (degree_fin_succ_lt (hr0 i)).trans_le ?_
      exact_mod_cast h_le_6955.trans (Nat.le_add_right _ _)
    refine ⟨Q + assemble_polynomial_family (g ^ 2) z, ?_, fun i => ?_⟩
    · have h0 : (a * A) *ᵥ (Q + assemble_polynomial_family (g ^ 2) z - x) = 0 := by
        rw [Matrix.mulVec_sub, Matrix.mulVec_add, extension_size_le, h_loc_16318, hcx]
        funext i
        simp only [Pi.sub_apply, Pi.add_apply, Pi.zero_apply]
        rw [hqr i]
        ring
      have h1 := exists_det_difference_representation _ h0
      rw [Matrix.mulVec_sub, sub_eq_zero] at h1
      exact h1
    · refine (totalDegree_add _ _).trans (max_le ?_ ?_)
      · simp only [hQ]
        split_ifs with h
        · exact (hq _).trans ((hab _).trans (by omega))
        · simp
      · exact (total_degree_assemble_le h_lt_877 i).trans (by omega)

end w_arith.number_field_absolute_value_condition_33
