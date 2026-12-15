module
public import P.IndexedAuxiliaryPolynomial_M67033

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.AdicLiftingConditions.MatrixPolynomial_2

open Ari_102 Ari_102.DenseRationalPlaceSystem Ari_102.weighted_atlas_transform Matrix Polynomial ExtendedRiemannHypothesis_1.AdicLiftingConditions.PolynomialPrimeFactors

variable {A : DenseRationalPlaceSystem} {k : ℕ} (F : IntegralNodeData A k)

def matrix_entry_polynomial_2 (b : ℕ) (m : Fin k) : ℤ[X] :=
  ∏ w ∈ (Finset.univ : Finset (Fin k)).filter (fun w => w < m), (Polynomial.X - Polynomial.C (F.node w)) ^ b

theorem nat_degree_add_lt (b : ℕ) {e' e : ℕ} (he : e' + k * b ≤ e) (m : Fin k) (j : ℕ) (hj : j < e') :
    (matrix_entry_polynomial_2 F b m).natDegree + j < e := by
  have h1 : (matrix_entry_polynomial_2 F b m).natDegree ≤ k * b := by
    unfold matrix_entry_polynomial_2
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    refine (Finset.sum_le_sum (g := fun _ => b) fun w _ => ?_).trans ?_
    · exact (Polynomial.natDegree_pow_le_of_le b (Polynomial.natDegree_X_sub_C_le (F.node w))).trans
        (Nat.mul_one b).le
    · rw [Finset.sum_const, smul_eq_mul]
      exact Nat.mul_le_mul_right b ((Finset.card_le_univ _).trans (Fintype.card_fin k).le)
  calc (matrix_entry_polynomial_2 F b m).natDegree + j < k * b + e' := Nat.add_lt_add_of_le_of_lt h1 hj
    _ = e' + k * b := Nat.add_comm _ _
    _ ≤ e := he

theorem coeff_comp_add_constant (c : ℤ) (b N : ℕ) (f : ℤ[X]) (hf : f.natDegree < N) (a : Fin b) :
    ∑ n : Fin N, integer_coefficient_matrix_1 c b N a n * f.coeff n = (f.comp (Polynomial.X + Polynomial.C c)).coeff a := by
  rw [Polynomial.comp_eq_sum_left, Polynomial.sum_over_range' _ (fun n => by simp) N hf,
    Polynomial.finset_sum_coeff, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_add_C_pow]
  simp only [integer_coefficient_matrix_1, Matrix.of_apply]
  ring

theorem coefficient_matrix_entry (q : ℤ[X]) (b : ℕ) {e' e : ℕ}
    (hq : ∀ i : Fin e', (q * Polynomial.X ^ (i : ℕ)).natDegree < e) (j : Fin b) (v : Fin k) (i : Fin e') :
    (F.block_integer_matrix b e * rectangular_polynomial_matrix q e' e) (j, v) i =
      ((q * Polynomial.X ^ (i : ℕ)).comp (Polynomial.X + Polynomial.C (F.node v))).coeff j := by
  rw [Matrix.mul_apply, ← coeff_comp_add_constant (F.node v) b e _ (hq i) j]
  rfl

theorem nat_degree_mul_monomial_lt (b : ℕ) {e' e : ℕ} (he : e' + k * b ≤ e) (m : Fin k) (i : Fin e') :
    (matrix_entry_polynomial_2 F b m * Polynomial.X ^ (i : ℕ)).natDegree < e := by
  have h1 := nat_degree_add_lt F b he m i i.2
  have h2 : (matrix_entry_polynomial_2 F b m * Polynomial.X ^ (i : ℕ)).natDegree ≤ (matrix_entry_polynomial_2 F b m).natDegree + i := by
    refine (Polynomial.natDegree_mul_le).trans ?_
    rw [Polynomial.natDegree_X_pow]
  omega

theorem node_translation_eq (b : ℕ) (m : Fin k) :
    (matrix_entry_polynomial_2 F b m).comp (Polynomial.X + Polynomial.C (F.node m)) = indexed_integer_polynomial F b m := by
  unfold matrix_entry_polynomial_2 indexed_integer_polynomial
  rw [Polynomial.prod_comp]
  refine Finset.prod_congr rfl fun w _ => ?_
  rw [Polynomial.pow_comp, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp,
    Polynomial.C_sub]
  ring

theorem coeff_translate_eq_sum (c : ℤ) (D P : ℤ[X])
    (h_loc_19178 : D.comp (Polynomial.X + Polynomial.C c) = P) (b i j : ℕ) (hj : j < b) :
    ((D * Polynomial.X ^ i).comp (Polynomial.X + Polynomial.C c)).coeff j =
      ∑ r ∈ Finset.range b, (P * Polynomial.X ^ r).coeff j * (((i.choose r : ℕ) : ℤ) * c ^ (i - r)) := by
  rw [Polynomial.mul_comp, h_loc_19178, Polynomial.X_pow_comp, mul_comm P, Polynomial.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hsub : Finset.range (j + 1) ⊆ Finset.range b := fun x hx => by
    have := Finset.mem_range.1 hx
    exact Finset.mem_range.2 (by omega)
  rw [← Finset.sum_subset hsub ?_]
  · refine Finset.sum_congr rfl fun r hr => ?_
    have hr' := Finset.mem_range.1 hr
    rw [Polynomial.coeff_X_add_C_pow, Polynomial.coeff_mul_X_pow', if_pos (by omega)]
    ring
  · intro r _ hr
    have hr' : ¬ r < j + 1 := fun h => hr (Finset.mem_range.2 h)
    rw [Polynomial.coeff_mul_X_pow', if_neg (by omega), zero_mul]

theorem coefficient_matrix_entry_zero (b : ℕ) {e' e : ℕ} (he : e' + k * b ≤ e) (m : Fin k) :
    low (Fin b) m * F.block_integer_matrix b e * rectangular_polynomial_matrix (matrix_entry_polynomial_2 F b m) e' e = 0 := by
  rw [Matrix.mul_assoc]
  ext ⟨j, v⟩ i
  simp only [low, Matrix.diagonal_mul, Matrix.zero_apply]
  rw [coefficient_matrix_entry F _ b (nat_degree_mul_monomial_lt F b he m) j v i]
  split_ifs with wed_100
  · rw [one_mul]
    have h_loc_17015 : (Polynomial.X - Polynomial.C (F.node v)) ^ b ∣ matrix_entry_polynomial_2 F b m :=
      Finset.dvd_prod_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, wed_100⟩)
    have hX : (Polynomial.X : ℤ[X]) ^ b ∣
        (matrix_entry_polynomial_2 F b m * Polynomial.X ^ (i : ℕ)).comp (Polynomial.X + Polynomial.C (F.node v)) := by
      obtain ⟨s, hs⟩ := h_loc_17015
      rw [hs, mul_assoc, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.sub_comp,
        Polynomial.X_comp, Polynomial.C_comp, add_sub_cancel_right]
      exact dvd_mul_right _ _
    exact (Polynomial.X_pow_dvd_iff.1 hX) j j.2
  · rw [zero_mul]

theorem node_coefficient_product (b : ℕ) {e' e : ℕ} (he : e' + k * b ≤ e) (m : Fin k) :
    block_projection_matrix (Fin b) m * F.block_integer_matrix b e * rectangular_polynomial_matrix (matrix_entry_polynomial_2 F b m) e' e =
      rectangular_polynomial_matrix (indexed_integer_polynomial F b m) b b * integer_coefficient_matrix_1 (F.node m) b e' := by
  rw [Matrix.mul_assoc]
  ext j i
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [block_projection_matrix, complexity_select_option, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [coefficient_matrix_entry F _ b (nat_degree_mul_monomial_lt F b he m) j m i,
    coeff_translate_eq_sum (F.node m) _ _ (node_translation_eq F b m) b i j j.2, Finset.sum_range]
  rfl

end ExtendedRiemannHypothesis_1.AdicLiftingConditions.MatrixPolynomial_2
