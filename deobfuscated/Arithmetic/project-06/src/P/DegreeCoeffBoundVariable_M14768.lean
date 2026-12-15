module
public import P.NumberFieldPolynomialCondition_M04412
public import P.Jump_M35996
public import P.MapWeightedExpression_M03421
public import P.EffectiveFormBoundMono_M40388
public import P.CoefficientHeightMonomialLe_M81379

@[expose] public section

noncomputable section
namespace w_arith.V.EffectiveForm_1.FiniteIndexData
open w_arith.V.SeparatingFormFamily

namespace single_lift_constraint
open scoped Matrix
open w_arith.V.EffectiveForm_1.Pol_100.mv_polynomial_relation_condition_2 (bounded_add_2 mv_polynomial_mul_bounded_add effective_form_bound_mono bounded_zero_1 bounded_of_variable_or_constant)

theorem bounded_sum_of_card_le_pow_two {σ ι : Type} {g : ℕ} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) (hf : ∀ i ∈ s, Bounded_1 g (f i)) :
    Bounded_1 (g + s.card) (∑ i ∈ s, f i) := by
  refine ⟨(MvPolynomial.totalDegree_finsetSum s f).trans (Finset.sup_le fun i hi => (hf i hi).1.trans
    (Nat.le_add_right _ _)), ?_⟩
  have h := w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1.coefficient_height_sum_le_2 s f
  have h' : ∑ i ∈ s, w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1.coefficient_height (f i) ≤ s.card * 2 ^ g := by
    have h₂ := Finset.sum_le_card_nsmul s (fun i => w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1.coefficient_height (f i)) (2 ^ g) fun i hi => (hf i hi).2
    rwa [smul_eq_mul] at h₂
  have hc : s.card ≤ 2 ^ s.card := (Nat.lt_two_pow_self).le
  calc _ ≤ s.card * 2 ^ g := h.trans h'
    _ ≤ 2 ^ s.card * 2 ^ g := Nat.mul_le_mul_right _ hc
    _ = 2 ^ (g + s.card) := by rw [pow_add, mul_comm]

theorem bounded_nat_cast {σ : Type} (n : ℕ) : Bounded_1 n (n : MvPolynomial σ ℤ) := by
  have h : (n : MvPolynomial σ ℤ) = ∑ _i ∈ Finset.range n, 1 := by simp
  rw [h]
  simpa using bounded_sum_of_card_le_pow_two (Finset.range n) (fun _ => (1 : MvPolynomial σ ℤ)) fun _ _ => bounded_of_variable_or_constant 0

theorem degree_coeff_bound_variable {σ : Type} (i : σ) : Bounded_1 1 (MvPolynomial.X i : MvPolynomial σ ℤ) := by
  refine ⟨by rw [MvPolynomial.totalDegree_X], ?_⟩
  simp [MvPolynomial.support_X]

theorem bounded_neg {σ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded_1 g P) : Bounded_1 g (-P) := by
  refine ⟨by rw [MvPolynomial.totalDegree_neg]; exact hP.1, ?_⟩
  have h := w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1.coefficient_height_neg P
  unfold w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1.coefficient_height at h
  rw [h]
  exact hP.2

theorem bounded_matrix_mul_entry {σ : Type} {N a b : ℕ} {A B : Matrix (Fin N) (Fin N) (MvPolynomial σ ℤ)}
    (hA : ∀ i j, Bounded_1 a (A i j)) (hB : ∀ i j, Bounded_1 b (B i j)) (i k : Fin N) : Bounded_1 (a + b + N) ((A * B) i k) := by
  rw [Matrix.mul_apply]
  simpa using bounded_sum_of_card_le_pow_two Finset.univ (fun j => A i j * B j k) fun j _ => mv_polynomial_mul_bounded_add (hA i j) (hB j k)

def indexed_auxiliary_poly (N k : ℕ) : MvPolynomial (Fin N) ℤ := if h : k < N then MvPolynomial.X ⟨k, h⟩ else 1

def polynomial_matrix_2 (N : ℕ) : Matrix (Fin N) (Fin N) (MvPolynomial (Fin N) ℤ) :=
  fun i k => if (i : ℕ) + 1 = k then 1 else if (i : ℕ) + 1 = N then -MvPolynomial.X k else 0

def laurent_coefficient_matrix (N : ℕ) : Matrix (Fin N) (Fin N) (MvPolynomial (Fin N) ℤ) :=
  fun i j => ∑ k ∈ Finset.range (N + 1), (k * indexed_auxiliary_poly N k) * (polynomial_matrix_2 N ^ k) i j

def universal_integer_polynomial (N E : ℕ) : MvPolynomial (Fin N) ℤ := (laurent_coefficient_matrix N ^ E).trace

theorem bounded_indexed_auxiliary_poly (N k : ℕ) : Bounded_1 1 (indexed_auxiliary_poly N k) := by
  unfold indexed_auxiliary_poly
  split_ifs
  · exact degree_coeff_bound_variable _
  · exact bounded_of_variable_or_constant 1

theorem bounded_companion_entry (N : ℕ) (i k : Fin N) : Bounded_1 1 (polynomial_matrix_2 N i k) := by
  unfold polynomial_matrix_2
  split_ifs
  · exact bounded_of_variable_or_constant 1
  · exact bounded_neg (degree_coeff_bound_variable k)
  · exact bounded_zero_1 1

theorem bounded_companion_pow_entry (N k : ℕ) (i j : Fin N) :
    Bounded_1 (k * (N + 1)) ((polynomial_matrix_2 N ^ k) i j) := by
  induction k generalizing i j with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    split_ifs
    · exact bounded_of_variable_or_constant _
    · exact bounded_zero_1 _
  | succ k ih =>
    rw [pow_succ]
    have h := bounded_matrix_mul_entry (fun i j => ih i j) (bounded_companion_entry N) i j
    exact effective_form_bound_mono (by ring_nf; omega) h

theorem bounded_weighted_matrix_entry (N : ℕ) (i j : Fin N) :
    Bounded_1 ((N + 1) * (N + 1) + (N + 1)) (laurent_coefficient_matrix N i j) := by
  unfold laurent_coefficient_matrix
  have h := bounded_sum_of_card_le_pow_two (g := (N + 1) * (N + 1)) (Finset.range (N + 1))
    (fun k => ((k : MvPolynomial (Fin N) ℤ) * indexed_auxiliary_poly N k) * (polynomial_matrix_2 N ^ k) i j) fun k hk => by
      have hk' : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      refine effective_form_bound_mono ?_ (mv_polynomial_mul_bounded_add (mv_polynomial_mul_bounded_add (bounded_nat_cast k) (bounded_indexed_auxiliary_poly N k))
        (bounded_companion_pow_entry N k i j))
      nlinarith
  simpa using h

theorem bounded_weighted_matrix_pow_entry (N E : ℕ) (i j : Fin N) :
    Bounded_1 (E * ((N + 1) * (N + 1) + (N + 1) + N)) ((laurent_coefficient_matrix N ^ E) i j) := by
  induction E generalizing i j with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    split_ifs
    · exact bounded_of_variable_or_constant _
    · exact bounded_zero_1 _
  | succ E ih =>
    rw [pow_succ]
    have h := bounded_matrix_mul_entry (fun i j => ih i j) (bounded_weighted_matrix_entry N) i j
    exact effective_form_bound_mono (by ring_nf; omega) h

theorem bounded_power_trace_poly (N E : ℕ) : Bounded_1 (E * ((N + 1) * (N + 1) + (N + 1) + N) + N) (universal_integer_polynomial N E) := by
  unfold universal_integer_polynomial Matrix.trace
  simpa using bounded_sum_of_card_le_pow_two Finset.univ (fun i => (laurent_coefficient_matrix N ^ E).diag i) fun i _ =>
    bounded_weighted_matrix_pow_entry N E i i


theorem companion_matrix_mul_vec_apply {S : Type} [CommRing S] {N : ℕ} (φ : MvPolynomial (Fin N) ℤ →+* S) (t : S)
    (ht : ∑ k ∈ Finset.range (N + 1), φ (indexed_auxiliary_poly N k) * t ^ k = 0) :
    (polynomial_matrix_2 N).map φ *ᵥ (fun k : Fin N => t ^ (k : ℕ)) = t • fun k : Fin N => t ^ (k : ℕ) := by
  funext i
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hd : (i : ℕ) + 1 = N
  · have hk : ∀ k : Fin N, φ (polynomial_matrix_2 N i k) * t ^ (k : ℕ) = -(φ (MvPolynomial.X k) * t ^ (k : ℕ)) := by
      intro k
      have eva_108 : (i : ℕ) + 1 ≠ k := by omega
      simp only [polynomial_matrix_2, eva_108, eq_true hd, ↓reduceIte, map_neg, neg_mul]
    rw [Finset.sum_congr rfl fun k _ => hk k, Finset.sum_neg_distrib]
    have hsum : ∑ k : Fin N, φ (MvPolynomial.X k) * t ^ (k : ℕ) =
        ∑ k ∈ Finset.range N, φ (indexed_auxiliary_poly N k) * t ^ k := by
      rw [← Fin.sum_univ_eq_sum_range (fun k => φ (indexed_auxiliary_poly N k) * t ^ k)]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [indexed_auxiliary_poly, k.isLt]
    have hN : indexed_auxiliary_poly N N = 1 := by simp [indexed_auxiliary_poly]
    rw [Finset.sum_range_succ, hN, map_one, one_mul] at ht
    rw [hsum, ← pow_succ', hd]
    linear_combination -ht
  · have hlt : (i : ℕ) + 1 < N := by omega
    rw [Finset.sum_eq_single ⟨(i : ℕ) + 1, hlt⟩]
    · simp [polynomial_matrix_2, pow_succ,        mul_comm]
    · intro k _ hk
      have eva_108 : (i : ℕ) + 1 ≠ k := fun h => hk (Fin.ext h.symm)
      simp [polynomial_matrix_2, eva_108, hd]
    · simp

theorem companion_pow_mul_root_vector {S : Type} [CommRing S] {N : ℕ} (φ : MvPolynomial (Fin N) ℤ →+* S) (t : S)
    (ht : ∑ k ∈ Finset.range (N + 1), φ (indexed_auxiliary_poly N k) * t ^ k = 0) (k : ℕ) :
    ((polynomial_matrix_2 N).map φ) ^ k *ᵥ (fun j : Fin N => t ^ (j : ℕ)) = t ^ k • fun j : Fin N => t ^ (j : ℕ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← Matrix.mulVec_mulVec, companion_matrix_mul_vec_apply φ t ht, Matrix.mulVec_smul, ih, smul_smul, pow_succ']

theorem weighted_matrix_mul_root_vector {S : Type} [CommRing S] {N : ℕ} (φ : MvPolynomial (Fin N) ℤ →+* S) (t : S)
    (ht : ∑ k ∈ Finset.range (N + 1), φ (indexed_auxiliary_poly N k) * t ^ k = 0) :
    (laurent_coefficient_matrix N).map φ *ᵥ (fun j : Fin N => t ^ (j : ℕ)) =
      (∑ k ∈ Finset.range (N + 1), (k : S) * φ (indexed_auxiliary_poly N k) * t ^ k) • fun j : Fin N => t ^ (j : ℕ) := by
  funext i
  have h := fun k => congrFun (companion_pow_mul_root_vector φ t ht k) i
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul] at h ⊢
  simp only [laurent_coefficient_matrix, map_sum, map_mul, map_natCast, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hk := h k
  rw [← Matrix.map_pow] at hk
  simp only [Matrix.map_apply] at hk
  simp only [mul_assoc, ← Finset.mul_sum, hk]

theorem weighted_matrix_pow_mul_root_vector {S : Type} [CommRing S] {N : ℕ} (φ : MvPolynomial (Fin N) ℤ →+* S) (t : S)
    (ht : ∑ k ∈ Finset.range (N + 1), φ (indexed_auxiliary_poly N k) * t ^ k = 0) (E : ℕ) :
    ((laurent_coefficient_matrix N).map φ) ^ E *ᵥ (fun j : Fin N => t ^ (j : ℕ)) =
      (∑ k ∈ Finset.range (N + 1), (k : S) * φ (indexed_auxiliary_poly N k) * t ^ k) ^ E • fun j : Fin N => t ^ (j : ℕ) := by
  induction E with
  | zero => simp
  | succ E ih =>
    rw [pow_succ, ← Matrix.mulVec_mulVec, weighted_matrix_mul_root_vector φ t ht, Matrix.mulVec_smul, ih, smul_smul, pow_succ']

theorem trace_eq_sum_of_vandermonde_eigenvectors {R : Type} [CommRing R] [IsDomain R] {N : ℕ} (x : Fin N → R)
    (hx : Function.Injective x) (M : Matrix (Fin N) (Fin N) R) (w : Fin N → R)
    (hM : ∀ i, M *ᵥ (fun k : Fin N => x i ^ (k : ℕ)) = w i • fun k : Fin N => x i ^ (k : ℕ)) :
    M.trace = ∑ i, w i := by
  set V : Matrix (Fin N) (Fin N) R := (Matrix.vandermonde x).transpose
  have hV : M * V = V * Matrix.diagonal w := by
    ext k i
    have h := congrFun (hM i) k
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h
    rw [Matrix.mul_diagonal, Matrix.mul_apply]
    simp only [V, Matrix.transpose_apply, Matrix.vandermonde_apply, h]
    ring
  have dif_105 : V.det ≠ 0 := by
    rw [Matrix.det_transpose]
    exact Matrix.det_vandermonde_ne_zero_iff.mpr hx
  refine mul_left_cancel₀ dif_105 ?_
  calc V.det * M.trace = (M * (V * V.adjugate)).trace := by
        rw [Matrix.mul_adjugate, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul]
    _ = (V * (Matrix.diagonal w * V.adjugate)).trace := by rw [← Matrix.mul_assoc, hV, Matrix.mul_assoc]
    _ = (Matrix.diagonal w * (V.adjugate * V)).trace := by rw [Matrix.trace_mul_comm, Matrix.mul_assoc]
    _ = V.det * ∑ i, w i := by
        rw [Matrix.adjugate_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, Matrix.trace_diagonal,
          smul_eq_mul]

theorem eval_derivative_mul_eq_sum {R : Type} [CommRing R] (p : Polynomial R) {n : ℕ} (hp : p.natDegree ≤ n) (t : R) :
    (Polynomial.derivative p).eval t * t = ∑ k ∈ Finset.range (n + 1), (k : R) * p.coeff k * t ^ k := by
  rw [Polynomial.derivative_eval, Polynomial.sum_over_range' _ (fun k => by simp) (n + 1) (by omega),
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rcases k with _ | k
  · simp
  · simp only [Nat.add_sub_cancel, pow_succ]
    ring

theorem aeval_power_trace_eq_sum (N E : ℕ) :
    MvPolynomial.aeval (fun j : Fin N => (∏ i, (Polynomial.X - Polynomial.C (MvPolynomial.X i :
      MvPolynomial (Fin N) ℤ))).coeff j) (universal_integer_polynomial N E) = ∑ i, weighted_norm_mul_le (MvPolynomial.X : Fin N → MvPolynomial (Fin N) ℤ) i ^ E := by
  set g : Polynomial (MvPolynomial (Fin N) ℤ) := ∏ i, (Polynomial.X - Polynomial.C (MvPolynomial.X i))
  set ψ : MvPolynomial (Fin N) ℤ →+* MvPolynomial (Fin N) ℤ :=
    (MvPolynomial.aeval fun j : Fin N => g.coeff j).toRingHom
  have exists_weighted_homogeneous_monic_relation : g.natDegree = N := by
    have h := Polynomial.natDegree_finsetProd_X_sub_C_eq_card Finset.univ
      (MvPolynomial.X : Fin N → MvPolynomial (Fin N) ℤ)
    rwa [Finset.card_univ, Fintype.card_fin] at h
  have hmonic : g.Monic := Polynomial.monic_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C _
  have hcoeff : ∀ k ∈ Finset.range (N + 1), ψ (indexed_auxiliary_poly N k) = g.coeff k := by
    intro k hk
    unfold indexed_auxiliary_poly
    split_ifs with h
    · simp [ψ]
    · have h_loc_21313 : k = N := by simp at hk; omega
      have h1 := hmonic.coeff_natDegree
      rw [exists_weighted_homogeneous_monic_relation] at h1
      rw [h_loc_21313, map_one, h1]
  have scaled_root_bound : ∀ i, ∑ k ∈ Finset.range (N + 1), ψ (indexed_auxiliary_poly N k) * MvPolynomial.X i ^ k = 0 := by
    intro i
    rw [Finset.sum_congr rfl fun k hk => by rw [hcoeff k hk], ← Polynomial.eval_eq_sum_range' (by omega)]
    rw [Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  have h_loc_17619 : ∀ i, ∑ k ∈ Finset.range (N + 1), (k : MvPolynomial (Fin N) ℤ) * ψ (indexed_auxiliary_poly N k) *
      MvPolynomial.X i ^ k = weighted_norm_mul_le MvPolynomial.X i := by
    intro i
    rw [weighted_norm_mul_le, eval_derivative_mul_eq_sum g exists_weighted_homogeneous_monic_relation.le]
    exact Finset.sum_congr rfl fun k hk => by rw [hcoeff k hk]
  have trace_bound_of_entry_bounds : ψ (universal_integer_polynomial N E) = (((laurent_coefficient_matrix N).map ψ) ^ E).trace := by
    rw [universal_integer_polynomial, ← Matrix.map_pow]
    simp [Matrix.trace, map_sum]
  change ψ (universal_integer_polynomial N E) = _
  rw [trace_bound_of_entry_bounds]
  refine trace_eq_sum_of_vandermonde_eigenvectors _ MvPolynomial.X_injective _ _ fun i => ?_
  rw [weighted_matrix_pow_mul_root_vector ψ _ (scaled_root_bound i), h_loc_17619 i]

theorem power_trace_polynomial_size (N E : ℕ) : integer_mv_polynomial_size_bound E (universal_integer_polynomial N E) := by
  intro S _ ε
  set c : Fin N → MvPolynomial (Fin N) ℤ := fun j =>
    (∏ i, (Polynomial.X - Polynomial.C (MvPolynomial.X i : MvPolynomial (Fin N) ℤ))).coeff j
  have h_loc_17041 : (fun j : Fin N => (∏ i, (Polynomial.X - Polynomial.C (ε i))).coeff j) =
      fun j => MvPolynomial.aeval ε (c j) := by
    funext j
    have h := root_derivative_power_sum_in_coefficients.map_coeff_prod_linear_factors (MvPolynomial.aeval ε : MvPolynomial (Fin N) ℤ →ₐ[ℤ] S).toRingHom
      MvPolynomial.X j
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X] at h
    exact h.symm
  rw [h_loc_17041, ← MvPolynomial.comp_aeval, AlgHom.comp_apply, aeval_power_trace_eq_sum]
  simp only [map_sum, map_pow]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := root_derivative_power_sum_in_coefficients.map_weighted_expression (MvPolynomial.aeval ε : MvPolynomial (Fin N) ℤ →ₐ[ℤ] S).toRingHom
    MvPolynomial.X i
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X] at h
  rw [h]

theorem auxiliary_index_card_le (N E : ℕ) :
    E * ((N + 1) * (N + 1) + (N + 1) + N) + N ≤ (N + E + 2) ^ (N + E + 2) := by
  rcases Nat.eq_zero_or_pos (N + E) with h | h
  · have hN : N = 0 := by omega
    have hE : E = 0 := by omega
    simp [hN, hE]
  · have h1 : (N + 1) * (N + 1) + (N + 1) + N ≤ (N + E + 2) * (N + E + 2) := by nlinarith
    have h2 : E * ((N + 1) * (N + 1) + (N + 1) + N) ≤ (N + E) * ((N + E + 2) * (N + E + 2)) :=
      Nat.mul_le_mul (by omega) h1
    have h3 : E * ((N + 1) * (N + 1) + (N + 1) + N) + N ≤ (N + E + 2) ^ 3 := by
      have h4 : (N + E + 2) ^ 3 = (N + E) * ((N + E + 2) * (N + E + 2)) + 2 * ((N + E + 2) * (N + E + 2)) := by ring
      rw [h4]
      nlinarith
    exact h3.trans (Nat.pow_le_pow_right (by omega) (by omega))

end single_lift_constraint

open single_lift_constraint in
theorem single_lift_constraint_holds : single_lift_constraint := by
  intro G G' hG N E
  refine ⟨universal_integer_polynomial N E, w_arith.V.EffectiveForm_1.Pol_100.mv_polynomial_relation_condition_2.effective_form_bound_mono ?_ (bounded_power_trace_poly N E), power_trace_polynomial_size N E⟩
  calc E * ((N + 1) * (N + 1) + (N + 1) + N) + N ≤ (N + E + 2) ^ (N + E + 2) := auxiliary_index_card_le N E
    _ ≤ G (N + E) := hG.1.2 (N + E)
    _ ≤ jump_1 G (N + E) := Num_100.le_jump_of_two_iterate_bounds hG.1 (N + E)
    _ ≤ G' (N + E) := by simpa using hG.2 (N + E)

end w_arith.V.EffectiveForm_1.FiniteIndexData
