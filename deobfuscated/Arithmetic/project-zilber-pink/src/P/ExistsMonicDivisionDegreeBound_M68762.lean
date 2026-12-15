import P.TripleSubOneMulEqZero_M98518

noncomputable section
namespace w_arith.D
open Polynomial

section
variable {K : Type} [Field K]

theorem ext_of_eval_ne_zero_coordinate [Infinite K] {σ : Type} {F F' : MvPolynomial σ K} (i : σ)
    (h : ∀ ξ : σ → K, ξ i ≠ 0 → MvPolynomial.eval ξ F = MvPolynomial.eval ξ F') : F = F' := by
  have hX : (MvPolynomial.X i : MvPolynomial σ K) * F = MvPolynomial.X i * F' := by
    apply MvPolynomial.funext
    intro ξ
    by_cases hξ : ξ i = 0
    · simp [hξ]
    · simp [h ξ hξ]
  exact mul_left_cancel₀ (MvPolynomial.X_ne_zero i) hX

theorem eval_weighted_homogeneous_1 {σ : Type} {w : σ → ℕ} {n : ℕ} {F : MvPolynomial σ K}
    (hF : F.IsWeightedHomogeneous w n) (c : K) (x : σ → K) :
    MvPolynomial.eval (fun i => c ^ w i * x i) F = c ^ n * MvPolynomial.eval x F := by
  conv_lhs => rw [F.as_sum]
  conv_rhs => rw [F.as_sum]
  rw [map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hw : Finsupp.weight w m = n := hF (MvPolynomial.mem_support_iff.mp hm)
  have hc : (m.prod fun i e => (c ^ w i) ^ e) = c ^ Finsupp.weight w m := by
    rw [Finsupp.weight_apply, Finsupp.prod, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_congr rfl fun i _ => by rw [← pow_mul, smul_eq_mul, mul_comm]
  rw [hw] at hc
  simp only [MvPolynomial.eval_monomial, mul_pow, Finsupp.prod_mul, hc]
  ring

theorem eval_weighted_homogenization_1 {a e : ℕ} {u : K[X][X]} (hu : DifferentialHeightData a e u) (ξ : Fin 3 × Fin 2 → K) (h0 : ξ (0, 0) ≠ 0) :
    MvPolynomial.eval ξ (polynomial_block_data a e u) =
      ξ (0, 0) ^ e * aeval_section_eq_inv_smul u (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) := by
  rw [aeval_section_eq_inv_smul, Polynomial.eval_eq_sum (p := u), Polynomial.sum_def, Polynomial.eval_finset_sum, polynomial_block_data, Polynomial.sum_def,
    map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Polynomial.sum_def, map_sum, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
    Polynomial.eval_eq_sum (p := u.coeff i), Polynomial.sum_def, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hle : j + a * i ≤ e := by
    have h1 := hu i (Polynomial.mem_support_iff.mp hi)
    have h2 := Polynomial.le_natDegree_of_mem_supp j hj
    omega
  obtain ⟨m, rfl⟩ : ∃ m, e = m + j + a * i := ⟨e - j - a * i, by omega⟩
  simp only [map_mul, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X,
    show m + j + a * i - j - a * i = m by omega]
  rw [div_pow, div_pow, ← pow_mul, pow_add, pow_add]
  have hj' : ξ (0, 0) ^ j ≠ 0 := pow_ne_zero _ h0
  have hi' : ξ (0, 0) ^ (a * i) ≠ 0 := pow_ne_zero _ h0
  field_simp

theorem polynomial_block_weighted_homogeneous {a e : ℕ} (p : ℕ) {u : K[X][X]} (hu : DifferentialHeightData a e u) :
    (polynomial_block_data a e u).IsWeightedHomogeneous (exponent_table a p) e := by
  rw [polynomial_block_data, Polynomial.sum_def]
  refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun i hi => ?_
  rw [Polynomial.sum_def]
  refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun j hj => ?_
  have hle : j + a * i ≤ e := by
    have h1 := hu i (Polynomial.mem_support_iff.mp hi)
    have h2 := Polynomial.le_natDegree_of_mem_supp j hj
    omega
  have hx : ∀ (v : Fin 3 × Fin 2) (k : ℕ), ((MvPolynomial.X v : block_matrix_data K) ^ k).IsWeightedHomogeneous (exponent_table a p) (k * exponent_table a p v) :=
    fun v k => (MvPolynomial.isWeightedHomogeneous_X K (exponent_table a p) v).pow k
  have := (((MvPolynomial.isWeightedHomogeneous_C (exponent_table a p) (((u.coeff i).coeff j) : K)).mul
    (hx (0, 0) (e - j - a * i))).mul (hx (2, 0) j)).mul (hx (1, 0) i)
  convert this using 1
  simp [exponent_table, analytic_tensor_entry]
  have := Nat.mul_comm i a
  omega

theorem var_pow_dvd_block_data {a e : ℕ} {n : ℤ} {u : K[X][X]} (hu : DifferentialHeightData a n u) (m : ℕ) (hm : n + m ≤ e) :
    (MvPolynomial.X ((0 : Fin 3), (0 : Fin 2)) : block_matrix_data K) ^ m ∣ polynomial_block_data a e u := by
  rw [polynomial_block_data, Polynomial.sum_def]
  refine Finset.dvd_sum fun i hi => ?_
  rw [Polynomial.sum_def]
  refine Finset.dvd_sum fun j hj => ?_
  have h1 := hu i (Polynomial.mem_support_iff.mp hi)
  have h2 := Polynomial.le_natDegree_of_mem_supp j hj
  exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left (pow_dvd_pow _ (by omega)) _) _) _

theorem eval_ternary_chart (F : MvPolynomial (Fin 3) K) (t0 s0 : K) :
    aeval_section_eq_inv_smul (ternary_to_bivariate_1 F) t0 s0 = MvPolynomial.eval ![1, s0, t0] F := by
  induction F using MvPolynomial.induction_on with
  | C k => simp [ternary_to_bivariate_1, aeval_section_eq_inv_smul]
  | add f g hf hg => simp only [ternary_to_bivariate_1, map_add, aeval_section_eq_inv_smul, Polynomial.eval_add] at *; rw [hf, hg]
  | mul_X f i hf =>
    simp only [ternary_to_bivariate_1, map_mul, aeval_section_eq_inv_smul, Polynomial.eval_mul, MvPolynomial.aeval_X, MvPolynomial.eval_X] at *
    rw [hf]
    fin_cases i <;> simp

private theorem eval_dehomogenization (c : OrthogonalTripotentDecomposition K) (t0 : K) : (tripotent_polynomial_2 c).eval t0 = MvPolynomial.eval ![1, t0] c := by
  induction c using MvPolynomial.induction_on with
  | C k => simp [tripotent_polynomial_2]
  | add f g hf hg => simp only [tripotent_polynomial_2, map_add, Polynomial.eval_add] at *; rw [hf, hg]
  | mul_X f i hf =>
    simp only [tripotent_polynomial_2, map_mul, Polynomial.eval_mul, MvPolynomial.aeval_X, MvPolynomial.eval_X] at *
    rw [hf]
    fin_cases i <;> simp

theorem to_polynomial_pderiv (c : OrthogonalTripotentDecomposition K) : tripotent_polynomial_2 (MvPolynomial.pderiv 1 c) = derivative (tripotent_polynomial_2 c) := by
  induction c using MvPolynomial.induction_on with
  | C k => simp [tripotent_polynomial_2]
  | add f g hf hg => simp only [tripotent_polynomial_2, map_add, derivative_add] at *; rw [hf, hg]
  | mul_X f i hf =>
    simp only [tripotent_polynomial_2, map_mul, Derivation.leibniz, MvPolynomial.aeval_X, derivative_mul, smul_eq_mul, map_add] at *
    rw [hf]
    fin_cases i <;> simp [MvPolynomial.pderiv_X] <;> ring

private theorem coeff_coefficient_derivative (u : K[X][X]) (n : ℕ) : (det_eq_vandermonde_sum u).coeff n = derivative (u.coeff n) := by
  rw [det_eq_vandermonde_sum, Polynomial.sum_def, Polynomial.finset_sum_coeff]
  simp only [Polynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [Polynomial.notMem_support_iff.mp h, derivative_zero]

private theorem coeff_pderiv_1 (i : Fin 2) (G : (OrthogonalTripotentDecomposition K)[X]) (n : ℕ) : (exists_monic_division_degree_bound i G).coeff n = MvPolynomial.pderiv i (G.coeff n) := by
  rw [exists_monic_division_degree_bound, Polynomial.finset_sum_coeff]
  simp only [Polynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [Polynomial.notMem_support_iff.mp h, map_zero]

theorem atlas_map_coefficient_derivative (G : (OrthogonalTripotentDecomposition K)[X]) : dehomogenize_ne_zero_of_is_homogeneous (exists_monic_division_degree_bound 1 G) = det_eq_vandermonde_sum (dehomogenize_ne_zero_of_is_homogeneous G) := by
  ext1 n
  rw [coeff_coefficient_derivative, dehomogenize_ne_zero_of_is_homogeneous, dehomogenize_ne_zero_of_is_homogeneous, Polynomial.coeff_map, Polynomial.coeff_map, coeff_pderiv_1]
  exact to_polynomial_pderiv _

theorem atlas_map_derivative (G : (OrthogonalTripotentDecomposition K)[X]) : dehomogenize_ne_zero_of_is_homogeneous (derivative G) = derivative (dehomogenize_ne_zero_of_is_homogeneous G) :=
  (Polynomial.derivative_map G _).symm

private theorem is_weighted_homogeneous_rename_of_homogeneous {a d : ℕ} {c : OrthogonalTripotentDecomposition K} (hc : c.IsHomogeneous d) :
    (MvPolynomial.rename ![(0 : Fin 3), 2] c).IsWeightedHomogeneous (analytic_tensor_entry a) d := by
  conv_lhs => rw [c.as_sum]
  rw [map_sum]
  refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun s hs => ?_
  rw [MvPolynomial.rename_monomial]
  refine MvPolynomial.isWeightedHomogeneous_monomial _ _ _ ?_
  have hd : Finsupp.weight 1 s = d := hc (MvPolynomial.mem_support_iff.mp hs)
  rw [← hd, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum_mapDomain_index
    (h := fun (i : Fin 3) (k : ℕ) => k • analytic_tensor_entry a i) (fun _ => zero_smul ℕ _) (fun _ _ _ => add_smul _ _ _)]
  refine Finsupp.sum_congr fun j _ => ?_
  fin_cases j <;> simp [analytic_tensor_entry]

def weighted_homogeneous_coefficients (a w : ℕ) (H : (OrthogonalTripotentDecomposition K)[X]) : Prop :=
  (∀ i, (H.coeff i).IsHomogeneous (w - a * i)) ∧ ∀ i, w < a * i → H.coeff i = 0

theorem trivariate_weighted_homogeneous {a w : ℕ} {H : (OrthogonalTripotentDecomposition K)[X]} (hH : weighted_homogeneous_coefficients a w H) :
    (to_trivariate_polynomial H).IsWeightedHomogeneous (analytic_tensor_entry a) w := by
  rw [to_trivariate_polynomial, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun i hi => ?_
  have hle : a * i ≤ w := by
    by_contra h
    exact Polynomial.mem_support_iff.mp hi (hH.2 i (by omega))
  have := (is_weighted_homogeneous_rename_of_homogeneous (a := a) (hH.1 i)).mul
    ((MvPolynomial.isWeightedHomogeneous_X K (analytic_tensor_entry a) (1 : Fin 3)).pow i)
  convert this using 1
  simp [analytic_tensor_entry]
  have := Nat.mul_comm i a
  omega

theorem eval_eq_pow_mul_dehomogenization {a w : ℕ} {H : (OrthogonalTripotentDecomposition K)[X]} (hH : weighted_homogeneous_coefficients a w H) (ξ : Fin 3 × Fin 2 → K)
    (h0 : ξ (0, 0) ≠ 0) :
    MvPolynomial.eval ξ (block_matrix_eval K (to_trivariate_polynomial H)) =
      ξ (0, 0) ^ w * aeval_section_eq_inv_smul (dehomogenize_ne_zero_of_is_homogeneous H) (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) := by
  rw [block_matrix_eval, MvPolynomial.eval_rename, to_trivariate_polynomial, Polynomial.hom_eval₂, Polynomial.eval₂_eq_sum, Polynomial.sum_def,
    aeval_section_eq_inv_smul, dehomogenize_ne_zero_of_is_homogeneous, Polynomial.eval_map, Polynomial.eval₂_eq_sum, Polynomial.sum_def, Polynomial.eval_finset_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hle : a * i ≤ w := by
    by_contra h
    exact Polynomial.mem_support_iff.mp hi (hH.2 i (by omega))
  have exists_ad_nilpotent_eigenvector_of_row_pairings : (fun j : Fin 2 => ξ (0, 0) ^ (1 : Fin 2 → ℕ) j * ![1, ξ (2, 0) / ξ (0, 0)] j) =
      ![ξ (0, 0), ξ (2, 0)] := by
    funext j
    fin_cases j <;> simp [mul_div_cancel₀ _ h0]
  have aev_102 := eval_weighted_homogeneous_1 (hH.1 i) (ξ (0, 0)) ![1, ξ (2, 0) / ξ (0, 0)]
  rw [exists_ad_nilpotent_eigenvector_of_row_pairings] at aev_102
  have hcomp : ((ξ ∘ fun j : Fin 3 => (j, (0 : Fin 2))) ∘ ![(0 : Fin 3), 2]) = ![ξ (0, 0), ξ (2, 0)] := by
    funext j
    fin_cases j <;> rfl
  have hd := eval_dehomogenization (H.coeff i) (ξ (2, 0) / ξ (0, 0))
  rw [tripotent_polynomial_2] at hd
  simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    MvPolynomial.coe_eval₂Hom, MvPolynomial.eval_rename, MvPolynomial.eval_X, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_C, map_mul, map_pow] at *
  rw [hcomp, aev_102, hd]
  obtain ⟨m, rfl⟩ : ∃ m, w = m + a * i := ⟨w - a * i, by omega⟩
  rw [Nat.add_sub_cancel, div_pow, ← pow_mul, pow_add]
  have hi' : ξ (0, 0) ^ (a * i) ≠ 0 := pow_ne_zero _ h0
  field_simp

theorem weighted_homogeneous_coefficients.derivative_coeff_bound {a w : ℕ} {H : (OrthogonalTripotentDecomposition K)[X]} (hH : weighted_homogeneous_coefficients a w H) :
    weighted_homogeneous_coefficients a (w - a) (derivative H) := by
  refine ⟨fun i => ?_, fun i hi => ?_⟩
  · rw [Polynomial.coeff_derivative]
    have h1 := (hH.1 (i + 1)).mul (MvPolynomial.isHomogeneous_C (Fin 2) ((i : K) + 1))
    rw [add_zero, show w - a * (i + 1) = w - a - a * i by rw [Nat.mul_succ]; omega] at h1
    simpa using h1
  · rw [Polynomial.coeff_derivative, hH.2 (i + 1) (by rw [Nat.mul_succ]; omega), zero_mul]

theorem weighted_homogeneous_coefficients.exists_monic_division_degree_bound {a w : ℕ} {H : (OrthogonalTripotentDecomposition K)[X]} (hH : weighted_homogeneous_coefficients a w H) : weighted_homogeneous_coefficients a (w - 1) (exists_monic_division_degree_bound 1 H) := by
  refine ⟨fun i => ?_, fun i hi => ?_⟩
  · rw [coeff_pderiv_1]
    have h1 := (hH.1 i).pderiv (i := (1 : Fin 2))
    rwa [show w - a * i - 1 = w - 1 - a * i by omega] at h1
  · rw [coeff_pderiv_1]
    rcases Nat.lt_or_ge w (a * i) with h | h
    · rw [hH.2 i h, map_zero]
    · have h0 : (H.coeff i).IsHomogeneous 0 := by
        have h1 := hH.1 i
        rwa [show w - a * i = 0 by omega] at h1
      by_cases hc : H.coeff i = 0
      · rw [hc, map_zero]
      · rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (h0.totalDegree hc), MvPolynomial.pderiv_C]

theorem trivariate_conversion_add (G H : (OrthogonalTripotentDecomposition K)[X]) : to_trivariate_polynomial (G + H) = to_trivariate_polynomial G + to_trivariate_polynomial H := Polynomial.eval₂_add _ _

theorem trivariate_pderiv_middle (H : (OrthogonalTripotentDecomposition K)[X]) :
    MvPolynomial.pderiv (1 : Fin 3) (to_trivariate_polynomial H) = to_trivariate_polynomial (derivative H) := by
  induction H using Polynomial.induction_on' with
  | add p q hp hq => rw [derivative_add, trivariate_conversion_add, trivariate_conversion_add, map_add, hp, hq]
  | monomial n c =>
    have hr : MvPolynomial.pderiv (1 : Fin 3) (MvPolynomial.rename ![(0 : Fin 3), 2] c) = 0 := by
      induction c using MvPolynomial.induction_on with
      | C k => simp
      | add f g hf hg => rw [map_add, map_add, hf, hg, add_zero]
      | mul_X f j hf =>
        rw [map_mul, Derivation.leibniz, hf, MvPolynomial.rename_X]
        fin_cases j <;> simp [MvPolynomial.pderiv_X]
    simp only [to_trivariate_polynomial, Polynomial.eval₂_monomial, Polynomial.derivative_monomial, Derivation.leibniz,
      Derivation.leibniz_pow, hr, MvPolynomial.pderiv_X_self, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      map_mul, map_natCast, smul_eq_mul, nsmul_eq_mul, smul_zero, add_zero]
    ring

theorem trivariate_pderiv_last (H : (OrthogonalTripotentDecomposition K)[X]) :
    MvPolynomial.pderiv (2 : Fin 3) (to_trivariate_polynomial H) = to_trivariate_polynomial (exists_monic_division_degree_bound 1 H) := by
  have log_height_add_le_of_finrank_le : ∀ p q : (OrthogonalTripotentDecomposition K)[X], exists_monic_division_degree_bound 1 (p + q) = exists_monic_division_degree_bound 1 p + exists_monic_division_degree_bound 1 q := fun p q => by
    ext1 n
    simp only [coeff_pderiv_1, Polynomial.coeff_add, map_add]
  have h_monic_17 : ∀ (n : ℕ) (c : OrthogonalTripotentDecomposition K), exists_monic_division_degree_bound 1 (monomial n c) = monomial n (MvPolynomial.pderiv 1 c) := fun n c => by
    ext1 m
    rw [coeff_pderiv_1, Polynomial.coeff_monomial, Polynomial.coeff_monomial]
    split_ifs <;> simp
  have hinj : Function.Injective ![(0 : Fin 3), 2] := by
    intro x y h
    fin_cases x <;> fin_cases y <;> simp_all
  induction H using Polynomial.induction_on' with
  | add p q hp hq => rw [log_height_add_le_of_finrank_le, trivariate_conversion_add, trivariate_conversion_add, map_add, hp, hq]
  | monomial n c =>
    have hr := MvPolynomial.pderiv_rename hinj (1 : Fin 2) c
    simp only [Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_zero] at hr
    rw [h_monic_17]
    simp only [to_trivariate_polynomial, Polynomial.eval₂_monomial, Derivation.leibniz, Derivation.leibniz_pow,
      AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, hr, MvPolynomial.pderiv_X, smul_eq_mul]
    simp [Pi.single_apply]
    ring

theorem trivariate_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (G : (MvPolynomial (Fin 2) R)[X]) :
    MvPolynomial.map f (to_trivariate_polynomial G) = to_trivariate_polynomial (G.map (MvPolynomial.map f)) := by
  rw [to_trivariate_polynomial, to_trivariate_polynomial, Polynomial.hom_eval₂, Polynomial.eval₂_map, MvPolynomial.map_X]
  congr 1
  exact RingHom.ext fun c => by simp [MvPolynomial.map_rename]

theorem block_matrix_derivative_identity {p : ℕ} [Fact p.Prime] [CharP K p] {a e : ℕ} {W : MvPolynomial (Fin 3) K}
    (C0 : MvPolynomial (Fin 3) K) (hW : W.IsWeightedHomogeneous (analytic_tensor_entry a) e) :
    MvPolynomial.X (0, 0) ^ p *
        (∑ j, block_matrix_eval K (MvPolynomial.pderiv j W ^ p) * MvPolynomial.X (j, 1) + block_matrix_eval K C0) -
      block_matrix_eval K (MvPolynomial.pderiv 1 W) ^ p * prime_power_block_data p a - block_matrix_eval K (MvPolynomial.pderiv 2 W) ^ p * adjoint_mem_and_neg_eigenvalue p -
      MvPolynomial.X (0, 0) ^ p * block_matrix_eval K C0 = (e : block_matrix_data K) * MvPolynomial.X (0, 1) * block_matrix_eval K W ^ p := by
  have log_height_nat_cast_le_finrank_mul : ∀ n : ℕ, ((n : block_matrix_data K)) ^ p = n := fun n => by rw [← frobenius_def, map_natCast]
  have h_loc_1940 := hW.sum_weight_X_mul_pderiv
  simp only [Fin.sum_univ_three, analytic_tensor_entry, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons, one_smul, nsmul_eq_mul] at h_loc_1940
  have hE := congrArg (block_matrix_eval K) h_loc_1940
  simp only [map_add, map_mul, map_natCast, block_matrix_eval, MvPolynomial.rename_X] at hE
  have hP := congrArg (· ^ p) hE
  simp only [add_pow_char, mul_pow, log_height_nat_cast_le_finrank_mul] at hP
  simp only [map_pow, Fin.sum_univ_three, prime_power_block_data, adjoint_mem_and_neg_eigenvalue, block_matrix_eval]
  linear_combination MvPolynomial.X ((0 : Fin 3), (1 : Fin 2)) * hP

theorem section_eval_sub (u v : K[X][X]) (t0 s0 : K) : aeval_section_eq_inv_smul (u - v) t0 s0 = aeval_section_eq_inv_smul u t0 s0 - aeval_section_eq_inv_smul v t0 s0 := by simp [aeval_section_eq_inv_smul]

theorem section_eval_mul (u v : K[X][X]) (t0 s0 : K) : aeval_section_eq_inv_smul (u * v) t0 s0 = aeval_section_eq_inv_smul u t0 s0 * aeval_section_eq_inv_smul v t0 s0 := by simp [aeval_section_eq_inv_smul]

theorem section_evaluation_pow (u : K[X][X]) (n : ℕ) (t0 s0 : K) : aeval_section_eq_inv_smul (u ^ n) t0 s0 = aeval_section_eq_inv_smul u t0 s0 ^ n := by simp [aeval_section_eq_inv_smul]

theorem section_eval_constant (h : K[X]) (t0 s0 : K) : aeval_section_eq_inv_smul (C h) t0 s0 = h.eval t0 := by simp [aeval_section_eq_inv_smul]

theorem eval_homogeneous_ternary_chart {a e : ℕ} {F : MvPolynomial (Fin 3) K}
    (hF : F.IsWeightedHomogeneous (analytic_tensor_entry a) e) (ξ : Fin 3 × Fin 2 → K) (h0 : ξ (0, 0) ≠ 0) :
    MvPolynomial.eval ξ (block_matrix_eval K F) =
      ξ (0, 0) ^ e * aeval_section_eq_inv_smul (ternary_to_bivariate_1 F) (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) := by
  have ha : ξ (0, 0) ^ a ≠ 0 := pow_ne_zero _ h0
  have exists_ad_nilpotent_eigenvector_of_row_pairings : (ξ ∘ fun j : Fin 3 => (j, (0 : Fin 2))) = fun i =>
      ξ (0, 0) ^ analytic_tensor_entry a i * ![1, ξ (1, 0) / ξ (0, 0) ^ a, ξ (2, 0) / ξ (0, 0)] i := by
    funext j
    fin_cases j <;> simp [analytic_tensor_entry, mul_div_cancel₀ _ h0, mul_div_cancel₀ _ ha]
  rw [eval_ternary_chart, block_matrix_eval, MvPolynomial.eval_rename, exists_ad_nilpotent_eigenvector_of_row_pairings, eval_weighted_homogeneous_1 hF]

theorem eval_homogeneous_binary_chart {d : ℕ} {r : OrthogonalTripotentDecomposition K} (hr : r.IsHomogeneous d) (ξ : Fin 3 × Fin 2 → K)
    (h0 : ξ (0, 0) ≠ 0) :
    MvPolynomial.eval ξ (block_matrix_eval K (MvPolynomial.rename ![(0 : Fin 3), 2] r)) =
      ξ (0, 0) ^ d * (tripotent_polynomial_2 r).eval (ξ (2, 0) / ξ (0, 0)) := by
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ((ξ ∘ fun j : Fin 3 => (j, (0 : Fin 2))) ∘ ![(0 : Fin 3), 2]) = fun i =>
      ξ (0, 0) ^ (1 : Fin 2 → ℕ) i * ![1, ξ (2, 0) / ξ (0, 0)] i := by
    funext j
    fin_cases j <;> simp [mul_div_cancel₀ _ h0]
  rw [block_matrix_eval, MvPolynomial.eval_rename, MvPolynomial.eval_rename, eval_dehomogenization, exists_ad_nilpotent_eigenvector_of_row_pairings, eval_weighted_homogeneous_1 hr]

end

end w_arith.D
