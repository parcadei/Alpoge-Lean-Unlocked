import Mathlib
import P.AnalyticIndexList_M55075
import P.AnalyticComplexityBound_M58891
import P.ExistsEmbeddingOfDvdDiscr_M95921
import P.ContDiffClmApplyOfContDiff_M21854
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace residue_matrix_condition_6.M

namespace PolynomialExpansion_11

open MvPolynomial residue_matrix_condition_6 residue_matrix_condition_6.E

section PolynomialGrowthFiltration

variable {σ τ R : Type*} [CommRing R]

theorem matrix_entry_bound_of_scaled_inverse {S : Type*} [CommRing S] (f : R →+* S) (p : MvPolynomial σ R) :
    (map f p).totalDegree ≤ p.totalDegree := by
  classical
  unfold totalDegree
  exact Finset.sup_mono (support_map_subset f p)

theorem total_degree_bind_linear_le_1 (g : σ → MvPolynomial τ R) (hg : ∀ i, (g i).totalDegree ≤ 1)
    (p : MvPolynomial σ R) : (bind₁ g p).totalDegree ≤ p.totalDegree := by
  classical
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hs => ?_)
  rw [bind₁_monomial]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  refine le_trans (Finset.sum_le_sum fun i _ => (totalDegree_pow (g i) (s i)).trans
    (Nat.mul_le_mul_left _ (hg i))) ?_
  simp only [mul_one]
  exact le_totalDegree hs

theorem matrix_condition_transport {a b : MvPolynomial σ R} {p q : ℕ} (ha : a.totalDegree ≤ p) (hb : b.totalDegree ≤ q) :
    (a + b).totalDegree ≤ max p q :=
  (totalDegree_add a b).trans (max_le_max ha hb)

theorem exists_integral_sub_error {a b : MvPolynomial σ R} {p q : ℕ} (ha : a.totalDegree ≤ p) (hb : b.totalDegree ≤ q) :
    (a - b).totalDegree ≤ max p q :=
  (totalDegree_sub a b).trans (max_le_max ha hb)

theorem derivation_bound_of_indicator_decomposition {a b : MvPolynomial σ R} {p q : ℕ} (ha : a.totalDegree ≤ p) (hb : b.totalDegree ≤ q) :
    (a * b).totalDegree ≤ p + q :=
  (totalDegree_mul a b).trans (Nat.add_le_add ha hb)

theorem neg_error_mem_double {a : MvPolynomial σ R} {p : ℕ} (ha : a.totalDegree ≤ p) : (-a).totalDegree ≤ p := by
  rw [totalDegree_neg]; exact ha

theorem twisted_derivation_pow_succ {a : MvPolynomial σ R} {p : ℕ} (n : ℕ) (ha : a.totalDegree ≤ p) :
    (a ^ n).totalDegree ≤ n * p :=
  (totalDegree_pow a n).trans (Nat.mul_le_mul_left n ha)

theorem deriv_coordinate_ratio (i : σ) : (X i : MvPolynomial σ R).totalDegree ≤ 1 := by
  classical
  refine (totalDegree_monomial_le _ _).trans ?_
  simp

theorem total_degree_of_nat_le_zero (n : ℕ) [n.AtLeastTwo] : (OfNat.ofNat n : MvPolynomial σ R).totalDegree ≤ 0 := by
  rw [← map_ofNat C n, totalDegree_C]

theorem total_degree_one_le : (1 : MvPolynomial σ R).totalDegree ≤ 0 := by
  rw [totalDegree_one]

theorem exists_index_of_pow_sub_eq_zero : (0 : MvPolynomial σ R).totalDegree ≤ 0 := by
  rw [totalDegree_zero]

end PolynomialGrowthFiltration

theorem total_degree_e_var_le (i : Fin 5) : (e ℤ (X i)).totalDegree ≤ 2 := by
  rw [ModularMatrixPolynomials.raising_derivation_var]
  fin_cases i <;> simp only [Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one, Matrix.cons_val,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  · exact exists_index_of_pow_sub_eq_zero.trans (by norm_num)
  · exact exists_index_of_pow_sub_eq_zero.trans (by norm_num)
  · exact (exists_integral_sub_error (twisted_derivation_pow_succ 2 (deriv_coordinate_ratio _)) (deriv_coordinate_ratio _)).trans (by norm_num)
  · exact (derivation_bound_of_indicator_decomposition (total_degree_of_nat_le_zero _) (exists_integral_sub_error (derivation_bound_of_indicator_decomposition (deriv_coordinate_ratio _) (deriv_coordinate_ratio _)) (deriv_coordinate_ratio _))).trans (by norm_num)
  · exact (derivation_bound_of_indicator_decomposition (total_degree_of_nat_le_zero _) (exists_integral_sub_error (derivation_bound_of_indicator_decomposition (deriv_coordinate_ratio _) (deriv_coordinate_ratio _)) (twisted_derivation_pow_succ 2 (deriv_coordinate_ratio _)))).trans (by norm_num)

theorem total_degree_h_var_le (i : Fin 5) : (h ℤ (X i)).totalDegree ≤ 2 := by
  rw [ModularMatrixPolynomials.weight_derivation_var]
  fin_cases i <;> simp only [Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one, Matrix.cons_val,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  · exact exists_index_of_pow_sub_eq_zero.trans (by norm_num)
  · exact exists_index_of_pow_sub_eq_zero.trans (by norm_num)
  · exact (derivation_bound_of_indicator_decomposition (total_degree_of_nat_le_zero _) (deriv_coordinate_ratio _)).trans (by norm_num)
  · exact (derivation_bound_of_indicator_decomposition (total_degree_of_nat_le_zero _) (deriv_coordinate_ratio _)).trans (by norm_num)
  · exact (derivation_bound_of_indicator_decomposition (total_degree_of_nat_le_zero _) (deriv_coordinate_ratio _)).trans (by norm_num)

theorem total_degree_weight_var_le (i : Fin 5) : (admissible_weight_valuation_bound_1 ℤ (X i)).totalDegree ≤ 2 := by
  rw [ModularMatrixPolynomials.lowering_derivation_var]
  fin_cases i <;> simp only [Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one, Matrix.cons_val,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  · exact exists_index_of_pow_sub_eq_zero.trans (by norm_num)
  · exact exists_index_of_pow_sub_eq_zero.trans (by norm_num)
  · exact total_degree_one_le.trans (by norm_num)
  · exact exists_index_of_pow_sub_eq_zero.trans (by norm_num)
  · exact exists_index_of_pow_sub_eq_zero.trans (by norm_num)

theorem total_degree_matrix_entry_le (m i : Fin 3) : (analytic_parameter_matrix ℤ m i).totalDegree ≤ 2 := by
  simp only [analytic_parameter_matrix, Matrix.of_apply]
  fin_cases m
  · exact total_degree_e_var_le _
  · exact total_degree_h_var_le _
  · exact total_degree_weight_var_le _

theorem total_degree_adjugate_entry_le {σ R : Type*} [CommRing R] (M : Matrix (Fin 3) (Fin 3) (MvPolynomial σ R)) (c : ℕ)
    (h : ∀ i j, (M i j).totalDegree ≤ c) (m i : Fin 3) : (M.adjugate m i).totalDegree ≤ c + c := by
  rw [Matrix.adjugate_fin_three]
  fin_cases m <;> fin_cases i <;> simp only [Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one,
    Matrix.of_apply, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one]
  · exact (exists_integral_sub_error (derivation_bound_of_indicator_decomposition (h _ _) (h _ _)) (derivation_bound_of_indicator_decomposition (h _ _) (h _ _))).trans (max_self _).le
  · exact (matrix_condition_transport (neg_error_mem_double (derivation_bound_of_indicator_decomposition (h _ _) (h _ _))) (derivation_bound_of_indicator_decomposition (h _ _) (h _ _))).trans (max_self _).le
  · exact (exists_integral_sub_error (derivation_bound_of_indicator_decomposition (h _ _) (h _ _)) (derivation_bound_of_indicator_decomposition (h _ _) (h _ _))).trans (max_self _).le
  · exact (matrix_condition_transport (neg_error_mem_double (derivation_bound_of_indicator_decomposition (h _ _) (h _ _))) (derivation_bound_of_indicator_decomposition (h _ _) (h _ _))).trans (max_self _).le
  · exact (exists_integral_sub_error (derivation_bound_of_indicator_decomposition (h _ _) (h _ _)) (derivation_bound_of_indicator_decomposition (h _ _) (h _ _))).trans (max_self _).le
  · exact (matrix_condition_transport (neg_error_mem_double (derivation_bound_of_indicator_decomposition (h _ _) (h _ _))) (derivation_bound_of_indicator_decomposition (h _ _) (h _ _))).trans (max_self _).le
  · exact (exists_integral_sub_error (derivation_bound_of_indicator_decomposition (h _ _) (h _ _)) (derivation_bound_of_indicator_decomposition (h _ _) (h _ _))).trans (max_self _).le
  · exact (matrix_condition_transport (neg_error_mem_double (derivation_bound_of_indicator_decomposition (h _ _) (h _ _))) (derivation_bound_of_indicator_decomposition (h _ _) (h _ _))).trans (max_self _).le
  · exact (exists_integral_sub_error (derivation_bound_of_indicator_decomposition (h _ _) (h _ _)) (derivation_bound_of_indicator_decomposition (h _ _) (h _ _))).trans (max_self _).le

theorem finrank_adjoin_le_degree_pow_card (m i : Fin 3) : ((analytic_parameter_matrix ℤ).adjugate m i).totalDegree ≤ 4 :=
  total_degree_adjugate_entry_le (analytic_parameter_matrix ℤ) 2 total_degree_matrix_entry_le m i

theorem total_degree_d_var_le (i : Fin 5) : (D ℤ (X i : analytic_parameter_space_1 ℤ)).totalDegree ≤ 3 :=
  (residue_matrix_condition_6.G.PartialDerivation.total_degree_derivation_le_add_two (X i)).trans (by have := deriv_coordinate_ratio (R := ℤ) i; omega)

theorem total_degree_regularity_le : (real_regularity_at ℤ).totalDegree ≤ 3 :=
  (exists_integral_sub_error (twisted_derivation_pow_succ 3 (deriv_coordinate_ratio (R := ℤ) (3 : Fin 5))) (twisted_derivation_pow_succ 2 (deriv_coordinate_ratio (R := ℤ) (4 : Fin 5)))).trans (by norm_num)

theorem value_direct_sum_ge_log_card {CyclotomicBaseField : Type*} [Field CyclotomicBaseField] [CharZero CyclotomicBaseField] (d : Derivation ℚ CyclotomicBaseField CyclotomicBaseField) {n : ℕ}
    (η : Fin n → CyclotomicBaseField) (P : MvPolynomial (Fin n) ℤ) :
    d (aeval η P) = ∑ j, aeval η (pderiv j P) * d (η j) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [Derivation.map_intCast]
  | add p q hp hq => simp [hp, hq, Finset.sum_add_distrib, add_mul]
  | mul_X p i hp =>
    simp only [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, hp, pderiv_X, map_add,
      add_mul, Finset.sum_add_distrib, Finset.mul_sum]
    simp [Pi.single_apply, mul_comm, mul_left_comm]

end PolynomialExpansion_11

end residue_matrix_condition_6.M

namespace residue_matrix_condition_6.M

namespace PolynomialExpansion_11

open MvPolynomial residue_matrix_condition_6 residue_matrix_condition_6.E

theorem triple_coordinate_derivation_formula {K : Type*} [Field K] [CharZero K] (d : Derivation ℚ K K) (y : Fin 5 → K) (n : Fin 3 → K) :
    IsUltrametricSeminorm d y n ↔ Matrix.vecMul n ((analytic_parameter_matrix ℤ).map (aeval y)) =
      fun i => d (y (triple_index_map_2 i)) - d (y 0) * aeval y (D ℤ (X (triple_index_map_2 i))) := by
  simp only [IsUltrametricSeminorm, funext_iff, Matrix.vecMul, dotProduct, Matrix.map_apply, analytic_parameter_matrix, Matrix.of_apply]
  constructor
  · intro h i
    rw [h i]
    ring
  · intro h i
    linear_combination -(h i)

theorem det_map_embedding (K : Type*) [Field K] (y : Fin 5 → K) :
    ((analytic_parameter_matrix ℤ).map (aeval y)).det = 24 * aeval y (real_regularity_at ℤ) := by
  have h := RingHom.map_det (aeval y).toRingHom (analytic_parameter_matrix ℤ)
  rw [analytic_linear_independence_2 ℤ] at h
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, map_ofNat] at h
  rw [h]
  rfl

end PolynomialExpansion_11

open MvPolynomial residue_matrix_condition_6 residue_matrix_condition_6.E

theorem exists_unique_derivation_coefficients : number_field_valuation_condition_35 := by
  intro K _ _ d y hy
  classical
  set A := (analytic_parameter_matrix ℤ).map (aeval y) with hA
  have dif_105 : IsUnit A.det := by
    rw [hA, PolynomialExpansion_11.det_map_embedding]
    exact (mul_ne_zero (by norm_num) hy).isUnit
  set r : Fin 3 → K := fun i => d (y (triple_index_map_2 i)) - d (y 0) * aeval y (D ℤ (X (triple_index_map_2 i))) with hr
  refine ⟨Matrix.vecMul r A⁻¹, ?_, ?_⟩
  · show IsUltrametricSeminorm d y (Matrix.vecMul r A⁻¹)
    rw [PolynomialExpansion_11.triple_coordinate_derivation_formula, ← hA, ← hr, Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ dif_105,
      Matrix.vecMul_one]
  · intro n hn
    change IsUltrametricSeminorm d y n at hn
    rw [PolynomialExpansion_11.triple_coordinate_derivation_formula, ← hA, ← hr] at hn
    rw [← hn, Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ dif_105, Matrix.vecMul_one]

namespace PolynomialExpansion_11

theorem exists_quartic_duplication_matrix {CyclotomicBaseField : Type*} [Field CyclotomicBaseField] [CharZero CyclotomicBaseField] (d : Derivation ℚ CyclotomicBaseField CyclotomicBaseField) (η : Fin 10 → CyclotomicBaseField)
    (Δ : CyclotomicBaseField) (hΔ : Δ ≠ 0) (G : Fin 10 → MvPolynomial (Fin 10) ℚ) (c : ℕ)
    (hG : ∀ j, (G j).totalDegree ≤ c) (h_le_3399 : ∀ j, Δ * d (η j) = aeval η (G j))
    (L : Fin 5 → MvPolynomial (Fin 10) ℤ) (hL : ∀ i, (L i).totalDegree ≤ 1)
    (analytic_norm_bound_eq : aeval (fun i => aeval η (L i)) (real_regularity_at ℤ) ≠ 0) (n : Fin 3 → CyclotomicBaseField)
    (hn : IsUltrametricSeminorm d (fun i => aeval η (L i)) n) (k : Fin 3) :
    ∃ N : MvPolynomial (Fin 10) ℚ, N.totalDegree ≤ c + 8 ∧
      n k = aeval η N / (Δ * aeval (fun i => aeval η (L i)) (real_regularity_at ℤ)) := by
  classical
  set y : Fin 5 → CyclotomicBaseField := fun i => aeval η (L i) with hy
  let HP : MvPolynomial (Fin 10) ℤ → MvPolynomial (Fin 10) ℚ :=
    fun P => ∑ j, map (algebraMap ℤ ℚ) (pderiv j P) * G j
  have h_le_6846 : ∀ P, aeval η (HP P) = Δ * d (aeval η P) := by
    intro P
    simp only [HP, map_sum, map_mul, aeval_map_algebraMap, value_direct_sum_ge_log_card, Finset.mul_sum, ← h_le_3399]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have h_le_5942 : ∀ P, (HP P).totalDegree ≤ P.totalDegree + c := by
    intro P
    refine totalDegree_finsetSum_le fun j _ => (derivation_bound_of_indicator_decomposition ((matrix_entry_bound_of_scaled_inverse _ _).trans ?_) (hG j))
    exact (residue_matrix_condition_6.E.PolynomialChart.total_degree_pderiv_le_of_le_succ j P).trans (Nat.sub_le _ _)
  have exi_115 : ∀ Q : analytic_parameter_space_1 ℤ, aeval y Q = aeval η (map (algebraMap ℤ ℚ) (bind₁ L Q)) := by
    intro Q
    rw [aeval_map_algebraMap, aeval_bind₁]
  set A := (analytic_parameter_matrix ℤ).map (aeval y) with hA
  have weierstrass_root_parameters := (triple_coordinate_derivation_formula d y n).1 hn
  rw [← hA] at weierstrass_root_parameters
  have key : Matrix.vecMul (Matrix.vecMul n A) A.adjugate = A.det • n := by
    rw [Matrix.vecMul_vecMul, Matrix.mul_adjugate, Matrix.vecMul_smul, Matrix.vecMul_one]
  rw [weierstrass_root_parameters, hA, det_map_embedding] at key
  have hadj : ((analytic_parameter_matrix ℤ).map (aeval y)).adjugate = (analytic_parameter_matrix ℤ).adjugate.map (aeval y) := by
    have := RingHom.map_adjugate (aeval y).toRingHom (analytic_parameter_matrix ℤ)
    exact this.symm
  rw [hadj] at key
  have hk := congrFun key k
  simp only [Matrix.vecMul, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul] at hk
  refine ⟨C (1 / 24 : ℚ) * ∑ i : Fin 3, (HP (L (triple_index_map_2 i)) - HP (L 0) *
      map (algebraMap ℤ ℚ) (bind₁ L (D ℤ (X (triple_index_map_2 i))))) * map (algebraMap ℤ ℚ) (bind₁ L ((analytic_parameter_matrix ℤ).adjugate i k)), ?_, ?_⟩
  · refine (derivation_bound_of_indicator_decomposition (totalDegree_C _).le (?_ : _ ≤ c + 8)).trans (by omega)
    refine totalDegree_finsetSum_le fun i _ => ?_
    refine (derivation_bound_of_indicator_decomposition (exists_integral_sub_error (h_le_5942 _) (derivation_bound_of_indicator_decomposition (h_le_5942 _) ((matrix_entry_bound_of_scaled_inverse _ _).trans
      ((total_degree_bind_linear_le_1 L hL _).trans (total_degree_d_var_le _))))) ((matrix_entry_bound_of_scaled_inverse _ _).trans
      ((total_degree_bind_linear_le_1 L hL _).trans (finrank_adjoin_le_degree_pow_card _ _)))).trans ?_
    have h1 := hL (triple_index_map_2 i)
    have h0 := hL 0
    omega
  · rw [eq_div_iff (mul_ne_zero hΔ analytic_norm_bound_eq)]
    simp only [map_mul, map_sum, map_sub, aeval_C, h_le_6846, ← exi_115]
    have hsum : ∑ x : Fin 3, (Δ * d (aeval η (L (triple_index_map_2 x))) - Δ * d (aeval η (L 0)) *
        aeval y (D ℤ (X (triple_index_map_2 x)))) * aeval y ((analytic_parameter_matrix ℤ).adjugate x k) =
        Δ * (24 * aeval y (real_regularity_at ℤ) * n k) := by
      rw [← hk, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [hsum]
    simp only [map_div₀, map_one, map_ofNat]
    field_simp

end PolynomialExpansion_11

theorem modular_polynomial_of_auxiliary_condition (abv_100 : residue_matrix_condition_6.E.cleared_derivative_degree_bound) : cyclotomic_coordinates_mem_differential_system := by
  intro F _ _ x z δ ξ lam mu m CyclotomicBaseField _ _ η d i hδ hS hG hu hi hD
  have h_loc_1905 := hS.2.2.2.1
  have hLP := hS.2.1
  have hu' := hu
  simp only [eva_110] at hu'
  have hq := right_ne_zero_of_mul hu'
  have hy := right_ne_zero_of_mul (left_ne_zero_of_mul hu')
  have hΔ := left_ne_zero_of_mul (left_ne_zero_of_mul hu')
  have hE := abv_100 F CyclotomicBaseField z δ ξ m η d i (by omega) h_loc_1905 hG hΔ hi hD
  choose G h_loc_19712 h_loc_10555 using hE
  have h_loc_17214 : ∀ L : Fin 5 → MvPolynomial (Fin 10) ℤ, (∀ i, (L i).totalDegree ≤ 1) →
      (map (algebraMap ℤ ℚ) (bind₁ L (real_regularity_at ℤ))).totalDegree ≤ 3 := fun L hL =>
    (PolynomialExpansion_11.matrix_entry_bound_of_scaled_inverse _ _).trans ((PolynomialExpansion_11.total_degree_bind_linear_le_1 L hL _).trans PolynomialExpansion_11.total_degree_regularity_le)
  have h_loc_23892 : ∀ i : Fin 5, (lam (Fin.castAdd 5 i)).totalDegree ≤ 1 :=
    fun i => ((hLP.1 _).1).totalDegree_le
  have h_loc_13970 : ∀ i : Fin 5, (lam (Fin.natAdd 5 i)).totalDegree ≤ 1 :=
    fun i => ((hLP.1 _).1).totalDegree_le
  refine ⟨fun n hn k => ?_, fun n hn k => ?_⟩
  · obtain ⟨N, hN, h_loc_15795⟩ := PolynomialExpansion_11.exists_quartic_duplication_matrix d η _ hΔ G (10 * δ) h_loc_19712 h_loc_10555 _ h_loc_23892 hy n hn k
    refine ⟨N * map (algebraMap ℤ ℚ) (bind₁ (fun i => lam (Fin.natAdd 5 i)) (real_regularity_at ℤ)), ?_, ?_⟩
    · exact (PolynomialExpansion_11.derivation_bound_of_indicator_decomposition hN (h_loc_17214 _ h_loc_13970)).trans (by omega)
    · have e1 : cyclotomic_coordinate_map lam η = fun i => aeval η (lam (Fin.castAdd 5 i)) := rfl
      have e2 : cyclotomic_coordinate_vector lam η = fun i => aeval η (lam (Fin.natAdd 5 i)) := rfl
      rw [h_loc_15795, pow_one, eva_110, map_mul, aeval_map_algebraMap, aeval_bind₁]
      rw [e1] at hy
      rw [e2] at hq
      rw [e1, e2]
      field_simp
  · obtain ⟨N, hN, h_loc_15795⟩ := PolynomialExpansion_11.exists_quartic_duplication_matrix d η _ hΔ G (10 * δ) h_loc_19712 h_loc_10555 _ h_loc_13970 hq n hn k
    refine ⟨N * map (algebraMap ℤ ℚ) (bind₁ (fun i => lam (Fin.castAdd 5 i)) (real_regularity_at ℤ)), ?_, ?_⟩
    · exact (PolynomialExpansion_11.derivation_bound_of_indicator_decomposition hN (h_loc_17214 _ h_loc_23892)).trans (by omega)
    · have e1 : cyclotomic_coordinate_map lam η = fun i => aeval η (lam (Fin.castAdd 5 i)) := rfl
      have e2 : cyclotomic_coordinate_vector lam η = fun i => aeval η (lam (Fin.natAdd 5 i)) := rfl
      rw [h_loc_15795, pow_one, eva_110, map_mul, aeval_map_algebraMap, aeval_bind₁]
      rw [e1] at hy
      rw [e2] at hq
      rw [e1, e2]
      field_simp

end residue_matrix_condition_6.M
