module
public import P.RealBoundOfPrimeEstimates_M25128
public import P.WeightedHomogeneousSub_M36884

@[expose] public section

noncomputable section
namespace w_arith.Roth_1
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

theorem ridout_data_of_form {d : ℕ} {F : MvPolynomial (Fin 2) ℤ} (hF : ridout_form_condition d F) (hd : 3 ≤ d) :
    Data_1 1 1 d F where
  pos := one_pos
  le := le_rfl
  eventually_distance_bound_of_rationality := Nat.coprime_one_left 1
  exi_138 := by omega
  iso := by
    have h : wt 1 1 = 1 := by
      funext i
      fin_cases i <;> rfl
    rw [h]
    exact hF.1
  weierstrass_pole_criterion := hF.2
  linear_dependence_of_minpoly_degree_bound := Or.inl ⟨rfl, rfl⟩

theorem real_exponent_pair_one : real_exponent_pair 1 1 = 1 := by
  funext i
  fin_cases i <;> simp [real_exponent_pair]

theorem padic_generator_bound (p : ℕ) [Fact p.Prime] (a b E : ℕ) (Q : NaturalScalarFamilyCondition.auxiliary_coefficient_polynomial p) (hQ : NaturalScalarFamilyCondition.auxiliary_degree_condition p a b E Q) :
    NaturalScalarFamilyCondition.exists_map_of_aeval_eq_zero_iff p a b Q ∈ weighted_polynomial_subspace p not_independent_of_single_generator (PrimeLocalAnalysis.padic_matrix_set_transform p) (real_exponent_pair a b) ((E : ℝ) / p) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hh : (NaturalScalarFamilyCondition.exists_map_of_aeval_eq_zero_iff p a b Q).IsWeightedHomogeneous (fun v : RelationTerm not_independent_of_single_generator => real_exponent_pair a b v.1.1 * exists_monic_division_degree_bound p v)
      ((E : ℝ) / p) := by
    rw [NaturalScalarFamilyCondition.exists_map_of_aeval_eq_zero_iff, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_eq_sum_range]
    refine NaturalScalarFamilyCondition.weighted_homogeneous_sum _ _ fun j _ => ?_
    by_cases hj : p * (a + b) * j ≤ E
    · have e : ((E - p * (a + b) * j : ℕ) : ℝ) / p + j • ((a : ℝ) + b) = (E : ℝ) / p := by
        rw [Nat.cast_sub hj, nsmul_eq_mul]
        push_cast
        field_simp <;> ring
      rw [← e]
      exact (NaturalScalarFamilyCondition.local_pair_exponent_bound a b _ (hQ j).1).mul ((NaturalScalarFamilyCondition.matrix_pair_exponent_bound p a b).pow j)
    · rw [(hQ j).2 (not_le.1 hj), map_zero, zero_mul]
      intro m hm
      exact absurd (by simp) hm
  exact mem_weighted_polynomial_subspace_iff.2 fun m hm => hh (mem_support_iff.1 hm)

theorem transform_variable_eq_power (p : ℕ) [Fact p.Prime] :
    disjoint_average_norm_dist_bounds p (constant_pair 2) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X 1) = X (NaturalScalarFamilyCondition.commuting_span_involution_bound 1 0) ^ p := by
  rw [disjoint_average_norm_dist_bounds, aeval_X]
  simp only [exists_universal_support_polynomial, WittVector.coeff_mk]
  rw [dif_pos (by norm_num), show constant_pair 2 1 - 1 = 1 from rfl, pow_one]
  rfl

theorem variable_pow_mem_weighted_subspace (p : ℕ) [Fact p.Prime] (K : ℕ) :
    disjoint_average_norm_dist_bounds p (constant_pair 2) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X 1) ^ K ∈ weighted_polynomial_subspace p (constant_pair 2) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 (K : ℝ) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have h := ((isWeightedHomogeneous_X (PrimeLocalAnalysis.padic_matrix_set_transform p)
    (fun v : RelationTerm (constant_pair 2) => (1 : Fin 2 → ℝ) v.1.1 * exists_monic_division_degree_bound p v) (NaturalScalarFamilyCondition.commuting_span_involution_bound 1 0)).pow p).pow K
  have e : K • (p • ((1 : Fin 2 → ℝ) (NaturalScalarFamilyCondition.commuting_span_involution_bound 1 0).1.1 * exists_monic_division_degree_bound p (NaturalScalarFamilyCondition.commuting_span_involution_bound 1 0))) = (K : ℝ) := by
    have hd : exists_monic_division_degree_bound p (NaturalScalarFamilyCondition.commuting_span_involution_bound 1 0) = (p : ℝ) ^ (0 + 1) / (p : ℝ) ^ 2 := rfl
    rw [hd, nsmul_eq_mul, nsmul_eq_mul, Pi.one_apply, one_mul, zero_add, pow_one]
    field_simp <;> ring
  rw [e] at h
  rw [transform_variable_eq_power]
  exact mem_weighted_polynomial_subspace_iff.2 fun m hm => h (mem_support_iff.1 hm)

theorem coeff_product_mem_witt_ideal (p : ℕ) [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}
    (f : WittVector p (Pol_101 K dep)) {ν j : ℕ} (hj : j ≤ ν) :
    f.coeff 0 ^ (p * (ν - j)) * f.coeff 1 ^ j ∈ witt_coordinate_ideal p K dep 2 f ν := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  set v₀ : RelationTerm (fun _ : Unit => 2) := ⟨((), 0), by norm_num⟩ with hv₀
  set v₁ : RelationTerm (fun _ : Unit => 2) := ⟨((), 1), by norm_num⟩ with hv₁
  refine Ideal.subset_span (Submodule.mem_map.2 ⟨X v₀ ^ (p * (ν - j)) * X v₁ ^ j, ?_, ?_⟩)
  · have h := ((isWeightedHomogeneous_X K
      (fun v : RelationTerm (fun _ : Unit => 2) => (1 : Unit → ℝ) v.1.1 * exists_monic_division_degree_bound p v) v₀).pow (p * (ν - j))).mul
      ((isWeightedHomogeneous_X K
      (fun v : RelationTerm (fun _ : Unit => 2) => (1 : Unit → ℝ) v.1.1 * exists_monic_division_degree_bound p v) v₁).pow j)
    have e : (p * (ν - j)) • ((1 : Unit → ℝ) v₀.1.1 * exists_monic_division_degree_bound p v₀) + j • ((1 : Unit → ℝ) v₁.1.1 * exists_monic_division_degree_bound p v₁) =
        (ν : ℝ) := by
      have h0 : exists_monic_division_degree_bound p v₀ = (p : ℝ) ^ (0 + 1) / (p : ℝ) ^ 2 := rfl
      have h1 : exists_monic_division_degree_bound p v₁ = (p : ℝ) ^ (1 + 1) / (p : ℝ) ^ 2 := rfl
      rw [h0, h1, nsmul_eq_mul, nsmul_eq_mul]
      simp only [Pi.one_apply, one_mul]
      rw [Nat.cast_mul, Nat.cast_sub hj]
      field_simp <;> ring
    rw [e] at h
    exact mem_filtration_iff_support.2 fun m hm => (h (mem_support_iff.1 hm)).ge
  · rw [AlgHom.toLinearMap_apply, map_mul, map_pow, map_pow, ev_variable, ev_variable]

theorem polynomial_bound_of_parametric_data (h2 : NaturalScalarFamilyCondition.mvpoly_degree_condition) (hS : NaturalScalarFamilyCondition.auxiliary_relation_change_of_residues) (hD : NaturalScalarFamilyCondition.mvpoly_height_condition) (hE : NaturalScalarFamilyCondition.mvpoly_vanishing_condition) (h3 : NaturalScalarFamilyCondition.mvpoly_independence_condition)
    (int_109 : NaturalScalarFamilyCondition.mvpoly_elimination_condition) : polynomial_relation_condition_10 := by
  intro p _ d ν F x y hF hd hν hp hlo_168 hxy
  have hΦ : Data_1 1 1 d F := ridout_data_of_form hF hd
  have five_le_prime_1 : d + 2 < p := by
    have h1 : d + ν + 2 ≤ (d + ν + 2) ^ 5 := Nat.le_self_pow (by norm_num) _
    omega
  have hx : ¬ (p : ℤ) ∣ (![x, y] : Fin 2 → ℤ) 0 * (![x, y] : Fin 2 → ℤ) 1 * eval ![x, y] F := hxy
  obtain ⟨l₁, m₁, l₂, m₂, w₁, w₂, -, -, hr₁, hd₁, -, -, -, -, -⟩ := hD p 1 1 d F hΦ hlo_168 five_le_prime_1
  obtain ⟨Q, E, T, hT, hle_123, hiso, h_loc_3752, hind, eva_108⟩ := h2 p 1 1 d ν l₁ m₁ F ![x, y] hΦ hlo_168 hν hp hr₁ hd₁ hx
  obtain ⟨K', A, hK', -, hsum⟩ := h3 p 1 1 d ν E T F Q hΦ hlo_168 hν hp hT hle_123 hiso
    (fun l m hr hdm => hS p 1 1 d (p * ν) F l₁ m₁ l m Q hΦ hlo_168 five_le_prime_1 hr₁ hd₁ hr hdm hind) 1
  have hpos : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  refine ⟨(((d + ν + 2) ^ 3 : ℕ) : ℝ) + (E : ℝ) / p, NaturalScalarFamilyCondition.exists_map_of_aeval_eq_zero_iff p 1 1 Q, ?_, ?_, ?_, ?_, ?_⟩
  · have hle_121 : (E : ℝ) / p ≤ Real.sqrt (2 * d) * (ν + 1 / 2) + 1 := by
      rw [div_le_iff₀ hpos]
      simp only [Nat.cast_one] at h_loc_3752
      rw [show (d : ℝ) * (1 + 1) = 2 * d by ring] at h_loc_3752
      linarith [mul_comm (p : ℝ) (Real.sqrt (2 * d) * (ν + 1 / 2) + 1)]
    push_cast
    linarith
  · rw [add_sub_cancel_left]
    have h := hE p 1 1 E Q hiso
    rwa [real_exponent_pair_one] at h
  · have hq := padic_generator_bound p 1 1 E Q hiso
    rw [real_exponent_pair_one] at hq
    exact mul_mem_filtration_add (variable_pow_mem_weighted_subspace p ((d + ν + 2) ^ 3)) hq
  · rw [← Nat.sub_add_cancel hK', pow_add, mul_assoc]
    have hs : disjoint_average_norm_dist_bounds p (constant_pair 2) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X 1) ^ K' * NaturalScalarFamilyCondition.exists_map_of_aeval_eq_zero_iff p 1 1 Q =
        ∑ j ∈ Finset.range (ν + 1), (eval_bivariate_int_polynomial_witt p 2 F).coeff 0 ^ (p * (ν - j)) * (eval_bivariate_int_polynomial_witt p 2 F).coeff 1 ^ j * A j :=
      hsum
    rw [hs]
    refine Ideal.mul_mem_left _ _ (Ideal.sum_mem _ fun j hj => Ideal.mul_mem_right _ _ ?_)
    exact coeff_product_mem_witt_ideal p (eval_bivariate_int_polynomial_witt p 2 F) (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))
  · have h_loc_16210 : disjoint_average_norm_dist_bounds p (constant_pair 2) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X 1) = NaturalScalarFamilyCondition.exists_map_of_aeval_eq_zero_iff p 1 1 (Polynomial.C (X 1 ^ p)) := by
      rw [transform_variable_eq_power, NaturalScalarFamilyCondition.exists_map_of_aeval_eq_zero_iff, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
      show X (NaturalScalarFamilyCondition.commuting_span_involution_bound 1 0) ^ p = NaturalScalarFamilyCondition.lo p (X 1 ^ p)
      rw [map_pow, NaturalScalarFamilyCondition.lo, rename_X]
    have hy : ¬ (p : ℤ) ∣ y := fun h => hxy (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h x) _)
    rw [h_loc_16210, map_mul, map_pow]
    refine mul_ne_zero (pow_ne_zero _ ?_) eva_108
    show NaturalScalarFamilyCondition.aeval_mem_and_val_eq p 1 1 ![x, y] (Polynomial.C (X 1 ^ p)) ≠ 0
    rw [int_109]
    simp only [eval_pow, eval_X, Matrix.cons_val_one, Matrix.head_cons]
    exact pow_ne_zero _ fun h => hy ((CharP.intCast_eq_zero_iff (PrimeLocalAnalysis.padic_matrix_set_transform p) p y).1 h)

end w_arith.Roth_1
