import P.DegreeBoundTransform_M49405
import P.PolynomialSizeNonneg_M66903

noncomputable section
namespace ExplicitBounds_1.NumberFieldPlaces_1
open w_arith w_arith.PlaneModel_1
open NumberField Polynomial IntermediateField Module WithZero w_arith.D

variable {K : Type} [Field K] [NumberField K] {δ : ℕ} {Λ : ℝ}

private def bivariate_integral_polynomial_degree_condition (P : (𝓞 K)[X][X]) (d : ℕ) : Prop := ∀ i, (P.coeff i).natDegree ≤ d

omit [NumberField K] in
private lemma bivariate_integral_polynomial_degree_condition.mono {P : (𝓞 K)[X][X]} {a b : ℕ} (h : bivariate_integral_polynomial_degree_condition P a) (hab : a ≤ b) :
    bivariate_integral_polynomial_degree_condition P b :=
  fun i => (h i).trans hab

omit [NumberField K] in
private lemma bivariate_integral_polynomial_degree_condition.mul {P Q : (𝓞 K)[X][X]} {a b : ℕ} (hP : bivariate_integral_polynomial_degree_condition P a) (hQ : bivariate_integral_polynomial_degree_condition Q b) :
    bivariate_integral_polynomial_degree_condition (P * Q) (a + b) := fun j => by
  rw [coeff_mul]
  exact natDegree_sum_le_of_forall_le _ _ fun x _ =>
    (natDegree_mul_le).trans (Nat.add_le_add (hP _) (hQ _))

omit [NumberField K] in
private lemma bivariate_integral_polynomial_degree_condition.fg_adjoin_and_is_transcendence_basis {P Q : (𝓞 K)[X][X]} {d : ℕ} (hP : bivariate_integral_polynomial_degree_condition P d) (hQ : bivariate_integral_polynomial_degree_condition Q d) :
    bivariate_integral_polynomial_degree_condition (P - Q) d := fun i => by
  rw [coeff_sub]
  exact (natDegree_sub_le _ _).trans (max_le (hP i) (hQ i))

omit [NumberField K] in
private lemma bivariate_integral_polynomial_degree_condition.add {P Q : (𝓞 K)[X][X]} {d : ℕ} (hP : bivariate_integral_polynomial_degree_condition P d) (hQ : bivariate_integral_polynomial_degree_condition Q d) :
    bivariate_integral_polynomial_degree_condition (P + Q) d := fun i => by
  rw [coeff_add]
  exact (natDegree_add_le _ _).trans (max_le (hP i) (hQ i))

omit [NumberField K] in
private lemma bivariate_degree_const_of_nat_degree_le {p : (𝓞 K)[X]} {d : ℕ} (h : p.natDegree ≤ d) : bivariate_integral_polynomial_degree_condition (C p) d :=
    fun i => by
  rw [coeff_C]
  split_ifs
  · exact h
  · simp

omit [NumberField K] in
private lemma bivariate_degree_nat_cast (m : ℕ) : bivariate_integral_polynomial_degree_condition (m : (𝓞 K)[X][X]) 0 := by
  rw [← map_natCast C m]
  exact bivariate_degree_const_of_nat_degree_le (natDegree_natCast m).le

omit [NumberField K] in
private lemma coeff_derivative_transform (P : (𝓞 K)[X][X]) (i : ℕ) : (degree_bound_transform P).coeff i =
    derivative (P.coeff i) := by
  rw [degree_bound_transform, Polynomial.sum_def, finsetSum_coeff]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, derivative_zero]

omit [NumberField K] in
private lemma nat_degree_derivative_transform_le (P : (𝓞 K)[X][X]) : (degree_bound_transform P).natDegree ≤ P.natDegree :=
  natDegree_le_iff_coeff_eq_zero.mpr fun i hi => by
    rw [coeff_derivative_transform, coeff_eq_zero_of_natDegree_lt (by exact_mod_cast hi), derivative_zero]

omit [NumberField K] in
private lemma bivariate_integral_polynomial_degree_condition.degree_bound_transform {P : (𝓞 K)[X][X]} {d : ℕ} (h : bivariate_integral_polynomial_degree_condition P d) : bivariate_integral_polynomial_degree_condition (degree_bound_transform P) d :=
    fun i => by
  rw [coeff_derivative_transform]
  exact (natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans (h i))

omit [NumberField K] in
private lemma bivariate_integral_polynomial_degree_condition.derivative_coeff_bound {P : (𝓞 K)[X][X]} {d : ℕ} (h : bivariate_integral_polynomial_degree_condition P d) :
    bivariate_integral_polynomial_degree_condition (derivative P) d := fun i => by
  rw [coeff_derivative, ← C_eq_natCast, ← C_1, ← map_add, mul_comm]
  exact (natDegree_C_mul_le _ _).trans (h _)

omit [NumberField K] in
private lemma degree_bound_transform_constant (p : (𝓞 K)[X]) : degree_bound_transform (C p) = C (derivative p) := by
  rw [degree_bound_transform, ← monomial_zero_left, sum_monomial_index _ _ (by simp)]
  simp

theorem auxiliary_polynomial_degree_bounds (M : ProjectiveImageCriterion K δ Λ) (e c k n : ℕ) (A : (𝓞 K)[X][X])
    (hA : A.natDegree ≤ n)
    (hA' : ∀ j, (A.coeff j).natDegree ≤ n) :
    (projective_auxiliary_polynomial M e c k A).natDegree ≤ n + 6 * δ ^ 3 ∧
      ∀ j, ((projective_auxiliary_polynomial M e c k A).coeff j).natDegree ≤ n + 6 * δ ^ 3 := by
  obtain ⟨hg, hB, hΔ, hR⟩ := M.sized
  have h_ne_zero_829 : M.Δ.natDegree ≤ 2 * δ ^ 3 := by simpa using (hΔ.2 0).1
  have hlo_118 : M.R.natDegree ≤ 2 * δ ^ 3 := by simpa using (hR.2 0).1
  have hδ : δ ≤ δ ^ 3 := by
    rcases Nat.eq_zero_or_pos δ with h | h
    · simp [h]
    · exact Nat.le_self_pow (by norm_num) δ
  generalize δ ^ 3 = D at hg hB hΔ hR h_ne_zero_829 hlo_118 hδ ⊢
  refine ⟨?_, fun j => ?_⟩
  · have t1 : (C M.Δ * degree_bound_transform A).natDegree ≤ n + 6 * D :=
      (natDegree_mul_le_of_le (natDegree_C _).le ((nat_degree_derivative_transform_le A).trans hA)).trans
          (by omega)
    have t2 : (degree_bound_transform M.g * M.B * derivative A).natDegree ≤ n + 6 * D :=
      (natDegree_mul_le_of_le (natDegree_mul_le_of_le
          ((nat_degree_derivative_transform_le M.g).trans M.degree) hB.1)
        ((natDegree_derivative_le A).trans ((Nat.sub_le _ _).trans hA))).trans (by omega)
    have matrix_submodule_bound_combined : (((k + 1 : ℕ) : (𝓞 K)[X][X]) * C (derivative M.Δ) * A).natDegree ≤ n + 6 * D :=
      (natDegree_mul_le_of_le (natDegree_mul_le_of_le (natDegree_natCast _).le (natDegree_C _).le)
        hA).trans (by omega)
    have integral_base_of_positive_level : (C M.Δ * degree_bound_transform A - degree_bound_transform M.g * M.B * derivative A -
        ((k + 1 : ℕ) : (𝓞 K)[X][X]) * C (derivative M.Δ) * A).natDegree ≤ n + 6 * D :=
      (natDegree_sub_le _ _).trans (max_le ((natDegree_sub_le _ _).trans (max_le t1 t2)) matrix_submodule_bound_combined)
    unfold projective_auxiliary_polynomial
    refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact (natDegree_mul_le_of_le (natDegree_mul_le_of_le (natDegree_natCast _).le
          (natDegree_C _).le) integral_base_of_positive_level).trans (by omega)
    · exact (natDegree_mul_le_of_le (natDegree_mul_le_of_le (natDegree_mul_le_of_le
          (natDegree_natCast _).le (natDegree_C _).le) (natDegree_C _).le) hA).trans (by omega)
  · have h_loc_22028 : bivariate_integral_polynomial_degree_condition A n := hA'
    have hgi : bivariate_integral_polynomial_degree_condition (degree_bound_transform M.g) (2 * D) := bivariate_integral_polynomial_degree_condition.degree_bound_transform fun i => (hg.2 i).1
    have hBi : bivariate_integral_polynomial_degree_condition M.B (2 * D) := fun i => (hB.2 i).1
    have h_integrable_31 : bivariate_integral_polynomial_degree_condition (C M.R) (2 * D) := bivariate_degree_const_of_nat_degree_le hlo_118
    have h_loc_19691 : bivariate_integral_polynomial_degree_condition (C M.Δ) (2 * D) := bivariate_degree_const_of_nat_degree_le h_ne_zero_829
    have h_loc_16195 : bivariate_integral_polynomial_degree_condition (C (derivative M.R)) (2 * D) :=
      bivariate_degree_const_of_nat_degree_le ((natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans hlo_118))
    have h_loc_4012 : bivariate_integral_polynomial_degree_condition (C (derivative M.Δ)) (2 * D) :=
      bivariate_degree_const_of_nat_degree_le ((natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans h_ne_zero_829))
    have hX : bivariate_integral_polynomial_degree_condition (C M.Δ * degree_bound_transform A - degree_bound_transform M.g * M.B * derivative A -
        ((k + 1 : ℕ) : (𝓞 K)[X][X]) * C (derivative M.Δ) * A) (n + 4 * D) :=
      (((h_loc_19691.mul h_loc_22028.degree_bound_transform).mono (by omega)).fg_adjoin_and_is_transcendence_basis
          (((hgi.mul hBi).mul h_loc_22028.derivative_coeff_bound).mono (by omega))).fg_adjoin_and_is_transcendence_basis
        ((((bivariate_degree_nat_cast _).mul h_loc_4012).mul h_loc_22028).mono (by omega))
    have hK : bivariate_integral_polynomial_degree_condition (projective_auxiliary_polynomial M e c k A) (n + 6 * D) :=
      ((((bivariate_degree_nat_cast e).mul h_integrable_31).mul hX).mono (by omega)).add
        (((((bivariate_degree_nat_cast c).mul h_loc_16195).mul h_loc_19691).mul h_loc_22028).mono (by omega))
    exact hK j

private lemma bivariate_height_nat_cast_le (m : ℕ) : bivariate_polynomial_height_1 (m : (𝓞 K)[X][X]) ≤ m := by
  induction m with
  | zero => simp [bivariate_polynomial_height_1]
  | succ m ih =>
    have h1 : bivariate_polynomial_height_1 (1 : (𝓞 K)[X][X]) ≤ 1 := by simpa using polynomial_norm_pow_le (0 : (𝓞 K)[X][X]) 0
    push_cast
    exact (bivariate_polynomial_height_add_le _ _).trans (add_le_add ih h1)

private lemma bivariate_height_neg_1 (P : (𝓞 K)[X][X]) : bivariate_polynomial_height_1 (-P) = bivariate_polynomial_height_1 P := by
  simp [bivariate_polynomial_height_1, house]

private lemma bivariate_height_sub_le (P Q : (𝓞 K)[X][X]) : bivariate_polynomial_height_1 (P - Q) ≤ bivariate_polynomial_height_1 P + bivariate_polynomial_height_1 Q := by
  rw [sub_eq_add_neg, ← bivariate_height_neg_1 Q]
  exact bivariate_polynomial_height_add_le _ _

private lemma height_constant_derivative_le {p : (𝓞 K)[X]} {m : ℕ} (h : Sized_1 (C p) m Λ) :
    bivariate_polynomial_height_1 (C (derivative p)) ≤ m * ((m + 1) ^ 2 * Real.exp Λ) := by
  rw [← degree_bound_transform_constant]
  exact (height_coeff_derivative_le (C p) m fun i => (h.2 i).1).trans
    (mul_le_mul_of_nonneg_left (bivariate_height_le_of_sized h) (Nat.cast_nonneg _))

theorem auxiliary_polynomial_height_bound (M : ProjectiveImageCriterion K δ Λ) (hδ : 1 ≤ δ) (e c k n : ℕ) (he : e ≤ δ)
    (hc : c ≤ 2 * δ ^ 4)
    (hk : k ≤ 2 * δ ^ 5) (hn : n ≤ 14 * δ ^ 8) (A : (𝓞 K)[X][X]) (hA : A.natDegree ≤ n)
    (hA' : ∀ j, (A.coeff j).natDegree ≤ n) :
    bivariate_polynomial_height_1 (projective_auxiliary_polynomial M e c k A) ≤ Real.exp (3 * Λ + 100 * δ) * bivariate_polynomial_height_1 A := by
  obtain ⟨hg, hB, hΔ, hR⟩ := M.sized
  have hΛ : 0 ≤ Λ := (Real.log_nonneg (le_max_left _ _)).trans ((hR.2 0).2 0)
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = δ := ⟨_, rfl⟩
  have exists_normalized_moment_derivative : 1 ≤ d := by rw [hd]; exact_mod_cast hδ
  have has_matrix_derivative_at_ratio : 0 ≤ d := zero_le_one.trans exists_normalized_moment_derivative
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = (2 * d ^ 3 + 1) ^ 2 * Real.exp Λ := ⟨_, rfl⟩
  have h_loc_3705 : 1 ≤ Q := by
    rw [hQ]
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by nlinarith [one_le_pow₀ (n := 3) exists_normalized_moment_derivative]))
      (Real.one_le_exp hΛ)
  have log_height_le_of_size_bound : ∀ {P : (𝓞 K)[X][X]}, Sized_1 P (2 * δ ^ 3) Λ → bivariate_polynomial_height_1 P ≤ Q := fun h => by
    have := bivariate_height_le_of_sized h
    push_cast at this
    rwa [← hd, ← hQ] at this
  have h_loc_19935 : ∀ {p : (𝓞 K)[X]}, Sized_1 (C p) (2 * δ ^ 3) Λ → bivariate_polynomial_height_1 (C (derivative p)) ≤
      2 * d ^ 3 * Q :=
    fun h => by
      have := height_constant_derivative_le h
      push_cast at this
      rwa [← hd, ← hQ] at this
  have ha := polynomial_size_nonneg A
  have h_loc_15100 := log_height_le_of_size_bound hR
  have h_loc_15298 := log_height_le_of_size_bound hΔ
  have add_le_of_power_bounds := log_height_le_of_size_bound hB
  have h_loc_23742 := h_loc_19935 hR
  have h_loc_649 := h_loc_19935 hΔ
  have h_le_5000 : bivariate_polynomial_height_1 (degree_bound_transform M.g) ≤ 2 * d ^ 3 * Q := by
    have := (height_coeff_derivative_le M.g _ fun i => (hg.2 i).1).trans
      (mul_le_mul_of_nonneg_left (log_height_le_of_size_bound hg) (Nat.cast_nonneg _))
    push_cast at this
    rwa [← hd] at this
  have local_subspace_mass : bivariate_polynomial_height_1 (degree_bound_transform A) ≤ n * bivariate_polynomial_height_1 A := height_coeff_derivative_le A n hA'
  have h_le_1194 : bivariate_polynomial_height_1 (derivative A) ≤ n * bivariate_polynomial_height_1 A :=
    (bivariate_height_derivative_le A).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hA) ha)
  have be : bivariate_polynomial_height_1 (e : (𝓞 K)[X][X]) ≤ d :=
    (bivariate_height_nat_cast_le e).trans (by rw [hd]; exact_mod_cast he)
  have eval_eq_zero_of_aeval_eq_zero_of_indep : bivariate_polynomial_height_1 (c : (𝓞 K)[X][X]) ≤ 2 * d ^ 4 :=
    (bivariate_height_nat_cast_le c).trans (by rw [hd]; exact_mod_cast hc)
  have bilinear_operation_bound : bivariate_polynomial_height_1 ((k + 1 : ℕ) : (𝓞 K)[X][X]) ≤ 2 * d ^ 5 + 1 :=
    (bivariate_height_nat_cast_le _).trans (by rw [hd]; push_cast; exact_mod_cast Nat.add_le_add_right hk 1)
  have recursive_bound_iff_norm_le : (n : ℝ) ≤ 14 * d ^ 8 := by rw [hd]; exact_mod_cast hn
  have hs := polynomial_size_nonneg (K := K)
  have step : bivariate_polynomial_height_1 (projective_auxiliary_polynomial M e c k A) ≤ bivariate_polynomial_height_1 (e : (𝓞 K)[X][X]) * bivariate_polynomial_height_1 (C M.R) *
      (bivariate_polynomial_height_1 (C M.Δ) * bivariate_polynomial_height_1 (degree_bound_transform A) + bivariate_polynomial_height_1 (degree_bound_transform M.g) * bivariate_polynomial_height_1 M.B * bivariate_polynomial_height_1
          (derivative A) +
        bivariate_polynomial_height_1 ((k + 1 : ℕ) : (𝓞 K)[X][X]) * bivariate_polynomial_height_1 (C (derivative M.Δ)) * bivariate_polynomial_height_1 A) +
      bivariate_polynomial_height_1 (c : (𝓞 K)[X][X]) * bivariate_polynomial_height_1 (C (derivative M.R)) * bivariate_polynomial_height_1
          (C M.Δ) * bivariate_polynomial_height_1 A := by
    unfold projective_auxiliary_polynomial
    refine (bivariate_polynomial_height_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (polynomial_height_mul_le _ _).trans (mul_le_mul (polynomial_height_mul_le _ _) ?_ (hs _)
        (mul_nonneg (hs _) (hs _)))
      refine (bivariate_height_sub_le _ _).trans (add_le_add ((bivariate_height_sub_le _ _).trans (add_le_add
        (polynomial_height_mul_le _ _) ((polynomial_height_mul_le _ _).trans
            (mul_le_mul_of_nonneg_right (polynomial_height_mul_le _ _)
        (hs _))))) ((polynomial_height_mul_le _ _).trans
            (mul_le_mul_of_nonneg_right (polynomial_height_mul_le _ _) (hs _))))
    · exact (polynomial_height_mul_le _ _).trans (mul_le_mul_of_nonneg_right ((polynomial_height_mul_le _ _).trans
        (mul_le_mul_of_nonneg_right (polynomial_height_mul_le _ _) (hs _))) (hs _))
  have rat_func_derivation_identity : bivariate_polynomial_height_1 (projective_auxiliary_polynomial M e c k A) ≤ (d * Q * (Q * n + 2 * d ^ 3 * Q * Q * n +
      (2 * d ^ 5 + 1) * (2 * d ^ 3 * Q)) + 2 * d ^ 4 * (2 * d ^ 3 * Q) * Q) * bivariate_polynomial_height_1 A := by
    have h_ne_zero_368 : 0 ≤ Q := zero_le_one.trans h_loc_3705
    have h_loc_3017 := mul_le_mul be h_loc_15100 (hs _) has_matrix_derivative_at_ratio
    have hX1 := mul_le_mul h_loc_15298 local_subspace_mass (hs _) h_ne_zero_368
    have hX2 := mul_le_mul (mul_le_mul h_le_5000 add_le_of_power_bounds (hs _) (by positivity)) h_le_1194 (hs _) (by positivity)
    have h_le_4943 := mul_le_mul_of_nonneg_right (mul_le_mul bilinear_operation_bound h_loc_649 (hs _) (by positivity)) ha
    have hY := mul_le_mul_of_nonneg_right (mul_le_mul
        (mul_le_mul eval_eq_zero_of_aeval_eq_zero_of_indep h_loc_23742 (hs _) (by positivity)) h_loc_15298 (hs _)
      (by positivity)) ha
    refine step.trans (le_of_le_of_eq (add_le_add
        (mul_le_mul h_loc_3017 (add_le_add (add_le_add hX1 hX2) h_le_4943)
      (add_nonneg (add_nonneg (mul_nonneg (hs _) (hs _))
          (mul_nonneg (mul_nonneg (hs _) (hs _)) (hs _)))
        (mul_nonneg (mul_nonneg (hs _) (hs _)) ha)) (by positivity)) hY) (by ring))
  have key : d * Q * (Q * n + 2 * d ^ 3 * Q * Q * n + (2 * d ^ 5 + 1) * (2 * d ^ 3 * Q)) +
      2 * d ^ 4 * (2 * d ^ 3 * Q) * Q ≤ 52 * d ^ 12 * Q ^ 3 := by
    have h_ne_zero_368 : 0 ≤ Q := zero_le_one.trans h_loc_3705
    have f1 : d ^ 9 * Q ^ 2 ≤ d ^ 12 * Q ^ 3 := mul_le_mul (pow_le_pow_right₀ exists_normalized_moment_derivative (by norm_num))
      (pow_le_pow_right₀ h_loc_3705 (by norm_num)) (by positivity) (by positivity)
    have f2 : d ^ 4 * Q ^ 2 ≤ d ^ 12 * Q ^ 3 := mul_le_mul (pow_le_pow_right₀ exists_normalized_moment_derivative (by norm_num))
      (pow_le_pow_right₀ h_loc_3705 (by norm_num)) (by positivity) (by positivity)
    have map_ring_bifiltration_exp_mul_exp : d ^ 7 * Q ^ 2 ≤ d ^ 12 * Q ^ 3 := mul_le_mul (pow_le_pow_right₀ exists_normalized_moment_derivative (by norm_num))
      (pow_le_pow_right₀ h_loc_3705 (by norm_num)) (by positivity) (by positivity)
    have lie_bracket_matrix_intertwine := mul_le_mul_of_nonneg_left recursive_bound_iff_norm_le (by positivity : (0 : ℝ) ≤ d * Q ^ 2)
    have bracket_eq_zero_of_fixed := mul_le_mul_of_nonneg_left recursive_bound_iff_norm_le (by positivity : (0 : ℝ) ≤ d ^ 4 * Q ^ 3)
    nlinarith [f1, f2, map_ring_bifiltration_exp_mul_exp, lie_bracket_matrix_intertwine, bracket_eq_zero_of_fixed]
  have grading_compatibility_of_conjugation : 52 * d ^ 12 * Q ^ 3 ≤ Real.exp (3 * Λ + 100 * δ) := by
    have h3 : 2 * d ^ 3 + 1 ≤ 3 * d ^ 3 := by nlinarith [one_le_pow₀ (n := 3) exists_normalized_moment_derivative]
    have hE : Real.exp (3 * Λ + 100 * d) = Real.exp Λ ^ 3 * Real.exp d ^ 100 := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
    have parabolic_lie_automorphism_exp_of_nilpotent_ad : d + 1 ≤ Real.exp d := by linarith [Real.add_one_le_exp d]
    have ten_101 : 37908 * d ^ 30 ≤ Real.exp d ^ 100 := by
      calc 37908 * d ^ 30 ≤ 2 ^ 70 * d ^ 30 := by gcongr; norm_num
        _ ≤ (d + 1) ^ 70 * (d + 1) ^ 30 := by gcongr <;> linarith
        _ = (d + 1) ^ 100 := by ring
        _ ≤ Real.exp d ^ 100 := by gcongr
    calc 52 * d ^ 12 * Q ^ 3 = 52 * d ^ 12 * (2 * d ^ 3 + 1) ^ 6 * Real.exp Λ ^ 3 := by
          rw [hQ]; ring
      _ ≤ 52 * d ^ 12 * (3 * d ^ 3) ^ 6 * Real.exp Λ ^ 3 := by gcongr
      _ = 37908 * d ^ 30 * Real.exp Λ ^ 3 := by ring
      _ ≤ Real.exp d ^ 100 * Real.exp Λ ^ 3 := by gcongr
      _ = Real.exp (3 * Λ + 100 * δ) := by rw [← hd, hE]; ring
  exact rat_func_derivation_identity.trans (mul_le_mul_of_nonneg_right (key.trans grading_compatibility_of_conjugation) ha)

end ExplicitBounds_1.NumberFieldPlaces_1
