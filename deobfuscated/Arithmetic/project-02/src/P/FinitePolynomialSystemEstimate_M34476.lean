module
public import P.IsFractionFieldImage_M05035
public import P.CoefficientHeightMonomialLe_M81379

@[expose] public section

noncomputable section
namespace w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1.polynomial_relation_condition_1
open MvPolynomial

def finite_polynomial_system_estimate {s : ℕ} (e : Fin s → ℕ) (P : integral_parameter_space (s + 1)) : Polynomial (integral_parameter_space s) :=
  finSuccEquiv ℤ s (aeval (Fin.cases (X 0) fun i => X i.succ + C (e i : ℤ) * X 0 : Fin (s + 1) → integral_parameter_space (s + 1)) P)

def weighted_univariate_substitution {s : ℕ} (e : Fin s → ℕ) : integral_parameter_space (s + 1) →+* Polynomial (integral_parameter_space s) :=
  (finSuccEquiv ℤ s).toRingEquiv.toRingHom.comp
    (aeval (Fin.cases (X 0) fun i => X i.succ + C (e i : ℤ) * X 0 : Fin (s + 1) → integral_parameter_space (s + 1))).toRingHom

theorem substitution_eq_polynomial_estimate {s : ℕ} (e : Fin s → ℕ) (P : integral_parameter_space (s + 1)) : weighted_univariate_substitution e P = finite_polynomial_system_estimate e P := rfl

theorem fin_succ_equiv_constant {s : ℕ} (c : ℤ) : finSuccEquiv ℤ s (C c) = Polynomial.C (C c) := by
  have h := (finSuccEquiv ℤ s).commutes c
  rw [MvPolynomial.algebraMap_eq] at h
  exact h.trans (congrArg (fun f : ℤ →+* Polynomial (integral_parameter_space s) => f c)
    (RingHom.ext_int _ (Polynomial.C.comp (C : ℤ →+* integral_parameter_space s))))

theorem polynomial_estimate_constant {s : ℕ} (e : Fin s → ℕ) (c : ℤ) : finite_polynomial_system_estimate e (C c) = Polynomial.C (C c) := by
  rw [finite_polynomial_system_estimate, aeval_C, MvPolynomial.algebraMap_eq, fin_succ_equiv_constant]

theorem polynomial_specialization_variable_zero {s : ℕ} (e : Fin s → ℕ) : finite_polynomial_system_estimate e (X 0) = Polynomial.X := by
  rw [finite_polynomial_system_estimate, aeval_X]
  simp only [Fin.cases_zero, finSuccEquiv_X_zero]

theorem substitution_succ_variable {s : ℕ} (e : Fin s → ℕ) (i : Fin s) :
    finite_polynomial_system_estimate e (X i.succ) = Polynomial.C (X i) + Polynomial.C (C (e i : ℤ)) * Polynomial.X := by
  rw [finite_polynomial_system_estimate, aeval_X]
  simp only [Fin.cases_succ]
  rw [map_add, map_mul, finSuccEquiv_X_succ, finSuccEquiv_X_zero, fin_succ_equiv_constant]

theorem nat_degree_shear_variable_le_one {s : ℕ} (e : Fin s → ℕ) (j : Fin (s + 1)) : (finite_polynomial_system_estimate e (X j)).natDegree ≤ 1 := by
  refine Fin.cases ?_ (fun i => ?_) j
  · rw [polynomial_specialization_variable_zero]
    exact Polynomial.natDegree_X_le
  · rw [substitution_succ_variable, add_comm]
    exact Polynomial.natDegree_linear_le

theorem coeff_one_shear_first_variable {s : ℕ} (e : Fin s → ℕ) : (finite_polynomial_system_estimate e (X 0)).coeff 1 = 1 := by
  rw [polynomial_specialization_variable_zero, Polynomial.coeff_X_one]

theorem coeff_one_shear_succ_variable {s : ℕ} (e : Fin s → ℕ) (i : Fin s) :
    (finite_polynomial_system_estimate e (X i.succ)).coeff 1 = C (e i : ℤ) := by
  rw [substitution_succ_variable, Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul_X]
  simp

theorem bivariate_polynomial_expansion {s : ℕ} (e : Fin s → ℕ) (H : integral_parameter_space (s + 1)) :
    finite_polynomial_system_estimate e H = ∑ a ∈ H.support, Polynomial.C (C (H.coeff a)) * ∏ j, finite_polynomial_system_estimate e (X j) ^ a j := by
  rw [← substitution_eq_polynomial_estimate]
  conv_lhs => rw [H.as_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [monomial_eq, Finsupp.prod_fintype _ _ fun _ => pow_zero _, map_mul, map_prod]
  simp only [map_pow, substitution_eq_polynomial_estimate, polynomial_estimate_constant]

theorem degree_and_top_coeff_prod_linear_powers {R ι : Type} [CommRing R] (S : Finset ι) (g : ι → Polynomial R)
    (a : ι → ℕ) (hg : ∀ j, (g j).natDegree ≤ 1) :
    (∏ j ∈ S, g j ^ a j).natDegree ≤ ∑ j ∈ S, a j ∧
      (∏ j ∈ S, g j ^ a j).coeff (∑ j ∈ S, a j) = ∏ j ∈ S, (g j).coeff 1 ^ a j := by
  classical
  refine Finset.induction_on S ?_ ?_
  · simp
  · intro j S hj ih
    rw [Finset.prod_insert hj, Finset.sum_insert hj, Finset.prod_insert hj]
    have hp : (g j ^ a j).natDegree ≤ a j := by
      simpa using Polynomial.natDegree_pow_le_of_le (a j) (hg j)
    refine ⟨Polynomial.natDegree_mul_le.trans (add_le_add hp ih.1), ?_⟩
    rw [Polynomial.coeff_mul_add_eq_of_natDegree_le hp ih.1, ih.2]
    congr 1
    simpa using Polynomial.coeff_pow_of_natDegree_le (m := a j) (hg j)

theorem prod_shear_linear_coeff_powers {s : ℕ} (e : Fin s → ℕ) (a : Fin (s + 1) →₀ ℕ) :
    ∏ j, (finite_polynomial_system_estimate e (X j)).coeff 1 ^ a j = C (∏ i, (e i : ℤ) ^ a i.succ) := by
  rw [Fin.prod_univ_succ, coeff_one_shear_first_variable, one_pow, one_mul, map_prod]
  exact Finset.prod_congr rfl fun i _ => by rw [coeff_one_shear_succ_variable, map_pow]

theorem finsupp_sum_eq_head_add_tail {s : ℕ} (a : Fin (s + 1) →₀ ℕ) :
    (a.sum fun _ k => k) = a 0 + (Finsupp.tail a).sum fun _ k => k := by
  rw [Finsupp.sum_fintype _ _ fun _ => rfl, Finsupp.sum_fintype _ _ fun _ => rfl, Fin.sum_univ_succ]
  simp only [Finsupp.tail_apply]

def drop_parameter {s : ℕ} (H : integral_parameter_space (s + 1)) : integral_parameter_space s :=
  ∑ a ∈ H.support.filter (fun a => (a.sum fun _ k => k) = H.totalDegree), monomial (Finsupp.tail a) (H.coeff a)

theorem eval_tail_monomial {s : ℕ} (e : Fin s → ℕ) (a : Fin (s + 1) →₀ ℕ) (c : ℤ) :
    eval (fun i => (e i : ℤ)) (monomial (Finsupp.tail a) c) = c * ∏ i, (e i : ℤ) ^ a i.succ := by
  rw [eval_monomial, Finsupp.prod_fintype _ _ fun _ => pow_zero _]
  simp only [Finsupp.tail_apply]

theorem coeff_shear_total_degree {s : ℕ} (e : Fin s → ℕ) (H : integral_parameter_space (s + 1)) :
    (finite_polynomial_system_estimate e H).natDegree ≤ H.totalDegree ∧
      (finite_polynomial_system_estimate e H).coeff H.totalDegree = C (eval (fun i => (e i : ℤ)) (drop_parameter H)) := by
  classical
  have key : ∀ a : Fin (s + 1) →₀ ℕ, (∏ j, finite_polynomial_system_estimate e (X j) ^ a j).natDegree ≤ ∑ j, a j ∧
      (∏ j, finite_polynomial_system_estimate e (X j) ^ a j).coeff (∑ j, a j) = C (∏ i, (e i : ℤ) ^ a i.succ) := fun a => by
    obtain ⟨h1, h2⟩ := degree_and_top_coeff_prod_linear_powers Finset.univ (fun j => finite_polynomial_system_estimate e (X j)) a
      (nat_degree_shear_variable_le_one e)
    exact ⟨h1, h2.trans (prod_shear_linear_coeff_powers e a)⟩
  have hsum : ∀ a : Fin (s + 1) →₀ ℕ, (a.sum fun _ k => k) = ∑ j, a j := fun a =>
    Finsupp.sum_fintype _ _ fun _ => rfl
  have hle : ∀ a ∈ H.support, ∑ j, a j ≤ H.totalDegree := fun a ha => (hsum a).symm.le.trans (le_totalDegree ha)
  rw [bivariate_polynomial_expansion]
  refine ⟨Polynomial.natDegree_sum_le_of_forall_le _ _ fun a ha =>
    (Polynomial.natDegree_C_mul_le _ _).trans ((key a).1.trans (hle a ha)), ?_⟩
  rw [Polynomial.finset_sum_coeff, drop_parameter]
  simp only [map_sum]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [Polynomial.coeff_C_mul]
  split_ifs with h
  · rw [← h, hsum a, (key a).2, eval_tail_monomial, map_mul]
  · have hlt : (∏ j, finite_polynomial_system_estimate e (X j) ^ a j).natDegree < H.totalDegree :=
      (key a).1.trans_lt (lt_of_le_of_ne (hle a ha) (by rwa [hsum a] at h))
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, mul_zero]

theorem total_degree_top_part_le {s : ℕ} (H : integral_parameter_space (s + 1)) :
    (drop_parameter H).totalDegree ≤ H.totalDegree := by
  refine (totalDegree_finset_sum _ _).trans (Finset.sup_le fun a ha => ?_)
  refine (total_degree_monomial_le _ _).trans ?_
  have h := (Finset.mem_filter.1 ha).2
  have h' := finsupp_sum_eq_head_add_tail a
  omega

theorem top_part_ne_zero {s : ℕ} (H : integral_parameter_space (s + 1)) (hH : H ≠ 0) : drop_parameter H ≠ 0 := by
  classical
  have eva_108 : H.support.Nonempty := Finset.nonempty_iff_ne_empty.2 fun h => hH (support_eq_empty.1 h)
  obtain ⟨a₀, ha₀, hsup⟩ := Finset.exists_mem_eq_sup H.support eva_108 fun a => a.sum fun _ k => k
  have hD : (a₀.sum fun _ k => k) = H.totalDegree := hsup.symm
  have hcoeff : (drop_parameter H).coeff (Finsupp.tail a₀) = H.coeff a₀ := by
    rw [drop_parameter, coeff_sum]
    simp only [coeff_monomial]
    rw [Finset.sum_eq_single a₀]
    · simp
    · intro b hb hba
      rw [if_neg]
      intro ht
      apply hba
      have hb' := (Finset.mem_filter.1 hb).2
      have h1 := finsupp_sum_eq_head_add_tail b
      have h2 := finsupp_sum_eq_head_add_tail a₀
      rw [ht] at h1
      have h0 : b 0 = a₀ 0 := by omega
      rw [← Finsupp.cons_tail b, ← Finsupp.cons_tail a₀, h0, ht]
    · intro h
      exact absurd (Finset.mem_filter.2 ⟨ha₀, hD⟩) h
  intro h
  apply mem_support_iff.1 ha₀
  rw [← hcoeff, h]
  simp

theorem exists_nonzero_constant_leading_coeff {s : ℕ} (H : integral_parameter_space (s + 1)) (hH : H ≠ 0) :
    ∃ (e : Fin s → ℕ) (h₀ : ℤ), (∀ i, e i ≤ H.totalDegree) ∧ h₀ ≠ 0 ∧ (finite_polynomial_system_estimate e H).leadingCoeff = C h₀ := by
  classical
  have hE := top_part_ne_zero H hH
  have exists_weighted_homogeneous_monic_relation : ∀ i, (drop_parameter H).degreeOf i ≤ H.totalDegree := fun i =>
    (degreeOf_le_totalDegree _ i).trans (total_degree_top_part_le H)
  have hx : ∃ x : Fin s → ℤ, (∀ i, x i ∈ (Finset.range (H.totalDegree + 1)).image fun k : ℕ => (k : ℤ)) ∧
      eval x (drop_parameter H) ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    exact hE (eq_zero_of_eval_zero_at_prod_finset _
      (fun _ => (Finset.range (H.totalDegree + 1)).image fun k : ℕ => (k : ℤ))
      (fun i => by
        rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
        exact Nat.lt_succ_of_le (exists_weighted_homogeneous_monic_relation i)) hcon)
  obtain ⟨x, hxS, eva_108⟩ := hx
  choose k hk hkx using fun i => Finset.mem_image.1 (hxS i)
  have hxk : x = fun i => ((k i : ℕ) : ℤ) := funext fun i => (hkx i).symm
  rw [hxk] at eva_108
  refine ⟨k, eval (fun i => (k i : ℤ)) (drop_parameter H),
    fun i => Nat.lt_succ_iff.1 (Finset.mem_range.1 (hk i)), eva_108, ?_⟩
  obtain ⟨h1, h2⟩ := coeff_shear_total_degree k H
  have hc : (finite_polynomial_system_estimate k H).coeff H.totalDegree ≠ 0 := by
    rw [h2]
    intro h
    exact eva_108 (MvPolynomial.C_injective (Fin s) ℤ (by rw [h, map_zero]))
  have hnd : (finite_polynomial_system_estimate k H).natDegree = H.totalDegree := le_antisymm h1 (Polynomial.le_natDegree_of_ne_zero hc)
  rw [Polynomial.leadingCoeff, hnd, h2]

theorem eval_shifted_polynomial_1 {s : ℕ} (e : Fin s → ℕ) (P : integral_parameter_space (s + 1)) (t : Fin (s + 1) → ℚ) :
    (finite_polynomial_system_estimate e P).eval₂ (aeval fun i => t i.succ - e i * t 0).toRingHom (t 0) = aeval t P := by
  have h : (Polynomial.eval₂RingHom (aeval fun i => t i.succ - e i * t 0).toRingHom (t 0)).comp (weighted_univariate_substitution e) =
      (aeval t).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) fun j => ?_
    · simp [substitution_eq_polynomial_estimate, polynomial_estimate_constant]
    · refine Fin.cases ?_ (fun i => ?_) j
      · simp [substitution_eq_polynomial_estimate, polynomial_specialization_variable_zero]
      · simp [substitution_eq_polynomial_estimate, substitution_succ_variable]
  exact RingHom.congr_fun h P

theorem total_degree_aeval_int_le {σ τ : Type} (Q : σ → MvPolynomial τ ℤ)
    (hQ : ∀ i, (Q i).totalDegree ≤ 1) (P : MvPolynomial σ ℤ) : (aeval Q P).totalDegree ≤ P.totalDegree := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (totalDegree_finset_sum _ _).trans (Finset.sup_le fun a ha => ?_)
  rw [aeval_monomial, MvPolynomial.algebraMap_eq]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finset_prod _ _).trans (le_trans (Finset.sum_le_sum fun i _ => ?_) (le_totalDegree ha))
  exact (totalDegree_pow _ _).trans ((Nat.mul_le_mul le_rfl (hQ i)).trans (mul_one _).le)

theorem projective_condition_coeff_fin_succ {X b s : ℕ} {f : integral_parameter_space (s + 1)} (hf : projective_point_field_condition X b f) (k : ℕ) :
    projective_point_field_condition X b ((finSuccEquiv ℤ s f).coeff k) := by
  classical
  refine ⟨?_, le_trans ?_ hf.2⟩
  · by_cases h : (finSuccEquiv ℤ s f).coeff k = 0
    · rw [h, totalDegree_zero]
      exact Nat.zero_le _
    · exact (Nat.le_add_right _ _).trans ((totalDegree_coeff_finSuccEquiv_add_le f k h).trans hf.1)
  · have hinj : Function.Injective (Finsupp.cons k : (Fin s →₀ ℕ) → Fin (s + 1) →₀ ℕ) := fun m m' h => by
      simpa using congrArg Finsupp.tail h
    unfold coefficient_height
    calc ∑ m ∈ ((finSuccEquiv ℤ s f).coeff k).support, (((finSuccEquiv ℤ s f).coeff k).coeff m).natAbs
        = ∑ m ∈ ((finSuccEquiv ℤ s f).coeff k).support.map ⟨Finsupp.cons k, hinj⟩, (f.coeff m).natAbs := by
          rw [Finset.sum_map]
          exact Finset.sum_congr rfl fun m _ => by rw [finSuccEquiv_coeff_coeff]; rfl
      _ ≤ ∑ m ∈ f.support, (f.coeff m).natAbs := by
          refine Finset.sum_le_sum_of_subset fun m hm => ?_
          obtain ⟨m', hm', rfl⟩ := Finset.mem_map.1 hm
          rw [mem_support_iff] at hm' ⊢
          rwa [finSuccEquiv_coeff_coeff] at hm'

theorem coefficient_height_X {σ : Type} (i : σ) : coefficient_height (X i : MvPolynomial σ ℤ) = 1 := by
  rw [X, coefficient_height_monomial_le]
  rfl

theorem total_degree_shear_le_one {s : ℕ} (e : Fin s → ℕ) (j : Fin (s + 1)) :
    (Fin.cases (X 0) (fun i => X i.succ + C (e i : ℤ) * X 0) j : integral_parameter_space (s + 1)).totalDegree ≤ 1 := by
  refine Fin.cases ?_ (fun i => ?_) j
  · simp only [Fin.cases_zero]
    exact (totalDegree_X _).le
  · simp only [Fin.cases_succ]
    refine (totalDegree_add _ _).trans (max_le (totalDegree_X _).le ?_)
    rw [C_mul_X_eq_monomial]
    exact (total_degree_monomial_le _ _).trans (by simp)

theorem shear_variable_formula {X b s : ℕ} (e : Fin s → ℕ) (hX : 2 ≤ X) (he : ∀ i, e i ≤ b) (j : Fin (s + 1)) :
    projective_point_field_condition X (b + 1) (Fin.cases (MvPolynomial.X 0) (fun i => MvPolynomial.X i.succ + C (e i : ℤ) * MvPolynomial.X 0) j :
      integral_parameter_space (s + 1)) := by
  refine ⟨(total_degree_shear_le_one e j).trans (by omega), ?_⟩
  have ten_101 := nat_le_pow_of_two_le hX (b + 1)
  refine Fin.cases ?_ (fun i => ?_) j
  · simp only [Fin.cases_zero]
    rw [coefficient_height_X]
    omega
  · simp only [Fin.cases_succ]
    refine (coefficient_height_add_le _ _).trans ?_
    rw [coefficient_height_X, C_mul_X_eq_monomial, coefficient_height_monomial_le, Int.natAbs_natCast]
    have := he i
    omega

theorem shifted_polynomial_degree_bound (hSC : intermediate_field_integrality_2) {X b s : ℕ} (e : Fin s → ℕ) (P : integral_parameter_space (s + 1)) (hX : 2 ≤ X)
    (he : ∀ i, e i ≤ b) (hP : projective_point_field_condition X b P) :
    bounded_integral_polynomial X (b + b * (b + 1)) (finite_polynomial_system_estimate e P) ∧ (finite_polynomial_system_estimate e P).natDegree ≤ b := by
  have hsub := (hSC (Fin (s + 1)) X b (b + 1) P P hX).2.2.2.2.2 (Fin (s + 1)) _ hP (shear_variable_formula e hX he)
  have exists_weighted_homogeneous_monic_relation : (finite_polynomial_system_estimate e P).natDegree ≤ b := by
    rw [finite_polynomial_system_estimate, natDegree_finSuccEquiv]
    exact (degreeOf_le_totalDegree _ 0).trans
      ((total_degree_aeval_int_le _ (total_degree_shear_le_one e) P).trans hP.1)
  exact ⟨⟨exists_weighted_homogeneous_monic_relation.trans (Nat.le_add_right _ _), fun k => projective_condition_coeff_fin_succ hsub k⟩, exists_weighted_homogeneous_monic_relation⟩

end w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1.polynomial_relation_condition_1
