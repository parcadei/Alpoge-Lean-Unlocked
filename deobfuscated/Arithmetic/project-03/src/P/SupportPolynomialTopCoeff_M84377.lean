import P.ExistsChartForParameterFiber_M53904

open MvPolynomial Ari_102.Pri_101.PolynomialElimination_2

noncomputable section
namespace w_arith.witt_lift_polynomial_condition
namespace PolynomialMonomials

section Lift
variable (p m : ℕ)

def ternary_relation_term : RelationTerm (exponent_vector 3 (m + 1)) := ⟨(2, 0), Nat.succ_pos m⟩

def relation_coordinate_exponent (l : Fin 3) (v : RelationTerm (exponent_vector 3 (m + 1))) : ℕ :=
  if v.1.1 = l ∧ v.1.2 ≠ 0 then p ^ v.1.2 else 0

def lift : Mat_100 (exponent_vector 3 (m + 1)) →+ Mat_100 (exponent_vector 3 (m + 1)) :=
  AddMonoidHom.id _ + (Finsupp.singleAddHom (relation_term_value m)).comp (Finsupp.weight (relation_coordinate_exponent p m 1)) +
    (Finsupp.singleAddHom (ternary_relation_term m)).comp (Finsupp.weight (relation_coordinate_exponent p m 2))

theorem ternary_weight_decomposition (a : Mat_100 (exponent_vector 3 (m + 1))) :
    lift p m a = a + Finsupp.single (relation_term_value m) (Finsupp.weight (relation_coordinate_exponent p m 1) a) +
      Finsupp.single (ternary_relation_term m) (Finsupp.weight (relation_coordinate_exponent p m 2) a) := rfl

theorem relation_value_exponent_zero (l : Fin 3) : relation_coordinate_exponent p m l (relation_term_value m) = 0 := by simp [relation_coordinate_exponent, relation_term_value]

theorem ternary_term_exponent_zero (l : Fin 3) : relation_coordinate_exponent p m l (ternary_relation_term m) = 0 := by simp [relation_coordinate_exponent, ternary_relation_term]

theorem relation_value_ne_ternary_term : relation_term_value m ≠ ternary_relation_term m := by
  intro h
  have := congrArg (fun v : RelationTerm (exponent_vector 3 (m + 1)) => v.1.1) h
  simp [relation_term_value, ternary_relation_term] at this

theorem weight_lift_eq (l : Fin 3) (a : Mat_100 (exponent_vector 3 (m + 1))) :
    Finsupp.weight (relation_coordinate_exponent p m l) (lift p m a) = Finsupp.weight (relation_coordinate_exponent p m l) a := by
  simp [ternary_weight_decomposition, Finsupp.weight_single, relation_value_exponent_zero, ternary_term_exponent_zero]

theorem linear_disjointness_of_preserves_independence : Function.Injective (lift p m) := by
  refine Function.LeftInverse.injective (g := fun b => b - Finsupp.single (ternary_relation_term m)
    (Finsupp.weight (relation_coordinate_exponent p m 2) b) - Finsupp.single (relation_term_value m) (Finsupp.weight (relation_coordinate_exponent p m 1) b)) ?_
  intro a
  simp only [weight_lift_eq]
  rw [ternary_weight_decomposition, add_tsub_cancel_right, add_tsub_cancel_right]

variable (K : Type) [Field K]

def exponent_substitution_1 : Pol_101 K (exponent_vector 3 (m + 1)) →ₐ[K] Pol_101 K (exponent_vector 3 (m + 1)) :=
  AddMonoidAlgebra.mapDomainAlgHom K K (lift p m)

theorem lift_monomial (a : Mat_100 (exponent_vector 3 (m + 1))) (c : K) :
    exponent_substitution_1 p m K (monomial a c) = monomial (lift p m a) c := by
  simp [MvPolynomial, exponent_substitution_1, monomial]

theorem coeff_lift_eq (F : Pol_101 K (exponent_vector 3 (m + 1))) (a : Mat_100 (exponent_vector 3 (m + 1))) :
    (exponent_substitution_1 p m K F).coeff (lift p m a) = F.coeff a := by
  classical
  induction F using MvPolynomial.induction_on' with
  | monomial b r =>
    rw [lift_monomial, coeff_monomial, coeff_monomial]
    simp only [(linear_disjointness_of_preserves_independence p m).eq_iff]
  | add F G hF hG => simp [hF, hG]

theorem ternary_relation_monomial_eq (v : RelationTerm (exponent_vector 3 (m + 1))) : exponent_substitution_1 p m K (X v) =
    X v * X (relation_term_value m) ^ relation_coordinate_exponent p m 1 v * X (ternary_relation_term m) ^ relation_coordinate_exponent p m 2 v := by
  rw [X, lift_monomial, ternary_weight_decomposition, Finsupp.weight_single, Finsupp.weight_single]
  simp only [smul_eq_mul, one_mul, X_pow_eq_monomial, monomial_mul_monomial, mul_one]

end Lift

section Witt
variable (p m : ℕ) [Fact p.Prime] (K : Type) [Field K]

omit [Fact p.Prime] in
theorem support_polynomial_top_coeff {ι : Type} (dep : ι → ℕ) (l : ι) (j : ℕ) :
    (exists_universal_support_polynomial p dep K l).coeff j = (if h : j < dep l then X (σ := RelationTerm dep) ⟨(l, j), h⟩ else 0 : Pol_101 K dep) := rfl

theorem witt_map_universal_polynomial : WittVector.map (exponent_substitution_1 p m K : Pol_101 K (exponent_vector 3 (m + 1)) →+* Pol_101 K (exponent_vector 3 (m + 1)))
    (exists_universal_support_polynomial p (exponent_vector 3 (m + 1)) K 0) = exists_universal_support_polynomial p (exponent_vector 3 (m + 1)) K 0 := by
  refine WittVector.ext fun j => ?_
  rw [WittVector.map_coeff, support_polynomial_top_coeff]
  by_cases h : j < m + 1
  · simp only [h, dite_true, RingHom.coe_coe]
    erw [ternary_relation_monomial_eq]
    simp [relation_coordinate_exponent]
  · simp [h]

theorem map_first_universal_witt_vector : WittVector.map (exponent_substitution_1 p m K : Pol_101 K (exponent_vector 3 (m + 1)) →+* Pol_101 K (exponent_vector 3 (m + 1)))
    (exists_universal_support_polynomial p (exponent_vector 3 (m + 1)) K 1) =
      WittVector.teichmuller p (X (relation_term_value m)) * MultivariatePolynomial_2.map_one_intertwine_iff p (exists_universal_support_polynomial p (exponent_vector 3 (m + 1)) K 1).coeff := by
  refine WittVector.ext fun j => ?_
  rw [WittVector.map_coeff, MultivariatePolynomial_2.teichmuller_mul_coeff_2]
  simp only [support_polynomial_top_coeff, MultivariatePolynomial_2.map_one_intertwine_iff, WittVector.coeff_mk]
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp only [dite_true, Nat.succ_pos, ite_true, RingHom.coe_coe]
    erw [ternary_relation_monomial_eq]
    simp [relation_coordinate_exponent, relation_term_value]
  · by_cases h : j < m + 1
    · simp only [h, dite_true, hj.ne', ite_false, RingHom.coe_coe]
      erw [ternary_relation_monomial_eq]
      simp [relation_coordinate_exponent, hj.ne', mul_comm]
    · simp [h, hj.ne']

theorem map_second_universal_witt_vector : WittVector.map (exponent_substitution_1 p m K : Pol_101 K (exponent_vector 3 (m + 1)) →+* Pol_101 K (exponent_vector 3 (m + 1)))
    (exists_universal_support_polynomial p (exponent_vector 3 (m + 1)) K 2) =
      WittVector.teichmuller p (X (ternary_relation_term m)) * MultivariatePolynomial_2.map_one_intertwine_iff p (exists_universal_support_polynomial p (exponent_vector 3 (m + 1)) K 2).coeff := by
  refine WittVector.ext fun j => ?_
  rw [WittVector.map_coeff, MultivariatePolynomial_2.teichmuller_mul_coeff_2]
  simp only [support_polynomial_top_coeff, MultivariatePolynomial_2.map_one_intertwine_iff, WittVector.coeff_mk]
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp only [dite_true, Nat.succ_pos, ite_true, RingHom.coe_coe]
    erw [ternary_relation_monomial_eq]
    simp [relation_coordinate_exponent, ternary_relation_term]
  · by_cases h : j < m + 1
    · simp only [h, dite_true, hj.ne', ite_false, RingHom.coe_coe]
      erw [ternary_relation_monomial_eq]
      simp [relation_coordinate_exponent, hj.ne', mul_comm]
    · simp [h, hj.ne']

end Witt

section Locus
variable (p m : ℕ) [Fact p.Prime] (K : Type) [Field K]

def witt_coordinate_vector (f : ℕ) : WittVector p (Pol_101 K (exponent_vector 3 (m + 1))) :=
  MultivariatePolynomial_2.map_one_intertwine_iff p (exists_universal_support_polynomial p (exponent_vector 3 (m + 1)) K 1).coeff * MultivariatePolynomial_2.map_one_intertwine_iff p (exists_universal_support_polynomial p (exponent_vector 3 (m + 1)) K 2).coeff ^ f

def relation_polynomial_atlas (e f : ℕ) (v : RelationTerm (exponent_vector 2 (m + 1))) : Pol_101 K (exponent_vector 3 (m + 1)) :=
  if v.1.1 = 0 then (if v.1.2 = 0 then X (relation_term_value m) ^ e * X (ternary_relation_term m) else (witt_coordinate_vector p m K f).coeff v.1.2)
  else X ⟨(0, v.1.2), v.2⟩

theorem witt_factor_first_coeff_one (f : ℕ) : (witt_coordinate_vector p m K f).coeff 0 = 1 := by
  simp [witt_coordinate_vector, WittVector.mul_coeff_zero, MultivariatePolynomial_2.PolynomialIdentities_6.witt_pow_coeff_zero, MultivariatePolynomial_2.map_one_intertwine_iff]

theorem truncate_witt_factor_eq (e f : ℕ) :
    WittVector.truncate (m + 1) (MultivariatePolynomial_2.map_one_intertwine_iff p fun i =>
      aeval (relation_polynomial_atlas p m K e f) ((exists_universal_support_polynomial p (exponent_vector 2 (m + 1)) K 0).coeff i)) =
      WittVector.truncate (m + 1) (witt_coordinate_vector p m K f) := by
  refine MultivariatePolynomial_2.truncate_eq_iff_coeff_eq.2 fun i hi => ?_
  rcases Nat.eq_zero_or_pos i with rfl | mul_vec_mem_kernel
  · simp [MultivariatePolynomial_2.map_one_intertwine_iff, witt_factor_first_coeff_one]
  · have has_fderiv_at_im_of_has_deriv_at : i < m + 1 := by omega
    simp only [MultivariatePolynomial_2.map_one_intertwine_iff, WittVector.coeff_mk, mul_vec_mem_kernel.ne', ite_false, support_polynomial_top_coeff, has_fderiv_at_im_of_has_deriv_at, dite_true]
    erw [aeval_X]
    simp [relation_polynomial_atlas, mul_vec_mem_kernel.ne']

theorem universal_witt_product_identity [CharP K p] (e f : ℕ) (hef : e * f % p ^ m = 1 % p ^ m) :
    WittVector.truncate (m + 1) ((WittVector.teichmuller p (X (relation_term_value m)) *
      MultivariatePolynomial_2.map_one_intertwine_iff p (exists_universal_support_polynomial p (exponent_vector 3 (m + 1)) K 1).coeff) ^ e * (WittVector.teichmuller p (X (ternary_relation_term m)) *
        MultivariatePolynomial_2.map_one_intertwine_iff p (exists_universal_support_polynomial p (exponent_vector 3 (m + 1)) K 2).coeff)) =
      WittVector.truncate (m + 1) (WittVector.teichmuller p (X (relation_term_value m) ^ e * X (ternary_relation_term m)) *
        witt_coordinate_vector p m K f ^ e) := by
  set a := WittVector.truncate (m + 1) (WittVector.teichmuller p (X (relation_term_value m) : Pol_101 K (exponent_vector 3 (m + 1))))
  set b := WittVector.truncate (m + 1) (WittVector.teichmuller p (X (ternary_relation_term m) : Pol_101 K (exponent_vector 3 (m + 1))))
  set c := WittVector.truncate (m + 1) (MultivariatePolynomial_2.map_one_intertwine_iff p (exists_universal_support_polynomial p (exponent_vector 3 (m + 1)) K 1).coeff)
  set d := WittVector.truncate (m + 1) (MultivariatePolynomial_2.map_one_intertwine_iff p (exists_universal_support_polynomial p (exponent_vector 3 (m + 1)) K 2).coeff)
  have h1 : (MultivariatePolynomial_2.map_one_intertwine_iff p (exists_universal_support_polynomial p (exponent_vector 3 (m + 1)) K 2).coeff).coeff 0 = 1 := by simp [MultivariatePolynomial_2.map_one_intertwine_iff]
  have h2 : d ^ (e * f) = d := by
    simp only [d, ← map_pow]
    rw [MultivariatePolynomial_2.PolynomialIdentities_6.truncate_pow_mod_prime_power h1, hef, ← MultivariatePolynomial_2.PolynomialIdentities_6.truncate_pow_mod_prime_power h1 1, pow_one]
  calc _ = a ^ e * b * c ^ e * d := by simp only [a, b, c, d, map_mul, map_pow]; ring
    _ = a ^ e * b * c ^ e * d ^ (e * f) := by rw [h2]
    _ = _ := by simp only [a, b, c, d, witt_coordinate_vector, map_mul, map_pow]; ring

theorem eval_chart_composition [CharP K p] (e f : ℕ) (hef : e * f % p ^ m = 1 % p ^ m) :
    (exponent_substitution_1 p m K).comp (ev K _ (binary_witt_polynomials p K m e)) =
      (aeval (relation_polynomial_atlas p m K e f)).comp (exists_chart_for_parameter_fiber p K m e) := by
  apply MvPolynomial.algHom_ext
  intro v
  simp only [AlgHom.comp_apply, ev, exists_chart_for_parameter_fiber, binary_witt_polynomials, aeval_X]
  obtain ⟨⟨l, j⟩, hj⟩ := v
  have hjm : j < m + 1 := hj
  fin_cases l
  · simp only [Fin.zero_eta, Matrix.cons_val_zero]
    have e1 := WittVector.map_coeff (exponent_substitution_1 p m K : Pol_101 K (exponent_vector 3 (m + 1)) →+* Pol_101 K (exponent_vector 3 (m + 1)))
      (exists_universal_support_polynomial p (exponent_vector 3 (m + 1)) K 1 ^ e * exists_universal_support_polynomial p (exponent_vector 3 (m + 1)) K 2) j
    have e2 := WittVector.map_coeff ((aeval (relation_polynomial_atlas p m K e f) : Pol_101 K (exponent_vector 2 (m + 1)) →ₐ[K] Pol_101 K (exponent_vector 3 (m + 1))) :
      Pol_101 K (exponent_vector 2 (m + 1)) →+* Pol_101 K (exponent_vector 3 (m + 1)))
      (WittVector.teichmuller p ((exists_universal_support_polynomial p (exponent_vector 2 (m + 1)) K 0).coeff 0) *
        MultivariatePolynomial_2.map_one_intertwine_iff p (exists_universal_support_polynomial p (exponent_vector 2 (m + 1)) K 0).coeff ^ e) j
    have h0 : aeval (relation_polynomial_atlas p m K e f) ((exists_universal_support_polynomial p (exponent_vector 2 (m + 1)) K 0).coeff 0) = X (relation_term_value m) ^ e * X (ternary_relation_term m) := by
      rw [support_polynomial_top_coeff]
      simp only [show 0 < exponent_vector 2 (m + 1) 0 from Nat.succ_pos m, dite_true]
      erw [aeval_X]
      simp [relation_polynomial_atlas]
    simp only [RingHom.coe_coe] at e1 e2
    rw [← e1, ← e2, map_mul, map_pow, map_first_universal_witt_vector, map_second_universal_witt_vector, map_mul, map_pow, WittVector.map_teichmuller,
      MultivariatePolynomial_2.map_witt_coordinates]
    refine MultivariatePolynomial_2.truncate_eq_iff_coeff_eq.1 ?_ j (Nat.lt_succ_iff.mp hjm)
    rw [universal_witt_product_identity p m K e f hef]
    simp only [RingHom.coe_coe, h0]
    simp only [map_mul, map_pow, truncate_witt_factor_eq]
  · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, support_polynomial_top_coeff]
    simp only [show j < exponent_vector 3 (m + 1) 0 from hjm, dite_true]
    erw [ternary_relation_monomial_eq, aeval_X]
    simp [relation_coordinate_exponent, relation_polynomial_atlas]

end Locus

section Weight
variable (p m : ℕ) [Fact p.Prime] (K : Type) [Field K]

omit [Fact p.Prime] in
theorem weight_sub_single {σ : Type} [Fintype σ] [DecidableEq σ] (w : σ → ℕ) (v0 : σ) (c : ℤ) (a : σ →₀ ℕ) :
    Finsupp.weight (fun v => (w v : ℤ) - if v = v0 then c else 0) a = (Finsupp.weight w a : ℤ) - a v0 * c := by
  rw [Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp),
    Finsupp.sum_fintype _ _ (by simp)]
  simp [mul_sub, Finset.sum_sub_distrib, Nat.cast_sum]

def adjusted_relation_coordinate_exponent : RelationTerm (exponent_vector 3 (m + 1)) → ℤ := fun v => (relation_coordinate_exponent p m 1 v : ℤ) - if v = relation_term_value m then 1 else 0

omit [Fact p.Prime] in
theorem relation_weight_eq_ite (v : RelationTerm (exponent_vector 3 (m + 1))) :
    adjusted_relation_coordinate_exponent p m v = if v.1.1 = 1 then (if v.1.2 = 0 then -1 else (p : ℤ) ^ v.1.2) else 0 := by
  have key : v = relation_term_value m ↔ v.1.1 = 1 ∧ v.1.2 = 0 :=
    ⟨fun h => by subst h; exact ⟨rfl, rfl⟩, fun h => Subtype.ext (Prod.ext h.1 h.2)⟩
  simp only [adjusted_relation_coordinate_exponent, relation_coordinate_exponent, key]
  split_ifs <;> simp_all

omit [Fact p.Prime] in
theorem weight_lift_eq_neg_exponent (a : Mat_100 (exponent_vector 3 (m + 1))) :
    Finsupp.weight (adjusted_relation_coordinate_exponent p m) (lift p m a) = -(a (relation_term_value m) : ℤ) := by
  unfold adjusted_relation_coordinate_exponent
  rw [weight_sub_single, weight_lift_eq, ternary_weight_decomposition]
  simp [(relation_value_ne_ternary_term m).symm]

def univariate_relation_term : RelationTerm (exponent_vector 2 (m + 1)) := ⟨(0, 0), Nat.succ_pos m⟩

def relation_coefficient (e : ℕ) : RelationTerm (exponent_vector 2 (m + 1)) → ℤ := fun v =>
  ((if v.1.1 = 0 then p ^ v.1.2 else 0 : ℕ) : ℤ) - if v = univariate_relation_term m then (e + 1 : ℤ) else 0

omit [Fact p.Prime] in
theorem relation_coefficient_apply (e : ℕ) (v : RelationTerm (exponent_vector 2 (m + 1))) :
    relation_coefficient p m e v = if v.1.1 = 0 then (if v.1.2 = 0 then -(e : ℤ) else (p : ℤ) ^ v.1.2) else 0 := by
  have key : v = univariate_relation_term m ↔ v.1.1 = 0 ∧ v.1.2 = 0 :=
    ⟨fun h => by subst h; exact ⟨rfl, rfl⟩, fun h => Subtype.ext (Prod.ext h.1 h.2)⟩
  simp only [relation_coefficient, key]
  split_ifs <;> simp_all

omit [Fact p.Prime] in
theorem relation_weight_eq_difference (e : ℕ) (a : Mat_100 (exponent_vector 2 (m + 1))) :
    Finsupp.weight (relation_coefficient p m e) a = (exists_ring_maps_with_nilpotent_images p a 0 : ℤ) - a (univariate_relation_term m) * (e + 1) := by
  unfold relation_coefficient
  rw [weight_sub_single]
  rfl

theorem witt_factor_filtration_bound (f : ℕ) : MultivariatePolynomial_2.witt_coefficient_condition (MultivariatePolynomial_2.weighted_polynomial_filtration_1 K (adjusted_relation_coordinate_exponent p m)) 1 m (witt_coordinate_vector p m K f) := by
  have hA : MultivariatePolynomial_2.witt_coefficient_condition (MultivariatePolynomial_2.weighted_polynomial_filtration_1 K (adjusted_relation_coordinate_exponent p m)) 1 m (MultivariatePolynomial_2.map_one_intertwine_iff p (exists_universal_support_polynomial p (exponent_vector 3 (m + 1)) K 1).coeff) := by
    intro j hj
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · simp only [MultivariatePolynomial_2.map_one_intertwine_iff, WittVector.coeff_mk, ite_true]
      exact MultivariatePolynomial_2.monotone_weight_filtration _ (by norm_num) (MultivariatePolynomial_2.weighted_polynomial_filtration_1 K (adjusted_relation_coordinate_exponent p m)).one
    · have hjm : j < m + 1 := by omega
      simp only [MultivariatePolynomial_2.map_one_intertwine_iff, WittVector.coeff_mk, hj0.ne', ite_false, support_polynomial_top_coeff,
        show j < exponent_vector 3 (m + 1) 1 from hjm, dite_true]
      convert MultivariatePolynomial_2.variable_mem_weighted_polynomial_filtration (R := K) (adjusted_relation_coordinate_exponent p m) (⟨(1, j), hjm⟩ : RelationTerm (exponent_vector 3 (m + 1))) using 2
      rw [relation_weight_eq_ite p m ⟨(1,        j), hjm⟩]
      simp [hj0.ne']
  have hB : MultivariatePolynomial_2.witt_coefficient_condition (MultivariatePolynomial_2.weighted_polynomial_filtration_1 K (adjusted_relation_coordinate_exponent p m)) 0 m (MultivariatePolynomial_2.map_one_intertwine_iff p (exists_universal_support_polynomial p (exponent_vector 3 (m + 1)) K 2).coeff) := by
    intro j hj
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · simpa [MultivariatePolynomial_2.map_one_intertwine_iff] using (MultivariatePolynomial_2.weighted_polynomial_filtration_1 K (adjusted_relation_coordinate_exponent p m)).one
    · have hjm : j < m + 1 := by omega
      simp only [MultivariatePolynomial_2.map_one_intertwine_iff, WittVector.coeff_mk, hj0.ne', ite_false, support_polynomial_top_coeff,
        show j < exponent_vector 3 (m + 1) 2 from hjm, dite_true]
      convert MultivariatePolynomial_2.variable_mem_weighted_polynomial_filtration (R := K) (adjusted_relation_coordinate_exponent p m) (⟨(2, j), hjm⟩ : RelationTerm (exponent_vector 3 (m + 1))) using 2
      rw [relation_weight_eq_ite p m ⟨(2,        j), hjm⟩]
      simp
  exact (hA.mul (hB.pow f)).ideal_morphism_transport (by ring)

theorem relation_variable_mem_filtration (e f : ℕ) (v : RelationTerm (exponent_vector 2 (m + 1))) :
    relation_polynomial_atlas p m K e f v ∈ (MultivariatePolynomial_2.weighted_polynomial_filtration_1 K (adjusted_relation_coordinate_exponent p m)).F (relation_coefficient p m e v) := by
  rw [relation_coefficient_apply]
  by_cases h0 : v.1.1 = 0
  · by_cases hj : v.1.2 = 0
    · have h := (MultivariatePolynomial_2.weighted_polynomial_filtration_1 K (adjusted_relation_coordinate_exponent p m)).mul
        (MultivariatePolynomial_2.Mri_100.pow _ (MultivariatePolynomial_2.variable_mem_weighted_polynomial_filtration (R := K) (adjusted_relation_coordinate_exponent p m) (relation_term_value m)) e)
        (MultivariatePolynomial_2.variable_mem_weighted_polynomial_filtration (R := K) (adjusted_relation_coordinate_exponent p m) (ternary_relation_term m))
      convert h using 2
      · rw [relation_weight_eq_ite p m (relation_term_value m), relation_weight_eq_ite p m (ternary_relation_term m)]
        simp [h0, hj, relation_term_value, ternary_relation_term]
      · simp [relation_polynomial_atlas, h0, hj]
    · convert witt_factor_filtration_bound p m K f v.1.2 (Nat.lt_succ_iff.mp v.2) using 2
      · simp [h0, hj]
      · simp [relation_polynomial_atlas, h0, hj]
  · convert MultivariatePolynomial_2.variable_mem_weighted_polynomial_filtration (R := K) (adjusted_relation_coordinate_exponent p m) (⟨(0, v.1.2), v.2⟩ : RelationTerm (exponent_vector 3 (m + 1))) using 2
    · rw [relation_weight_eq_ite p m ⟨(0, v.1.2), v.2⟩]
      simp [h0]
    · simp [relation_polynomial_atlas, h0]

theorem mem_weighted_polynomial_filtration_1 (e f g : ℕ) (Q : Pol_101 K (exponent_vector 2 (m + 1))) (hQ : polynomial_atlas_bound p K m e g Q) :
    aeval (relation_polynomial_atlas p m K e f) (exists_chart_for_parameter_fiber p K m e Q) ∈ (MultivariatePolynomial_2.weighted_polynomial_filtration_1 K (adjusted_relation_coordinate_exponent p m)).F (-(g : ℤ)) := by
  refine MultivariatePolynomial_2.Mri_100.aeval_mem_complexity_filtration _ (MultivariatePolynomial_2.monotone_weight_filtration _) (fun c => ?_) (relation_coefficient p m e) _ _ _
    (fun v _ => relation_variable_mem_filtration p m K e f v) (fun a ha => ?_)
  · simpa [MvPolynomial.algebraMap_eq] using MultivariatePolynomial_2.constant_mem_weight_zero_2 (R := K) (adjusted_relation_coordinate_exponent p m) c
  · have h := hQ a ha
    rw [relation_weight_eq_difference]
    change g + exists_ring_maps_with_nilpotent_images p a 0 ≤ (e + 1) * a (univariate_relation_term m) at h
    zify at h
    linarith

end Weight

end PolynomialMonomials

open PolynomialMonomials in
theorem prime_field_estimate_1 : chart_polynomial_specialization_condition := by
  intro p _ K _ _ m e g Q hpe hQ
  have hp : p.Prime := Fact.out
  have hcop : Nat.Coprime e (p ^ m) :=
    Nat.Coprime.pow_right m ((Nat.Prime.coprime_iff_not_dvd hp).2 hpe).symm
  have : NeZero (p ^ m) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hef : e * ((e : ZMod (p ^ m))⁻¹).val % p ^ m = 1 % p ^ m := by
    rw [← ZMod.natCast_eq_natCast_iff']
    push_cast
    rw [ZMod.natCast_zmod_val]
    exact ZMod.coe_mul_inv_eq_one e hcop
  set F := ev K _ (binary_witt_polynomials p K m e) Q with hF
  have hmem : exponent_substitution_1 p m K F ∈ (MultivariatePolynomial_2.weighted_polynomial_filtration_1 K (adjusted_relation_coordinate_exponent p m)).F (-(g : ℤ)) := by
    have h := AlgHom.congr_fun (eval_chart_composition p m K e _ hef) Q
    simp only [AlgHom.comp_apply] at h
    rw [h]
    exact mem_weighted_polynomial_filtration_1 p m K e _ g Q hQ
  have has_independent_restrictions : ∀ a ∈ F.support, g ≤ a (relation_term_value m) := by
    intro a ha
    have h1 : lift p m a ∈ (exponent_substitution_1 p m K F).support := by
      rw [mem_support_iff, coeff_lift_eq]
      exact mem_support_iff.1 ha
    have h2 := (MultivariatePolynomial_2.mem_weight_filtration_iff_1.1 hmem) _ h1
    rw [weight_lift_eq_neg_exponent] at h2
    omega
  rw [as_sum F]
  refine Finset.dvd_sum fun a ha => ⟨monomial (a - Finsupp.single (relation_term_value m) g) (F.coeff a), ?_⟩
  rw [X_pow_eq_monomial, monomial_mul_monomial, one_mul,
    add_tsub_cancel_of_le (Finsupp.single_le_iff.2 (has_independent_restrictions a ha))]

end w_arith.witt_lift_polynomial_condition
