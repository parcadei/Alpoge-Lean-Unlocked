import P.LiftedDerivativeEq_M64798

open scoped BigOperators
noncomputable section

namespace ExplicitBounds_1.PolynomialDegreeBounds_1

open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

section expansion
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {ι κ : Type}

private theorem map_witt_polynomial_eval_1 {α S S' : Type} [CommRing S] [Algebra K S] [CommRing S']
    [Algebra K S'] (φ : S →+* S') (hφ : ∀ a : K, φ (algebraMap K S a) = algebraMap K S' a)
    (x : α → WittVector p S) (P : MvPolynomial α (WittVector p K)) :
    WittVector.map φ (IntegralPolynomialModel.witt_vector_mv_polynomial_eval p K x P) = IntegralPolynomialModel.witt_vector_mv_polynomial_eval p K
        (fun a => WittVector.map φ (x a)) P := by
  have e : (WittVector.map φ).comp (IntegralPolynomialModel.witt_vector_mv_polynomial_eval p K x) =
      IntegralPolynomialModel.witt_vector_mv_polynomial_eval p K (fun a => WittVector.map φ (x a)) := by
    refine MvPolynomial.ringHom_ext (fun w => ?_) fun i => ?_
    · ext j
      simp [IntegralPolynomialModel.witt_vector_mv_polynomial_eval, WittVector.map_coeff, hφ]
    · simp [IntegralPolynomialModel.witt_vector_mv_polynomial_eval]
  exact RingHom.congr_fun e P

private theorem witt_eval_coeff_lt {α S : Type} [CommRing S] [Algebra K S]
    {x x' : α → WittVector p S} {N : ℕ}
    (h : ∀ a, WittVector.truncate N (x a) = WittVector.truncate N (x' a))
    (P : MvPolynomial α (WittVector p K)) {j : ℕ} (hj : j < N) :
    (IntegralPolynomialModel.witt_vector_mv_polynomial_eval p K x P).coeff j = (IntegralPolynomialModel.witt_vector_mv_polynomial_eval p K x' P).coeff j := by
  have e : (WittVector.truncate N).comp (IntegralPolynomialModel.witt_vector_mv_polynomial_eval p K x) =
      (WittVector.truncate N).comp (IntegralPolynomialModel.witt_vector_mv_polynomial_eval p K x') :=
    MvPolynomial.ringHom_ext
        (fun w => by simp [IntegralPolynomialModel.witt_vector_mv_polynomial_eval]) fun i => by simpa [IntegralPolynomialModel.witt_vector_mv_polynomial_eval] using h i
  exact MultivariatePolynomialTheory.truncate_eq_iff_coeff_eq.1 (RingHom.congr_fun e P) j hj

variable (p K n ι) in
private def witt_column_lift : WittCoordinateLift p ι (Pol_101 (IntegralPolynomialModel.polynomial_coordinate_index K n ι) fun _ : ι => n) :=
  WittCoordinateLift.map (C : IntegralPolynomialModel.polynomial_coordinate_index K n ι →+* Pol_101 (IntegralPolynomialModel.polynomial_coordinate_index K n ι)
      fun _ : ι => n) (exists_universal_support_polynomial p (fun _ : ι => n) K)

variable (p K n ι) in
private def integral_polynomial_atlas : WittCoordinateLift p ι (Pol_101 (IntegralPolynomialModel.polynomial_coordinate_index K n ι) fun _ : ι => n) :=
  witt_column_lift p K n ι + exists_universal_support_polynomial p (fun _ : ι => n) (IntegralPolynomialModel.polynomial_coordinate_index K n ι)

private theorem witt_eval_coeff_eq (P : MvPolynomial ι (WittVector p K)) {j : ℕ} (hj : j < n) :
    eventually_distance_bound_of_rationality p (fun _ : ι => n) K ((IntegralPolynomialModel.witt_vector_mv_polynomial_eval p K (exists_universal_support_polynomial p (fun _ : ι => n) K) P).coeff j) =
      (IntegralPolynomialModel.witt_vector_mv_polynomial_eval p K (integral_polynomial_atlas p K n ι) P).coeff j := by
  change (WittVector.map (ev K (fun _ : ι => n) (integral_polynomial_atlas p K n ι) :
      IntegralPolynomialModel.polynomial_coordinate_index K n ι →+* Pol_101 (IntegralPolynomialModel.polynomial_coordinate_index K n ι)
          fun _ : ι => n) (IntegralPolynomialModel.witt_vector_mv_polynomial_eval p K (exists_universal_support_polynomial p _ K) P)).coeff j = _
  rw [map_witt_polynomial_eval_1 _ (fun a => by simp)]
  exact witt_eval_coeff_lt (fun l => truncate_eval_universal_witt (integral_polynomial_atlas p K n ι) l) P hj

private theorem witt_eval_column_lift (P : MvPolynomial ι (WittVector p K)) :
    IntegralPolynomialModel.witt_vector_mv_polynomial_eval p K (witt_column_lift p K n ι) P =
      WittVector.map (C : IntegralPolynomialModel.polynomial_coordinate_index K n ι →+* Pol_101 (IntegralPolynomialModel.polynomial_coordinate_index K n ι)
          fun _ : ι => n)
        (IntegralPolynomialModel.witt_vector_mv_polynomial_eval p K (exists_universal_support_polynomial p (fun _ : ι => n) K) P) :=
  (map_witt_polynomial_eval_1 _ (fun a => (MvPolynomial.algebraMap_apply a).symm) _ P).symm

private theorem witt_coefficient_condition_zero_1 {m : ℕ} (a : WittVector p (Pol_101 (IntegralPolynomialModel.polynomial_coordinate_index K n ι)
    fun _ : ι => n)) :
    MultivariatePolynomial_2.witt_coefficient_condition (polynomial_atlas_family p K n ι) 0 m a := fun _ _ => mem_graded_at_rank_bound.2 fun J => mem_graded_of_bound <| by
  simpa using degree_nonneg_of_effective (p := p) (ω := 1) (fun _ => zero_le_one) J

omit [Fact p.Prime] in
private theorem universal_coordinate_witt_coeff_bound {m : ℕ} (hm : m < n) (l : ι) :
    MultivariatePolynomial_2.witt_coefficient_condition (polynomial_atlas_family p K n ι) 1 m (exists_universal_support_polynomial p
        (fun _ : ι => n) (IntegralPolynomialModel.polynomial_coordinate_index K n ι) l) := fun j hj => by
  classical
  refine mem_graded_at_rank_bound.2 fun J => ?_
  rw [MultivariatePolynomialTheory.coeff_universal_polynomial_of_lt (dep := fun _ : ι => n) (hj.trans_lt hm), coeff_X]
  split_ifs with h
  · refine mem_graded_of_bound ?_
    rw [← h, weight_single_relation, lifted_derivative_eq]
    simp [MultivariatePolynomialTheory.relation_term_of_lt]
  · exact zero_mem _

private theorem constant_mem_atlas_filtration_zero (a : K) :
    algebraMap K (Pol_101 (IntegralPolynomialModel.polynomial_coordinate_index K n ι) fun _ : ι => n) a ∈ (polynomial_atlas_filtration p K n ι).F 0 :=
  local_bound_sub_rank.2 fun J => by
    classical
    rw [MvPolynomial.algebraMap_apply, coeff_C]
    split_ifs with h
    · rw [← h, weighted_rank_zero, MvPolynomial.algebraMap_eq]; exact constant_mem_unit_weight_filtration a (by simp)
    · exact zero_mem _

private theorem witt_column_lift_coeff_condition {m : ℕ} (hm : m < n) (l : ι) :
    MultivariatePolynomial_2.witt_coefficient_condition (polynomial_atlas_filtration p K n ι) 1 m (witt_column_lift p K n ι l) := fun j hj => by
  classical
  refine local_bound_sub_rank.2 fun J => ?_
  simp only [witt_column_lift, WittCoordinateLift.map, WittVector.map_coeff,
    MultivariatePolynomialTheory.coeff_universal_polynomial_of_lt (dep := fun _ : ι => n) (hj.trans_lt hm), coeff_C]
  split_ifs with h
  · rw [← h, weighted_rank_zero, sub_zero]
    exact variable_mem_weight_filtration_const_two _ (le_of_eq (by rw [lifted_derivative_eq]; simp [MultivariatePolynomialTheory.relation_term_of_lt]))
  · exact zero_mem _

private theorem universal_coordinate_atlas_coeff_bound {m : ℕ} (hm : m < n) (l : ι) :
    MultivariatePolynomial_2.witt_coefficient_condition (polynomial_atlas_filtration p K n ι) 1 m (exists_universal_support_polynomial p
        (fun _ : ι => n) (IntegralPolynomialModel.polynomial_coordinate_index K n ι) l) := fun j hj => by
  classical
  refine local_bound_sub_rank.2 fun J => ?_
  rw [MultivariatePolynomialTheory.coeff_universal_polynomial_of_lt (dep := fun _ : ι => n) (hj.trans_lt hm), coeff_X]
  split_ifs with h
  · rw [← h, weight_single_relation, lifted_derivative_eq]
    exact one_mem_weight_filtration_zero_1 (by simp [MultivariatePolynomialTheory.relation_term_of_lt])
  · exact zero_mem _

private theorem witt_coefficients_of_degree_bound {m : ℕ} {z : ι → WittVector p (Pol_101 (IntegralPolynomialModel.polynomial_coordinate_index K n ι)
    fun _ : ι => n)}
    (hz : ∀ l, MultivariatePolynomial_2.witt_coefficient_condition (polynomial_atlas_filtration p K n ι) 1 m (z l)) (c : ℕ) (P : MvPolynomial ι (WittVector p K))
    (hP : P.totalDegree ≤ c) : MultivariatePolynomial_2.witt_coefficient_condition (polynomial_atlas_filtration p K n ι) c m (IntegralPolynomialModel.witt_vector_mv_polynomial_eval p K z P) := by
  classical
  rw [P.as_sum, map_sum]
  refine MultivariatePolynomial_2.witt_coefficient_condition.pol_100 fun a ha => ?_
  rw [IntegralPolynomialModel.witt_vector_mv_polynomial_eval, eval₂Hom_monomial]
  have h1 : MultivariatePolynomial_2.witt_coefficient_condition (polynomial_atlas_filtration p K n ι) 0 m (WittVector.map (algebraMap K _) (P.coeff a)) :=
    MultivariatePolynomial_2.witt_coefficient_condition.algebraic_relation_of_cofinite_specializations (fun w => constant_mem_atlas_filtration_zero w) (P.coeff a)
  have h2 := witt_coefficient_condition_prod_pow (m := m) a.support z (fun l => a l) (γ := 1) fun l _ => hz l
  refine (h1.mul h2).mono polynomial_atlas_filtration_monotone ?_
  have : ((∑ l ∈ a.support, a l : ℕ) : ℤ) ≤ c := by exact_mod_cast (le_totalDegree ha).trans hP
  linarith

private theorem witt_column_lift_eval {m : ℕ} (hm : m < n) (P : MvPolynomial ι (WittVector p K)) :
    MultivariatePolynomial_2.witt_coefficient_condition (polynomial_atlas_family p K n ι) 1 m
      (IntegralPolynomialModel.witt_vector_mv_polynomial_eval p K (integral_polynomial_atlas p K n ι) P - IntegralPolynomialModel.witt_vector_mv_polynomial_eval p K (witt_column_lift p K n ι)
          P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp only [IntegralPolynomialModel.witt_vector_mv_polynomial_eval, eval₂Hom_C, sub_self]; exact MultivariatePolynomial_2.witt_coefficient_condition.exists_bounded_local_ideal_expansion
  | add P Q hP hQ => rw [map_add, map_add, add_sub_add_comm]; exact hP.add hQ
  | mul_X P l hP =>
    have e : IntegralPolynomialModel.witt_vector_mv_polynomial_eval p K (integral_polynomial_atlas p K n ι) (P * X l) -
          IntegralPolynomialModel.witt_vector_mv_polynomial_eval p K (witt_column_lift p K n ι) (P * X l) =
        IntegralPolynomialModel.witt_vector_mv_polynomial_eval p K (integral_polynomial_atlas p K n ι) P * exists_universal_support_polynomial p
            (fun _ : ι => n) (IntegralPolynomialModel.polynomial_coordinate_index K n ι) l +
          (IntegralPolynomialModel.witt_vector_mv_polynomial_eval p K (integral_polynomial_atlas p K n ι) P - IntegralPolynomialModel.witt_vector_mv_polynomial_eval p K (witt_column_lift p K n
              ι) P) *
            witt_column_lift p K n ι l := by
      simp only [map_mul, IntegralPolynomialModel.witt_vector_mv_polynomial_eval, eval₂Hom_X', integral_polynomial_atlas, Pi.add_apply]
      ring
    rw [e]
    exact (((witt_coefficient_condition_zero_1 _).mul (universal_coordinate_witt_coeff_bound hm l)).ideal_morphism_transport (zero_add 1)).add
      ((hP.mul (witt_coefficient_condition_zero_1 _)).ideal_morphism_transport (add_zero 1))

private theorem coeff_mem_witt_weight_submodule {r : WittCoordinateLift p κ (IntegralPolynomialModel.polynomial_coordinate_index K n ι)} (i : κ) {j : ℕ} (hj :
    j < n)
    {lo hi e : ℝ} (hl : lo ≤ (p : ℝ) ^ j * polynomial_bound_constant_1 p n) (hh : (p : ℝ) ^ j * polynomial_bound_constant_1 p n ≤ hi)
    (he : 0 ≤ e) : (r i).coeff j ∈ witt_weight_submodule_2 K r lo hi e := by
  have h1 : (r i).coeff j ∈ (weighted_polynomial_submodule_1 p (fun _ : κ => n) K 1 lo ⊓ weight_filtration_1 p (fun _ : κ => n) K 1 hi).map
      (ev K (fun _ : κ => n) r).toLinearMap :=
    Submodule.mem_map.2 ⟨X (MultivariatePolynomialTheory.relation_term_of_lt i j hj), Submodule.mem_inf.2
      ⟨mem_unit_weight_polynomial_submodule _ (by rwa [lifted_derivative_eq]), variable_mem_weight_filtration_const_two _ (by rwa [lifted_derivative_eq])⟩, ev_variable r _⟩
  have h := Submodule.mul_mem_mul h1
    (one_mem_weight_filtration_zero_1 (p := p) (dep := fun _ : ι => n) (K := K) (ω := 1) he)
  rwa [mul_one] at h

private theorem coordinate_mem_filtration_prime_power {r : WittCoordinateLift p κ (IntegralPolynomialModel.polynomial_coordinate_index K n ι)} {c : ℝ} (hc : 0 ≤ c)
    (i : κ) {j : ℕ}
    (hj : j < n) :
    (C ((r i).coeff j) : Pol_101 (IntegralPolynomialModel.polynomial_coordinate_index K n ι)
        fun _ : ι => n) ∈ (polynomial_model_filtration K r c).F ((p : ℤ) ^ j) :=
  graded_parameter_difference.2 fun J => by
    classical
    rw [coeff_C]
    split_ifs with h
    · rw [← h, weighted_rank_zero, sub_zero, sub_zero]
      exact coeff_mem_witt_weight_submodule i hj (by push_cast; rfl) (by push_cast; rfl)
        (mul_nonneg hc (mul_nonneg (by positivity) polynomial_bound_nonneg))
    · exact zero_mem _

variable (F : κ → MvPolynomial ι (WittVector p K)) (c : ℕ)

private theorem universal_eval_coeff_mem_filtration (hF : ∀ i, (F i).totalDegree ≤ c) (i : κ) {j : ℕ}
    (hj : j < n) :
    eventually_distance_bound_of_rationality p (fun _ : ι => n) K ((IntegralPolynomialModel.witt_vector_mv_polynomial_eval p K (exists_universal_support_polynomial p (fun _ : ι => n) K) (F i)).coeff j) ∈
      (polynomial_model_filtration K
          (fun i => IntegralPolynomialModel.witt_vector_mv_polynomial_eval p K (exists_universal_support_polynomial p (fun _ : ι => n) K) (F i)) c).F
        ((p : ℤ) ^ j) := by
  have hm : n - 1 < n := by omega
  set G := IntegralPolynomialModel.witt_vector_mv_polynomial_eval p K (integral_polynomial_atlas p K n ι) (F i) - IntegralPolynomialModel.witt_vector_mv_polynomial_eval p K (witt_column_lift p
      K n ι) (F i)
  have hT : MultivariatePolynomial_2.witt_coefficient_condition (polynomial_atlas_filtration p K n ι) c (n - 1) G := by
    simp only [G, sub_eq_add_neg]
    exact (witt_coefficients_of_degree_bound (fun l => (witt_column_lift_coeff_condition hm l).add (universal_coordinate_atlas_coeff_bound hm l))
      c _ (hF i)).add (witt_coefficients_of_degree_bound (witt_column_lift_coeff_condition hm) c _ (hF i)).exi_106
  have hG : MultivariatePolynomial_2.witt_coefficient_condition (polynomial_model_filtration K
      (fun i => IntegralPolynomialModel.witt_vector_mv_polynomial_eval p K (exists_universal_support_polynomial p (fun _ : ι => n) K) (F i)) c) 1
      (n - 1) G := fun j' hj' =>
    mem_rescaled_filtration (witt_column_lift_eval hm (F i) j' hj') (hT j' hj') (by push_cast; ring) (by positivity)
  have hY : MultivariatePolynomial_2.witt_coefficient_condition (polynomial_model_filtration K
      (fun i => IntegralPolynomialModel.witt_vector_mv_polynomial_eval p K (exists_universal_support_polynomial p (fun _ : ι => n) K) (F i)) c) 1
      (n - 1) (IntegralPolynomialModel.witt_vector_mv_polynomial_eval p K (witt_column_lift p K n ι) (F i)) := fun j' hj' => by
    rw [witt_eval_column_lift, WittVector.map_coeff, one_mul]
    exact coordinate_mem_filtration_prime_power (Nat.cast_nonneg c) i (by omega)
  simpa [G, witt_eval_coeff_eq _ hj] using (hY.add hG) j (by omega)

private theorem universal_eval_weight_bound (hF : ∀ i, (F i).totalDegree ≤ c) (a : Mat_100 fun _ : κ => n) :
    eventually_distance_bound_of_rationality p (fun _ : ι => n) K (ev K (fun _ : κ => n)
            (fun i => IntegralPolynomialModel.witt_vector_mv_polynomial_eval p K (exists_universal_support_polynomial p (fun _ : ι => n) K) (F i)) (monomial a 1)) ∈
      (polynomial_model_filtration K (fun i => IntegralPolynomialModel.witt_vector_mv_polynomial_eval p K (exists_universal_support_polynomial p (fun _ : ι => n) K) (F i)) c).F
        (∑ v ∈ a.support, (a v : ℤ) * (p : ℤ) ^ v.1.2) := by
  rw [ev, aeval_monomial, map_one, one_mul, map_finsuppProd]
  simp only [map_pow]
  exact prod_pow_mem_filtration_1 _ a.support _ (fun v => a v) _ fun v _ =>
    universal_eval_coeff_mem_filtration F c hF v.1.1 v.2

omit [Fact p.Prime] in
private theorem adjoint_weight_eq_scaled_weight (a : Mat_100 fun _ : κ => n) :
    finrank_adjoin_le_card_of_galois_labels p 1 a = ((∑ v ∈ a.support, (a v : ℤ) * (p : ℤ) ^ v.1.2 : ℤ) : ℝ) * polynomial_bound_constant_1 p n := by
  rw [finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_apply, Finsupp.sum]
  push_cast
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [lifted_derivative_eq]
  simp only [Pi.one_apply, one_mul, nsmul_eq_mul]
  ring

private theorem weighted_monomial_product_bound [Finite ι] (hF : ∀ i, (F i).totalDegree ≤ c) (k : ℕ)
    (t b : ℝ) (I : Mat_100 fun _ : ι => n) (a : Mat_100 fun _ : κ => n) (global_bound_of_local_estimates : t ≤ finrank_adjoin_le_card_of_galois_labels p 1 a)
    (hak : finrank_adjoin_le_card_of_galois_labels p 1 a ≤ k) {B : IntegralPolynomialModel.polynomial_coordinate_index K n ι} (hB : B ∈ weight_filtration_1 p
        (fun _ : ι => n) K 1 b) :
    D p K I (ev K
        (fun _ : κ => n) (fun i => IntegralPolynomialModel.witt_vector_mv_polynomial_eval p K (exists_universal_support_polynomial p (fun _ : ι => n) K) (F i))
        (monomial a 1) * B) ∈
      witt_weight_submodule_2 K (fun i => IntegralPolynomialModel.witt_vector_mv_polynomial_eval p K (exists_universal_support_polynomial p (fun _ : ι => n) K) (F i)) (t - finrank_adjoin_le_card_of_galois_labels p 1 I) k
        (b + c * k) := by
  classical
  have := Fintype.ofFinite ι
  rw [derivative_mul_antidiagonal]
  refine sum_mem fun x hx => ?_
  have hx' : finrank_adjoin_le_card_of_galois_labels p 1 x.1 + finrank_adjoin_le_card_of_galois_labels p 1 x.2 = finrank_adjoin_le_card_of_galois_labels p 1 I := by
    rw [← adjoin_rank_subadditivity, Finset.HasAntidiagonal.mem_antidiagonal.1 hx]
  have h1 := graded_parameter_difference.1 (universal_eval_weight_bound F c hF a) x.1
  rw [← adjoint_weight_eq_scaled_weight] at h1
  have h3 := mul_mem_witt_weight_submodule h1 (derivative_mem_weight_filtration_2 x.2 hB)
  have hx1 : 0 ≤ finrank_adjoin_le_card_of_galois_labels p 1 x.1 := degree_nonneg_of_effective (ω := 1) (fun _ => zero_le_one) _
  have hx2 : 0 ≤ finrank_adjoin_le_card_of_galois_labels p 1 x.2 := degree_nonneg_of_effective (ω := 1) (fun _ => zero_le_one) _
  have h_loc_24255 : (c : ℝ) * finrank_adjoin_le_card_of_galois_labels p 1 a ≤ c * k := mul_le_mul_of_nonneg_left hak (Nat.cast_nonneg c)
  exact witt_weight_submodule_mono (by linarith) hak (by linarith) h3

end expansion

theorem integral_witt_polynomial_model (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) :
    IntegralPolynomialModel.witt_weight_filtration_derivative_bound p K n := by
  intro ι κ _ _ F c k t b I A hF hA
  classical
  refine Submodule.mul_induction_on hA (fun x hx y hy => ?_) fun x y hx hy => ?_
  · obtain ⟨Q, hQ, rfl⟩ := Submodule.mem_map.1 hx
    rw [Q.as_sum, map_sum, Finset.sum_mul, map_sum]
    refine sum_mem fun a ha => ?_
    have e : monomial a (Q.coeff a) = Q.coeff a • monomial a 1 := by
      rw [smul_monomial, smul_eq_mul, mul_one]
    rw [e, map_smul, smul_mul_assoc, map_smul]
    exact Submodule.smul_mem _ _ (weighted_monomial_product_bound F c hF k t b I a
      (mem_filtration_iff_support.1 (Submodule.mem_inf.1 hQ).1 a ha) (mem_iff_support_weight_le.1 (Submodule.mem_inf.1 hQ).2 a ha) hy)
  · rw [map_add]; exact add_mem hx hy

end ExplicitBounds_1.PolynomialDegreeBounds_1
