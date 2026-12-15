import P.WittMonomialEvaluationCondition_M04642

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.DifferentialHypotheses
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial ConstantTuple_1
open Ari_102.Pri_101 (BoundedLatticePairs)

namespace monomial_evaluation_condition

section gen
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]

theorem weight_add_1 (ω₁ ω₂ : ι → ℝ) (a : Mat_100 dep) :
    finrank_adjoin_le_card_of_galois_labels p (fun l => ω₁ l + ω₂ l) a = finrank_adjoin_le_card_of_galois_labels p ω₁ a + finrank_adjoin_le_card_of_galois_labels p ω₂ a := by
  induction a using Finsupp.induction_linear with
  | zero => simp [finrank_adjoin_le_card_of_galois_labels]
  | add a b ha hb => rw [support_partial_degree_add, support_partial_degree_add, support_partial_degree_add, ha, hb]; ring
  | single v c => simp only [finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_single, nsmul_eq_mul]; ring

theorem adjoint_weight_eq_scaled_weight [DecidableEq ι] {n : ℕ} (hn : ∀ l, dep l ≤ n) (T : Finset ι) (a : Mat_100 dep) :
    finrank_adjoin_le_card_of_galois_labels p (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero T) a = (Finsupp.weight (weighted_monomial_index p n T) a : ℝ) * p / (p : ℝ) ^ n := by
  have h := weight_mul_prime_eq (p := p) hn T a
  have hp : (0 : ℝ) < (p : ℝ) ^ n := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) n
  rw [h]; field_simp

omit [Fact p.Prime] in
theorem eval_monomial_mem_weight_filtration {S : Type} [CommRing S] [Algebra K S] (Φ : MultivariatePolynomial_2.Mri_100 S)
    (hK : ∀ c : K, algebraMap K S c ∈ Φ.F 0) (u : RelationTerm dep → ℤ) (z : WittCoordinateLift p ι S)
    (hz : ∀ v : RelationTerm dep, (z v.1.1).coeff v.1.2 ∈ Φ.F (u v)) (a : Mat_100 dep) :
    ev K dep z (monomial a 1) ∈ Φ.F (Finsupp.weight u a) :=
  MultivariatePolynomial_2.Mri_100.eval_mem_complexity_filtration Φ hK u _ _ _ (fun v _ => hz v) fun b hb => by
    rw [Finset.mem_singleton.1 (support_monomial_subset hb)]

theorem mem_negative_weight_filtration_zero {σ : Type} (w : σ → ℕ) (P : MvPolynomial σ K) :
    P ∈ (MultivariatePolynomial_2.weighted_polynomial_filtration_1 K fun v => -(w v : ℤ)).F 0 := MultivariatePolynomial_2.mem_weight_filtration_iff_1.2 fun a _ => by
  simp only [Finsupp.weight_apply, Finsupp.sum]
  exact Finset.sum_nonpos fun v _ => by simp; positivity
end gen

section weights
variable {σ : Type}

theorem weight_neg_monomial_index (w : σ → ℕ) (a : σ →₀ ℕ) :
    Finsupp.weight (fun v => -(w v : ℤ)) a = -(Finsupp.weight w a : ℤ) := by
  rw [← MultivariatePolynomial_2.weight_int_cast]
  simp [Finsupp.weight_apply, Finsupp.sum, Finset.sum_neg_distrib]

theorem weight_integer_scale (c : ℤ) (w : σ → ℕ) (a : σ →₀ ℕ) :
    Finsupp.weight (fun v => c * (w v : ℤ)) a = c * (Finsupp.weight w a : ℤ) := by
  rw [← MultivariatePolynomial_2.weight_int_cast]
  simp [Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, mul_left_comm]
end weights

section subst
variable {p : ℕ} [Fact p.Prime] {S R σ : Type} [CommRing S] [CommRing R] {Φ : MultivariatePolynomial_2.Mri_100 S} {m : ℕ}

theorem witt_polynomial_filtration_bound (hm : Monotone Φ.F) (f : R →+* WittVector p S) (hf : ∀ a, MultivariatePolynomial_2.witt_coefficient_condition Φ 0 m (f a))
    {u : σ → WittVector p S} {γ : ℤ} (hγ : 0 ≤ γ) (hu : ∀ i, MultivariatePolynomial_2.witt_coefficient_condition Φ γ m (u i))
    {P : MvPolynomial σ R} {e₀ : ℕ} (hP : P.totalDegree ≤ e₀) : MultivariatePolynomial_2.witt_coefficient_condition Φ (e₀ * γ) m (eval₂ f u P) := by
  rw [eval₂_eq]
  refine MultivariatePolynomial_2.witt_coefficient_condition.pol_100 fun a ha => ?_
  have height_bound_prod : ∀ t : Finset σ, MultivariatePolynomial_2.witt_coefficient_condition Φ (((∑ i ∈ t, a i : ℕ) : ℤ) * γ) m (∏ i ∈ t, u i ^ a i) := by
    classical
    intro t
    induction t using Finset.induction_on with
    | empty => simpa using MultivariatePolynomial_2.witt_coefficient_condition.tendsto_of_flat_valuation_transfer
    | insert i t hi ih =>
      rw [Finset.sum_insert hi, Finset.prod_insert hi]
      exact (((hu i).pow (a i)).mul ih).ideal_morphism_transport (by push_cast; ring)
  refine ((hf _).mul (height_bound_prod a.support)).mono hm ?_
  rw [zero_add]
  have h : ∑ i ∈ a.support, a i ≤ e₀ := (le_totalDegree ha).trans hP
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) hγ

theorem witt_coefficient_bound_of_perturbation (hm : Monotone Φ.F) (f : R →+* WittVector p S) (hf : ∀ a, MultivariatePolynomial_2.witt_coefficient_condition Φ 0 m (f a))
    {u c : σ → WittVector p S} {γ : ℤ} (hγ : γ ≤ 0) (hc : ∀ i, MultivariatePolynomial_2.witt_coefficient_condition Φ 0 m (c i))
    (hu : ∀ i, MultivariatePolynomial_2.witt_coefficient_condition Φ γ m (u i - c i)) (P : MvPolynomial σ R) :
    MultivariatePolynomial_2.witt_coefficient_condition Φ γ m (eval₂ f u P - eval₂ f c P) := by
  have hu0 : ∀ i, MultivariatePolynomial_2.witt_coefficient_condition Φ 0 m (u i) := fun i => by
    simpa using ((hu i).mono hm hγ).add (hc i)
  induction P using MvPolynomial.induction_on with
  | C a => simpa using MultivariatePolynomial_2.witt_coefficient_condition.exists_bounded_local_ideal_expansion
  | add P Q hP hQ =>
    have e : eval₂ f u (P + Q) - eval₂ f c (P + Q) = (eval₂ f u P - eval₂ f c P) + (eval₂ f u Q - eval₂ f c Q) := by
      rw [eval₂_add, eval₂_add]; ring
    rw [e]
    exact hP.add hQ
  | mul_X P i hP =>
    have e : eval₂ f u (P * X i) - eval₂ f c (P * X i) =
        (eval₂ f u P - eval₂ f c P) * u i + eval₂ f c P * (u i - c i) := by
      rw [eval₂_mul, eval₂_mul, eval₂_X, eval₂_X]; ring
    have h_loc_21733 : MultivariatePolynomial_2.witt_coefficient_condition Φ 0 m (eval₂ f c P) := by
      simpa using witt_polynomial_filtration_bound hm f hf le_rfl hc (le_refl P.totalDegree)
    rw [e]
    exact ((hP.mul (hu0 i)).ideal_morphism_transport (add_zero γ)).add ((h_loc_21733.mul (hu i)).ideal_morphism_transport (zero_add γ))
end subst

section finite_variables_of_polynomial
variable {ι κ : Type} [Fintype ι] [Fintype κ] {n s : ℕ} (p : ℕ) [Fact p.Prime]

def binary_index_degree (κ : Type) (n : ℕ) : Bool × κ → ℕ := fun _ => n

omit [Fintype ι] [Fintype κ] in
variable {p} in
theorem prime_family_index_le (hn : 0 < n) (l : CompatibleLevelOperators ι κ Unit s) : summand_degree ι κ Unit n s l ≤ n := by
  unfold summand_degree; split <;> omega

variable (s) in
def tagged_witt_lift (ρ : κ → MvPolynomial ι (witt_vector_ring p)) : WittCoordinateLift p (Bool × κ) (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (summand_degree ι κ Unit n s)) :=
  fun eval_eq_zero_of_aeval_eq_zero_of_indep =>
  if eval_eq_zero_of_aeval_eq_zero_of_indep.1 then eval₂ (WittVector.map C) (fun m => exists_universal_support_polynomial p (summand_degree ι κ Unit n s) (PrimeLocalAnalysis.padic_matrix_set_transform p) (.inl m)) (ρ eval_eq_zero_of_aeval_eq_zero_of_indep.2) -
      exists_universal_support_polynomial p (summand_degree ι κ Unit n s) (PrimeLocalAnalysis.padic_matrix_set_transform p) (.inr (.inl eval_eq_zero_of_aeval_eq_zero_of_indep.2))
  else exists_universal_support_polynomial p (summand_degree ι κ Unit n s) (PrimeLocalAnalysis.padic_matrix_set_transform p) (.inr (.inl eval_eq_zero_of_aeval_eq_zero_of_indep.2))

theorem witt_condition_universal_polynomial {τ : Type} [Fintype τ] [DecidableEq τ] {dep : τ → ℕ} (l : τ) (hl : dep l = n) (m : ℕ) :
    MultivariatePolynomial_2.witt_coefficient_condition (witt_coefficient_filtration p dep (PrimeLocalAnalysis.padic_matrix_set_transform p) n Finset.univ) 1 m (exists_universal_support_polynomial p dep (PrimeLocalAnalysis.padic_matrix_set_transform p) l) := by
  have h := witt_coeff_universal_support (p := p) (K := PrimeLocalAnalysis.padic_matrix_set_transform p) (dep := dep) (n := n) Finset.univ l m
  simpa [hl] using h

theorem witt_atlas_estimate {τ : Type} [Fintype τ] [DecidableEq τ] {dep : τ → ℕ} (m : ℕ) (a : witt_vector_ring p) :
    MultivariatePolynomial_2.witt_coefficient_condition (witt_coefficient_filtration p dep (PrimeLocalAnalysis.padic_matrix_set_transform p) n Finset.univ) 0 m
      (WittVector.map (C : PrimeLocalAnalysis.padic_matrix_set_transform p →+* Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) dep) a) := fun j _ => by
  rw [WittVector.map_coeff, zero_mul]
  exact MultivariatePolynomial_2.constant_mem_weight_zero_2 _ _

theorem witt_polynomial_substitution_bound_1 {k : ℕ} (hk : 1 ≤ k) (ρ : κ → MvPolynomial ι (witt_vector_ring p)) (hρ : ∀ c, (ρ c).totalDegree ≤ k)
    (eval_eq_zero_of_aeval_eq_zero_of_indep : Bool × κ) (m : ℕ) :
    MultivariatePolynomial_2.witt_coefficient_condition (witt_coefficient_filtration p (summand_degree ι κ Unit n s) (PrimeLocalAnalysis.padic_matrix_set_transform p) n Finset.univ) (k : ℤ) m (tagged_witt_lift s p ρ eval_eq_zero_of_aeval_eq_zero_of_indep) := by
  have hm : Monotone (witt_coefficient_filtration p (summand_degree ι κ Unit n s) (PrimeLocalAnalysis.padic_matrix_set_transform p) n Finset.univ).F := MultivariatePolynomial_2.monotone_weight_filtration _
  have hk' : (1 : ℤ) ≤ k := by exact_mod_cast hk
  have hy := (witt_condition_universal_polynomial (τ := CompatibleLevelOperators ι κ Unit s) (dep := summand_degree ι κ Unit n s) p (.inr (.inl eval_eq_zero_of_aeval_eq_zero_of_indep.2)) rfl m).mono hm hk'
  unfold tagged_witt_lift
  split_ifs
  · have hr := witt_polynomial_filtration_bound hm _ (witt_atlas_estimate p m) zero_le_one
      (fun l => witt_condition_universal_polynomial (τ := CompatibleLevelOperators ι κ Unit s) (dep := summand_degree ι κ Unit n s) p (.inl l) rfl m) (hρ eval_eq_zero_of_aeval_eq_zero_of_indep.2)
    rw [sub_eq_add_neg]
    exact (hr.ideal_morphism_transport (by ring)).add hy.exi_106
  · exact hy
end finite_variables_of_polynomial

section split
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ] {n s : ℕ} (p : ℕ) [Fact p.Prime]

variable (κ) in
def tagged_indices : Finset (Bool × κ) := Finset.univ.filter fun eval_eq_zero_of_aeval_eq_zero_of_indep => eval_eq_zero_of_aeval_eq_zero_of_indep.1 = false
variable (κ) in
def tagged_variable_set : Finset (Bool × κ) := Finset.univ.filter fun eval_eq_zero_of_aeval_eq_zero_of_indep => eval_eq_zero_of_aeval_eq_zero_of_indep.1 = true

theorem relation_polynomial_coeff_eq_variable {τ : Type} {dep : τ → ℕ} (l : τ) {j : ℕ} (hj : j < dep l) :
    (exists_universal_support_polynomial p dep (PrimeLocalAnalysis.padic_matrix_set_transform p) l).coeff j = X (⟨(l, j), hj⟩ : RelationTerm dep) := by
  simp only [exists_universal_support_polynomial, WittVector.coeff_mk]; exact dite_eq_left hj

theorem coeff_zero_of_depth_le {τ : Type} {dep : τ → ℕ} (l : τ) {j : ℕ} (hj : ¬ j < dep l) :
    (exists_universal_support_polynomial p dep (PrimeLocalAnalysis.padic_matrix_set_transform p) l).coeff j = 0 := by
  simp only [exists_universal_support_polynomial, WittVector.coeff_mk]; exact dite_eq_right hj

theorem universal_polynomial_weight_bound {τ : Type} [Fintype τ] [DecidableEq τ] {dep : τ → ℕ} (l : τ) (hl : dep l = n) (m : ℕ) :
    MultivariatePolynomial_2.witt_coefficient_condition (MultivariatePolynomial_2.weighted_polynomial_filtration_1 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun v : RelationTerm dep => -(weighted_monomial_index p n Finset.univ v : ℤ)) (-1) m
      (exists_universal_support_polynomial p dep (PrimeLocalAnalysis.padic_matrix_set_transform p) l) := by
  intro j _
  by_cases hj : j < dep l
  · rw [relation_polynomial_coeff_eq_variable p l hj]
    have hw : -1 * (p : ℤ) ^ j = -(weighted_monomial_index p n Finset.univ (⟨(l, j), hj⟩ : RelationTerm dep) : ℤ) := by
      simp [weighted_monomial_index, hl]
    rw [hw]; exact MultivariatePolynomial_2.variable_mem_weighted_polynomial_filtration _ _
  · rw [coeff_zero_of_depth_le p l hj]; exact zero_mem _

theorem weighted_monomial_index_neg (ρ : κ → MvPolynomial ι (witt_vector_ring p)) (v : RelationTerm (binary_index_degree κ n)) :
    (tagged_witt_lift s p ρ v.1.1).coeff v.1.2 ∈
      (MultivariatePolynomial_2.weighted_polynomial_filtration_1 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun w : RelationTerm (summand_degree ι κ Unit n s) =>
        -(weighted_monomial_index p n (compatible_level_operator_set (ι := ι) (φ := Unit) (s := s) κ) w : ℤ)).F (-(weighted_monomial_index p n (tagged_indices κ) v : ℤ)) := by
  obtain ⟨⟨⟨b, c⟩, j⟩, hj⟩ := v
  dsimp only
  cases b
  · have hj' : j < summand_degree ι κ Unit n s (.inr (.inl c)) := hj
    have hc : (tagged_witt_lift s p ρ (false, c)).coeff j = X (⟨(.inr (.inl c), j), hj'⟩ : RelationTerm (summand_degree ι κ Unit n s)) :=
      relation_polynomial_coeff_eq_variable p (dep := summand_degree ι κ Unit n s) (.inr (.inl c)) hj'
    have h1 : (false, c) ∈ tagged_indices κ := by simp [tagged_indices]
    have h2 : (.inr (.inl c) : CompatibleLevelOperators ι κ Unit s) ∈ compatible_level_operator_set (ι := ι) (φ := Unit) (s := s) κ := by simp [compatible_level_operator_set]
    have hw : (weighted_monomial_index p n (tagged_indices κ) (⟨((false, c), j), hj⟩ : RelationTerm (binary_index_degree κ n)) : ℤ) =
        weighted_monomial_index p n (compatible_level_operator_set (ι := ι) (φ := Unit) (s := s) κ) (⟨(.inr (.inl c), j), hj'⟩ : RelationTerm (summand_degree ι κ Unit n s)) := by
      simp only [weighted_monomial_index]; rw [ite_eq_left h1, ite_eq_left h2]; rfl
    rw [hc, hw]; exact MultivariatePolynomial_2.variable_mem_weighted_polynomial_filtration _ _
  · have hw : (weighted_monomial_index p n (tagged_indices κ) (⟨((true, c), j), hj⟩ : RelationTerm (binary_index_degree κ n)) : ℤ) = 0 := by
      simp [weighted_monomial_index, tagged_indices]
    rw [hw]; exact mem_negative_weight_filtration_zero _ _

theorem witt_filtration_monotone_2 {τ : Type} [Fintype τ] [DecidableEq τ] {dep : τ → ℕ} (T : Finset τ)
    (y : WittCoordinateLift p τ (PrimeLocalAnalysis.padic_matrix_set_transform p)) : Monotone (witt_complexity_filtration dep (PrimeLocalAnalysis.padic_matrix_set_transform p) n T y).F :=
  fun _ _ h _ hP => AddSubgroup.mem_comap.2 (MultivariatePolynomial_2.monotone_weight_filtration _ h (AddSubgroup.mem_comap.1 hP))

theorem mem_complexity_filtration_zero {τ : Type} [Fintype τ] [DecidableEq τ] {dep : τ → ℕ} (T : Finset τ)
    (y : WittCoordinateLift p τ (PrimeLocalAnalysis.padic_matrix_set_transform p)) (P : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) dep) : P ∈ (witt_complexity_filtration dep (PrimeLocalAnalysis.padic_matrix_set_transform p) n T y).F 0 :=
  AddSubgroup.mem_comap.2 (mem_negative_weight_filtration_zero _ _)

theorem witt_lift_mem_complexity_filtration {τ : Type} [Fintype τ] [DecidableEq τ] {dep : τ → ℕ} (T : Finset τ)
    (y : WittCoordinateLift p τ (PrimeLocalAnalysis.padic_matrix_set_transform p)) (m : ℕ) (w : WittVector p (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) dep)) :
    MultivariatePolynomial_2.witt_coefficient_condition (witt_complexity_filtration dep (PrimeLocalAnalysis.padic_matrix_set_transform p) n T y) 0 m w := fun j _ => by
  rw [zero_mul]; exact mem_complexity_filtration_zero p T y _

omit [Fintype κ] [DecidableEq κ] in
variable {p} in
theorem witt_operator_eval_of_full_degree {k : ℕ} (z : ι → witt_vector_ring p) (ρ : κ → MvPolynomial ι (witt_vector_ring p)) (pl : ℕ → ι)
    (v : analytic_ideal_condition_1 ι s (derivation_pairing ι n s k)) (l : CompatibleLevelOperators ι κ Unit s) (hl : summand_degree ι κ Unit n s l = n) :
    witt_operator_eval (s := s) (k := k) n z ρ pl v l = witt_level_entries (s := s) (k := k) n z ρ pl v l := by
  simp only [witt_operator_eval, WittCoordinateLift.frobenius_scaling_of_pow_mem_subring, hl, Nat.sub_self, Function.iterate_zero, id]

variable {p} in
theorem witt_coeff_mem_complexity_filtration {k : ℕ} (z : ι → witt_vector_ring p) (ρ : κ → MvPolynomial ι (witt_vector_ring p)) (pl : ℕ → ι)
    (i : Fin s) (g : ι → Fin (derivation_pairing ι n s k + 1)) (v : RelationTerm (binary_index_degree κ n)) :
    (tagged_witt_lift s p ρ v.1.1).coeff v.1.2 ∈
      (witt_complexity_filtration (summand_degree ι κ Unit n s) (PrimeLocalAnalysis.padic_matrix_set_transform p) n (valuation_test_family (ι := ι) (φ := Unit) κ i)
        (witt_operator_eval (s := s) (k := k) n z ρ pl (.inr (.inr (i, g))))).F
        (-(weighted_monomial_index p n (tagged_variable_set κ) v : ℤ)) := by
  set y := witt_operator_eval (s := s) (k := k) n z ρ pl (.inr (.inr (i, g))) with hy
  have h_ne_zero_553 := witt_filtration_monotone_2 p (n := n) (dep := summand_degree ι κ Unit n s) (valuation_test_family (ι := ι) (φ := Unit) κ i) y
  obtain ⟨⟨⟨b, c⟩, j⟩, hj⟩ := v
  dsimp only
  cases b
  · have hw : (weighted_monomial_index p n (tagged_variable_set κ) (⟨((false, c), j), hj⟩ : RelationTerm (binary_index_degree κ n)) : ℤ) = 0 := by
      simp [weighted_monomial_index, tagged_variable_set]
    rw [hw]; exact mem_complexity_filtration_zero p _ _ _
  · have hn : 0 < n := by have : j < n := hj; omega
    have hU : ∀ l : CompatibleLevelOperators ι κ Unit s, l ∈ valuation_test_family (ι := ι) (φ := Unit) κ i → summand_degree ι κ Unit n s l = n →
        MultivariatePolynomial_2.witt_coefficient_condition (witt_complexity_filtration (summand_degree ι κ Unit n s) (PrimeLocalAnalysis.padic_matrix_set_transform p) n (valuation_test_family (ι := ι) (φ := Unit) κ i) y) (-1) (n - 1)
          (exists_universal_support_polynomial p (summand_degree ι κ Unit n s) (PrimeLocalAnalysis.padic_matrix_set_transform p) l -
            WittCoordinateLift.map (C : PrimeLocalAnalysis.padic_matrix_set_transform p →+* Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (summand_degree ι κ Unit n s)) y l) := fun l hl hd => by
      have h := witt_coordinate_difference (p := p) (K := PrimeLocalAnalysis.padic_matrix_set_transform p) (dep := summand_degree ι κ Unit n s) (n := n)
        (valuation_test_family (ι := ι) (φ := Unit) κ i) y l (m := n - 1) (by rw [hd]; omega)
      simpa [hl, hd] using h
    have h3 : eval₂ (WittVector.map C)
        (fun m => WittCoordinateLift.map (C : PrimeLocalAnalysis.padic_matrix_set_transform p →+* Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (summand_degree ι κ Unit n s)) y (.inl m)) (ρ c) =
        WittCoordinateLift.map (C : PrimeLocalAnalysis.padic_matrix_set_transform p →+* Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (summand_degree ι κ Unit n s)) y (.inr (.inl c)) := by
      simp only [WittCoordinateLift.map, hy, witt_operator_eval_of_full_degree z ρ pl _ (.inl _) rfl,
        witt_operator_eval_of_full_degree z ρ pl _ (.inr (.inl c)) rfl, witt_level_entries, MvPolynomial.eval, coe_eval₂Hom]
      rw [hom_eval₂, RingHom.comp_id]
    have hsub := witt_coefficient_bound_of_perturbation h_ne_zero_553 (WittVector.map C) (fun _ => witt_lift_mem_complexity_filtration p _ y _ _) (by norm_num : (-1 : ℤ) ≤ 0)
      (c := fun m => WittCoordinateLift.map (C : PrimeLocalAnalysis.padic_matrix_set_transform p →+* Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (summand_degree ι κ Unit n s)) y (.inl m))
      (u := fun m => exists_universal_support_polynomial p (summand_degree ι κ Unit n s) (PrimeLocalAnalysis.padic_matrix_set_transform p) (.inl m))
      (fun m => witt_lift_mem_complexity_filtration p _ y _ _)
      (fun m => hU (.inl m) (by simp [valuation_test_family]) rfl) (ρ c)
    have hE : MultivariatePolynomial_2.witt_coefficient_condition (witt_complexity_filtration (summand_degree ι κ Unit n s) (PrimeLocalAnalysis.padic_matrix_set_transform p) n (valuation_test_family (ι := ι) (φ := Unit) κ i) y) (-1) (n - 1)
        (tagged_witt_lift s p ρ (true, c)) := by
      have e : tagged_witt_lift s p ρ (true, c) =
          (eval₂ (WittVector.map C) (fun m => exists_universal_support_polynomial p (summand_degree ι κ Unit n s) (PrimeLocalAnalysis.padic_matrix_set_transform p) (.inl m)) (ρ c) -
            eval₂ (WittVector.map C)
              (fun m => WittCoordinateLift.map (C : PrimeLocalAnalysis.padic_matrix_set_transform p →+* Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (summand_degree ι κ Unit n s)) y (.inl m)) (ρ c)) +
          -(exists_universal_support_polynomial p (summand_degree ι κ Unit n s) (PrimeLocalAnalysis.padic_matrix_set_transform p) (.inr (.inl c)) -
            WittCoordinateLift.map (C : PrimeLocalAnalysis.padic_matrix_set_transform p →+* Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (summand_degree ι κ Unit n s)) y (.inr (.inl c))) := by
        show eval₂ (WittVector.map C) (fun m => exists_universal_support_polynomial p (summand_degree ι κ Unit n s) (PrimeLocalAnalysis.padic_matrix_set_transform p) (.inl m)) (ρ c) -
          exists_universal_support_polynomial p (summand_degree ι κ Unit n s) (PrimeLocalAnalysis.padic_matrix_set_transform p) (.inr (.inl c)) = _
        rw [h3]; ring
      rw [e]; exact hsub.add (hU _ (by simp [valuation_test_family]) rfl).exi_106
    have hw : (-(weighted_monomial_index p n (tagged_variable_set κ) (⟨((true, c), j), hj⟩ : RelationTerm (binary_index_degree κ n)) : ℤ)) = -1 * (p : ℤ) ^ j := by
      simp [weighted_monomial_index, tagged_variable_set, binary_index_degree]
    rw [hw]; exact hE j (by have : j < n := hj; omega)
end split

section h_arg_3088
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ] {n s : ℕ} (p : ℕ) [Fact p.Prime]

variable (κ n) in
def polynomial_atlas_witt_coordinate_lift_1 : WittCoordinateLift p κ (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (binary_index_degree κ n)) := fun c =>
  exists_universal_support_polynomial p (binary_index_degree κ n) (PrimeLocalAnalysis.padic_matrix_set_transform p) (false, c) + exists_universal_support_polynomial p (binary_index_degree κ n) (PrimeLocalAnalysis.padic_matrix_set_transform p) (true, c)

theorem weight_of_mem_witt_support (B : Mat_100 (fun _ : κ => n)) (a : Mat_100 (binary_index_degree κ n))
    (ha : a ∈ (ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : κ => n) (polynomial_atlas_witt_coordinate_lift_1 κ n p) (monomial B 1)).support) :
    Finsupp.weight (weighted_monomial_index p n (Finset.univ : Finset (Bool × κ))) a =
      Finsupp.weight (weighted_monomial_index p n (Finset.univ : Finset κ)) B := by
  have hK : ∀ (u : RelationTerm (binary_index_degree κ n) → ℤ) (c : PrimeLocalAnalysis.padic_matrix_set_transform p),
      algebraMap (PrimeLocalAnalysis.padic_matrix_set_transform p) (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (binary_index_degree κ n)) c ∈ (MultivariatePolynomial_2.weighted_polynomial_filtration_1 (PrimeLocalAnalysis.padic_matrix_set_transform p) u).F 0 :=
    fun u c => by rw [MvPolynomial.algebraMap_eq]; exact MultivariatePolynomial_2.constant_mem_weight_zero_2 _ c
  apply le_antisymm
  · have hV : ∀ c m, MultivariatePolynomial_2.witt_coefficient_condition (witt_coefficient_filtration p (binary_index_degree κ n) (PrimeLocalAnalysis.padic_matrix_set_transform p) n Finset.univ) 1 m (polynomial_atlas_witt_coordinate_lift_1 κ n p c) :=
      fun c m => (witt_condition_universal_polynomial p (τ := Bool × κ) (dep := binary_index_degree κ n) (false, c) rfl m).add
        (witt_condition_universal_polynomial p (τ := Bool × κ) (dep := binary_index_degree κ n) (true, c) rfl m)
    have h := eval_monomial_mem_weight_filtration (witt_coefficient_filtration p (binary_index_degree κ n) (PrimeLocalAnalysis.padic_matrix_set_transform p) n Finset.univ) (hK _)
      (fun v : RelationTerm (fun _ : κ => n) => (weighted_monomial_index p n Finset.univ v : ℤ)) (polynomial_atlas_witt_coordinate_lift_1 κ n p) (fun v => by
        have h1 := hV v.1.1 v.1.2 v.1.2 le_rfl
        have e : (weighted_monomial_index p n Finset.univ v : ℤ) = 1 * (p : ℤ) ^ v.1.2 := by simp [weighted_monomial_index]
        rw [e]; exact h1) B
    have h2 := MultivariatePolynomial_2.mem_weight_filtration_iff_1.1 h a ha
    rw [MultivariatePolynomial_2.weight_int_cast, MultivariatePolynomial_2.weight_int_cast] at h2
    exact_mod_cast h2
  · have hV : ∀ c m, MultivariatePolynomial_2.witt_coefficient_condition (MultivariatePolynomial_2.weighted_polynomial_filtration_1 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun v : RelationTerm (binary_index_degree κ n) =>
        -(weighted_monomial_index p n Finset.univ v : ℤ)) (-1) m (polynomial_atlas_witt_coordinate_lift_1 κ n p c) :=
      fun c m => (universal_polynomial_weight_bound p (τ := Bool × κ) (dep := binary_index_degree κ n) (false, c) rfl m).add
        (universal_polynomial_weight_bound p (τ := Bool × κ) (dep := binary_index_degree κ n) (true, c) rfl m)
    have h := eval_monomial_mem_weight_filtration (MultivariatePolynomial_2.weighted_polynomial_filtration_1 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun v : RelationTerm (binary_index_degree κ n) => -(weighted_monomial_index p n Finset.univ v : ℤ))
      (hK _) (fun v : RelationTerm (fun _ : κ => n) => -(weighted_monomial_index p n Finset.univ v : ℤ)) (polynomial_atlas_witt_coordinate_lift_1 κ n p) (fun v => by
        have h1 := hV v.1.1 v.1.2 v.1.2 le_rfl
        have e : -(weighted_monomial_index p n Finset.univ v : ℤ) = -1 * (p : ℤ) ^ v.1.2 := by simp [weighted_monomial_index]
        rw [e]; exact h1) B
    have h2 := MultivariatePolynomial_2.mem_weight_filtration_iff_1.1 h a ha
    rw [weight_neg_monomial_index, weight_neg_monomial_index] at h2
    exact_mod_cast neg_le_neg_iff.1 h2

omit [Fintype ι] [Fintype κ] [DecidableEq κ] in
theorem eval_witt_lift_monomial (ρ : κ → MvPolynomial ι (witt_vector_ring p)) (B : Mat_100 (fun _ : κ => n)) :
    ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (binary_index_degree κ n) (tagged_witt_lift s p ρ)
        (ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : κ => n) (polynomial_atlas_witt_coordinate_lift_1 κ n p) (monomial B 1)) =
      exists_map_of_aeval_eq_zero_iff (κ := κ) (φ := Unit) (s := s) p n (ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : κ => n) (witt_polynomial_lift p n ρ) (monomial B 1)) := by
  simp only [ev]
  rw [MvPolynomial.comp_aeval_apply, MvPolynomial.comp_aeval_apply]
  refine congrArg (fun f => aeval f (monomial B 1)) (funext fun v => ?_)
  obtain ⟨⟨c, j⟩, hj⟩ := v
  have hj' : j < n := hj
  let σ : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (binary_index_degree κ n) →+* Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (summand_degree ι κ Unit n s) :=
    (ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (binary_index_degree κ n) (tagged_witt_lift (n := n) s p ρ) :
      Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (binary_index_degree κ n) →+* Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (summand_degree ι κ Unit n s))
  let ε : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => n) →+* Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (summand_degree ι κ Unit n s) :=
    (exists_map_of_aeval_eq_zero_iff (ι := ι) (κ := κ) (φ := Unit) (s := s) p n :
      Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => n) →+* Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (summand_degree ι κ Unit n s))
  have hb : ∀ b : Bool, WittVector.truncate n (WittVector.map σ (exists_universal_support_polynomial p (binary_index_degree κ n) (PrimeLocalAnalysis.padic_matrix_set_transform p) (b, c))) =
      WittVector.truncate n (tagged_witt_lift s p ρ (b, c)) := fun b =>
    truncate_eval_universal_witt (p := p) (K := PrimeLocalAnalysis.padic_matrix_set_transform p) (dep := binary_index_degree κ n) (tagged_witt_lift (n := n) s p ρ) (b, c)
  have hε : ∀ m, WittVector.map ε (exists_universal_support_polynomial p (fun _ : ι => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) m) =
      exists_universal_support_polynomial p (summand_degree ι κ Unit n s) (PrimeLocalAnalysis.padic_matrix_set_transform p) (.inl m) := fun m => by
    refine WittVector.ext fun j => ?_
    rw [WittVector.map_coeff]
    by_cases hjm : j < n
    · rw [relation_polynomial_coeff_eq_variable p (dep := fun _ : ι => n) m hjm,
        relation_polynomial_coeff_eq_variable p (dep := summand_degree ι κ Unit n s) (.inl m) (show j < summand_degree ι κ Unit n s (.inl m) from hjm)]
      show rename (include_relation_term (κ := κ) (φ := Unit) (s := s) n)
        (X (⟨(m, j), hjm⟩ : RelationTerm (fun _ : ι => n)) : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => n)) = _
      exact rename_X _ _
    · rw [coeff_zero_of_depth_le p (dep := fun _ : ι => n) m hjm,
        coeff_zero_of_depth_le p (dep := summand_degree ι κ Unit n s) (.inl m) (show ¬ j < summand_degree ι κ Unit n s (.inl m) from hjm), map_zero]
  have hC : (WittVector.map (p := p) ε).comp
        (WittVector.map (p := p) (C : PrimeLocalAnalysis.padic_matrix_set_transform p →+* Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => n))) =
      WittVector.map (p := p) (C : PrimeLocalAnalysis.padic_matrix_set_transform p →+* Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (summand_degree ι κ Unit n s)) := by
    refine RingHom.ext fun w => WittVector.ext fun j => ?_
    simp only [RingHom.comp_apply, WittVector.map_coeff]
    exact MvPolynomial.algHom_C (exists_map_of_aeval_eq_zero_iff (ι := ι) (κ := κ) (φ := Unit) (s := s) p n) _
  have trace_bound_of_entry_bounds : WittVector.truncate n (WittVector.map σ (polynomial_atlas_witt_coordinate_lift_1 κ n p c)) =
      WittVector.truncate n (WittVector.map ε (witt_polynomial_lift p n ρ c)) := by
    rw [witt_polynomial_lift, hom_eval₂, hC, funext hε, polynomial_atlas_witt_coordinate_lift_1, map_add, map_add, hb, hb, ← map_add]
    congr 1
    show exists_universal_support_polynomial p (summand_degree ι κ Unit n s) (PrimeLocalAnalysis.padic_matrix_set_transform p) (.inr (.inl c)) +
      (eval₂ (WittVector.map C) (fun m => exists_universal_support_polynomial p (summand_degree ι κ Unit n s) (PrimeLocalAnalysis.padic_matrix_set_transform p) (.inl m)) (ρ c) -
        exists_universal_support_polynomial p (summand_degree ι κ Unit n s) (PrimeLocalAnalysis.padic_matrix_set_transform p) (.inr (.inl c))) = _
    ring
  have h := congrArg (TruncatedWittVector.coeff ⟨j, hj'⟩) trace_bound_of_entry_bounds
  rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.map_coeff, WittVector.map_coeff] at h
  exact h
end h_arg_3088

section mono
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ] {n s : ℕ} (p : ℕ) [Fact p.Prime]

theorem eval_tagged_witt_lift_of_pos (hn : 0 < n) {k : ℕ} (hk : 1 ≤ k) (ρ : κ → MvPolynomial ι (witt_vector_ring p))
    (hρ : ∀ c, (ρ c).totalDegree ≤ k) (a : Mat_100 (binary_index_degree κ n)) :
    ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (binary_index_degree κ n) (tagged_witt_lift (n := n) s p ρ) (monomial a 1) ∈
      weight_filtration_1 p (summand_degree ι κ Unit n s) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 (k * finrank_adjoin_le_card_of_galois_labels p (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero (Finset.univ : Finset (Bool × κ))) a) := by
  have h := eval_monomial_mem_weight_filtration (K := PrimeLocalAnalysis.padic_matrix_set_transform p) (dep := binary_index_degree κ n)
    (witt_coefficient_filtration p (summand_degree ι κ Unit n s) (PrimeLocalAnalysis.padic_matrix_set_transform p) n Finset.univ)
    (fun c => by rw [MvPolynomial.algebraMap_eq]; exact MultivariatePolynomial_2.constant_mem_weight_zero_2 _ c)
    (fun v : RelationTerm (binary_index_degree κ n) => (k : ℤ) * (weighted_monomial_index p n Finset.univ v : ℤ)) (tagged_witt_lift (n := n) s p ρ) (fun v => by
      have h1 := (witt_polynomial_substitution_bound_1 (s := s) (n := n) p hk ρ hρ v.1.1 v.1.2) v.1.2 le_rfl
      have e : (k : ℤ) * (weighted_monomial_index p n Finset.univ v : ℤ) = (k : ℤ) * (p : ℤ) ^ v.1.2 := by simp [weighted_monomial_index, binary_index_degree]
      rw [e]; exact h1) a
  rw [weight_integer_scale] at h
  refine mem_iff_support_weight_le.2 fun b hb => ?_
  have h2 := MultivariatePolynomial_2.mem_weight_filtration_iff_1.1 h b hb
  rw [MultivariatePolynomial_2.weight_int_cast] at h2
  have h3 : (Finsupp.weight (weighted_monomial_index p n (Finset.univ : Finset (CompatibleLevelOperators ι κ Unit s))) b : ℝ) ≤
      k * (Finsupp.weight (weighted_monomial_index p n (Finset.univ : Finset (Bool × κ))) a : ℝ) := by exact_mod_cast h2
  have e1 : finrank_adjoin_le_card_of_galois_labels p (1 : CompatibleLevelOperators ι κ Unit s → ℝ) b = finrank_adjoin_le_card_of_galois_labels p (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero (Finset.univ : Finset (CompatibleLevelOperators ι κ Unit s))) b := by
    congr 1; funext l; simp [coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero]
  rw [e1, adjoint_weight_eq_scaled_weight (p := p) (dep := summand_degree ι κ Unit n s) (n := n) (prime_family_index_le hn) Finset.univ b,
    adjoint_weight_eq_scaled_weight (p := p) (dep := binary_index_degree κ n) (n := n) (fun _ => le_rfl) Finset.univ a]
  have hp : (0 : ℝ) ≤ (p : ℝ) / (p : ℝ) ^ n := by positivity
  calc (Finsupp.weight (weighted_monomial_index p n (Finset.univ : Finset (CompatibleLevelOperators ι κ Unit s))) b : ℝ) * p / (p : ℝ) ^ n
        = (Finsupp.weight (weighted_monomial_index p n (Finset.univ : Finset (CompatibleLevelOperators ι κ Unit s))) b : ℝ) * ((p : ℝ) / (p : ℝ) ^ n) := by
          ring
    _ ≤ k * (Finsupp.weight (weighted_monomial_index p n (Finset.univ : Finset (Bool × κ))) a : ℝ) * ((p : ℝ) / (p : ℝ) ^ n) :=
        mul_le_mul_of_nonneg_right h3 hp
    _ = _ := by ring

theorem eval_tagged_witt_lift (hn : 0 < n) (ρ : κ → MvPolynomial ι (witt_vector_ring p)) (a : Mat_100 (binary_index_degree κ n)) :
    ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (binary_index_degree κ n) (tagged_witt_lift (n := n) s p ρ) (monomial a 1) ∈
      weighted_polynomial_submodule_1 p (summand_degree ι κ Unit n s) (PrimeLocalAnalysis.padic_matrix_set_transform p) (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero (compatible_level_operator_set (ι := ι) (φ := Unit) (s := s) κ))
        (finrank_adjoin_le_card_of_galois_labels p (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero (tagged_indices κ)) a) := by
  have h := eval_monomial_mem_weight_filtration (K := PrimeLocalAnalysis.padic_matrix_set_transform p) (dep := binary_index_degree κ n)
    (MultivariatePolynomial_2.weighted_polynomial_filtration_1 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun w : RelationTerm (summand_degree ι κ Unit n s) =>
      -(weighted_monomial_index p n (compatible_level_operator_set (ι := ι) (φ := Unit) (s := s) κ) w : ℤ))
    (fun c => by rw [MvPolynomial.algebraMap_eq]; exact MultivariatePolynomial_2.constant_mem_weight_zero_2 _ c)
    (fun v : RelationTerm (binary_index_degree κ n) => -(weighted_monomial_index p n (tagged_indices κ) v : ℤ)) (tagged_witt_lift (n := n) s p ρ) (weighted_monomial_index_neg p ρ) a
  rw [weight_neg_monomial_index] at h
  refine mem_filtration_iff_support.2 fun b hb => ?_
  have h2 := MultivariatePolynomial_2.mem_weight_filtration_iff_1.1 h b hb
  rw [weight_neg_monomial_index] at h2
  have h3 : (Finsupp.weight (weighted_monomial_index p n (tagged_indices κ)) a : ℝ) ≤
      (Finsupp.weight (weighted_monomial_index p n (compatible_level_operator_set (ι := ι) (φ := Unit) (s := s) κ)) b : ℝ) := by
    exact_mod_cast neg_le_neg_iff.1 h2
  rw [adjoint_weight_eq_scaled_weight (p := p) (dep := summand_degree ι κ Unit n s) (n := n) (prime_family_index_le hn) _ b,
    adjoint_weight_eq_scaled_weight (p := p) (dep := binary_index_degree κ n) (n := n) (fun _ => le_rfl) _ a]
  have hp : (0 : ℝ) ≤ (p : ℝ) / (p : ℝ) ^ n := by positivity
  have := mul_le_mul_of_nonneg_right h3 hp
  calc (Finsupp.weight (weighted_monomial_index p n (tagged_indices κ)) a : ℝ) * p / (p : ℝ) ^ n
        = (Finsupp.weight (weighted_monomial_index p n (tagged_indices κ)) a : ℝ) * ((p : ℝ) / (p : ℝ) ^ n) := by ring
    _ ≤ _ := this
    _ = _ := by ring

variable {p} in
theorem witt_summand_degree_bound (hn : 0 < n) {k : ℕ} (z : ι → witt_vector_ring p) (ρ : κ → MvPolynomial ι (witt_vector_ring p))
    (pl : ℕ → ι) (i : Fin s) (g : ι → Fin (derivation_pairing ι n s k + 1)) (a : Mat_100 (binary_index_degree κ n)) :
    trdeg_of_independent_coordinate_polynomials (summand_degree ι κ Unit n s) (PrimeLocalAnalysis.padic_matrix_set_transform p) (witt_operator_eval (s := s) (k := k) n z ρ pl (.inr (.inr (i, g))))
             (ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (binary_index_degree κ n) (tagged_witt_lift (n := n) s p ρ) (monomial a 1)) ∈
      weighted_polynomial_submodule_1 p (summand_degree ι κ Unit n s) (PrimeLocalAnalysis.padic_matrix_set_transform p) (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero (valuation_test_family (ι := ι) (φ := Unit) κ i))
        (finrank_adjoin_le_card_of_galois_labels p (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero (tagged_variable_set κ)) a) := by
  have h := eval_monomial_mem_weight_filtration (K := PrimeLocalAnalysis.padic_matrix_set_transform p) (dep := binary_index_degree κ n)
    (witt_complexity_filtration (summand_degree ι κ Unit n s) (PrimeLocalAnalysis.padic_matrix_set_transform p) n (valuation_test_family (ι := ι) (φ := Unit) κ i)
      (witt_operator_eval (s := s) (k := k) n z ρ pl (.inr (.inr (i, g)))))
    (fun c => mem_complexity_filtration_zero p _ _ _) (fun v : RelationTerm (binary_index_degree κ n) => -(weighted_monomial_index p n (tagged_variable_set κ) v : ℤ))
    (tagged_witt_lift (n := n) s p ρ) (witt_coeff_mem_complexity_filtration z ρ pl i g) a
  rw [weight_neg_monomial_index] at h
  have h' := AddSubgroup.mem_comap.1 h
  refine mem_filtration_iff_support.2 fun b hb => ?_
  have h2 := MultivariatePolynomial_2.mem_weight_filtration_iff_1.1 h' b hb
  rw [weight_neg_monomial_index] at h2
  have h3 : (Finsupp.weight (weighted_monomial_index p n (tagged_variable_set κ)) a : ℝ) ≤
      (Finsupp.weight (weighted_monomial_index p n (valuation_test_family (ι := ι) (φ := Unit) κ i)) b : ℝ) := by
    exact_mod_cast neg_le_neg_iff.1 h2
  rw [adjoint_weight_eq_scaled_weight (p := p) (dep := summand_degree ι κ Unit n s) (n := n) (prime_family_index_le hn) _ b,
    adjoint_weight_eq_scaled_weight (p := p) (dep := binary_index_degree κ n) (n := n) (fun _ => le_rfl) _ a]
  have hp : (0 : ℝ) ≤ (p : ℝ) / (p : ℝ) ^ n := by positivity
  have := mul_le_mul_of_nonneg_right h3 hp
  calc (Finsupp.weight (weighted_monomial_index p n (tagged_variable_set κ)) a : ℝ) * p / (p : ℝ) ^ n
        = (Finsupp.weight (weighted_monomial_index p n (tagged_variable_set κ)) a : ℝ) * ((p : ℝ) / (p : ℝ) ^ n) := by ring
    _ ≤ _ := this
    _ = _ := by ring
end mono

section main

theorem lattice_pair_list_bound {τ V : Type} [Fintype τ] [DecidableEq τ] (p : ℕ) [Fact p.Prime] (dep : τ → ℕ) (N : ℝ)
    (y : V → τ → witt_vector_ring p) (x₀ : BoundedLatticePairs (SevenIndexConstraint τ V)) (l : List (BoundedLatticePairs (SevenIndexConstraint τ V)))
    {q : uniform_projective_property p dep (PrimeLocalAnalysis.padic_matrix_set_transform p) N} (h₀ : q ∈ dual_lattice_submodule_1 p dep N y x₀) (h : ∀ x ∈ l, q ∈ dual_lattice_submodule_1 p dep N y x) :
    q ∈ dual_lattice_submodule_1 p dep N y (BoundedLatticePairs.fold_lattice_pairs x₀ l) := by
  induction l with
  | nil => exact h₀
  | cons x l ih =>
    show q ∈ dual_lattice_submodule_1 p dep N y x ⊓ dual_lattice_submodule_1 p dep N y (BoundedLatticePairs.fold_lattice_pairs x₀ l)
    exact Submodule.mem_inf.2 ⟨h x List.mem_cons_self, ih fun x' hx' => h x' (List.mem_cons_of_mem _ hx')⟩

theorem sum_map_products_factor {τ K S : Type} [CommRing K] [CommRing S] [Algebra K S] (σ : MvPolynomial τ K →ₐ[K] S)
    (G : MvPolynomial τ K) (A : S) (P : (τ →₀ ℕ) → Prop) [DecidablePred P] :
    σ G * A = ∑ a ∈ G.support.filter (fun a => ¬ P a), G.coeff a • σ (monomial a 1) * A +
      ∑ a ∈ G.support.filter P, G.coeff a • σ (monomial a 1) * A := by
  rw [add_comm, Finset.sum_filter_add_sum_filter_not]
  conv_lhs => rw [G.as_sum]
  rw [map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [show monomial a (G.coeff a) = G.coeff a • monomial a (1 : K) by rw [smul_monomial, smul_eq_mul, mul_one],
    map_smul]
end main

end monomial_evaluation_condition

open monomial_evaluation_condition in
theorem monomial_evaluation_of_size_bounds : monomial_evaluation_condition := by
  intro _ ι κ _ _ n s k _ _ hn hnk _ p _ z ρ pl N hρ _ _ i B A ana_102 hB hA hBN
  classical
  have hk : 1 ≤ k := hn.trans_le hnk
  have hω : ∀ (T : Finset (CompatibleLevelOperators ι κ Unit s)) l, 0 ≤ coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero T l := fun T l => by unfold coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero; split_ifs <;> norm_num
  rw [← eval_witt_lift_monomial (s := s) p ρ B, sum_map_products_factor _ _ A (fun a => period_point_functional k s * N < finrank_adjoin_le_card_of_galois_labels p (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero (tagged_indices κ)) a)]
  set G := ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : κ => n) (polynomial_atlas_witt_coordinate_lift_1 κ n p) (monomial B 1) with hG
  set σ := ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (binary_index_degree κ n) (tagged_witt_lift (n := n) s p ρ) with hσ
  set y := witt_operator_eval (s := s) (k := k) n z ρ pl with hy
  have exists_weighted_homogeneous_monic_relation : ∀ a ∈ G.support, finrank_adjoin_le_card_of_galois_labels p (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero (Finset.univ : Finset (Bool × κ))) a = finrank_adjoin_le_card_of_galois_labels p 1 B := fun a ha => by
    have e1 : finrank_adjoin_le_card_of_galois_labels p (1 : κ → ℝ) B = finrank_adjoin_le_card_of_galois_labels p (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero (Finset.univ : Finset κ)) B := by
      congr 1; funext l; simp [coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero]
    rw [e1, adjoint_weight_eq_scaled_weight (p := p) (dep := binary_index_degree κ n) (n := n) (fun _ => le_rfl) _ a,
      adjoint_weight_eq_scaled_weight (p := p) (dep := fun _ : κ => n) (n := n) (fun _ => le_rfl) _ B, weight_of_mem_witt_support p B a ha]
  have h_loc_22810 : ∀ S : Finset (Mat_100 (binary_index_degree κ n)), S ⊆ G.support →
      ∑ a ∈ S, G.coeff a • σ (monomial a 1) * A ∈ uniform_projective_property p (summand_degree ι κ Unit n s) (PrimeLocalAnalysis.padic_matrix_set_transform p) N :=
    fun S hS => Submodule.sum_mem _ fun a ha => by
      have h1 := eval_tagged_witt_lift_of_pos (s := s) p hn hk ρ hρ a
      rw [exists_weighted_homogeneous_monic_relation a (hS ha)] at h1
      have h2 := mul_mem_weight_filtration_add_2 (Submodule.smul_mem _ (G.coeff a) h1) hA
      exact mem_weighted_submodule_iff_support.2 fun b hb => (mem_iff_support_weight_le.1 h2 b hb).trans_lt hBN
  have hY : ∑ a ∈ G.support.filter (fun a => period_point_functional k s * N < finrank_adjoin_le_card_of_galois_labels p (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero (tagged_indices κ)) a),
      G.coeff a • σ (monomial a 1) * A ∈
        weight_filtration_submodule (summand_degree ι κ Unit n s) (PrimeLocalAnalysis.padic_matrix_set_transform p) (y (.inl ()))
          (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero (compatible_level_operator_set (ι := ι) (φ := Unit) (s := s) κ)) (period_point_functional k s * N) := by
    have h0 : y (.inl ()) = 0 := funext fun l => Function.iterate_fixed (map_zero _) _
    rw [h0, zero_lift_eq_weighted_space]
    refine Submodule.sum_mem _ fun a ha => ?_
    have polynomial_differentiation := (Finset.mem_filter.1 ha).2
    have h1 := eval_tagged_witt_lift (s := s) p hn ρ a
    have h2 : σ (monomial a 1) ∈ weighted_polynomial_space p (summand_degree ι κ Unit n s) (PrimeLocalAnalysis.padic_matrix_set_transform p)
        (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero (compatible_level_operator_set (ι := ι) (φ := Unit) (s := s) κ)) (period_point_functional k s * N) :=
      mem_weight_submodule_iff.2 fun b hb => polynomial_differentiation.trans_le (mem_filtration_iff_support.1 h1 b hb)
    have h3 := mul_mem_weighted_polynomial_space h2 (mem_filtration_iff_support.2 fun b _ => degree_nonneg_of_effective (hω _) b : A ∈ weighted_polynomial_submodule_1 p _ _ _ 0)
    rw [add_zero] at h3
    rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ h3
  have h_lt_654 : ∀ g : ι → Fin (derivation_pairing ι n s k + 1),
      ∑ a ∈ G.support.filter (fun a => ¬ period_point_functional k s * N < finrank_adjoin_le_card_of_galois_labels p (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero (tagged_indices κ)) a),
        G.coeff a • σ (monomial a 1) * A ∈
        weight_filtration_submodule (summand_degree ι κ Unit n s) (PrimeLocalAnalysis.padic_matrix_set_transform p) (y (.inr (.inr (i, g))))
          (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero (valuation_test_family (ι := ι) (φ := Unit) κ i)) (2 * period_point_functional k s * N) := by
    intro g
    refine Submodule.sum_mem _ fun a ha => ?_
    obtain ⟨harnack_imaginary_part, polynomial_differentiation⟩ := Finset.mem_filter.1 ha
    have hsplit : finrank_adjoin_le_card_of_galois_labels p (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero (Finset.univ : Finset (Bool × κ))) a =
        finrank_adjoin_le_card_of_galois_labels p (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero (tagged_indices κ)) a + finrank_adjoin_le_card_of_galois_labels p (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero (tagged_variable_set κ)) a := by
      rw [← weight_add_1]; congr 1; funext eval_eq_zero_of_aeval_eq_zero_of_indep
      rcases eval_eq_zero_of_aeval_eq_zero_of_indep with ⟨b, c⟩; cases b <;> simp [coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero, tagged_indices, tagged_variable_set]
    have hE : 2 * period_point_functional k s * N < finrank_adjoin_le_card_of_galois_labels p (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero (tagged_variable_set κ)) a := by
      have := exists_weighted_homogeneous_monic_relation a harnack_imaginary_part; push Not at polynomial_differentiation; linarith
    have h1 := witt_summand_degree_bound (p := p) (s := s) hn z ρ pl i g a
    have h2 : σ (monomial a 1) ∈ weight_filtration_submodule (summand_degree ι κ Unit n s) (PrimeLocalAnalysis.padic_matrix_set_transform p) (y (.inr (.inr (i, g))))
        (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero (valuation_test_family (ι := ι) (φ := Unit) κ i)) (2 * period_point_functional k s * N) :=
      Submodule.mem_comap.2 (mem_weight_submodule_iff.2 fun b hb => hE.trans_le (mem_filtration_iff_support.1 h1 b hb))
    have h3 := mul_mem_weight_filtration_of_left_mem (hω _) h2 A
    rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ h3
  unfold lattice_polynomial_condition
  refine ⟨add_mem (h_loc_22810 _ (Finset.filter_subset _ _)) (h_loc_22810 _ (Finset.filter_subset _ _)), ?_⟩
  show _ ∈ dual_lattice_submodule_1 p (summand_degree ι κ Unit n s) N y (map_111 κ n i) ⊔ dual_lattice_submodule_1 p (summand_degree ι κ Unit n s) N y (level_operator_lattice_pairs κ n)
  refine Submodule.mem_sup.2 ⟨⟨_, h_loc_22810 _ (Finset.filter_subset _ _)⟩, ?_, ⟨_, h_loc_22810 _ (Finset.filter_subset _ _)⟩, hY, rfl⟩
  unfold map_111
  refine lattice_pair_list_bound p _ N y _ _ (h_lt_654 _) fun x hx => ?_
  obtain ⟨g, -, rfl⟩ := List.mem_map.1 hx
  exact h_lt_654 g

end w_arith.AllDegreesForm_1.DifferentialHypotheses
