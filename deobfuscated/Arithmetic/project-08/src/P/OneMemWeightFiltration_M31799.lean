module
public import P.RelationCoeffWeightFiltration_M56690

@[expose] public section

open scoped BigOperators
noncomputable section
namespace w_arith.exists_symplectic_action_with_shift.IndicatorDecomposition
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith.exists_symplectic_action_with_shift.cartier_image_condition

section h_arg_4004
variable {p : ℕ} [Fact p.Prime] {K : Type} [CommRing K] {ι : Type} {dep : ι → ℕ}

theorem one_mem_weight_filtration (ω : ι → ℝ) : (1 : Pol_101 K dep) ∈ weight_filtration_1 p dep K ω 0 :=
  mem_iff_support_weight_le.2 fun a ha => by
    rw [← MvPolynomial.C_1] at ha
    rw [MultivariatePolynomial_2.PolynomialRelations_4.eq_zero_of_mem_constant_support ha]
    simp [finrank_adjoin_le_card_of_galois_labels]

theorem constant_mem_weight_zero (ω : ι → ℝ) (x : K) : (C x : Pol_101 K dep) ∈ weighted_polynomial_subspace p dep K ω 0 :=
  mem_weighted_polynomial_subspace_iff.2 fun a ha => by
    rw [MultivariatePolynomial_2.PolynomialRelations_4.eq_zero_of_mem_constant_support ha]
    simp [finrank_adjoin_le_card_of_galois_labels]

theorem weighted_coordinate_mem_subspace [Nontrivial K] (v : RelationTerm dep) : (X v : Pol_101 K dep) ∈ weighted_polynomial_subspace p dep K 1 (exists_monic_division_degree_bound p v) :=
  mem_weighted_polynomial_subspace_iff.2 fun a ha => by
    classical
    rw [MvPolynomial.support_X, Finset.mem_singleton] at ha
    subst ha
    simp [finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_single]

theorem coeff_X_mem_weight_filtration {σ : Type} (ω : ι → ℝ) (v : σ) (a : σ →₀ ℕ) :
    (X v : MvPolynomial σ (Pol_101 K dep)).coeff a ∈ weight_filtration_1 p dep K ω 0 := by
  classical
  rw [MvPolynomial.coeff_X]
  split_ifs
  · exact one_mem_weight_filtration ω
  · exact zero_mem _

variable (p K dep) in
def weighted_polynomial_subgroup (σ : Type) (ω : ι → ℝ) (t : ℝ) : AddSubgroup (MvPolynomial σ (Pol_101 K dep)) where
  carrier := {P | ∀ a, P.coeff a ∈ weight_filtration_1 p dep K ω t}
  add_mem' {P Q} hP hQ a := by
    have h : (P + Q).coeff a = P.coeff a + Q.coeff a := by simp
    rw [h]; exact add_mem (hP a) (hQ a)
  zero_mem' a := by
    have h : (0 : MvPolynomial σ (Pol_101 K dep)).coeff a = 0 := by simp
    rw [h]; exact zero_mem _
  neg_mem' {P} hP a := by
    have h : (-P).coeff a = -P.coeff a := by simp
    rw [h]; exact neg_mem (hP a)

omit [Fact p.Prime] in
theorem mem_weighted_polynomial_iff {σ : Type} {ω : ι → ℝ} {t : ℝ} {P : MvPolynomial σ (Pol_101 K dep)} :
    P ∈ weighted_polynomial_subgroup p K dep σ ω t ↔ ∀ a, P.coeff a ∈ weight_filtration_1 p dep K ω t := Iff.rfl

variable (p K dep) in
def scaled_weight_polynomial_filtration (σ : Type) (ω : ι → ℝ) (c : ℝ) : MultivariatePolynomial_2.Mri_100 (MvPolynomial σ (Pol_101 K dep)) where
  F k := weighted_polynomial_subgroup p K dep σ ω (c * k)
  one := mem_weighted_polynomial_iff.2 fun a => by
    classical
    rw [← MvPolynomial.C_1, MvPolynomial.coeff_C]
    split_ifs
    · simpa using one_mem_weight_filtration (p := p) (K := K) (dep := dep) ω
    · exact zero_mem _
  mul := by
    classical
    intro x y P Q hP hQ
    refine mem_weighted_polynomial_iff.2 fun a => ?_
    rw [MvPolynomial.coeff_mul]
    refine sum_mem fun b _ => ?_
    have h := mul_mem_weight_filtration_add_2 (mem_weighted_polynomial_iff.1 hP b.1) (mem_weighted_polynomial_iff.1 hQ b.2)
    rwa [← mul_add, ← Int.cast_add] at h

variable (p) in
def weighted_polynomial_ring_filtration (R : Type) [CommRing R] (dep : ι → ℕ) (c : ℝ) : MultivariatePolynomial_2.Mri_100 (Pol_101 R dep) where
  F k := (weighted_polynomial_subspace p dep R 1 (c * k)).toAddSubgroup
  one := by
    rw [Submodule.mem_toAddSubgroup, Int.cast_zero, mul_zero, ← MvPolynomial.C_1]
    exact constant_mem_weight_zero 1 1
  mul := by
    intro x y P Q hP hQ
    have h := mul_mem_filtration_add ((Submodule.mem_toAddSubgroup _).1 hP) ((Submodule.mem_toAddSubgroup _).1 hQ)
    rw [Submodule.mem_toAddSubgroup, Int.cast_add, mul_add]
    exact h

theorem mem_filtration_iff_weighted_polynomial {R : Type} [CommRing R] {c : ℝ} {k : ℤ} {P : Pol_101 R dep} :
    P ∈ (weighted_polynomial_ring_filtration p R dep c).F k ↔ P ∈ weighted_polynomial_subspace p dep R 1 (c * k) := Submodule.mem_toAddSubgroup _

end h_arg_4004

section Universal
variable {p : ℕ} [Fact p.Prime] {K : Type} [CommRing K] {ι κ : Type} {dep : ι → ℕ}

theorem universal_support_polynomial_bound_1 (N m : ℕ) (ω : ι → ℝ) (c : ℝ) (i : κ) :
    MultivariatePolynomial_2.witt_coefficient_condition (scaled_weight_polynomial_filtration p K dep (RelationTerm fun _ : κ => N) ω c) 0 m (exists_universal_support_polynomial p (fun _ : κ => N) (Pol_101 K dep) i) := by
  intro k _
  refine mem_weighted_polynomial_iff.2 fun a => ?_
  simp only [exists_universal_support_polynomial, WittVector.coeff_mk]
  split_ifs
  · simpa using coeff_X_mem_weight_filtration (p := p) (K := K) (dep := dep) ω _ a
  · have h : (0 : MvPolynomial (RelationTerm fun _ : κ => N) (Pol_101 K dep)).coeff a = 0 := by simp
    rw [h]; exact zero_mem _

theorem universal_support_polynomial_weight_bound [Nontrivial K] (N m : ℕ) (i : κ) :
    MultivariatePolynomial_2.witt_coefficient_condition (weighted_polynomial_ring_filtration p K (fun _ : κ => N) ((p : ℝ) / (p : ℝ) ^ N)) 1 m (exists_universal_support_polynomial p (fun _ : κ => N) K i) := by
  intro k _
  rw [mem_filtration_iff_weighted_polynomial]
  simp only [exists_universal_support_polynomial, WittVector.coeff_mk]
  split_ifs with h
  · have e : exists_monic_division_degree_bound (dep := fun _ : κ => N) p ⟨(i, k), h⟩ =
        (p : ℝ) / (p : ℝ) ^ N * (((1 : ℤ) * (p : ℤ) ^ k : ℤ) : ℝ) := by
      simp only [exists_monic_division_degree_bound]; push_cast; ring
    rw [← e]
    exact weighted_coordinate_mem_subspace _
  · exact zero_mem _

theorem witt_map_constant_bound_1 {R : Type} [CommRing R] (m : ℕ) (c : ℝ) (Z : WittVector p R) :
    MultivariatePolynomial_2.witt_coefficient_condition (weighted_polynomial_ring_filtration p R dep c) 0 m (WittVector.map (C : R →+* Pol_101 R dep) Z) := by
  intro k _
  rw [mem_filtration_iff_weighted_polynomial, WittVector.map_coeff]
  simpa using constant_mem_weight_zero (p := p) (dep := dep) 1 (Z.coeff k)

end Universal

section Evaluation
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι κ : Type}

theorem witt_coefficient_condition_of_bound_1 (m : ℕ) (σ : Type) (ω : ι → ℝ) (γ : ℝ) (Z : WittVector p (AnalyticCoordinateData K (m + 1) ι))
    (int_109 : ∀ k < m + 1, Z.coeff k ∈ weight_filtration_1 p _ K ω (γ * ((p : ℝ) ^ (k + 1) / (p : ℝ) ^ (m + 1)))) :
    MultivariatePolynomial_2.witt_coefficient_condition (scaled_weight_polynomial_filtration p K (fun _ : ι => m + 1) σ ω (γ * ((p : ℝ) / (p : ℝ) ^ (m + 1)))) 1 m
      (WittVector.map (C : AnalyticCoordinateData K (m + 1) ι →+* MvPolynomial σ (AnalyticCoordinateData K (m + 1) ι)) Z) := by
  intro k hk
  refine mem_weighted_polynomial_iff.2 fun a => ?_
  classical
  rw [WittVector.map_coeff, MvPolynomial.coeff_C]
  split_ifs
  · have e : γ * ((p : ℝ) / (p : ℝ) ^ (m + 1)) * (((1 : ℤ) * (p : ℤ) ^ k : ℤ) : ℝ) =
        γ * ((p : ℝ) ^ (k + 1) / (p : ℝ) ^ (m + 1)) := by
      push_cast; ring
    rw [e]
    exact int_109 k (by omega)
  · exact zero_mem _

theorem witt_lift_weighted_polynomial_bound {n : ℕ} (r : WittCoordinateLift p κ (AnalyticCoordinateData K n ι)) (ω : ι → ℝ) (w γ' : ℝ)
    (P : Pol_101 (AnalyticCoordinateData K n ι) fun _ : κ => n) (h1 : ∀ a, P.coeff a ∈ weight_filtration_1 p (fun _ : ι => n) K ω γ')
    (h2 : P ∈ weighted_polynomial_subspace p (fun _ : κ => n) (AnalyticCoordinateData K n ι) 1 w) :
    MvPolynomial.eval (fun v : RelationTerm (fun _ : κ => n) => (r v.1.1).coeff v.1.2) P ∈
      witt_coordinate_span_1 p K n w r * weight_filtration_1 p _ K ω γ' := by
  classical
  rw [MvPolynomial.eval_eq]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [mul_comm (P.coeff a)]
  refine Submodule.mul_mem_mul ⟨monomial a 1, mem_weighted_polynomial_subspace_iff.2 fun b hb => ?_, ?_⟩ (h1 a)
  · rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hb)]
    exact mem_weighted_polynomial_subspace_iff.1 h2 a ha
  · show MvPolynomial.aeval (fun v : RelationTerm (fun _ : κ => n) => (r v.1.1).coeff v.1.2) (monomial a (1 : K)) = _
    rw [MvPolynomial.aeval_monomial, map_one, one_mul]
    rfl

theorem coeff_mul_eq_coordinate_eval {m : ℕ} (r : WittCoordinateLift p κ (AnalyticCoordinateData K (m + 1) ι)) (i : κ) (Z : WittVector p (AnalyticCoordinateData K (m + 1) ι))
    {j : ℕ} (hj : j ≤ m) :
    (r i * Z).coeff j = MvPolynomial.eval (fun v : RelationTerm (fun _ : κ => m + 1) => (r v.1.1).coeff v.1.2)
      ((exists_universal_support_polynomial p (fun _ : κ => m + 1) (AnalyticCoordinateData K (m + 1) ι) i *
        WittVector.map (C : AnalyticCoordinateData K (m + 1) ι →+* Pol_101 (AnalyticCoordinateData K (m + 1) ι) fun _ : κ => m + 1) Z).coeff j) := by
  rw [← WittVector.map_coeff, map_mul]
  have int_109 : WittVector.map (MvPolynomial.eval fun v : RelationTerm (fun _ : κ => m + 1) => (r v.1.1).coeff v.1.2)
      (WittVector.map (C : AnalyticCoordinateData K (m + 1) ι →+* Pol_101 (AnalyticCoordinateData K (m + 1) ι) fun _ : κ => m + 1) Z) = Z := by
    ext k
    simp [WittVector.map_coeff]
  have hY : ∀ k ≤ m, (r i).coeff k = (WittVector.map
      (MvPolynomial.eval fun v : RelationTerm (fun _ : κ => m + 1) => (r v.1.1).coeff v.1.2)
      (exists_universal_support_polynomial p (fun _ : κ => m + 1) (AnalyticCoordinateData K (m + 1) ι) i)).coeff k := by
    intro k hk
    rw [WittVector.map_coeff]
    have hk' : k < m + 1 := by omega
    show (r i).coeff k = MvPolynomial.eval (fun v : RelationTerm (fun _ : κ => m + 1) => (r v.1.1).coeff v.1.2)
      (if h : k < m + 1 then
        (X (⟨(i, k), h⟩ : RelationTerm fun _ : κ => m + 1) : Pol_101 (AnalyticCoordinateData K (m + 1) ι) fun _ : κ => m + 1) else 0)
    simp only [hk', ↓reduceDIte]
    exact (MvPolynomial.eval_X (f := fun v : RelationTerm (fun _ : κ => m + 1) => (r v.1.1).coeff v.1.2)
      (⟨(i, k), hk'⟩ : RelationTerm fun _ : κ => m + 1)).symm
  rw [int_109]
  refine MultivariatePolynomial_2.truncate_eq_iff_coeff_eq.1 ?_ j hj
  rw [map_mul, map_mul, MultivariatePolynomial_2.truncate_eq_iff_coeff_eq.2 hY]

end Evaluation

theorem prime_field_polynomial_property_2 : weighted_witt_coordinate_span_bound := by
  intro p _ K _ _ n ι κ r i Z ω γ int_109 j hj
  classical
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hj' : j ≤ m := by omega
  have h1 := (universal_support_polynomial_bound_1 (p := p) (K := K) (dep := fun _ : ι => m + 1) (m + 1) m ω
    (γ * ((p : ℝ) / (p : ℝ) ^ (m + 1))) i).mul
    (witt_coefficient_condition_of_bound_1 m (RelationTerm fun _ : κ => m + 1) ω γ Z int_109) j hj'
  have h2 := (universal_support_polynomial_weight_bound (p := p) (K := AnalyticCoordinateData K (m + 1) ι) (m + 1) m i).mul
    (witt_map_constant_bound_1 (dep := fun _ : κ => m + 1) m ((p : ℝ) / (p : ℝ) ^ (m + 1)) Z) j hj'
  rw [coeff_mul_eq_coordinate_eval r i Z hj']
  have e1 : γ * ((p : ℝ) / (p : ℝ) ^ (m + 1)) * ((((0 : ℤ) + 1) * (p : ℤ) ^ j : ℤ) : ℝ) =
      γ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ (m + 1)) := by
    push_cast; ring
  have e2 : (p : ℝ) / (p : ℝ) ^ (m + 1) * ((((1 : ℤ) + 0) * (p : ℤ) ^ j : ℤ) : ℝ) =
      (p : ℝ) ^ (j + 1) / (p : ℝ) ^ (m + 1) := by
    push_cast; ring
  rw [mem_filtration_iff_weighted_polynomial, e2] at h2
  have h_loc_21736 := mem_weighted_polynomial_iff.1 h1
  rw [e1] at h_loc_21736
  exact witt_lift_weighted_polynomial_bound r ω _ _ _ h_loc_21736 h2

end w_arith.exists_symplectic_action_with_shift.IndicatorDecomposition
