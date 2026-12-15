import P.WittPolynomialCoeffBound_M16729

open scoped BigOperators
noncomputable section

namespace ExplicitBounds_1.PolynomialDegreeBounds_1

open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

section h_arg_4004

variable {p : ℕ} [Fact p.Prime] {K : Type} [CommRing K] {ι : Type} {dep : ι → ℕ}

private theorem constant_mem_weight_zero (ω : ι → ℝ) (x : K) : (C x : Pol_101 K dep) ∈ weighted_polynomial_subspace p dep K ω 0 :=
  mem_weighted_polynomial_subspace_iff.2 fun a ha => by
    rw [eq_zero_of_mem_support_const ha]
    simp [finrank_adjoin_le_card_of_galois_labels]

private theorem variable_mem_weighted_subspace_1 [Nontrivial K] (v : RelationTerm dep) :
    (X v : Pol_101 K dep) ∈ weighted_polynomial_subspace p dep K 1 (exists_monic_division_degree_bound p v) :=
  mem_weighted_polynomial_subspace_iff.2 fun a ha => by
    classical
    rw [MvPolynomial.support_X, Finset.mem_singleton] at ha
    subst ha
    simp [finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_single]

private theorem coeff_variable_mem_zero_filtration {σ : Type} (ω : ι → ℝ) (v : σ) (a : σ →₀ ℕ) :
    (X v : MvPolynomial σ (Pol_101 K dep)).coeff a ∈ weight_filtration_1 p dep K ω 0 := by
  classical
  rw [MvPolynomial.coeff_X]
  split_ifs
  · exact one_mem_weight_filtration_zero_1 le_rfl
  · exact zero_mem _

variable (p K dep) in
private def filtered_polynomial_subgroup_1 (σ : Type) (ω : ι → ℝ) (t : ℝ) :
    AddSubgroup (MvPolynomial σ (Pol_101 K dep)) where
  carrier := {P | ∀ a, P.coeff a ∈ weight_filtration_1 p dep K ω t}
  add_mem' hP hQ a := by simpa using add_mem (hP a) (hQ a)
  zero_mem' a := by simp
  neg_mem' hP a := by simpa using neg_mem (hP a)

omit [Fact p.Prime] in
private theorem mem_coefficient_filtration_iff {σ : Type} {ω : ι → ℝ} {t : ℝ} {P : MvPolynomial σ (Pol_101 K dep)} :
    P ∈ filtered_polynomial_subgroup_1 p K dep σ ω t ↔ ∀ a, P.coeff a ∈ weight_filtration_1 p dep K ω t := Iff.rfl

variable (p K dep) in
private def polynomial_complexity_filtration_1 (σ : Type) (ω : ι → ℝ) (c : ℝ) :
    MultivariatePolynomial_2.Mri_100 (MvPolynomial σ (Pol_101 K dep)) where
  F k := filtered_polynomial_subgroup_1 p K dep σ ω (c * k)
  one := mem_coefficient_filtration_iff.2 fun a => by
    classical
    rw [← MvPolynomial.C_1, MvPolynomial.coeff_C]
    split_ifs
    · simpa using one_mem_weight_filtration_zero_1 (p := p) (K := K) (dep := dep) (ω := ω) le_rfl
    · exact zero_mem _
  mul := by
    classical
    intro x y P Q hP hQ
    refine mem_coefficient_filtration_iff.2 fun a => ?_
    rw [MvPolynomial.coeff_mul]
    refine sum_mem fun b _ => ?_
    have h := mul_mem_weight_filtration_add_2 (mem_coefficient_filtration_iff.1 hP b.1) (mem_coefficient_filtration_iff.1 hQ b.2)
    rwa [← mul_add, ← Int.cast_add] at h

variable (p) in
private def uniform_weight_filtration (R : Type) [CommRing R] (dep : ι → ℕ) (c : ℝ) :
    MultivariatePolynomial_2.Mri_100 (Pol_101 R dep) where
  F k := (weighted_polynomial_subspace p dep R 1 (c * k)).toAddSubgroup
  one := by
    rw [Submodule.mem_toAddSubgroup, Int.cast_zero, mul_zero, ← MvPolynomial.C_1]
    exact constant_mem_weight_zero 1 1
  mul hP hQ := by
    have h := mul_mem_filtration_add ((Submodule.mem_toAddSubgroup _).1 hP) ((Submodule.mem_toAddSubgroup _).1 hQ)
    rwa [Submodule.mem_toAddSubgroup, Int.cast_add, mul_add]

private theorem mem_uniform_filtration_iff {R : Type} [CommRing R] {c : ℝ} {k : ℤ} {P : Pol_101 R dep} :
    P ∈ (uniform_weight_filtration p R dep c).F k ↔ P ∈ weighted_polynomial_subspace p dep R 1 (c * k) :=
  Submodule.mem_toAddSubgroup _

end h_arg_4004

section Universal

variable {p : ℕ} [Fact p.Prime] {K : Type} [CommRing K] {ι κ : Type} {dep : ι → ℕ}

private theorem universal_polynomial_witt_bound (N m : ℕ) (ω : ι → ℝ) (c : ℝ) (i : κ) :
    MultivariatePolynomial_2.witt_coefficient_condition (polynomial_complexity_filtration_1 p K dep (RelationTerm fun _ : κ => N) ω c) 0 m
      (exists_universal_support_polynomial p (fun _ : κ => N) (Pol_101 K dep) i) := by
  classical
  intro k _
  refine mem_coefficient_filtration_iff.2 fun a => ?_
  simp only [exists_universal_support_polynomial, WittVector.coeff_mk]
  split_ifs
  · simpa using coeff_variable_mem_zero_filtration (p := p) (K := K) (dep := dep) ω _ a
  · simp

private theorem universal_polynomial_scaled_witt_bound [Nontrivial K] (N m : ℕ) (i : κ) :
    MultivariatePolynomial_2.witt_coefficient_condition (uniform_weight_filtration p K (fun _ : κ => N) ((p : ℝ) / (p : ℝ) ^ N)) 1 m
      (exists_universal_support_polynomial p (fun _ : κ => N) K i) := by
  intro k _
  rw [mem_uniform_filtration_iff]
  simp only [exists_universal_support_polynomial, WittVector.coeff_mk]
  split_ifs with h
  · have e : exists_monic_division_degree_bound (dep := fun _ : κ => N) p ⟨(i, k), h⟩ =
        (p : ℝ) / (p : ℝ) ^ N * (((1 : ℤ) * (p : ℤ) ^ k : ℤ) : ℝ) := by
      simp only [exists_monic_division_degree_bound]
      push_cast
      ring
    rw [← e]
    exact variable_mem_weighted_subspace_1 _
  · exact zero_mem _

private theorem witt_map_constant_zero_weight {R : Type} [CommRing R] (m : ℕ) (c : ℝ)
    (Z : WittVector p R) :
    MultivariatePolynomial_2.witt_coefficient_condition (uniform_weight_filtration p R dep c) 0 m (WittVector.map (C : R →+* Pol_101 R dep) Z) := by
  intro k _
  rw [mem_uniform_filtration_iff, WittVector.map_coeff]
  simpa using constant_mem_weight_zero (p := p) (dep := dep) 1 (Z.coeff k)

end Universal

section Evaluation

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι κ : Type}

private theorem witt_coefficient_condition_of_bound (m : ℕ) (σ : Type) (ω : ι → ℝ) (γ : ℝ)
    (Z : WittVector p (IntegralPolynomialModel.polynomial_coordinate_index K (m + 1) ι))
    (int_109 : ∀ k < m + 1, Z.coeff k ∈ weight_filtration_1 p _ K ω (γ * ((p : ℝ) ^ (k + 1) / (p : ℝ) ^ (m + 1)))) :
    MultivariatePolynomial_2.witt_coefficient_condition
      (polynomial_complexity_filtration_1 p K (fun _ : ι => m + 1) σ ω (γ * ((p : ℝ) / (p : ℝ) ^ (m + 1)))) 1 m
      (WittVector.map (C : IntegralPolynomialModel.polynomial_coordinate_index K (m + 1) ι →+* MvPolynomial σ
          (IntegralPolynomialModel.polynomial_coordinate_index K (m + 1) ι)) Z) := by
  classical
  intro k hk
  refine mem_coefficient_filtration_iff.2 fun a => ?_
  rw [WittVector.map_coeff, MvPolynomial.coeff_C]
  split_ifs
  · convert int_109 k (by omega) using 2
    push_cast
    ring
  · exact zero_mem _

private theorem filtered_witt_substitution_bound {n : ℕ} (r : WittCoordinateLift p κ (IntegralPolynomialModel.polynomial_coordinate_index K n ι))
    (ω : ι → ℝ) (w γ : ℝ) (P : Pol_101 (IntegralPolynomialModel.polynomial_coordinate_index K n ι) fun _ : κ => n)
    (h1 : ∀ a, P.coeff a ∈ weight_filtration_1 p (fun _ : ι => n) K ω γ)
    (h2 : P ∈ weighted_polynomial_subspace p (fun _ : κ => n) (IntegralPolynomialModel.polynomial_coordinate_index K n ι) 1 w) :
    MvPolynomial.eval (fun v : RelationTerm (fun _ : κ => n) => (r v.1.1).coeff v.1.2) P ∈
      witt_weight_submodule_3 p K n w r * weight_filtration_1 p _ K ω γ := by
  classical
  rw [MvPolynomial.eval_eq]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [mul_comm (P.coeff a)]
  refine Submodule.mul_mem_mul ⟨monomial a 1, mem_weighted_polynomial_subspace_iff.2 fun b hb => ?_, ?_⟩ (h1 a)
  · rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hb)]
    exact mem_weighted_polynomial_subspace_iff.1 h2 a ha
  · change MvPolynomial.aeval (fun v : RelationTerm (fun _ : κ => n) => (r v.1.1).coeff v.1.2)
      (monomial a (1 : K)) = _
    rw [MvPolynomial.aeval_monomial, map_one, one_mul]
    rfl

private theorem coeff_mul_eq_coordinate_eval {m : ℕ} (r : WittCoordinateLift p κ (IntegralPolynomialModel.polynomial_coordinate_index K (m + 1) ι)) (i : κ)
    (Z : WittVector p (IntegralPolynomialModel.polynomial_coordinate_index K (m + 1) ι)) {j : ℕ} (hj : j ≤ m) :
    (r i * Z).coeff j =
      MvPolynomial.eval (fun v : RelationTerm (fun _ : κ => m + 1) => (r v.1.1).coeff v.1.2)
        ((exists_universal_support_polynomial p (fun _ : κ => m + 1) (IntegralPolynomialModel.polynomial_coordinate_index K (m + 1) ι) i *
          WittVector.map (C : IntegralPolynomialModel.polynomial_coordinate_index K (m + 1) ι →+*
            Pol_101 (IntegralPolynomialModel.polynomial_coordinate_index K (m + 1) ι) fun _ : κ => m + 1) Z).coeff
            j) := by
  set e := MvPolynomial.eval fun v : RelationTerm (fun _ : κ => m + 1) => (r v.1.1).coeff v.1.2
  rw [← WittVector.map_coeff, map_mul]
  have int_109 : WittVector.map e (WittVector.map C Z) = Z := by
    ext k
    simp [e, WittVector.map_coeff]
  have hY : ∀ k ≤ m, (r i).coeff k =
      (WittVector.map e
        (exists_universal_support_polynomial p (fun _ : κ => m + 1) (IntegralPolynomialModel.polynomial_coordinate_index K (m + 1) ι) i)).coeff k := by
    intro k hk
    have hk' : k < m + 1 := by omega
    rw [WittVector.map_coeff]
    change (r i).coeff k = e (if h : k < m + 1 then
      (X (⟨(i, k), h⟩ : RelationTerm fun _ : κ => m + 1) :
        Pol_101 (IntegralPolynomialModel.polynomial_coordinate_index K (m + 1) ι) fun _ : κ => m + 1) else 0)
    simp only [hk', ↓reduceDIte]
    exact (MvPolynomial.eval_X (f := fun v : RelationTerm (fun _ : κ => m + 1) => (r v.1.1).coeff v.1.2)
      (⟨(i, k), hk'⟩ : RelationTerm fun _ : κ => m + 1)).symm
  rw [int_109]
  refine MultivariatePolynomial_2.truncate_eq_iff_coeff_eq.1 ?_ j hj
  rw [map_mul, map_mul, MultivariatePolynomial_2.truncate_eq_iff_coeff_eq.2 hY]

end Evaluation

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ}

omit [CharP K p] in
theorem witt_coeff_mem_scaled_filtration {ι κ : Type}
    (r : WittCoordinateLift p κ (IntegralPolynomialModel.polynomial_coordinate_index K n ι)) (i : κ)
    {Z : WittVector p (IntegralPolynomialModel.polynomial_coordinate_index K n ι)} {ω : ι → ℝ} {γ : ℝ}
    (int_109 : ∀ j < n, Z.coeff j ∈ weight_filtration_1 p _ K ω (γ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)))
    {j : ℕ} (hj : j < n) :
    (r i * Z).coeff j ∈ witt_weight_submodule_3 p K n ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) r *
      weight_filtration_1 p _ K ω (γ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hj' : j ≤ m := by omega
  have h1 := (universal_polynomial_witt_bound (p := p) (K := K) (dep := fun _ : ι => m + 1) (m + 1)
    m ω (γ * ((p : ℝ) / (p : ℝ) ^ (m + 1))) i).mul
    (witt_coefficient_condition_of_bound m (RelationTerm fun _ : κ => m + 1) ω γ Z int_109) j hj'
  have h2 := (universal_polynomial_scaled_witt_bound (p := p) (K := IntegralPolynomialModel.polynomial_coordinate_index K (m + 1) ι)
      (m + 1) m i).mul
    (witt_map_constant_zero_weight (dep := fun _ : κ => m + 1) m ((p : ℝ) / (p : ℝ) ^ (m + 1)) Z)
    j hj'
  rw [coeff_mul_eq_coordinate_eval r i Z hj']
  refine filtered_witt_substitution_bound r ω _ _ _ (fun a => ?_) ?_
  · convert mem_coefficient_filtration_iff.1 h1 a using 2
    push_cast
    ring
  · convert mem_uniform_filtration_iff.1 h2 using 2
    push_cast
    ring

theorem extended_variable_coeff_bound {α β : Type}
    (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) {c : ℕ}
    (hden : den.totalDegree ≤ c) (hnum : ∀ l, (num l).totalDegree ≤ c) (l : β) {j : ℕ}
    (hj : j < n) :
    (extended_variable_polynomial p K n den num (.inr l)).coeff j ∈
      witt_weight_submodule_3 p K n ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) (IntegralPolynomialModel.right_witt_coordinate_lift p K n den num)
          *
        weight_filtration_1 p _ K 1 (((n : ℝ) - 1) * c * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)) := by
  have hD : ∀ j < n, (sum_indexed_witt_vector p K n (β := β) den).coeff j ∈
      weight_filtration_1 p _ K (1 : α ⊕ β → ℝ) ((c : ℝ) * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)) := fun j hj => by
    simpa using witt_polynomial_coeff_bound (n := n) (β := β) den (τ := 1) hden zero_le_one
      (fun _ => ⟨zero_le_one, le_rfl⟩) hj
  exact witt_coeff_mem_scaled_filtration _ _
    (fun j hj => neg_sum_coeff_weight_bound hD hj) hj

end ExplicitBounds_1.PolynomialDegreeBounds_1
