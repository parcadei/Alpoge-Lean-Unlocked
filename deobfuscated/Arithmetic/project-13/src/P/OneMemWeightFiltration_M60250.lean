import P.ExistsUniformGrowthExponent_M67765
import Q.ArithmeticAction_M31110

section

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
    MultivariatePolynomial_2.witt_coefficient_condition (scaled_weight_polynomial_filtration p K dep (RelationTerm fun _ : κ => N) ω c) 0 m
        (exists_universal_support_polynomial p (fun _ : κ => N) (Pol_101 K dep) i) := by
  intro k _
  refine mem_weighted_polynomial_iff.2 fun a => ?_
  simp only [exists_universal_support_polynomial, WittVector.coeff_mk]
  split_ifs
  · simpa using coeff_X_mem_weight_filtration (p := p) (K := K) (dep := dep) ω _ a
  · have h : (0 : MvPolynomial (RelationTerm fun _ : κ => N) (Pol_101 K dep)).coeff a = 0 := by simp
    rw [h]; exact zero_mem _

theorem universal_support_polynomial_weight_bound [Nontrivial K] (N m : ℕ) (i : κ) :
    MultivariatePolynomial_2.witt_coefficient_condition (weighted_polynomial_ring_filtration p K (fun _ : κ => N) ((p : ℝ) / (p : ℝ) ^ N)) 1 m
        (exists_universal_support_polynomial p (fun _ : κ => N) K i) := by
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

theorem witt_coefficient_condition_of_bound_1 (m : ℕ) (σ : Type) (ω : ι → ℝ) (γ : ℝ)
    (Z : WittVector p (AnalyticCoordinateData K (m + 1) ι))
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
  · show MvPolynomial.aeval (fun v : RelationTerm (fun _ : κ => n) => (r v.1.1).coeff v.1.2)
        (monomial a (1 : K)) = _
    rw [MvPolynomial.aeval_monomial, map_one, one_mul]
    rfl

theorem coeff_mul_eq_coordinate_eval {m : ℕ} (r : WittCoordinateLift p κ (AnalyticCoordinateData K (m + 1) ι)) (i : κ)
    (Z : WittVector p (AnalyticCoordinateData K (m + 1) ι))
    {j : ℕ} (hj : j ≤ m) :
    (r i * Z).coeff j = MvPolynomial.eval
        (fun v : RelationTerm (fun _ : κ => m + 1) => (r v.1.1).coeff v.1.2)
      ((exists_universal_support_polynomial p (fun _ : κ => m + 1) (AnalyticCoordinateData K (m + 1) ι) i *
        WittVector.map (C : AnalyticCoordinateData K (m + 1) ι →+* Pol_101 (AnalyticCoordinateData K (m + 1) ι) fun _ : κ => m + 1) Z).coeff
            j) := by
  rw [← WittVector.map_coeff, map_mul]
  have int_109 : WittVector.map (MvPolynomial.eval fun v : RelationTerm (fun _ : κ => m + 1) =>
      (r v.1.1).coeff v.1.2)
      (WittVector.map (C : AnalyticCoordinateData K (m + 1) ι →+* Pol_101 (AnalyticCoordinateData K (m + 1) ι) fun _ : κ => m + 1) Z) = Z := by
    ext k
    simp [WittVector.map_coeff]
  have hY : ∀ k ≤ m, (r i).coeff k = (WittVector.map
      (MvPolynomial.eval fun v : RelationTerm (fun _ : κ => m + 1) => (r v.1.1).coeff v.1.2)
      (exists_universal_support_polynomial p (fun _ : κ => m + 1) (AnalyticCoordinateData K (m + 1) ι) i)).coeff k := by
    intro k hk
    rw [WittVector.map_coeff]
    have hk' : k < m + 1 := by omega
    show (r i).coeff k = MvPolynomial.eval
        (fun v : RelationTerm (fun _ : κ => m + 1) => (r v.1.1).coeff v.1.2)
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

end

end

section

open scoped BigOperators
noncomputable section
namespace w_arith.exists_symplectic_action_with_shift.IndicatorDecomposition
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith.exists_symplectic_action_with_shift.cartier_image_condition w_arith.exists_symplectic_action_with_shift.Core

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

private theorem multi_index_weight_ratio {n : ℕ} {ι : Type} (a : Mat_100 fun _ : ι => n) :
    finrank_adjoin_le_card_of_galois_labels p 1 a = (relation_term_weight_2 p a : ℝ) * ((p : ℝ) / (p : ℝ) ^ n) := by
  rw [finrank_adjoin_le_card_of_galois_labels, relation_term_weight_2, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum,
      Nat.cast_sum,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [exists_monic_division_degree_bound, Pi.one_apply, one_mul, nsmul_eq_mul, smul_eq_mul, Nat.cast_mul, Nat.cast_pow]
  ring

private theorem multi_index_weight_le_1 {n : ℕ} {ι : Type} (hn : 0 < n)
    {a : Mat_100 fun _ : ι => n} {b : ℕ}
    (h : finrank_adjoin_le_card_of_galois_labels p 1 a ≤ b) : relation_term_weight_2 p a ≤ p ^ (n - 1) * b := by
  rw [multi_index_weight_ratio] at h
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  simp only [Nat.add_sub_cancel]
  have e : (relation_term_weight_2 p a : ℝ) * ((p : ℝ) / (p : ℝ) ^ (m + 1)) =
      (relation_term_weight_2 p a : ℝ) / (p : ℝ) ^ m := by
    rw [pow_succ]
    field_simp
  rw [e, div_le_iff₀ (by positivity)] at h
  exact_mod_cast (by linarith : (relation_term_weight_2 p a : ℝ) ≤ (p : ℝ) ^ m * b)

private theorem eval_teichmuller_scaled_monomial {ι : Type} {dep : ι → ℕ} {S : Type} [CommRing S]
    [Algebra K S] (c : S)
    (y : WittCoordinateLift p ι S) (a : Mat_100 dep) :
    ev K dep (fun l => WittVector.teichmuller p c * y l) (monomial a 1) =
      c ^ relation_term_weight_2 p a * ev K dep y (monomial a 1) := by
  simp only [ev, aeval_monomial, map_one, one_mul, MultivariatePolynomial_2.teichmuller_mul_coeff_2, mul_pow, Finsupp.prod,
    Finset.prod_mul_distrib]
  congr 1
  rw [relation_term_weight_2, Finsupp.weight_apply, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [← pow_mul, smul_eq_mul, mul_comm]

private theorem witt_polynomial_eval_map {S S' : Type} [CommRing S] [Algebra K S] [CommRing S'] [Algebra K S']
    (φ : S →ₐ[K] S') {γ : Type} (z : γ → WittVector p S) (P : MvPolynomial γ (WittVector p K)) :
    witt_vector_mv_polynomial_eval p K (fun a => WittVector.map (φ : S →+* S') (z a)) P =
      WittVector.map (φ : S →+* S') (witt_vector_mv_polynomial_eval p K z P) := by
  have h : witt_vector_mv_polynomial_eval p K (fun a => WittVector.map (φ : S →+* S') (z a)) =
      (WittVector.map (φ : S →+* S')).comp (witt_vector_mv_polynomial_eval p K z) := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) (fun i => ?_)
    · simp only [RingHom.comp_apply, witt_vector_mv_polynomial_eval, coe_eval₂Hom, eval₂_C]
      ext j
      simp [WittVector.map_coeff]
    · simp [witt_vector_mv_polynomial_eval]
  exact RingHom.congr_fun h P

private theorem map_witt_shift {S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') (m : ℕ)
    (D : WittVector p S) : WittVector.map f (witt_vector_shift m D) = witt_vector_shift m (WittVector.map f D) := by
  simp [witt_vector_shift, map_sum, map_mul, map_pow, map_sub, map_neg, map_one, WittVector.map_teichmuller,
    WittVector.map_coeff]

private theorem witt_mul_coeff_eq_below_level {S : Type} [CommRing S] {m : ℕ} {Y T : WittVector p S}
    (h : MonicPlaneModel m Y T)
    (η : WittVector p S) {j : ℕ} (hj : j < m) : (η * Y).coeff j = (η * T).coeff j := by
  have ht : WittVector.truncate m Y = WittVector.truncate m T :=
    TruncatedWittVector.ext fun i => by rw [WittVector.coeff_truncate, WittVector.coeff_truncate];
                                          exact h i i.2
  have h2 : WittVector.truncate m (η * Y) = WittVector.truncate m (η * T) := by
    rw [map_mul, map_mul, ht]
  have h3 := congrArg (fun Z : TruncatedWittVector p m S => Z.coeff ⟨j, hj⟩) h2
  simpa only [WittVector.coeff_truncate] using h3

end

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ} {α β : Type}
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K))

private theorem map_coordinate_witt_vector (hE : witt_shift_product_teichmuller_condition) {S : Type} [CommRing S] [Algebra K S]
    [CharP S p]
    (φ : AnalyticCoordinateData K n (α ⊕ β) →ₐ[K] S) (l : β) (y : WittVector p S)
    (hy : WittVector.map (φ : AnalyticCoordinateData K n (α ⊕ β) →+* S) (coordinate_witt_vector p K n (β := β) den) * y =
      WittVector.map (φ : AnalyticCoordinateData K n (α ⊕ β) →+* S)
          (witt_vector_mv_polynomial_eval p K (fun a => exists_universal_support_polynomial p _ K (.inl a)) (num l)))
    {j : ℕ} (hj : j < n) :
    φ ((extended_variable_polynomial p K n den num (.inr l)).coeff j) =
      (φ ((coordinate_witt_vector p K n (β := β) den).coeff 0) ^ n) ^ p ^ j *
        (y - WittVector.map (φ : AnalyticCoordinateData K n (α ⊕ β) →+* S) (exists_universal_support_polynomial p _ K (.inr l))).coeff j := by
  have key : WittVector.map (φ : AnalyticCoordinateData K n (α ⊕ β) →+* S) (extended_variable_polynomial p K n den num (.inr l)) =
      (y - WittVector.map (φ : AnalyticCoordinateData K n (α ⊕ β) →+* S) (exists_universal_support_polynomial p _ K (.inr l))) *
        (WittVector.map (φ : AnalyticCoordinateData K n (α ⊕ β) →+* S) (coordinate_witt_vector p K n (β := β) den) *
          witt_vector_shift n (WittVector.map (φ : AnalyticCoordinateData K n (α ⊕ β) →+* S)
              (coordinate_witt_vector p K n (β := β) den))) := by
    simp only [extended_variable_polynomial, Sum.elim_inr, rel, map_mul, map_neg, map_sub, map_witt_shift]
    rw [← hy]
    simp only [coordinate_witt_vector]
    ring
  have hle_121 := hE p S n (WittVector.map (φ : AnalyticCoordinateData K n (α ⊕ β) →+* S) (coordinate_witt_vector p K n (β := β) den))
  have hc : φ ((extended_variable_polynomial p K n den num (.inr l)).coeff j) =
      (WittVector.map (φ : AnalyticCoordinateData K n (α ⊕ β) →+* S) (extended_variable_polynomial p K n den num (.inr l))).coeff j :=
    (WittVector.map_coeff _ _ _).symm
  rw [hc, key, witt_mul_coeff_eq_below_level hle_121 _ hj, ← map_pow, mul_comm, MultivariatePolynomial_2.teichmuller_mul_coeff_2,
      WittVector.map_coeff]
  all_goals rfl

end

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ} {α β : Type} [Fintype α]
  [Fintype β]
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K))

private theorem support_subset_bounded_adjoint_spans {b : ℕ} {A : AnalyticCoordinateData K n (α ⊕ β)} (hA : A ∈ weight_filtration_1 p _ K 1 b) :
    (eventually_distance_bound_of_rationality p _ K A).support ⊆ bounded_adjoint_spans p (fun _ : α ⊕ β => n) b := by
  classical
  intro I hI
  unfold bounded_adjoint_spans
  rw [Set.Finite.mem_toFinset]
  show finrank_adjoin_le_card_of_galois_labels p 1 I ≤ b
  by_contra hlt
  push_neg at hlt
  apply MvPolynomial.mem_support_iff.mp hI
  show D p K I A = 0
  by_contra eva_108
  obtain ⟨a, ha⟩ := MvPolynomial.ne_zero_iff.mp eva_108
  have h1 := (mem_iff_support_weight_le.1 (derivative_mem_weight_filtration_2 I hA)) a (MvPolynomial.mem_support_iff.mpr ha)
  have h2 : 0 ≤ finrank_adjoin_le_card_of_galois_labels p (1 : α ⊕ β → ℝ) a := degree_nonneg_of_effective (fun _ => by simp) a
  linarith

private theorem specialize_witt_coordinates (hE : witt_shift_product_teichmuller_condition) {S : Type} [Field S] [Algebra K S]
    [CharP S p]
    (φ : AnalyticCoordinateData K n (α ⊕ β) →ₐ[K] S) (hφ : Function.Injective φ) {b : ℕ} {A : AnalyticCoordinateData K n (α ⊕ β)}
    (hn : 0 < n)
    (hden : sum_coordinate_data p K n (β := β) den ≠ 0) (hA : A ∈ weight_filtration_1 p _ K 1 b)
    (hV : flag_vanishing_condition p K n den num A) :
    ∑ I ∈ bounded_adjoint_spans p (fun _ : α ⊕ β => n) b, D p K I A * ((coordinate_witt_vector p K n (β := β) den).coeff 0 ^
      (n * (p ^ (n - 1) * b - relation_term_weight_2 p I)) * ev K _ (extended_variable_polynomial p K n den num)
          (monomial I 1)) = 0 := by
  have hc0 : (coordinate_witt_vector p K n (β := β) den).coeff 0 ≠ 0 := by
    intro h
    apply hden
    show (coordinate_witt_vector p K n (β := β) den).coeff 0 ^ p ^ (n - 1) = 0
    rw [h, zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)]
  obtain ⟨d0, has_matrix_derivative_at_ratio⟩ : ∃ d0, φ ((coordinate_witt_vector p K n (β := β) den).coeff 0) = d0 := ⟨_, rfl⟩
  have h_ne_zero_329 : d0 ≠ 0 := fun h => hc0 (hφ (by rw [has_matrix_derivative_at_ratio, h, map_zero]))
  let X : WittCoordinateLift p (α ⊕ β) S := WittCoordinateLift.map (φ : AnalyticCoordinateData K n (α ⊕ β) →+* S) (exists_universal_support_polynomial p _ K)
  let auxiliary_matrix_minor : WittVector p S := WittVector.map (φ : AnalyticCoordinateData K n (α ⊕ β) →+* S) (coordinate_witt_vector p K n (β := β) den)
  have h_loc_1485 : auxiliary_matrix_minor.coeff 0 = d0 := by
    rw [WittVector.map_coeff]
    exact has_matrix_derivative_at_ratio
  have hU : IsUnit auxiliary_matrix_minor := WittVector.isUnit_of_coeff_zero_ne_zero auxiliary_matrix_minor (by rw [h_loc_1485]; exact h_ne_zero_329)
  let y : β → WittVector p S := fun l =>
    WittVector.map (φ : AnalyticCoordinateData K n (α ⊕ β) →+* S)
        (witt_vector_mv_polynomial_eval p K (fun a => exists_universal_support_polynomial p _ K (.inl a)) (num l)) * ↑hU.unit⁻¹
  have hy : ∀ l, auxiliary_matrix_minor * y l =
      WittVector.map (φ : AnalyticCoordinateData K n (α ⊕ β) →+* S)
          (witt_vector_mv_polynomial_eval p K (fun a => exists_universal_support_polynomial p _ K (.inl a)) (num l)) := fun l => by
    show auxiliary_matrix_minor * (_ * ↑hU.unit⁻¹) = _
    rw [mul_left_comm, hU.mul_val_inv, mul_one]
  let η : WittCoordinateLift p (α ⊕ β) S := Sum.elim 0 fun l => y l - X (.inr l)
  have hxl : (X + η) ∘ Sum.inl = fun a =>
      WittVector.map (φ : AnalyticCoordinateData K n (α ⊕ β) →+* S) (exists_universal_support_polynomial p _ K (.inl a)) := by
    funext a
    simp [η, X, WittCoordinateLift.map]
  have h_loc_15074 : witt_vector_mv_polynomial_eval p K ((X + η) ∘ Sum.inl) den = auxiliary_matrix_minor := by
    rw [hxl, witt_polynomial_eval_map]
    all_goals rfl
  have h_ne_zero_1059 : ∀ l, witt_vector_mv_polynomial_eval p K ((X + η) ∘ Sum.inl) (num l) =
      WittVector.map (φ : AnalyticCoordinateData K n (α ⊕ β) →+* S)
          (witt_vector_mv_polynomial_eval p K (fun a => exists_universal_support_polynomial p _ K (.inl a)) (num l)) := fun l => by
    rw [hxl, witt_polynomial_eval_map]
  have h_mem_816 : ev K _ (X + η) A = 0 := hV S (X + η) (by rw [h_loc_15074, h_loc_1485]; exact h_ne_zero_329) fun l => by
    rw [h_loc_15074, h_ne_zero_1059, ← hy l]
    simp [η]
  have h_loc_5809 : ∀ Q, φ Q = ev K _ X Q := fun Q => by
    have h := map_coordinate_eval (p := p) φ (exists_universal_support_polynomial p (fun _ : α ⊕ β => n) K) Q
    rwa [eval_elimination_coordinate] at h
  have h_loc_25038 : ∀ I : Mat_100 fun _ : α ⊕ β => n, φ (ev K _ (extended_variable_polynomial p K n den num) (monomial I 1)) =
      (d0 ^ n) ^ relation_term_weight_2 p I * ev K _ η (monomial I 1) := by
    intro I
    rw [map_coordinate_eval, ← eval_teichmuller_scaled_monomial (d0 ^ n) η I]
    congr 1
    refine ev_eq_of_truncate_eq fun l => TruncatedWittVector.ext fun i => ?_
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate]
    rcases l with a | l
    · simp [extended_variable_polynomial, WittCoordinateLift.map, η]
    · rw [show (WittCoordinateLift.map (φ : AnalyticCoordinateData K n (α ⊕ β) →+* S) (extended_variable_polynomial p K n den num) (.inr l)).coeff
          (i : ℕ) =
          φ ((extended_variable_polynomial p K n den num (.inr l)).coeff (i : ℕ)) from WittVector.map_coeff _ _ _,
        map_coordinate_witt_vector den num hE φ l (y l) (hy l) i.2, MultivariatePolynomial_2.teichmuller_mul_coeff_2, has_matrix_derivative_at_ratio]
      all_goals rfl
  have hP : ∀ I ∈ bounded_adjoint_spans p (fun _ : α ⊕ β => n) b, relation_term_weight_2 p I ≤ p ^ (n - 1) * b :=
      fun I hI => by
    unfold bounded_adjoint_spans at hI
    rw [Set.Finite.mem_toFinset] at hI
    exact multi_index_weight_le_1 hn hI
  apply hφ
  rw [map_zero, map_sum]
  calc ∑ I ∈ bounded_adjoint_spans p (fun _ : α ⊕ β => n) b, φ (D p K I A * ((coordinate_witt_vector p K n (β := β) den).coeff 0 ^
        (n * (p ^ (n - 1) * b - relation_term_weight_2 p I)) * ev K _ (extended_variable_polynomial p K n den num)
            (monomial I 1)))
      = ∑ I ∈ bounded_adjoint_spans p (fun _ : α ⊕ β => n) b,
          d0 ^ (n * (p ^ (n - 1) * b)) * (ev K _ X (D p K I A) * ev K _ η (monomial I 1)) := by
        refine Finset.sum_congr rfl fun I hI => ?_
        rw [map_mul, map_mul, map_pow, h_loc_25038 I, h_loc_5809 (D p K I A), has_matrix_derivative_at_ratio]
        have e : n * (p ^ (n - 1) * b - relation_term_weight_2 p I) + n * relation_term_weight_2 p I =
            n * (p ^ (n - 1) * b) := by
          rw [← mul_add, Nat.sub_add_cancel (hP I hI)]
        rw [← e, pow_add, ← pow_mul d0 n (relation_term_weight_2 p I)]
        ring
    _ = d0 ^ (n * (p ^ (n - 1) * b)) * ev K _ (X + η) A := by
        rw [← Finset.mul_sum, exists_eval_sub_eq_sum X η A (support_subset_bounded_adjoint_spans hA)]
    _ = 0 := by rw [h_mem_816, mul_zero]

end

end w_arith.exists_symplectic_action_with_shift.IndicatorDecomposition

theorem w_arith.exists_symplectic_action_with_shift.IndicatorDecomposition.polynomial_indicator : w_arith.exists_symplectic_action_with_shift.IndicatorDecomposition.monomial_vanishing_of_elimination := by
  intro hE p _ K _ _ n α β _ _ den num b A hn hden hA hV
  haveI : CharP (FractionRing (w_arith.exists_symplectic_action_with_shift.cartier_image_condition.AnalyticCoordinateData K n (α ⊕ β))) p :=
    charP_of_injective_algebraMap (algebraMap K
        (FractionRing (w_arith.exists_symplectic_action_with_shift.cartier_image_condition.AnalyticCoordinateData K n (α ⊕ β)))).injective p
  exact w_arith.exists_symplectic_action_with_shift.IndicatorDecomposition.specialize_witt_coordinates den num hE
    (IsScalarTower.toAlgHom K (w_arith.exists_symplectic_action_with_shift.cartier_image_condition.AnalyticCoordinateData K n (α ⊕ β))
        (FractionRing (w_arith.exists_symplectic_action_with_shift.cartier_image_condition.AnalyticCoordinateData K n (α ⊕ β))))
    (IsFractionRing.injective _ _) hn hden hA hV

end

end
