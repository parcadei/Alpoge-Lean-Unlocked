import P.WeightedHomogeneousWittCoeffBound_M06306
import P.WeightSingle_M81211

noncomputable section
namespace ExplicitBounds_1.PolynomialGrowthBounds
open w_arith w_arith.Roth_1
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

section degrees
variable {p : ℕ} [Fact p.Prime] {ι ι' : Type} {dep : ι → ℕ} {h_loc_2562 : ι' → ℕ} {K : Type} [CommRing K]

omit [Fact p.Prime] in
theorem weight_eq_support_sum (ω : ι → ℝ) (a : Mat_100 dep) :
    finrank_adjoin_le_card_of_galois_labels p ω a = ∑ v ∈ a.support, (a v : ℝ) * (ω v.1.1 * exists_monic_division_degree_bound p v) := by
  simp only [finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul]

omit [Fact p.Prime] in
theorem monomial_weight_smul (c : ℝ) (ω : ι → ℝ) (a : Mat_100 dep) :
    finrank_adjoin_le_card_of_galois_labels p (fun l => c * ω l) a = c * finrank_adjoin_le_card_of_galois_labels p ω a := by
  rw [weight_eq_support_sum, weight_eq_support_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun v _ => by ring

theorem const_mem_weight_zero (ω : ι → ℝ) (x : K) : (C x : Pol_101 K dep) ∈ weighted_polynomial_subspace p dep K ω 0 := by
  classical
  refine mem_weighted_polynomial_subspace_iff.2 fun b hb => ?_
  rw [mem_support_iff, coeff_C] at hb
  split_ifs at hb with h
  · subst h
    simp [finrank_adjoin_le_card_of_galois_labels]
  · exact absurd rfl hb

theorem monomial_mem_weighted_subspace_1 (ω : ι → ℝ) (a : Mat_100 dep) (x : K) :
    (monomial a x : Pol_101 K dep) ∈ weighted_polynomial_subspace p dep K ω (finrank_adjoin_le_card_of_galois_labels p ω a) :=
  mem_weighted_polynomial_subspace_iff.2 fun b hb => by rw [Finset.mem_singleton.1 (support_monomial_subset hb)]

theorem mem_weighted_of_le {ω : ι → ℝ} {γ γ' : ℝ} {Q : Pol_101 K dep} (hQ : Q ∈ weighted_polynomial_subspace p dep K ω γ)
    (h : γ' ≤ γ) :
    Q ∈ weighted_polynomial_submodule_1 p dep K ω γ' :=
  mem_filtration_iff_support.2 fun b hb => by rw [mem_weighted_polynomial_subspace_iff.1 hQ b hb]; exact h

theorem mem_weight_filtration_of_le_3 {ω : ι → ℝ} {γ γ' : ℝ} {Q : Pol_101 K dep} (hQ : Q ∈ weighted_polynomial_subspace p dep K ω γ)
    (h : γ ≤ γ') :
    Q ∈ weight_filtration_1 p dep K ω γ' :=
  mem_iff_support_weight_le.2 fun b hb => by rw [mem_weighted_polynomial_subspace_iff.1 hQ b hb]; exact h

theorem mem_binary_padic_weight_filtration_of_le {ω : ι → ℝ} {γ γ' : ℝ} {Q : Pol_101 K dep} (hQ : Q ∈ weight_filtration_1 p dep K ω γ) (h : γ ≤ γ') :
    Q ∈ weight_filtration_1 p dep K ω γ' :=
  mem_iff_support_weight_le.2 fun b hb => (mem_iff_support_weight_le.1 hQ b hb).trans h

theorem weight_filtration_antitone {ω ω' : ι → ℝ} {γ : ℝ} {Q : Pol_101 K dep} (hω : ∀ l, ω' l ≤ ω l)
    (hQ : Q ∈ weight_filtration_1 p dep K ω γ) : Q ∈ weight_filtration_1 p dep K ω' γ :=
  mem_iff_support_weight_le.2 fun b hb => (adjoint_bound_mono hω b).trans (mem_iff_support_weight_le.1 hQ b hb)

theorem prod_mem_weighted_subspace {β : Type} (s : Finset β) (f : β → Pol_101 K dep) (g : β → ℝ) {ω : ι → ℝ}
    (h : ∀ b ∈ s, f b ∈ weighted_polynomial_subspace p dep K ω (g b)) : ∏ b ∈ s, f b ∈ weighted_polynomial_subspace p dep K ω (∑ b ∈ s, g b) := by
  classical
  revert h
  refine Finset.induction_on s (fun _ => ?_) (@fun b s hb ih h => ?_)
  · rw [Finset.prod_empty, Finset.sum_empty, ← C_1]
    exact const_mem_weight_zero ω 1
  · rw [Finset.prod_insert hb, Finset.sum_insert hb]
    exact mul_mem_filtration_add (h b (Finset.mem_insert_self b s))
        (ih fun c hc => h c (Finset.mem_insert_of_mem hc))

theorem fin_prod_mem_weight_filtration_mul {β : Type} (s : Finset β) (f : β → Pol_101 K dep) (g : β → ℝ) {ω : ι → ℝ}
    (h : ∀ b ∈ s, f b ∈ weight_filtration_1 p dep K ω (g b)) : ∏ b ∈ s, f b ∈ weight_filtration_1 p dep K ω (∑ b ∈ s, g b) := by
  classical
  revert h
  refine Finset.induction_on s (fun _ => ?_) (@fun b s hb ih h => ?_)
  · rw [Finset.prod_empty, Finset.sum_empty, ← C_1]
    exact mem_weight_filtration_of_le_3 (const_mem_weight_zero ω 1) le_rfl
  · rw [Finset.prod_insert hb, Finset.sum_insert hb]
    exact mul_mem_weight_filtration_add_2 (h b (Finset.mem_insert_self b s))
        (ih fun c hc => h c (Finset.mem_insert_of_mem hc))

theorem relation_mem_weighted_subspace (φ : RelationTerm dep → Pol_101 K h_loc_2562) (c : ι → ℝ) {ω : ι' → ℝ}
    (hφ : ∀ v, φ v ∈ weighted_polynomial_subspace p h_loc_2562 K ω (c v.1.1 * exists_monic_division_degree_bound p v)) (a : Mat_100 dep) (x : K) :
    aeval φ (monomial a x) ∈ weighted_polynomial_subspace p h_loc_2562 K ω (finrank_adjoin_le_card_of_galois_labels p c a) := by
  rw [aeval_monomial, weight_eq_support_sum, Finsupp.prod, algebraMap_eq]
  have h := mul_mem_filtration_add (const_mem_weight_zero (p := p) ω x) (prod_mem_weighted_subspace a.support (fun v => φ v ^ a v)
    (fun v => (a v : ℝ) * (c v.1.1 * exists_monic_division_degree_bound p v)) fun v _ => pow_mem_weighted_polynomial_subspace (hφ v) (a v))
  rwa [zero_add] at h

theorem aeval_monomial_mem_weight_filtration (φ : RelationTerm dep → Pol_101 K h_loc_2562) (c : ι → ℝ) {ω : ι' → ℝ}
    (hφ : ∀ v, φ v ∈ weight_filtration_1 p h_loc_2562 K ω (c v.1.1 * exists_monic_division_degree_bound p v)) (a : Mat_100 dep) (x : K) :
    aeval φ (monomial a x) ∈ weight_filtration_1 p h_loc_2562 K ω (finrank_adjoin_le_card_of_galois_labels p c a) := by
  rw [aeval_monomial, weight_eq_support_sum, Finsupp.prod, algebraMap_eq]
  have h := mul_mem_weight_filtration_add_2 (mem_weight_filtration_of_le_3 (const_mem_weight_zero (p := p) ω x) le_rfl) (fin_prod_mem_weight_filtration_mul a.support
    (fun v => φ v ^ a v) (fun v => (a v : ℝ) * (c v.1.1 * exists_monic_division_degree_bound p v)) fun v _ => pow_mem_weight_filtration_4 (hφ v) (a v))
  rwa [zero_add] at h

theorem aeval_mem_weighted_subspace (φ : RelationTerm dep → Pol_101 K h_loc_2562) (c : ι → ℝ) {ω : ι' → ℝ}
    (hφ : ∀ v, φ v ∈ weighted_polynomial_subspace p h_loc_2562 K ω (c v.1.1 * exists_monic_division_degree_bound p v)) {Q : Pol_101 K dep} {γ : ℝ}
        (hQ : Q ∈ weighted_polynomial_subspace p dep K c γ) :
    aeval φ Q ∈ weighted_polynomial_subspace p h_loc_2562 K ω γ := by
  rw [Q.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [← mem_weighted_polynomial_subspace_iff.1 hQ a ha]
  exact relation_mem_weighted_subspace φ c hφ a _

theorem aeval_mem_weighted_submodule_1 (φ : RelationTerm dep → Pol_101 K h_loc_2562) (c : ι → ℝ) {ω : ι' → ℝ}
    (hφ : ∀ v, φ v ∈ weighted_polynomial_subspace p h_loc_2562 K ω (c v.1.1 * exists_monic_division_degree_bound p v)) {Q : Pol_101 K dep} {γ : ℝ}
        (hQ : Q ∈ weighted_polynomial_submodule_1 p dep K c γ) :
    aeval φ Q ∈ weighted_polynomial_submodule_1 p h_loc_2562 K ω γ := by
  rw [Q.as_sum, map_sum]
  exact Submodule.sum_mem _ fun a ha =>
    mem_weighted_of_le (relation_mem_weighted_subspace φ c hφ a _) (mem_filtration_iff_support.1 hQ a ha)

omit [Fact p.Prime] in
theorem rename_mem_weighted_subspace {κ : Type} {h_arg_4499 : κ → ℕ} {φ : κ → ι}
    (h : ∀ k, h_arg_4499 k = dep (φ k)) {ω : ι → ℝ}
    {c : κ → ℝ} (hω : ∀ k, ω (φ k) = c k) {γ : ℝ} {Q : Pol_101 K h_arg_4499} (hQ : Q ∈ weighted_polynomial_subspace p h_arg_4499 K c γ) :
    rename (MultivariatePolynomials_1.map_val_1 φ h) Q ∈ weighted_polynomial_subspace p dep K ω γ := by
  classical
  have hc : (fun k => ω (φ k)) = c := funext hω
  intro a ha
  obtain ⟨b, rfl, hb⟩ := coeff_rename_ne_zero _ _ _ (mem_support_iff.1 ha)
  show finrank_adjoin_le_card_of_galois_labels p ω _ = γ
  rw [MultivariatePolynomials_1.weight_rename_of_proportional, hc]
  exact hQ (mem_support_iff.2 hb)

theorem weighted_polynomial_eq_zero_of_support {ω : ι → ℝ} {γ : ℝ} {Q : Pol_101 K dep} (hQ : Q ∈ weighted_polynomial_subspace p dep K ω γ)
    (eva_108 : ∀ b ∈ Q.support, finrank_adjoin_le_card_of_galois_labels p ω b ≠ γ) : Q = 0 := by
  by_contra h0
  obtain ⟨b, hb⟩ := (MvPolynomial.ne_zero_iff).1 h0
  exact eva_108 b (mem_support_iff.2 hb) (mem_weighted_polynomial_subspace_iff.1 hQ b (mem_support_iff.2 hb))

theorem aeval_mul_monomial {σ : Type} (φ₁ φ₂ : σ → Pol_101 K h_loc_2562) (a : σ →₀ ℕ) (x : K) :
    aeval (fun v => φ₁ v * φ₂ v) (monomial a x) = aeval φ₁ (monomial a (1 : K)) * aeval φ₂
        (monomial a x) := by
  simp only [aeval_monomial, Finsupp.prod, mul_pow, Finset.prod_mul_distrib, map_one, one_mul]
  ring

end degrees

section exists_surjective_witt_lift
variable {p : ℕ} [Fact p.Prime]

theorem witt_sub_coeff_eq_of_agree {R : Type} [CommRing R] {n : ℕ} (z x y : WittVector p R)
    (h : ∀ i < n, x.coeff i = y.coeff i) {j : ℕ} (hj : j < n) : (z - x).coeff j =
        (z - y).coeff j := by
  have ht : WittVector.truncate n x = WittVector.truncate n y := by
    ext i
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate, h i i.2]
  have h2 : WittVector.truncate n (z - x) = WittVector.truncate n (z - y) := by
    rw [map_sub, map_sub, ht]
  have h3 := congrArg (TruncatedWittVector.coeff ⟨j, hj⟩) h2
  rwa [WittVector.coeff_truncate, WittVector.coeff_truncate] at h3

theorem witt_map_aeval_1 {σ R S : Type} [CommRing R] [CommRing S] (g : R →+* S)
    (x : σ → WittVector p R)
    (G : MvPolynomial σ ℤ) : WittVector.map g (aeval x G) = aeval
        (fun i => WittVector.map g (x i)) G := by
  exact AlgHom.congr_fun (MvPolynomial.comp_aeval (f := x) (WittVector.map g).toIntAlgHom) G

theorem variable_sub_weighted_homogeneous (e : ℕ) :
    (X 0 - X 1 : MvPolynomial (Fin 2) ℤ).IsWeightedHomogeneous (fun _ => e) e := by
  have h0 := isWeightedHomogeneous_X ℤ (fun _ : Fin 2 => e) 0
  have h1 := isWeightedHomogeneous_X ℤ (fun _ : Fin 2 => e) 1
  have h : (X 0 - X 1 : MvPolynomial (Fin 2) ℤ) ∈ weightedHomogeneousSubmodule ℤ
      (fun _ : Fin 2 => e) e :=
    Submodule.sub_mem _ ((mem_weightedHomogeneousSubmodule _ _ _ _).2 h0)
      ((mem_weightedHomogeneousSubmodule _ _ _ _).2 h1)
  exact (mem_weightedHomogeneousSubmodule _ _ _ _).1 h

end exists_surjective_witt_lift

abbrev optional_coordinate_exponent (n : ℕ) : Option (Fin 3) → ℕ := fun _ => n

def extend_triple (ω : Fin 3 → ℝ) (c : ℝ) : Option (Fin 3) → ℝ := fun o => o.elim c ω

def real_pair_to_triple (a b : ℝ) : Fin 3 → ℝ := fun l => if l = 2 then b else a

def adjoint_component_weight (p n : ℕ) (a : Mat_100 (optional_coordinate_exponent n)) (o : Option (Fin 3)) : ℝ := (exists_ring_maps_with_nilpotent_images p a o : ℝ) * p / (p :
    ℝ) ^ n

theorem adjoint_component_weight_nonneg (p n : ℕ) (a : Mat_100 (optional_coordinate_exponent n)) (o : Option (Fin
    3)) : 0 ≤ adjoint_component_weight p n a o :=
  div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (pow_nonneg (Nat.cast_nonneg _) _)

theorem adjoint_weight_expansion {p : ℕ} [Fact p.Prime] {n : ℕ} (ω : Fin 3 → ℝ) (c : ℝ) (a : Mat_100 (optional_coordinate_exponent
    n)) :
    finrank_adjoin_le_card_of_galois_labels p (extend_triple ω c) a = ω 0 * adjoint_component_weight p n a (some 0) + ω 1 * adjoint_component_weight p n a (some
            1) + ω 2 * adjoint_component_weight p n a
            (some 2) +
      c * adjoint_component_weight p n a none := by
  rw [adjoint_weight_one_eq_sum, Fintype.sum_option, Fin.sum_univ_three]
  simp only [extend_triple, Option.elim_none, Option.elim_some, adjoint_component_weight]
  ring

theorem real_pair_to_triple_zero (a b : ℝ) : real_pair_to_triple a b 0 = a := if_neg (by decide)
theorem real_pair_to_triple_one (a b : ℝ) : real_pair_to_triple a b 1 = a := if_neg (by decide)
theorem real_pair_to_triple_last (a b : ℝ) : real_pair_to_triple a b 2 = b := if_pos rfl

theorem extend_triple_nonneg {ω : Fin 3 → ℝ} {c : ℝ} (hω : ∀ l, 0 ≤ ω l) (hc : 0 ≤ c) (o : Option
    (Fin 3)) :
    0 ≤ extend_triple ω c o := by
  cases o
  · exact hc
  · exact hω _

theorem real_pair_to_triple_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (l : Fin
    3) : 0 ≤ real_pair_to_triple a b l := by
  unfold real_pair_to_triple
  split_ifs
  · exact hb
  · exact ha

section relation
variable (p : ℕ) [Fact p.Prime] (n : ℕ) (F : MvPolynomial (Fin 2) ℤ)

def optional_coordinate_polynomial_1 : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (constant_pair n) →ₐ[PrimeLocalAnalysis.padic_matrix_set_transform p] Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (optional_coordinate_exponent
    n) :=
  rename (MultivariatePolynomials_1.map_val_1 (dep := optional_coordinate_exponent n) (h_loc_2562 := constant_pair n)
      (fun i => some (Fin.castSucc i)) fun _ => rfl)

def optional_coordinate_polynomial_2 : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : Fin 2 => n) →ₐ[PrimeLocalAnalysis.padic_matrix_set_transform p] Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform
    p)
    (optional_coordinate_exponent n) :=
  rename (MultivariatePolynomials_1.map_val_1 (dep := optional_coordinate_exponent n) (h_loc_2562 := fun _ : Fin 2 => n)
    (fun i => if i = 0 then some 2 else none) fun _ => rfl)

def binary_atlas_witt_vector : WittVector p (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : Fin 2 => n)) :=
  exists_universal_support_polynomial p (fun _ : Fin 2 => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) 0 - exists_universal_support_polynomial p (fun _ : Fin 2 => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1

def optional_atlas_condition : WittVector p (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (optional_coordinate_exponent n)) :=
  exists_universal_support_polynomial p (optional_coordinate_exponent n) (PrimeLocalAnalysis.padic_matrix_set_transform p) (some 2) - exists_universal_support_polynomial p (optional_coordinate_exponent n) (PrimeLocalAnalysis.padic_matrix_set_transform p) none

def ternary_padic_subspace : WittVector p (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : Fin 3 => n) :=
  WittVector.map (binary_to_ternary_substitution p n).toRingHom (eval_bivariate_int_polynomial_witt p n F)

def relation_term_polynomial (v : RelationTerm (optional_coordinate_exponent n)) : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : Unit => n :=
  v.1.1.elim (X ⟨((), v.1.2), v.2⟩) fun _ => 1

def reindex_relation_term (v : RelationTerm (optional_coordinate_exponent n)) : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : Fin 3 => n :=
  v.1.1.elim 1 fun l => X ⟨(l, v.1.2), v.2⟩

def padic_polynomial_atlas_2 (v : RelationTerm (optional_coordinate_exponent n)) : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : Fin 3 => n :=
  ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : Unit => n) (witt_lift_of_bivariate_polynomial p n F) (relation_term_polynomial p n v) * reindex_relation_term p n v

def ternary_atlas_map : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (optional_coordinate_exponent n) →ₐ[PrimeLocalAnalysis.padic_matrix_set_transform p] Pol_101
    (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : Fin 3 => n :=
  aeval (padic_polynomial_atlas_2 p n F)

def padic_polynomial_atlas : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : Fin 2 => n) →ₐ[PrimeLocalAnalysis.padic_matrix_set_transform p] Pol_101
    (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : Fin 3 => n :=
  aeval fun v => if v.1.1 = 0 then X ⟨(2, v.1.2), v.2⟩ else (ternary_padic_subspace p n F).coeff v.1.2

theorem lift_coordinate_eq_witt_coeff (j : ℕ) (hj : j < n) : padic_polynomial_atlas_2 p n F ⟨(none, j), hj⟩ =
    (witt_lift_of_bivariate_polynomial p n F ()).coeff j := by
  show ev _ _ _ (X _) * 1 = _
  rw [mul_one]
  exact aeval_X _ _

theorem optional_coordinate_some (l : Fin 3) (j : ℕ) (hj : j < n) : padic_polynomial_atlas_2 p n F ⟨(some l, j),
    hj⟩ = X
    ⟨(l, j), hj⟩ := by
  show ev _ _ _ 1 * X _ = _
  rw [map_one, one_mul]

theorem binary_to_ternary_variable (v : RelationTerm (constant_pair n)) :
    binary_to_ternary_substitution p n (X v) =
        (X ⟨(Fin.castSucc v.1.1, v.1.2), v.2⟩ : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : Fin 3 => n) :=
  rename_X _ _

theorem ternary_atlas_map_binary_lift (q : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (constant_pair n)) : ternary_atlas_map p n F
    (optional_coordinate_polynomial_1 p n q) = binary_to_ternary_substitution p n q := by
  have h : (ternary_atlas_map p n F).comp (optional_coordinate_polynomial_1 p n) = binary_to_ternary_substitution p n := by
    refine MvPolynomial.algHom_ext fun v => ?_
    rw [AlgHom.comp_apply, optional_coordinate_polynomial_1, rename_X, ternary_atlas_map, aeval_X, binary_to_ternary_variable]
    exact optional_coordinate_some p n F (Fin.castSucc v.1.1) v.1.2 v.2
  exact AlgHom.congr_fun h q

theorem binary_to_ternary_universal_polynomial (i : Fin 2) :
    WittVector.map (binary_to_ternary_substitution p n).toRingHom (exists_universal_support_polynomial p (constant_pair n) (PrimeLocalAnalysis.padic_matrix_set_transform p) i) =
      exists_universal_support_polynomial p (fun _ : Fin 3 => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) (Fin.castSucc i) :=
  MultivariatePolynomials_1.map_rename_universal_witt (dep := fun _ : Fin 3 => n) (h_loc_2562 := constant_pair n) (φ := Fin.castSucc)
      (fun _ => rfl) i

theorem ternary_coordinate_sub_binary_lift : witt_lift_of_bivariate_polynomial p n F () = exists_universal_support_polynomial p (fun _ : Fin 3 => n)
    (PrimeLocalAnalysis.padic_matrix_set_transform p) 2 - ternary_padic_subspace p n F := by
  simp only
      [witt_lift_of_bivariate_polynomial, lift_binary_equation, ternary_padic_subspace, eval_bivariate_int_polynomial_witt, witt_map_aeval_1, binary_to_ternary_universal_polynomial, map_sub,
      aeval_X, aeval_rename] <;> rfl

theorem ternary_atlas_map_coeff {j : ℕ} (hj : j < n) :
    ternary_atlas_map p n F ((optional_atlas_condition p n).coeff j) = (ternary_padic_subspace p n F).coeff j := by
  have hm : WittVector.map (ternary_atlas_map p n F).toRingHom (exists_universal_support_polynomial p (optional_coordinate_exponent n) (PrimeLocalAnalysis.padic_matrix_set_transform p) (some
      2)) =
      exists_universal_support_polynomial p (fun _ : Fin 3 => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) 2 := by
    ext1 i
    simp only [WittVector.map_coeff, exists_universal_support_polynomial, WittVector.coeff_mk]
    split_ifs with hi
    · exact (aeval_X (padic_polynomial_atlas_2 p n F) _).trans (optional_coordinate_some p n F 2 i hi)
    · exact map_zero _
  have hg : ∀ i < n,
      (WittVector.map (ternary_atlas_map p n F).toRingHom (exists_universal_support_polynomial p (optional_coordinate_exponent n) (PrimeLocalAnalysis.padic_matrix_set_transform p)
          none)).coeff i =
      (witt_lift_of_bivariate_polynomial p n F ()).coeff i := by
    intro i hi
    simp only [WittVector.map_coeff, exists_universal_support_polynomial, WittVector.coeff_mk, dif_pos hi]
    exact (aeval_X (padic_polynomial_atlas_2 p n F) _).trans (lift_coordinate_eq_witt_coeff p n F i hi)
  calc ternary_atlas_map p n F ((optional_atlas_condition p n).coeff j)
      = (WittVector.map (ternary_atlas_map p n F).toRingHom (optional_atlas_condition p n)).coeff j :=
        (WittVector.map_coeff (ternary_atlas_map p n F).toRingHom (optional_atlas_condition p n) j).symm
    _ = (exists_universal_support_polynomial p (fun _ : Fin 3 => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) 2 -
          WittVector.map (ternary_atlas_map p n F).toRingHom (exists_universal_support_polynomial p (optional_coordinate_exponent n) (PrimeLocalAnalysis.padic_matrix_set_transform p) none)).coeff
              j := by
        rw [optional_atlas_condition, map_sub, hm]
    _ = (exists_universal_support_polynomial p (fun _ : Fin 3 => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) 2 - witt_lift_of_bivariate_polynomial p n F ()).coeff j :=
        witt_sub_coeff_eq_of_agree _ _ _ hg hj
    _ = (ternary_padic_subspace p n F).coeff j := by rw [ternary_coordinate_sub_binary_lift, sub_sub_cancel]

variable {p n F}

theorem padic_weighted_degree_bound (hW : weighted_homogeneous_witt_coeff_bound) {d : ℕ} (hF : F.IsHomogeneous d) {j : ℕ} (hj : j < n) :
    (witt_lift_of_bivariate_polynomial p n F ()).coeff j ∈
      weighted_polynomial_subspace p (fun _ : Fin 3 => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) (real_pair_to_triple 1 d)
              ((d : ℝ) * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) := by
  have hD := hW p (Fin 2) (fun _ => d) n d j (X 0 - X 1) (variable_sub_weighted_homogeneous d) hj
  rw [map_sub, aeval_X, aeval_X] at hD
  have h0 : WittVector.map (padic_polynomial_atlas p n F).toRingHom (exists_universal_support_polynomial p (fun _ : Fin 2 => n) (PrimeLocalAnalysis.padic_matrix_set_transform p)
      0) =
      exists_universal_support_polynomial p (fun _ : Fin 3 => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) 2 := by
    ext1 i
    simp only [WittVector.map_coeff, exists_universal_support_polynomial, WittVector.coeff_mk]
    split_ifs with hi
    · exact (aeval_X _ _).trans (if_pos rfl)
    · exact map_zero _
  have h1 : ∀ i < n,
      (WittVector.map (padic_polynomial_atlas p n F).toRingHom
      (exists_universal_support_polynomial p (fun _ : Fin 2 => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1)).coeff i =
      (ternary_padic_subspace p n F).coeff i := by
    intro i hi
    simp only [WittVector.map_coeff, exists_universal_support_polynomial, WittVector.coeff_mk, dif_pos hi]
    exact (aeval_X _ _).trans (if_neg (by simp))
  have hr : (witt_lift_of_bivariate_polynomial p n F ()).coeff j = padic_polynomial_atlas p n F
      ((exists_universal_support_polynomial p (fun _ : Fin 2 => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) 0 -
      exists_universal_support_polynomial p (fun _ : Fin 2 => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1).coeff j) := by
    calc (witt_lift_of_bivariate_polynomial p n F ()).coeff j
        = (exists_universal_support_polynomial p (fun _ : Fin 3 => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) 2 - ternary_padic_subspace p n F).coeff j :=
            by rw [ternary_coordinate_sub_binary_lift]
      _ = (exists_universal_support_polynomial p (fun _ : Fin 3 => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) 2 -
            WittVector.map (padic_polynomial_atlas p n F).toRingHom
                (exists_universal_support_polynomial p (fun _ : Fin 2 => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1)).coeff j :=
          (witt_sub_coeff_eq_of_agree _ _ _ h1 hj).symm
      _ = (WittVector.map (padic_polynomial_atlas p n F).toRingHom (exists_universal_support_polynomial p (fun _ : Fin 2 => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) 0 -
            exists_universal_support_polynomial p (fun _ : Fin 2 => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1)).coeff j := by rw [map_sub, h0]
      _ = _ := WittVector.map_coeff _ _ _
  rw [hr, padic_polynomial_atlas]
  refine aeval_mem_weighted_subspace _ (fun _ => (d : ℝ)) ?_ hD
  rintro ⟨⟨l, i⟩, hi⟩
  by_cases hl : l = 0
  · subst hl
    have h := MultivariatePolynomials_1.weighted_coordinate_mem (p := p) (K := PrimeLocalAnalysis.padic_matrix_set_transform p) (dep := fun _ : Fin 3 => n)
        (ω := real_pair_to_triple 1 d)
      ⟨(2, i), hi⟩ 1
    rw [pow_one, Nat.cast_one, one_mul, real_pair_to_triple_last] at h
    show (if (0 : Fin 2) = 0 then _ else _) ∈ _
    rw [if_pos rfl]
    exact h
  · have hf := hW p (Fin 2) 1 n d i F hF hi
    have hw : ∀ k : Fin 2, real_pair_to_triple 1 d (Fin.castSucc k) = (((1 : Fin 2 → ℕ) k : ℕ) : ℝ) := by
      intro k
      fin_cases k <;> simp [real_pair_to_triple, Fin.ext_iff]
    have he := rename_mem_weighted_subspace (p := p) (K := PrimeLocalAnalysis.padic_matrix_set_transform p) (dep := fun _ : Fin 3 => n)
        (h_arg_4499 := constant_pair n)
      (φ := Fin.castSucc) (ω := real_pair_to_triple 1 d) (fun _ => rfl) hw hf
    rw [mul_div_assoc] at he
    show (if l = 0 then _ else _) ∈ _
    rw [if_neg hl, ternary_padic_subspace, WittVector.map_coeff]
    exact he

theorem witt_coeff_mem_weighted_subspace (hW : weighted_homogeneous_witt_coeff_bound) (e : ℕ) {w : Option (Fin 3) → ℝ} (hm : w (some 2) = e)
    (hg : w none = e) {j : ℕ} (hj : j < n) :
    (optional_atlas_condition p n).coeff j ∈ weighted_polynomial_subspace p (optional_coordinate_exponent n) (PrimeLocalAnalysis.padic_matrix_set_transform p) w
        ((e : ℝ) * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) := by
  have hD := hW p (Fin 2) (fun _ => e) n e j (X 0 - X 1) (variable_sub_weighted_homogeneous e) hj
  rw [map_sub, aeval_X, aeval_X] at hD
  have hw : ∀ k : Fin 2, w (if k = 0 then some 2 else none) = (e : ℝ) := by
    intro k
    by_cases hk : k = 0
    · rw [if_pos hk, hm]
    · rw [if_neg hk, hg]
  have is_unit_of_matrix_base_change : WittVector.map (optional_coordinate_polynomial_2 p n).toRingHom (binary_atlas_witt_vector p n) = optional_atlas_condition p n := by
    rw [binary_atlas_witt_vector, map_sub, optional_coordinate_polynomial_2, MultivariatePolynomials_1.map_rename_universal_witt,
        MultivariatePolynomials_1.map_rename_universal_witt] <;> rfl
  rw [← is_unit_of_matrix_base_change, WittVector.map_coeff]
  exact rename_mem_weighted_subspace (p := p) (K := PrimeLocalAnalysis.padic_matrix_set_transform p) (dep := optional_coordinate_exponent n) (h_arg_4499 := fun _ : Fin 2 =>
      n)
    (φ := fun i : Fin 2 => if i = 0 then some 2 else none) (ω := w) (c := fun _ => (e : ℝ))
        (fun _ => rfl) hw hD

end relation

end ExplicitBounds_1.PolynomialGrowthBounds

end
