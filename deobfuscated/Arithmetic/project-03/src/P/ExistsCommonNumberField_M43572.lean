module
public import P.ExtendedTripleWeights_M96165
public import P.IdealMorphismTransport_M17470

@[expose] public section

noncomputable section
namespace w_arith.Roth_1
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

section
variable (p : ℕ) [Fact p.Prime]

def binary_polynomial_extension (n : ℕ) :
    Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (constant_pair n) →ₐ[PrimeLocalAnalysis.padic_matrix_set_transform p] Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : Option (Fin 3) => n) :=
  rename fun v => (⟨(some (Fin.castSucc v.1.1), v.1.2), v.2⟩ : RelationTerm (fun _ : Option (Fin 3) => n))

def lifted_matrix_polynomial (n : ℕ) : WittVector p (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : Option (Fin 3) => n)) :=
  exists_universal_support_polynomial p _ (PrimeLocalAnalysis.padic_matrix_set_transform p) (some 2) - exists_universal_support_polynomial p _ (PrimeLocalAnalysis.padic_matrix_set_transform p) none

def level_polynomial_degree_1 (R d : ℕ) : level_polynomial_data R → ℕ := fun l => if l = Sum.inl 2 then d else 1

def ternary_weights : Option (Fin 3) → ℕ := fun l => if l = some 2 ∨ l = none then 1 else 0

theorem universal_support_polynomial_coeff {ι : Type} (dep : ι → ℕ) (K : Type) [CommRing K] (l : ι) {j : ℕ} (h : j < dep l) :
    (exists_universal_support_polynomial p dep K l).coeff j = X (⟨(l, j), h⟩ : RelationTerm dep) := by
  rw [exists_universal_support_polynomial, WittVector.coeff_mk, dif_pos h]
  rfl

theorem coeff_eq_zero_of_not_lt_depth {ι : Type} (dep : ι → ℕ) (K : Type) [CommRing K] (l : ι) {j : ℕ}
    (h : ¬ j < dep l) : (exists_universal_support_polynomial p dep K l).coeff j = 0 := by
  simp [exists_universal_support_polynomial, h]

theorem weighted_coordinate_mem_subspace {ι : Type} {dep : ι → ℕ} {K : Type} [Field K] (ω : ι → ℝ) (v : RelationTerm dep) :
    (X v : Pol_101 K dep) ∈ weighted_polynomial_subspace p dep K ω (ω v.1.1 * exists_monic_division_degree_bound p v) := by
  rw [mem_weighted_polynomial_subspace_iff]
  intro a ha
  rw [support_X, Finset.mem_singleton] at ha
  subst ha
  simp [finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_apply, Finsupp.sum_single_index]

theorem local_subspace_transform {ι ι' : Type} {dep : ι → ℕ} {h_loc_2562 : ι' → ℕ} {K : Type} [Field K]
    (φ : Pol_101 K dep →ₐ[K] Pol_101 K h_loc_2562) {ω : ι → ℝ} {ω' : ι' → ℝ}
    (h : ∀ v : RelationTerm dep, φ (X v) ∈ weighted_polynomial_subspace p h_loc_2562 K ω' (ω v.1.1 * exists_monic_division_degree_bound p v)) (a : Mat_100 dep) (c : K) :
    φ (monomial a c) ∈ weighted_polynomial_subspace p h_loc_2562 K ω' (finrank_adjoin_le_card_of_galois_labels p ω a) := by
  classical
  have hC : φ (C c) ∈ weighted_polynomial_subspace p h_loc_2562 K ω' 0 := by
    have e : φ (C c) = C c := by simpa [algebraMap_eq] using φ.commutes c
    rw [e, mem_weighted_polynomial_subspace_iff]
    intro b hb
    rw [mem_support_iff, coeff_C] at hb
    split_ifs at hb with h0
    · subst h0
      simp [finrank_adjoin_le_card_of_galois_labels]
    · exact absurd rfl hb
  have h1 : (1 : Pol_101 K h_loc_2562) ∈ weighted_polynomial_subspace p h_loc_2562 K ω' 0 := by
    simpa using pow_mem_weighted_polynomial_subspace (Submodule.zero_mem _ : (0 : Pol_101 K h_loc_2562) ∈ weighted_polynomial_subspace p h_loc_2562 K ω' 0) 0
  have key : ∀ s : Finset (RelationTerm dep), (∏ v ∈ s, φ (X v ^ a v)) ∈
      weighted_polynomial_subspace p h_loc_2562 K ω' (∑ v ∈ s, (a v : ℝ) * (ω v.1.1 * exists_monic_division_degree_bound p v)) := by
    intro s
    refine Finset.induction_on s ?_ ?_
    · simpa using h1
    · intro v s wed_100 ih
      rw [Finset.prod_insert wed_100, Finset.sum_insert wed_100]
      exact mul_mem_filtration_add (by rw [map_pow]; exact pow_mem_weighted_polynomial_subspace (h v) _) ih
  have exists_weighted_homogeneous_monic_relation : finrank_adjoin_le_card_of_galois_labels p ω a = ∑ v ∈ a.support, (a v : ℝ) * (ω v.1.1 * exists_monic_division_degree_bound p v) := by
    simp [finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul]
  rw [monomial_eq, map_mul, Finsupp.prod, map_prod, exists_weighted_homogeneous_monic_relation, ← zero_add (∑ v ∈ a.support, _)]
  exact mul_mem_filtration_add hC (key _)

theorem weighted_subspace_substitution_bound {ι ι' : Type} {dep : ι → ℕ} {h_loc_2562 : ι' → ℕ} {K : Type} [Field K]
    (φ : Pol_101 K dep →ₐ[K] Pol_101 K h_loc_2562) {ω : ι → ℝ} {ω' : ι' → ℝ}
    (h : ∀ v : RelationTerm dep, φ (X v) ∈ weighted_polynomial_subspace p h_loc_2562 K ω' (ω v.1.1 * exists_monic_division_degree_bound p v)) {Q : Pol_101 K dep} {γ : ℝ}
    (hQ : Q ∈ weighted_polynomial_subspace p dep K ω γ) : φ Q ∈ weighted_polynomial_subspace p h_loc_2562 K ω' γ := by
  rw [Q.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [← mem_weighted_polynomial_subspace_iff.1 hQ a ha]
  exact local_subspace_transform p φ h a _

end


section
variable (p : ℕ) [Fact p.Prime]

theorem rename_eq_aeval_var {σ τ : Type} (f : σ → τ) (G : MvPolynomial σ ℤ) :
    rename f G = aeval (fun i => (X (f i) : MvPolynomial τ ℤ)) G := by
  induction G using MvPolynomial.induction_on <;> simp_all

theorem weighted_homogeneous_lift (R d : ℕ) (F : MvPolynomial (Fin 2) ℤ) (hF : F.IsHomogeneous d) :
    IsWeightedHomogeneous (level_polynomial_degree_1 R d) (level_polynomial F R (Sum.inl 0)) d := by
  simp only [level_polynomial, Sum.elim_inl, Matrix.cons_val_zero]
  refine IsWeightedHomogeneous.sub ?_ ?_
  · simpa [level_polynomial_degree_1] using isWeightedHomogeneous_X ℤ (level_polynomial_degree_1 R d) (Sum.inl 2 : level_polynomial_data R)
  · rw [rename_eq_aeval_var]
    refine PolynomialSpecialization_5.weighted_homogeneous_subst hF fun i => ?_
    have hi : binary_variable_index R i ≠ Sum.inl 2 := by fin_cases i <;> simp [binary_variable_index, Fin.ext_iff]
    simpa [level_polynomial_degree_1, hi] using isWeightedHomogeneous_X ℤ (level_polynomial_degree_1 R d) (binary_variable_index R i)

theorem substitution_var_mem_weighted (n R d : ℕ) (F : MvPolynomial (Fin 2) ℤ) (hF : F.IsHomogeneous d)
    (v : RelationTerm (fun _ : Option (Fin 3) => n)) :
    padic_polynomial_substitution p n R F (X v) ∈ weighted_polynomial_subspace p (fun _ : level_polynomial_data R => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun l => (level_polynomial_degree_1 R d l : ℝ))
      (extended_triple_weights d v.1.1 * exists_monic_division_degree_bound p v) := by
  obtain ⟨⟨l, j⟩, hj⟩ := v
  cases l with
  | none =>
    have h := polynomial_transform_condition_holds p (level_polynomial_data R) (level_polynomial_degree_1 R d) n d j (level_polynomial F R (Sum.inl 0))
      (weighted_homogeneous_lift R d F hF) hj
    have e : extended_triple_weights d (none : Option (Fin 3)) * exists_monic_division_degree_bound p (dep := fun _ : Option (Fin 3) => n) ⟨(none, j), hj⟩ =
        (d : ℝ) * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n := by
      simp only [extended_triple_weights, exists_monic_division_degree_bound]
      simp
      ring
    have hx : padic_polynomial_substitution p n R F (X ⟨(none, j), hj⟩) = (bivariate_witt_lift p n R F (Sum.inl 0)).coeff j := by
      exact aeval_X _ _
    rw [e, hx]
    exact h
  | some i =>
    have e : extended_triple_weights d (some i) * exists_monic_division_degree_bound p (dep := fun _ : Option (Fin 3) => n) ⟨(some i, j), hj⟩ =
        (level_polynomial_degree_1 R d (level_coordinate R i) : ℝ) *
          exists_monic_division_degree_bound p (dep := fun _ : level_polynomial_data R => n) ⟨(level_coordinate R i, j), hj⟩ := by
      have hw : extended_triple_weights d (some i) = (level_polynomial_degree_1 R d (level_coordinate R i) : ℝ) := by
        fin_cases i <;> simp [extended_triple_weights, level_polynomial_degree_1, level_coordinate, Fin.ext_iff]
      rw [hw]
      rfl
    have hx : padic_polynomial_substitution p n R F (X ⟨(some i, j), hj⟩) =
        X (R := PrimeLocalAnalysis.padic_matrix_set_transform p) (σ := RelationTerm (fun _ : level_polynomial_data R => n)) ⟨(level_coordinate R i, j), hj⟩ := by
      exact aeval_X _ _
    rw [e, hx]
    exact weighted_coordinate_mem_subspace p (K := PrimeLocalAnalysis.padic_matrix_set_transform p) (fun l => (level_polynomial_degree_1 R d l : ℝ))
      (dep := fun _ : level_polynomial_data R => n) ⟨(level_coordinate R i, j), hj⟩

theorem padic_substitution_comp (n R : ℕ) (F : MvPolynomial (Fin 2) ℤ) :
    (padic_polynomial_substitution p n R F).comp (binary_polynomial_extension p n) = padic_polynomial_substitution_1 p n R := by
  apply MvPolynomial.algHom_ext
  intro v
  rw [AlgHom.comp_apply]
  erw [rename_X, rename_X, aeval_X] <;> rfl

theorem witt_map_aeval {σ S S' : Type} [CommRing S] [CommRing S'] (g : S →+* S') (x : σ → WittVector p S)
    (G : MvPolynomial σ ℤ) : WittVector.map g (aeval x G) = aeval (fun i => WittVector.map g (x i)) G := by
  induction G using MvPolynomial.induction_on <;> simp_all

end

section
variable (p : ℕ) [Fact p.Prime]

theorem binary_variable_mem_weighted (n R : ℕ) (i : Fin 2) :
    WittVector.map (padic_polynomial_substitution_1 p n R).toRingHom (exists_universal_support_polynomial p (constant_pair n) (PrimeLocalAnalysis.padic_matrix_set_transform p) i) =
      exists_universal_support_polynomial p (fun _ : level_polynomial_data R => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) (binary_variable_index R i) := by
  refine WittVector.ext fun j => ?_
  rw [WittVector.map_coeff]
  by_cases h : j < n
  · rw [universal_support_polynomial_coeff p (constant_pair n) _ i h, universal_support_polynomial_coeff p (fun _ : level_polynomial_data R => n) _ (binary_variable_index R i) h]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    exact rename_X (R := PrimeLocalAnalysis.padic_matrix_set_transform p) _ _
  · rw [coeff_eq_zero_of_not_lt_depth p (constant_pair n) _ i h,
      coeff_eq_zero_of_not_lt_depth p (fun _ : level_polynomial_data R => n) _ (binary_variable_index R i) h, map_zero]

theorem extended_variable_mem_weighted (n R : ℕ) (F : MvPolynomial (Fin 2) ℤ) :
    WittVector.map (padic_polynomial_substitution p n R F).toRingHom (exists_universal_support_polynomial p (fun _ : Option (Fin 3) => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) (some 2)) =
      exists_universal_support_polynomial p (fun _ : level_polynomial_data R => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) (Sum.inl 2) := by
  refine WittVector.ext fun j => ?_
  rw [WittVector.map_coeff]
  by_cases h : j < n
  · rw [universal_support_polynomial_coeff p (fun _ : Option (Fin 3) => n) _ (some 2) h,
      universal_support_polynomial_coeff p (fun _ : level_polynomial_data R => n) _ (Sum.inl 2) h]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    exact aeval_X _ _
  · rw [coeff_eq_zero_of_not_lt_depth p (fun _ : Option (Fin 3) => n) _ (some 2) h,
      coeff_eq_zero_of_not_lt_depth p (fun _ : level_polynomial_data R => n) _ (Sum.inl 2) h, map_zero]

theorem witt_coeff_substitution (n R : ℕ) (F : MvPolynomial (Fin 2) ℤ) {j : ℕ} (hj : j < n) :
    padic_polynomial_substitution p n R F ((lifted_matrix_polynomial p n).coeff j) = padic_polynomial_substitution_1 p n R ((eval_bivariate_int_polynomial_witt p n F).coeff j) := by
  set U := exists_universal_support_polynomial p (fun _ : level_polynomial_data R => n) (PrimeLocalAnalysis.padic_matrix_set_transform p)
  have hg : WittVector.truncate n (WittVector.map (padic_polynomial_substitution p n R F).toRingHom
      (exists_universal_support_polynomial p (fun _ : Option (Fin 3) => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) none)) =
      WittVector.truncate n (bivariate_witt_lift p n R F (Sum.inl 0)) := by
    refine TruncatedWittVector.ext fun i => ?_
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.map_coeff,
      universal_support_polynomial_coeff p (fun _ : Option (Fin 3) => n) _ none i.2]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    exact aeval_X _ _
  have hrel : bivariate_witt_lift p n R F (Sum.inl 0) = U (Sum.inl 2) - aeval (fun i => U (binary_variable_index R i)) F := by
    simp only [bivariate_witt_lift, level_polynomial, Sum.elim_inl, Matrix.cons_val_zero, map_sub, aeval_X, aeval_rename]
    rfl
  have complex_function_pairing : WittVector.map (padic_polynomial_substitution_1 p n R).toRingHom (eval_bivariate_int_polynomial_witt p n F) = aeval (fun i => U (binary_variable_index R i)) F := by
    rw [eval_bivariate_int_polynomial_witt, witt_map_aeval]
    simp only [binary_variable_mem_weighted, U]
  calc padic_polynomial_substitution p n R F ((lifted_matrix_polynomial p n).coeff j)
      = (WittVector.map (padic_polynomial_substitution p n R F).toRingHom (lifted_matrix_polynomial p n)).coeff j :=
        (WittVector.map_coeff _ _ _).symm
    _ = (WittVector.truncate n (WittVector.map (padic_polynomial_substitution p n R F).toRingHom (lifted_matrix_polynomial p n))).coeff ⟨j, hj⟩ :=
        by rw [WittVector.coeff_truncate]
    _ = (WittVector.truncate n (U (Sum.inl 2) - bivariate_witt_lift p n R F (Sum.inl 0))).coeff ⟨j, hj⟩ := by
        rw [lifted_matrix_polynomial, map_sub, map_sub, map_sub, hg, extended_variable_mem_weighted]
    _ = (U (Sum.inl 2) - bivariate_witt_lift p n R F (Sum.inl 0)).coeff j := by
        rw [WittVector.coeff_truncate]
    _ = padic_polynomial_substitution_1 p n R ((eval_bivariate_int_polynomial_witt p n F).coeff j) := by
        rw [hrel, sub_sub_cancel, ← complex_function_pairing, WittVector.map_coeff]
        rfl

end

section
variable (p : ℕ) [Fact p.Prime]

theorem witt_coeff_mem_weighted (n : ℕ) {j : ℕ} (hj : j < n) :
    (lifted_matrix_polynomial p n).coeff j ∈
      weighted_polynomial_subspace p (fun _ : Option (Fin 3) => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) extended_triple_weight ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) := by
  have h1 : IsWeightedHomogeneous ternary_weights (X (some 2) : MvPolynomial (Option (Fin 3)) ℤ) 1 := by
    simpa [ternary_weights] using isWeightedHomogeneous_X ℤ ternary_weights (some 2 : Option (Fin 3))
  have h2 : IsWeightedHomogeneous ternary_weights (X none : MvPolynomial (Option (Fin 3)) ℤ) 1 := by
    simpa [ternary_weights] using isWeightedHomogeneous_X ℤ ternary_weights (none : Option (Fin 3))
  have h := polynomial_transform_condition_holds p (Option (Fin 3)) ternary_weights n 1 j _ (h1.sub h2) hj
  have e1 : aeval (exists_universal_support_polynomial p (fun _ : Option (Fin 3) => n) (PrimeLocalAnalysis.padic_matrix_set_transform p))
      (X (some 2) - X none : MvPolynomial (Option (Fin 3)) ℤ) = lifted_matrix_polynomial p n := by
    simp [lifted_matrix_polynomial]
  have e2 : (fun l => (ternary_weights l : ℝ)) = extended_triple_weight := by
    funext l
    simp only [ternary_weights, extended_triple_weight]
    split_ifs <;> simp
  rw [e1, e2, Nat.cast_one, one_mul] at h
  exact h

theorem exists_common_number_field (n R t : ℕ) (F : MvPolynomial (Fin 2) ℤ) {B : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (constant_pair n)}
    (hB : B ∈ witt_coordinate_ideal p (PrimeLocalAnalysis.padic_matrix_set_transform p) (constant_pair n) n (eval_bivariate_int_polynomial_witt p n F) t) :
    ∃ Q ∈ weighted_polynomial_submodule_1 p (fun _ : Option (Fin 3) => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) extended_triple_weight t,
      padic_polynomial_substitution p n R F Q = padic_polynomial_substitution_1 p n R B := by
  have hnn : ∀ l, 0 ≤ extended_triple_weight l := fun l => by
    simp only [extended_triple_weight]
    split_ifs <;> norm_num
  induction hB using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨exists_dot_product_eq_1, h_loc_16678, rfl⟩ := hx
    refine ⟨ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : Unit => n) (fun _ => lifted_matrix_polynomial p n) exists_dot_product_eq_1, ?_, ?_⟩
    · rw [exists_dot_product_eq_1.as_sum, map_sum]
      refine Submodule.sum_mem _ fun a ha => ?_
      have hm := local_subspace_transform p (ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : Unit => n) (fun _ => lifted_matrix_polynomial p n))
        (ω := 1) (ω' := extended_triple_weight) (fun v => by
          have e : ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : Unit => n) (fun _ => lifted_matrix_polynomial p n) (X v) =
              (lifted_matrix_polynomial p n).coeff v.1.2 := aeval_X _ _
          rw [e]
          simpa [exists_monic_division_degree_bound] using witt_coeff_mem_weighted p n v.2) a (exists_dot_product_eq_1.coeff a)
      rw [mem_filtration_iff_support]
      intro b hb
      rw [mem_weighted_polynomial_subspace_iff.1 hm b hb]
      exact mem_filtration_iff_support.1 h_loc_16678 a ha
    · have hc : (padic_polynomial_substitution p n R F).comp (ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : Unit => n) (fun _ => lifted_matrix_polynomial p n)) =
          (padic_polynomial_substitution_1 p n R).comp (ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : Unit => n) (fun _ => eval_bivariate_int_polynomial_witt p n F)) := by
        apply MvPolynomial.algHom_ext
        intro v
        rw [AlgHom.comp_apply, AlgHom.comp_apply]
        erw [aeval_X, aeval_X]
        exact witt_coeff_substitution p n R F v.2
      exact AlgHom.congr_fun hc exists_dot_product_eq_1
  | zero => exact ⟨0, Submodule.zero_mem _, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨Q, hQ, hQx⟩ := hx
    obtain ⟨Q', hQ', h_ne_zero_775⟩ := hy
    exact ⟨Q + Q', add_mem hQ hQ', by rw [map_add, map_add, hQx, h_ne_zero_775]⟩
  | smul c x _ hx =>
    obtain ⟨Q, hQ, hQx⟩ := hx
    refine ⟨binary_polynomial_extension p n c * Q, ?_, ?_⟩
    · have h0 : binary_polynomial_extension p n c ∈ weighted_polynomial_submodule_1 p (fun _ : Option (Fin 3) => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) extended_triple_weight 0 :=
        mem_filtration_iff_support.2 fun b _ => degree_nonneg_of_effective hnn b
      simpa using mul_mem_weighted_submodule h0 hQ
    · rw [map_mul, ← AlgHom.comp_apply, padic_substitution_comp, hQx, smul_eq_mul, map_mul]

end

theorem polynomial_filtration_estimate_1 : multivariate_polynomial_property_30 := by
  intro p _ n d t R F A E hF hA h_loc_14065
  classical
  obtain ⟨Q, h_loc_18107, h_le_4957⟩ := exists_common_number_field p n R t F h_loc_14065
  set polynomial_saturation_criterion_1 := ∑ a ∈ Q.support.filter (fun a => finrank_adjoin_le_card_of_galois_labels p (extended_triple_weights d) a = E), monomial a (Q.coeff a) with h_loc_379
  set h_loc_8132 := ∑ a ∈ Q.support.filter (fun a => ¬ finrank_adjoin_le_card_of_galois_labels p (extended_triple_weights d) a = E), monomial a (Q.coeff a) with h_loc_16921
  have hsplit : Q = polynomial_saturation_criterion_1 + h_loc_8132 := by
    rw [h_loc_379, h_loc_16921, Finset.sum_filter_add_sum_filter_not]
    exact Q.as_sum
  have hgr := substitution_var_mem_weighted p n R d F hF
  have hsupp : ∀ (a : Mat_100 (fun _ : Option (Fin 3) => n)) (c : PrimeLocalAnalysis.padic_matrix_set_transform p),
      ∀ b ∈ (monomial a c : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : Option (Fin 3) => n)).support, b = a :=
    fun a c b hb => Finset.mem_singleton.1 (support_monomial_subset hb)
  have h_mem_1162 : polynomial_saturation_criterion_1 ∈ weighted_polynomial_subspace p (fun _ : Option (Fin 3) => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) (extended_triple_weights d) E := by
    rw [h_loc_379]
    refine Submodule.sum_mem _ fun a ha => ?_
    rw [mem_weighted_polynomial_subspace_iff]
    intro b hb
    rw [hsupp a _ b hb]
    exact (Finset.mem_filter.1 ha).2
  have h_mem_397 : polynomial_saturation_criterion_1 ∈ weighted_polynomial_submodule_1 p (fun _ : Option (Fin 3) => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) extended_triple_weight t := by
    rw [h_loc_379]
    refine Submodule.sum_mem _ fun a ha => ?_
    rw [mem_filtration_iff_support]
    intro b hb
    rw [hsupp a _ b hb]
    exact mem_filtration_iff_support.1 h_loc_18107 a (Finset.mem_filter.1 ha).1
  refine ⟨polynomial_saturation_criterion_1, Submodule.mem_inf.2 ⟨h_mem_1162, h_mem_397⟩, ?_⟩
  have complex_derivative_eq : padic_polynomial_substitution_1 p n R A ∈
      weighted_polynomial_subspace p (fun _ : level_polynomial_data R => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun l => (level_polynomial_degree_1 R d l : ℝ)) E := by
    refine weighted_subspace_substitution_bound p (padic_polynomial_substitution_1 p n R) (ω := 1) (fun v => ?_) hA
    obtain ⟨⟨i, j⟩, hj⟩ := v
    have hw : (level_polynomial_degree_1 R d (binary_variable_index R i) : ℝ) = 1 := by
      fin_cases i <;> simp [level_polynomial_degree_1, binary_variable_index, Fin.ext_iff]
    have hx : padic_polynomial_substitution_1 p n R (X ⟨(i, j), hj⟩) =
        X (R := PrimeLocalAnalysis.padic_matrix_set_transform p) (σ := RelationTerm (fun _ : level_polynomial_data R => n)) ⟨(binary_variable_index R i, j), hj⟩ :=
      rename_X (R := PrimeLocalAnalysis.padic_matrix_set_transform p) _ _
    have key := weighted_coordinate_mem_subspace p (K := PrimeLocalAnalysis.padic_matrix_set_transform p) (fun l => (level_polynomial_degree_1 R d l : ℝ))
      (dep := fun _ : level_polynomial_data R => n) ⟨(binary_variable_index R i, j), hj⟩
    rw [hx]
    convert key using 2
    show (1 : Fin 2 → ℝ) i * _ = (level_polynomial_degree_1 R d (binary_variable_index R i) : ℝ) * _
    rw [hw]
    rfl
  have h_mem_836 : padic_polynomial_substitution p n R F polynomial_saturation_criterion_1 ∈
      weighted_polynomial_subspace p (fun _ : level_polynomial_data R => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun l => (level_polynomial_degree_1 R d l : ℝ)) E :=
    weighted_subspace_substitution_bound p (padic_polynomial_substitution p n R F) hgr h_mem_1162
  have h_mem_1799 : padic_polynomial_substitution p n R F h_loc_8132 ∈ restrictSupport (PrimeLocalAnalysis.padic_matrix_set_transform p)
      {b | finrank_adjoin_le_card_of_galois_labels p (fun l => (level_polynomial_degree_1 R d l : ℝ)) b ≠ E} := by
    rw [h_loc_16921, map_sum]
    refine Submodule.sum_mem _ fun a ha => ?_
    have h1 := local_subspace_transform p (padic_polynomial_substitution p n R F) hgr a (Q.coeff a)
    rw [mem_restrictSupport_iff]
    intro b hb
    rw [Set.mem_setOf_eq, mem_weighted_polynomial_subspace_iff.1 h1 b hb]
    exact (Finset.mem_filter.1 ha).2
  have hsum : padic_polynomial_substitution p n R F polynomial_saturation_criterion_1 + padic_polynomial_substitution p n R F h_loc_8132 = padic_polynomial_substitution_1 p n R A := by
    rw [← map_add, ← hsplit, h_le_4957]
  have int_109 : padic_polynomial_substitution p n R F polynomial_saturation_criterion_1 - padic_polynomial_substitution_1 p n R A = -padic_polynomial_substitution p n R F h_loc_8132 := by
    rw [← hsum]
    ring
  have map_zeta_ratio := sub_mem h_mem_836 complex_derivative_eq
  have hZ2 : padic_polynomial_substitution p n R F polynomial_saturation_criterion_1 - padic_polynomial_substitution_1 p n R A ∈ restrictSupport (PrimeLocalAnalysis.padic_matrix_set_transform p)
      {b | finrank_adjoin_le_card_of_galois_labels p (fun l => (level_polynomial_degree_1 R d l : ℝ)) b ≠ E} := by
    rw [int_109]
    exact neg_mem h_mem_1799
  have h_diff : padic_polynomial_substitution p n R F polynomial_saturation_criterion_1 - padic_polynomial_substitution_1 p n R A = 0 := by
    ext b
    rw [MvPolynomial.coeff_zero]
    by_contra eva_108
    have hb : b ∈ (padic_polynomial_substitution p n R F polynomial_saturation_criterion_1 - padic_polynomial_substitution_1 p n R A).support := mem_support_iff.2 eva_108
    exact ((mem_restrictSupport_iff _).1 hZ2 (Finset.mem_coe.2 hb)) (mem_weighted_polynomial_subspace_iff.1 map_zeta_ratio b hb)
  exact sub_eq_zero.1 h_diff

end w_arith.Roth_1
