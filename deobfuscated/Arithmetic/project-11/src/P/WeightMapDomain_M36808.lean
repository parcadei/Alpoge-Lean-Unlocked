import P.FiveVariableRelationTerm_M31156

noncomputable section
namespace ExplicitBounds_1.Curves_1
open Polynomial Ari_102.Pri_101.PolynomialElimination_2

theorem weight_map_domain_2 {σ τ M : Type} [AddCommMonoid M] (f : σ → τ) (w : τ → M) (u : σ →₀ ℕ) :
    Finsupp.weight w (u.mapDomain f) = Finsupp.weight (w ∘ f) u := by
  simp only [Finsupp.weight_apply]
  exact Finsupp.sum_mapDomain_index (fun i => zero_smul ℕ (w i)) fun i c₁ c₂ => add_smul c₁ c₂ (w i)

theorem rename_weighted_homogeneous_2 {R : Type} [CommRing R] (a n : ℕ)
    {q : MvPolynomial (Fin 2) R}
    (hq : q.IsHomogeneous n) :
    (MvPolynomial.rename ![(0 : Fin 3), 2] q).IsWeightedHomogeneous (ternary_exponent a) n := by
  intro d hd
  obtain ⟨u, rfl, hu⟩ := MvPolynomial.coeff_rename_ne_zero _ _ _ hd
  have hw : ternary_exponent a ∘ ![(0 : Fin 3), 2] = 1 := by
    funext i
    fin_cases i <;> rfl
  rw [weight_map_domain_2, ← hq hu, hw]

theorem flatten_trivariate_weighted_homogeneous {R : Type} [CommRing R] {a N : ℕ} {G : (MvPolynomial
    (Fin 2) R)[X]}
    (hG : WeightedHomogeneousMonic a N G) : (flatten_trivariate G).IsWeightedHomogeneous (ternary_exponent a)
      (a * N) := by
  rw [flatten_trivariate, Polynomial.eval₂_eq_sum_range, hG.natDegree_eq]
  refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun i hi => ?_
  have hi : i ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have h := (rename_weighted_homogeneous_2 a _ (hG.coeff_is_homogeneous i hi)).mul
    ((MvPolynomial.isWeightedHomogeneous_X R (ternary_exponent a) (1 : Fin 3)).pow i)
  convert h using 1
  change a * N = a * (N - i) + i * a
  rw [mul_comm i a, ← mul_add, Nat.sub_add_cancel hi]

theorem map_flatten_trivariate {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (G :
    (MvPolynomial (Fin 2) R)[X]) :
    MvPolynomial.map f (flatten_trivariate G) = flatten_trivariate (G.map (MvPolynomial.map f)) := by
  rw [flatten_trivariate, flatten_trivariate, Polynomial.hom_eval₂, Polynomial.eval₂_map,
    MvPolynomial.map_X]
  congr 1
  exact RingHom.ext fun q => by simp [MvPolynomial.map_rename]

private theorem rename_flatten_trivariate {R : Type} [CommRing R] (G : (MvPolynomial (Fin 2) R)[X]) :
    MvPolynomial.rename triple_index_map (flatten_trivariate G) = expand_to_five_variables G := by
  change (MvPolynomial.rename triple_index_map).toRingHom (G.eval₂ _ _) = G.eval₂ _ _
  rw [Polynomial.hom_eval₂]
  congr 1
  · refine RingHom.ext fun q => ?_
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      MvPolynomial.rename_rename]
    have hx : triple_index_map ∘ ![(0 : Fin 3), 2] = ![(0 : Fin 5), 2] := by
      funext i
      fin_cases i <;> rfl
    rw [hx]
  · simp [triple_index_map]

section exists_surjective_witt_lift
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

private theorem witt_map_comp_constant :
    (WittVector.map (five_variable_algebra_hom K).toRingHom).comp
        (WittVector.map (MvPolynomial.C : K →+* polynomial_algebra K)) =
      WittVector.map (p := p) (MvPolynomial.C : K →+* Pol_101 K five_variable_exponents) :=
  RingHom.ext fun x => WittVector.ext fun n => by simp [WittVector.map_coeff, five_variable_algebra_hom]

private theorem truncate_eval_eq {R ι : Type} [CommRing R] (n : ℕ)
    (F : MvPolynomial ι (WittVector p R)) (s t : ι → WittVector p R)
    (h : ∀ j, WittVector.truncate n (s j) = WittVector.truncate n (t j)) :
    WittVector.truncate n (MvPolynomial.eval s F) =
      WittVector.truncate n (MvPolynomial.eval t F) := by
  change WittVector.truncate n (MvPolynomial.eval₂ (RingHom.id _) s F) =
    WittVector.truncate n (MvPolynomial.eval₂ (RingHom.id _) t F)
  rw [MvPolynomial.eval₂_comp_left, MvPolynomial.eval₂_comp_left]
  congr 1
  exact funext h

theorem five_variable_witt_coordinate (j : Fin 3) :
    WittVector.map (five_variable_algebra_hom K).toRingHom (witt_coordinate_triple p K j) = exists_universal_support_polynomial p five_variable_exponents K
      (triple_index_map j) := by
  refine WittVector.ext fun n => ?_
  rw [WittVector.map_coeff]
  match n with
  | 0 =>
    simp only [witt_coordinate_triple, exists_universal_support_polynomial, five_variable_algebra_hom, WittVector.coeff_mk]
    exact MvPolynomial.rename_X _ _
  | 1 =>
    simp only [witt_coordinate_triple, exists_universal_support_polynomial, five_variable_algebra_hom, WittVector.coeff_mk]
    exact MvPolynomial.rename_X _ _
  | n + 2 => simp [witt_coordinate_triple, exists_universal_support_polynomial]

theorem eval_witt_coordinate_coeff (G : (MvPolynomial (Fin 2) (WittVector p K))[X])
    (m0 : WittVector p K) (i : ℕ) :
    five_variable_algebra_hom K (witt_polynomial_component_1 p K G i) = (witt_coordinate_pair p K G m0 0).coeff i := by
  have hu : WittVector.map (five_variable_algebra_hom K).toRingHom ∘ witt_coordinate_triple p K =
      exists_universal_support_polynomial p five_variable_exponents K ∘ triple_index_map :=
    funext five_variable_witt_coordinate
  have h : five_variable_algebra_hom K (witt_polynomial_component_1 p K G i) = (WittVector.map (five_variable_algebra_hom K).toRingHom
      (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (witt_coordinate_triple p K)
        (flatten_trivariate G))).coeff i := by
    rw [WittVector.map_coeff]
    rfl
  rw [h, MvPolynomial.eval₂_comp_left, witt_map_comp_constant, hu, witt_coordinate_pair,
    ← MvPolynomial.eval₂_rename, rename_flatten_trivariate]
  rfl

theorem relation_polynomial_expansion (G : (MvPolynomial (Fin 2) (WittVector p K))[X])
    (m0 : WittVector p K) :
    (witt_coordinate_pair p K G m0 1).coeff 0 = MvPolynomial.C (witt_constant_coeff m0) -
      (MvPolynomial.X (five_variable_relation_term 3 0) * MvPolynomial.X (five_variable_relation_term 0 0) + MvPolynomial.X
        (five_variable_relation_term 4 0) * MvPolynomial.X (five_variable_relation_term 2 0)) := by
  have hc : ∀ x : WittVector p (Pol_101 K five_variable_exponents), x.coeff 0 = WittVector.constantCoeff x :=
    fun _ => rfl
  have hr : auxiliary_polynomial_pair G m0 1 = MvPolynomial.C m0 - MvPolynomial.X 3 * MvPolynomial.X 0 -
      MvPolynomial.X 4 * MvPolynomial.X 2 := rfl
  rw [witt_coordinate_pair, hr]
  simp only [MvPolynomial.eval₂_sub, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C,
    MvPolynomial.eval₂_X]
  rw [hc]
  simp only [map_sub, map_mul]
  simp only [← hc, WittVector.map_coeff]
  rw [sub_sub]
  rfl

omit [Fact p.Prime] in
theorem eval_five_variable_substitution (ζ : Fin 5 → WittVector p K) (P : polynomial_algebra K) :
    ev K five_variable_exponents ζ (five_variable_algebra_hom K P) = MvPolynomial.eval (witt_coordinate_array_2 ζ) P := by
  rw [ev, five_variable_algebra_hom, MvPolynomial.aeval_rename]
  rfl

theorem eval_low_witt_coordinate (G : (MvPolynomial (Fin 2) (WittVector p K))[X])
    (m0 : WittVector p K)
    (ζ : Fin 5 → WittVector p K) (hζ : MvPolynomial.eval ζ (auxiliary_polynomial_pair G m0 0) = 0) (i : ℕ)
      (hi : i < 2) :
    MvPolynomial.eval (witt_coordinate_array_2 ζ) (witt_polynomial_component_1 p K G i) = 0 := by
  have h1 : (WittVector.map (MvPolynomial.eval (witt_coordinate_array_2 ζ))).comp
      (WittVector.map (MvPolynomial.C : K →+* polynomial_algebra K)) = RingHom.id (WittVector p K) :=
    RingHom.ext fun x => WittVector.ext fun n => by simp [WittVector.map_coeff]
  have e1 : MvPolynomial.eval (witt_coordinate_array_2 ζ) (witt_polynomial_component_1 p K G i) = (MvPolynomial.eval
      (fun j => WittVector.map (MvPolynomial.eval (witt_coordinate_array_2 ζ)) (witt_coordinate_triple p K j))
      (flatten_trivariate G)).coeff i := by
    rw [witt_polynomial_component_1, ← WittVector.map_coeff, MvPolynomial.eval₂_comp_left, h1]
    rfl
  have e2 : MvPolynomial.eval (ζ ∘ triple_index_map) (flatten_trivariate G) = 0 := by
    rw [← MvPolynomial.eval_rename, rename_flatten_trivariate]
    exact hζ
  have spe_100 := truncate_eval_eq 2 (flatten_trivariate G)
    (fun j => WittVector.map (MvPolynomial.eval (witt_coordinate_array_2 ζ)) (witt_coordinate_triple p K j))
    (ζ ∘ triple_index_map) fun j => TruncatedWittVector.ext fun k => by
      rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.map_coeff]
      fin_cases k <;> simp [witt_coordinate_triple, witt_coordinate_array_2]
  rw [e1, ← WittVector.coeff_truncate _ ⟨i, hi⟩, spe_100, e2, WittVector.coeff_truncate]
  exact WittVector.zero_coeff _ _ _

end exists_surjective_witt_lift

private theorem relation_weight_eq_exponent_div_prime (a p : ℕ) (hp : (p : ℝ) ≠ 0) (v : Fin 3 × Fin 2) :
    weight_vector a (triple_index_map v.1) * exists_monic_division_degree_bound p (five_variable_relation_term (triple_index_map v.1) v.2) =
      (exponent_table_1 a p v : ℝ) / p := by
  obtain ⟨j, l⟩ := v
  fin_cases j <;> fin_cases l <;>
    simp [weight_vector, ternary_exponent, exponent_table_1, triple_index_map, five_variable_relation_term, exists_monic_division_degree_bound] <;>
    field_simp

private theorem relation_term_weight_le (a p : ℕ) (hp : (p : ℝ) ≠ 0) (ha : 1 ≤ a) (v : Fin 3 × Fin 2) :
    (1 : Fin 5 → ℝ) (triple_index_map v.1) * exists_monic_division_degree_bound p (five_variable_relation_term (triple_index_map v.1) v.2) ≤
      (exponent_table_1 a p v : ℝ) / p := by
  rw [← relation_weight_eq_exponent_div_prime a p hp v, Pi.one_apply]
  refine mul_le_mul_of_nonneg_right ?_ (by unfold exists_monic_division_degree_bound; positivity)
  obtain ⟨j, l⟩ := v
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  fin_cases j <;> simp [weight_vector, triple_index_map, ha']

theorem weight_filtration_of_variable_bounds {a p : ℕ} [Fact p.Prime] {K : Type} [Field K] (ω : Fin 5 → ℝ)
    (hω : ∀ v : Fin 3 × Fin 2,
      ω (triple_index_map v.1) * Ari_102.Pri_101.PolynomialElimination_2.exists_monic_division_degree_bound p (five_variable_relation_term
        (triple_index_map v.1) v.2) ≤ (exponent_table_1 a p v : ℝ) / p)
    {e : ℕ} {P : polynomial_algebra K} (hP : P.IsWeightedHomogeneous (exponent_table_1 a p) e) :
    five_variable_algebra_hom K P ∈ weight_filtration_1 p five_variable_exponents K ω ((e : ℝ) / p) := by
  rw [weight_filtration_1, MvPolynomial.mem_restrictSupport_iff]
  intro m hm
  obtain ⟨u, rfl, hu⟩ :=
    MvPolynomial.coeff_rename_ne_zero _ _ _ (MvPolynomial.mem_support_iff.mp hm)
  rw [Set.mem_ofPred_eq, finrank_adjoin_le_card_of_galois_labels, weight_map_domain_2, ← hP hu]
  simp only [Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, smul_eq_mul, Nat.cast_mul,
    nsmul_eq_mul, Finset.sum_div, Function.comp_apply]
  refine Finset.sum_le_sum fun v _ => ?_
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (hω v) (Nat.cast_nonneg _)

theorem polynomial_components_mem_weight_filtration {a p : ℕ} [Fact p.Prime] {K : Type} [Field K] (ha : 1 ≤ a)
    {e : ℕ} {P : polynomial_algebra K} (hP : P.IsWeightedHomogeneous (exponent_table_1 a p) e) :
    five_variable_algebra_hom K P ∈ weight_filtration_1 p five_variable_exponents K (weight_vector a) ((e : ℝ) / p) ∧
      five_variable_algebra_hom K P ∈ weight_filtration_1 p five_variable_exponents K 1 ((e : ℝ) / p) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  exact ⟨weight_filtration_of_variable_bounds _ (fun v => (relation_weight_eq_exponent_div_prime a p hp v).le) hP,
    weight_filtration_of_variable_bounds _ (relation_term_weight_le a p hp ha) hP⟩

theorem block_generator_eq_pow {p : ℕ} [Fact p.Prime] {K : Type} [Field K] :
    disjoint_average_norm_dist_bounds p five_variable_exponents K (MvPolynomial.X 0) = five_variable_algebra_hom K (MvPolynomial.X (0, 0)) ^ p := by
  rw [disjoint_average_norm_dist_bounds, MvPolynomial.aeval_X, five_variable_algebra_hom, MvPolynomial.rename_X]
  simp [exists_universal_support_polynomial]
  rfl

end ExplicitBounds_1.Curves_1

