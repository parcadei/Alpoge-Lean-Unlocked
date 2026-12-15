import P.ScalarTowerPolynomialComparison_M47438

noncomputable section
namespace w_arith.D
open Polynomial Ari_102.Pri_101.PolynomialElimination_2

theorem weight_map_domain_2 {σ τ M : Type} [AddCommMonoid M] (f : σ → τ) (w : τ → M) (u : σ →₀ ℕ) :
    Finsupp.weight w (u.mapDomain f) = Finsupp.weight (w ∘ f) u := by
  simp only [Finsupp.weight_apply]
  exact Finsupp.sum_mapDomain_index (fun i => zero_smul ℕ (w i)) (fun i c₁ c₂ => add_smul c₁ c₂ (w i))

theorem is_weighted_homogeneous_rename_of_homogeneous {R : Type} [CommRing R] (a n : ℕ) {q : MvPolynomial (Fin 2) R}
    (hq : q.IsHomogeneous n) :
    (MvPolynomial.rename ![(0 : Fin 3), 2] q).IsWeightedHomogeneous (analytic_tensor_entry a) n := by
  intro d hd
  obtain ⟨u, rfl, hu⟩ := MvPolynomial.coeff_rename_ne_zero _ _ _ hd
  have hw : analytic_tensor_entry a ∘ ![(0 : Fin 3), 2] = 1 := by
    funext i
    fin_cases i <;> rfl
  rw [weight_map_domain_2, ← hq hu, hw]

theorem trivariate_polynomial_weighted_homogeneous {R : Type} [CommRing R] {a N : ℕ} {G : (MvPolynomial (Fin 2) R)[X]}
    (hG : WeightedMonicPolynomial a N G) : (to_trivariate_polynomial G).IsWeightedHomogeneous (analytic_tensor_entry a) (a * N) := by
  rw [to_trivariate_polynomial, Polynomial.eval₂_eq_sum_range, hG.deg]
  refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun i hi => ?_
  have hi : i ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have h := (is_weighted_homogeneous_rename_of_homogeneous a _ (hG.hom i hi)).mul
    ((MvPolynomial.isWeightedHomogeneous_X R (analytic_tensor_entry a) (1 : Fin 3)).pow i)
  have e : a * (N - i) + i • analytic_tensor_entry a 1 = a * N := by
    change a * (N - i) + i • a = a * N
    rw [smul_eq_mul, mul_comm i a, ← mul_add, Nat.sub_add_cancel hi]
  rw [e] at h
  exact h

theorem map_to_trivariate {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (G : (MvPolynomial (Fin 2) R)[X]) :
    MvPolynomial.map f (to_trivariate_polynomial G) = to_trivariate_polynomial (G.map (MvPolynomial.map f)) := by
  simp only [to_trivariate_polynomial]
  rw [Polynomial.hom_eval₂, Polynomial.eval₂_map, MvPolynomial.map_X]
  congr 1
  refine RingHom.ext fun q => ?_
  simp [MvPolynomial.map_rename]

theorem rename_trivariate_eq_block_relation {R : Type} [CommRing R] (G : (MvPolynomial (Fin 2) R)[X]) :
    MvPolynomial.rename three_to_five_index (to_trivariate_polynomial G) = reindex_block_relation G := by
  simp only [to_trivariate_polynomial, reindex_block_relation]
  change (MvPolynomial.rename three_to_five_index).toRingHom (G.eval₂ _ _) = _
  rw [Polynomial.hom_eval₂]
  congr 1
  · refine RingHom.ext fun q => ?_
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.rename_rename]
    have hx : three_to_five_index ∘ ![(0 : Fin 3), 2] = ![(0 : Fin 5), 2] := by
      funext i
      fin_cases i <;> rfl
    rw [hx]
  · simp [three_to_five_index]

section exists_surjective_witt_lift
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

theorem universal_polynomial_three_to_five (j : Fin 3) :
    WittVector.map (block_polynomial_hom K).toRingHom (triple_sub_one_mul_eq_zero p K j) = exists_universal_support_polynomial p not_independent_of_single_generator K (three_to_five_index j) := by
  refine WittVector.ext fun n => ?_
  rw [WittVector.map_coeff]
  match n with
  | 0 => simp [triple_sub_one_mul_eq_zero, exists_universal_support_polynomial, block_polynomial_hom, scalar_tower_polynomial_comparison]; exact MvPolynomial.rename_X _ _
  | 1 => simp [triple_sub_one_mul_eq_zero, exists_universal_support_polynomial, block_polynomial_hom, scalar_tower_polynomial_comparison]; exact MvPolynomial.rename_X _ _
  | n + 2 => simp [triple_sub_one_mul_eq_zero, exists_universal_support_polynomial]

theorem witt_map_constant_comp :
    (WittVector.map (block_polynomial_hom K).toRingHom).comp (WittVector.map (MvPolynomial.C : K →+* block_matrix_data K)) =
      WittVector.map (p := p) (MvPolynomial.C : K →+* Pol_101 K not_independent_of_single_generator) := by
  refine RingHom.ext fun x => WittVector.ext fun n => ?_
  simp [WittVector.map_coeff, block_polynomial_hom]

theorem witt_component_coeff_identity (G : (MvPolynomial (Fin 2) (WittVector p K))[X]) (m0 : WittVector p K) (i : ℕ) :
    block_polynomial_hom K (witt_polynomial_component p K G i) = (witt_coordinate_pair_2 p K G m0 0).coeff i := by
  have h : block_polynomial_hom K (witt_polynomial_component p K G i) = (WittVector.map (block_polynomial_hom K).toRingHom
      (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (triple_sub_one_mul_eq_zero p K) (to_trivariate_polynomial G))).coeff i := by
    rw [WittVector.map_coeff]
    rfl
  have hu : WittVector.map (block_polynomial_hom K).toRingHom ∘ triple_sub_one_mul_eq_zero p K = exists_universal_support_polynomial p not_independent_of_single_generator K ∘ three_to_five_index :=
    funext fun j => universal_polynomial_three_to_five j
  rw [h, MvPolynomial.eval₂_comp_left, witt_map_constant_comp, hu, witt_coordinate_pair_2, ← MvPolynomial.eval₂_rename,
    rename_trivariate_eq_block_relation]
  rfl

theorem cross_product_identity (G : (MvPolynomial (Fin 2) (WittVector p K))[X]) (m0 : WittVector p K) :
    (witt_coordinate_pair_2 p K G m0 1).coeff 0 = MvPolynomial.C (witt_constant_coeff_1 m0) -
      (MvPolynomial.X (scalar_tower_polynomial_comparison 3 0) * MvPolynomial.X (scalar_tower_polynomial_comparison 0 0) + MvPolynomial.X (scalar_tower_polynomial_comparison 4 0) * MvPolynomial.X (scalar_tower_polynomial_comparison 2 0)) := by
  have hc : ∀ x : WittVector p (Pol_101 K not_independent_of_single_generator), x.coeff 0 = WittVector.constantCoeff x := fun _ => rfl
  have hr : lie_representation_of_adjoint_generation G m0 1 = MvPolynomial.C m0 - MvPolynomial.X 3 * MvPolynomial.X 0 -
      MvPolynomial.X 4 * MvPolynomial.X 2 := rfl
  rw [witt_coordinate_pair_2, hr]
  simp only [MvPolynomial.eval₂_sub, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C, MvPolynomial.eval₂_X]
  rw [hc]
  simp only [map_sub, map_mul]
  simp only [← hc, WittVector.map_coeff]
  rw [sub_sub]
  rfl

omit [Fact p.Prime] in
theorem eval_block_polynomial (ζ : Fin 5 → WittVector p K) (P : block_matrix_data K) :
    ev K not_independent_of_single_generator ζ (block_polynomial_hom K P) = MvPolynomial.eval (witt_coordinate_array ζ) P := by
  rw [ev, block_polynomial_hom, MvPolynomial.aeval_rename]
  rfl

theorem truncate_eval_eq {R ι : Type} [CommRing R] (n : ℕ) (F : MvPolynomial ι (WittVector p R))
    (s t : ι → WittVector p R) (h : ∀ j, WittVector.truncate n (s j) = WittVector.truncate n (t j)) :
    WittVector.truncate n (MvPolynomial.eval s F) = WittVector.truncate n (MvPolynomial.eval t F) := by
  change WittVector.truncate n (MvPolynomial.eval₂ (RingHom.id _) s F) =
    WittVector.truncate n (MvPolynomial.eval₂ (RingHom.id _) t F)
  rw [MvPolynomial.eval₂_comp_left, MvPolynomial.eval₂_comp_left]
  congr 1
  funext j
  exact h j

theorem eval_witt_polynomial_component (G : (MvPolynomial (Fin 2) (WittVector p K))[X]) (m0 : WittVector p K)
    (ζ : Fin 5 → WittVector p K) (hζ : MvPolynomial.eval ζ (lie_representation_of_adjoint_generation G m0 0) = 0) (i : ℕ) (hi : i < 2) :
    MvPolynomial.eval (witt_coordinate_array ζ) (witt_polynomial_component p K G i) = 0 := by
  have h1 : (WittVector.map (MvPolynomial.eval (witt_coordinate_array ζ))).comp (WittVector.map (MvPolynomial.C : K →+* block_matrix_data K)) =
      RingHom.id (WittVector p K) := by
    refine RingHom.ext fun x => WittVector.ext fun n => ?_
    simp [WittVector.map_coeff]
  have e1 : MvPolynomial.eval (witt_coordinate_array ζ) (witt_polynomial_component p K G i) = (MvPolynomial.eval
      (fun j => WittVector.map (MvPolynomial.eval (witt_coordinate_array ζ)) (triple_sub_one_mul_eq_zero p K j)) (to_trivariate_polynomial G)).coeff i := by
    rw [witt_polynomial_component, ← WittVector.map_coeff, MvPolynomial.eval₂_comp_left, h1]
    rfl
  have e2 : MvPolynomial.eval (ζ ∘ three_to_five_index) (to_trivariate_polynomial G) = 0 := by
    rw [← MvPolynomial.eval_rename, rename_trivariate_eq_block_relation]
    exact hζ
  have spe_100 := truncate_eval_eq 2 (to_trivariate_polynomial G)
    (fun j => WittVector.map (MvPolynomial.eval (witt_coordinate_array ζ)) (triple_sub_one_mul_eq_zero p K j)) (ζ ∘ three_to_five_index) fun j => by
      refine TruncatedWittVector.ext fun k => ?_
      rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.map_coeff]
      fin_cases k <;> simp [triple_sub_one_mul_eq_zero, witt_coordinate_array]
  rw [e1, ← WittVector.coeff_truncate _ ⟨i, hi⟩, spe_100, e2, WittVector.coeff_truncate]
  exact WittVector.zero_coeff _ _ _
end exists_surjective_witt_lift

theorem normalized_exponent_eq_ratio (a p : ℕ) (hp : (p : ℝ) ≠ 0) (v : Fin 3 × Fin 2) :
    wt a (three_to_five_index v.1) * Ari_102.Pri_101.PolynomialElimination_2.exists_monic_division_degree_bound p (scalar_tower_polynomial_comparison (three_to_five_index v.1) v.2) = (exponent_table a p v : ℝ) / p := by
  obtain ⟨j, l⟩ := v
  fin_cases j <;> fin_cases l <;> simp [wt, analytic_tensor_entry, exponent_table, three_to_five_index, scalar_tower_polynomial_comparison, Ari_102.Pri_101.PolynomialElimination_2.exists_monic_division_degree_bound] <;>
    field_simp

theorem norm_transformed_le_div_prime (a p : ℕ) (hp : (p : ℝ) ≠ 0) (ha : 1 ≤ a) (v : Fin 3 × Fin 2) :
    (1 : Fin 5 → ℝ) (three_to_five_index v.1) * Ari_102.Pri_101.PolynomialElimination_2.exists_monic_division_degree_bound p (scalar_tower_polynomial_comparison (three_to_five_index v.1) v.2) ≤
      (exponent_table a p v : ℝ) / p := by
  rw [← normalized_exponent_eq_ratio a p hp v, Pi.one_apply]
  refine mul_le_mul_of_nonneg_right ?_ (by unfold Ari_102.Pri_101.PolynomialElimination_2.exists_monic_division_degree_bound; positivity)
  obtain ⟨j, l⟩ := v
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  fin_cases j <;> simp [wt, three_to_five_index, ha']

theorem exponent_table_block_estimate {a p : ℕ} [Fact p.Prime] {K : Type} [Field K] (ω : Fin 5 → ℝ)
    (hω : ∀ v : Fin 3 × Fin 2,
      ω (three_to_five_index v.1) * Ari_102.Pri_101.PolynomialElimination_2.exists_monic_division_degree_bound p (scalar_tower_polynomial_comparison (three_to_five_index v.1) v.2) ≤ (exponent_table a p v : ℝ) / p)
    {e : ℕ} {P : block_matrix_data K} (hP : P.IsWeightedHomogeneous (exponent_table a p) e) :
    block_polynomial_hom K P ∈ weight_filtration_1 p not_independent_of_single_generator K ω ((e : ℝ) / p) := by
  rw [weight_filtration_1, MvPolynomial.mem_restrictSupport_iff]
  intro m hm
  have hm' : (MvPolynomial.rename (fun v : Fin 3 × Fin 2 => scalar_tower_polynomial_comparison (three_to_five_index v.1) v.2) P).coeff m ≠ 0 :=
    MvPolynomial.mem_support_iff.mp hm
  obtain ⟨u, rfl, hu⟩ := MvPolynomial.coeff_rename_ne_zero _ _ _ hm'
  rw [Set.mem_ofPred_eq, Ari_102.Pri_101.PolynomialElimination_2.finrank_adjoin_le_card_of_galois_labels, weight_map_domain_2, ← hP hu]
  simp only [Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, smul_eq_mul, Nat.cast_mul, nsmul_eq_mul,
    Finset.sum_div, Function.comp_apply]
  refine Finset.sum_le_sum fun v _ => ?_
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (hω v) (Nat.cast_nonneg _)

theorem block_generator_eq_pow {p : ℕ} [Fact p.Prime] {K : Type} [Field K] :
    disjoint_average_norm_dist_bounds p not_independent_of_single_generator K (MvPolynomial.X 0) = block_polynomial_hom K (MvPolynomial.X (0, 0)) ^ p := by
  rw [disjoint_average_norm_dist_bounds, MvPolynomial.aeval_X, block_polynomial_hom, MvPolynomial.rename_X]
  simp [exists_universal_support_polynomial]
  rfl

theorem multivariate_polynomial_criterion_7 : polynomial_identity_condition_3 := by
  intro p _ K _ a N G m0 ζ hG
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  exact ⟨trivariate_polynomial_weighted_homogeneous hG, map_to_trivariate witt_constant_coeff_1 G, fun i _ => witt_component_coeff_identity G m0 i,
    cross_product_identity G m0, eval_block_polynomial ζ, fun h i hi => eval_witt_polynomial_component G m0 ζ h i hi,
    fun ha _ _ hP => ⟨exponent_table_block_estimate _ (fun v => (normalized_exponent_eq_ratio a p hp v).le) hP,
      exponent_table_block_estimate _ (norm_transformed_le_div_prime a p hp ha) hP⟩, block_generator_eq_pow⟩

end w_arith.D
