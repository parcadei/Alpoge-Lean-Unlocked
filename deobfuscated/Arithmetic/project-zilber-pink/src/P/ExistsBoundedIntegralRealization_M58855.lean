import P.ExistsRatioGenerators_M51359

set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.period_block_projection
open SiegelGeometry Matrix MvPolynomial differentiable_function_integral_estimate
open PolynomialMatrix_4 (ContainsSpecialLinear_1 E is_relative_polynomial_zero_locus CommonFormallyEtaleHypersurfaceChart Le con_101 valuation_comparison_of_relations le_expansion exp_bound_mono exp_iterate_add)
open SiegelGeometry.scalar_extension_condition_1 (ClosedProjectiveEmbedding)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

attribute [local irreducible] is_admissible_matrix.co PolynomialMatrix_4.E
variable (g_of_lefschetz_and_symmetric_operators : polynomial_pair_relation) (symmetric_shear_conjugation : F.frame_zilber_pink_height_bound) (p1 : scalar_extension_condition_1.scaled_corrections_mem_valuation_subring) {j M M' R v : ℕ} (h_loc_15100 : PolynomialMatrix_4.ContainsSpecialLinear_1 R) (hM : 0 < M') (combine_algebra_blocks : ThetaMonodromyCriterion g r M' (relation_witness_subsets g M'))
  (eq : matrix_representation_condition g r M' R) (c0 : 8 * M' ^ 2 ≤ R) {π : Fin j → is_admissible_complex_matrix (g * j) (r * j) M' → is_admissible_complex_matrix g r M'}
  (hπ : ∀ p : Fin j → WittCoordinateLift (g + r), (∀ i, p i ∈ theta_coordinate_value_pow_four_transform g r) →
    block_diagonal_adjoint j p ∈ theta_coordinate_value_pow_four_transform (g * j) (r * j) ∧ ∀ k, co M' (block_diagonal_adjoint j p) k = ∏ i, co M' (p i) (π i k))
  {ι : is_admissible_complex_matrix g r M → is_admissible_complex_matrix g r M'} (hι : ∀ T k, co M T k = co M' T (ι k)) {c₀ : is_admissible_complex_matrix g r M} {I : Fin v → is_admissible_complex_matrix g r M}
include hπ in
theorem product_eq_smul_product {p : Fin j → WittCoordinateLift (g + r)} {c : is_admissible_complex_matrix g r M'} (hp : ∀ i, p i ∈ theta_coordinate_value_pow_four_transform g r ∧ co M' (p i) c ≠ 0) :
    co M' (block_diagonal_adjoint j p) = (∏ i, co M' (p i) c) • fun k => ∏ i, F.exists_intermediate_field_with_indep_generators (co M') c (p i) (π i k) := funext fun k => by
  rw [(hπ p fun i => (hp i).1).2, Pi.smul_apply, smul_eq_mul, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => (mul_div_cancel₀ _ (hp i).2).symm
theorem polarized_period_of_projective_embedding (p1 : scalar_extension_condition_1.scaled_corrections_mem_valuation_subring) {σ : Type} [Fintype σ] {f : MvPolynomial σ ℤ} {Z : ℕ} (h : ClosedProjectiveEmbedding f Z (2 ^ Z)) : PolarizedPeriodData Z f :=
  ⟨(p1 σ f _ _ h).1, fun m => by exact_mod_cast (p1 σ f _ _ h).2 m⟩
include g_of_lefschetz_and_symmetric_operators symmetric_shear_conjugation p1 h_loc_15100 hM combine_algebra_blocks eq c0 hπ hι
theorem exists_bounded_integral_realization (al : ∀ T ∈ theta_coordinate_value_pow_four_transform g r, coordinate_field_relation_1 F.Alg_100 (co M T) (co M' T)) {e w : ℕ} {f : is_admissible_complex_matrix g r M → (Option (Fin v) → ℂ) → ℂ}
    (hf : ∀ c, matrix_function_bound e (f c)) (t : is_admissible_complex_matrix g r M → ℂ) (hw : Fintype.card (is_admissible_complex_matrix g r M) * (e + 1) ^ (v + 1) + j * v ≤ w)
    (c1 : w + 2 + j * Fintype.card (is_admissible_complex_matrix g r M') ≤ R) (c2 : (e + 1) ^ (v + 1) ≤ R) (curve_point_vanishing_of_fiber_hypotheses : 1 + (v + 1) * e ≤ R) (integer_ring_criterion_of_saturation : 1 + j ≤ R)
    {p : Fin j → WittCoordinateLift (g + r)} (hp : ∀ i, p i ∈ theta_coordinate_value_pow_four_transform g r ∧ co M (p i) c₀ ≠ 0 ∧ ∀ c,
      f c (fun o => o.elim (F.exists_intermediate_field_with_indep_generators (co M) c₀ (p i) c) fun l => F.exists_intermediate_field_with_indep_generators (co M) c₀ (p i) (I l)) = 0 ∧
      f c (fun o => o.elim (t c) fun l => F.exists_intermediate_field_with_indep_generators (co M) c₀ (p i) (I l)) ≠ 0) :
    block_diagonal_adjoint j p ∈ matrix_coefficient_family_1 (g * j) (r * j) M' w (E 2 R) := by
  classical
  have definable_coordinate_bounds : ∀ T k, F.exists_intermediate_field_with_indep_generators (co M) c₀ T k = F.exists_intermediate_field_with_indep_generators (co M') (ι c₀) T (ι k) := fun T k => by simp only [F.exists_intermediate_field_with_indep_generators, hι]
  have hp' : ∀ i, p i ∈ theta_coordinate_value_pow_four_transform g r ∧ co M' (p i) (ι c₀) ≠ 0 := fun i => ⟨(hp i).1, hι _ _ ▸ (hp i).2.1⟩
  refine ⟨(hπ p fun i => (hp i).1).1, fun cc => ?_⟩
  choose P d1 d2 using hf
  choose a ha using fun c => eval_eq_sum_bounded_monomials (d1 c)
  simp only [d2, ha, definable_coordinate_bounds] at hp
  obtain ⟨u, hu⟩ : ∃ u, u = fun l => ∏ i, F.exists_intermediate_field_with_indep_generators (co M') (ι c₀) (p i) (π i (cc l)) := ⟨_, rfl⟩
  have submodule_size_bound := countable_algebraic_closure (K := F.Alg_100) ((Set.countable_range t).union (Set.countable_range u))
  generalize hK : exists_countable_algebraic_closure F.Alg_100 (Set.range t ∪ Set.range u) = K at submodule_size_bound
  have h_loc_19056 : IsAlgClosed K := hK ▸ inferInstance
  have conjugate_field_at : ∀ c, t c ∈ K := fun c => hK ▸ mem_closure_of_mem_1 (Or.inl ⟨c, rfl⟩)
  have submodule_rank_bound : ∀ c, u c ∈ K := fun c => hK ▸ mem_closure_of_mem_1 (Or.inr ⟨c, rfl⟩)
  obtain ⟨s, hs⟩ : ∃ s, s ∉ K := by_contra fun hn => not_countable_complex
    ((Set.countable_coe_iff.1 submodule_size_bound).mono fun s _ => not_not.1 fun z => hn ⟨s, z⟩)
  rcases exists_ratio_generators g_of_lefschetz_and_symmetric_operators symmetric_shear_conjugation h_loc_15100 hM combine_algebra_blocks eq c0 (α₀ := Empty) (α := Fin (w + 2)) (β := Option (is_admissible_complex_matrix g r M × (Option (Fin v) → Fin (e + 1))))
    (by simp; omega) (by simp only [Fintype.card_option, Fintype.card_prod (is_admissible_complex_matrix g r M), Fintype.card_fun, Fintype.card_fin]; omega)
    K (ι c₀) Empty.elim (s • u) (fun o => o.elim s fun x => a x.1 x.2) hp' with ⟨F, f1, f2, y, map_ring_bifiltration_exp_mul_exp⟩ | ⟨a', b', p', h1, h2, h3, h4⟩
  · have ev : ∀ x : Fin (w + 2) → ℂ, aeval x (rename (Sum.elim Empty.elim id) F) = aeval (Sum.elim Empty.elim x) F :=
      fun x => by rw [aeval_rename]; congr 2; ext (i | i); exacts [i.elim, rfl]
    obtain ⟨F', x⟩ := exists_nonzero_homogeneous_relation (f := rename (Sum.elim Empty.elim id) F) (fun z => map_ring_bifiltration_exp_mul_exp (by rw [← ev, z, map_zero]))
      (polarized_period_of_projective_embedding p1 fun x ρ mixed_anticommutator_eq_scaled_delta y2 => by rw [ev]; exact f1 _ ρ mixed_anticommutator_eq_scaled_delta (by rintro (i | i); exacts [i.elim, y2 i])) (u := u)
      (fun x => by_contra fun z => hs (mem_of_is_algebraic (is_algebraic_of_specialized_root_1 (indexed_substitution_condition.ev (K := K)
        (P := MvPolynomial.map (Int.castRingHom ℂ) (rename (Sum.elim Empty.elim id) F)) (fun m => by
          rw [coeff_map]; exact intCast_mem K _) (e := fun x l => x none * x (some l)) fun _ => (indexed_substitution_condition.exists_complex_lattice_realization _).mul (indexed_substitution_condition.exists_complex_lattice_realization _))
        submodule_rank_bound (t := x) ((valuation_sum_monomials_le_one _ _).trans ((ev _).trans f2)) fun y => z ((valuation_sum_monomials_le_one _ _).symm.trans y))))
      (∏ i, co M' (p i) (ι c₀))
    exact ⟨F', by rw [product_eq_smul_product hπ hp']; rw [hu] at x; exact x⟩
  exfalso
  generalize hL : exists_countable_algebraic_closure K (Set.range (Sum.elim b' fun x : Fin j × Fin v => F.exists_intermediate_field_with_indep_generators (co M') (ι c₀) (p' x.1) (ι (I x.2)))) = L
  have galois_integral_label : IsAlgClosed L := hL ▸ inferInstance
  have bL : ∀ o, b' o ∈ L := fun o => hL ▸ mem_closure_of_mem_1 ⟨.inl o, rfl⟩
  have period_pair_function : ∀ i c, co M (p' i) c / co M (p' i) c₀ ∈ L := fun i c => by
    rw [hι, hι]
    refine mem_of_is_algebraic (is_algebraic_of_specialized_root_1 (indexed_substitution_condition.pol_100 Finset.univ fun m => (indexed_substitution_condition.const (bL (some (c, m)))).mul
      (indexed_substitution_condition.witt_filtration_finset_prod Finset.univ fun o => indexed_substitution_pow (indexed_substitution_condition.exists_complex_lattice_realization o) (m o))) (x := fun l => F.exists_intermediate_field_with_indep_generators (co M') (ι c₀) (p' i) (ι (I l)))
      (fun l => hL ▸ mem_closure_of_mem_1 ⟨.inr (i, l), rfl⟩) (t := t c) ?_ fun z => ((hp i).2.2 c).2 ?_)
    · have key := h3 _ (SmoothHypersurfaces_1.pol_100 Finset.univ (fun m : Option (Fin v) → Fin (e + 1) => ((complex_function_degree_condition.exists_complex_lattice_realization (Sum.inr (Sum.inl (some (c, m))))).mul
        (complex_function_degree_condition.witt_filtration_finset_prod Finset.univ fun o : Option (Fin v) => (complex_function_degree_condition.pow (f := fun x => o.elim (x (Sum.inr (Sum.inr (i, ι c))))
          fun l => x (Sum.inr (Sum.inr (i, ι (I l))))) (by cases o <;> exact complex_function_degree_condition.exists_complex_lattice_realization _) (m o)).mono
          (Nat.le_of_lt_succ (m o).2))).mono (by simpa using curve_point_vanishing_of_fiber_hypotheses)) (by simpa using c2))
      simp only [optional_place_transition, Sum.elim_inl, Sum.elim_inr, Option.elim_some, Option.elim_none] at key
      exact key ((hp i).2.2 c).1
    · have key := h4 _ (indexed_substitution_condition.pol_100 Finset.univ fun m : Option (Fin v) → Fin (e + 1) => (indexed_substitution_condition.exists_complex_lattice_realization (Sum.inr (Sum.inl (some (c, m))))).mul
        (indexed_substitution_condition.witt_filtration_finset_prod Finset.univ fun o : Option (Fin v) => indexed_substitution_pow (f := fun x => o.elim (t c)
          fun l => x (Sum.inr (Sum.inr (i, ι (I l))))) (by cases o; exacts [indexed_substitution_condition.const (conjugate_field_at c), indexed_substitution_condition.exists_complex_lattice_realization _]) (m o)))
      simp only [optional_place_transition, Sum.elim_inl, Sum.elim_inr, Option.elim_some, Option.elim_none] at key
      exact key z
  have mem : ∀ l, a' l ∈ L := fun l => by
    have key := h3 _ (SmoothHypersurfaces_1.fg_adjoin_and_is_transcendence_basis ((complex_function_degree_condition.exists_complex_lattice_realization (Sum.inl (Sum.inr l))).mono (by omega)) (((complex_function_degree_condition.exists_complex_lattice_realization (Sum.inr (Sum.inl none))).mul
        (complex_function_degree_condition.witt_filtration_finset_prod Finset.univ fun i => complex_function_degree_condition.exists_complex_lattice_realization (Sum.inr (Sum.inr (i, π i (cc l)))))).mono (by simpa using integer_ring_criterion_of_saturation)) (by omega))
    simp only [optional_place_transition, Sum.elim_inl, Sum.elim_inr, Option.elim_some, Option.elim_none] at key
    rw [sub_eq_zero.1 (key (by rw [hu]; exact sub_self _))]
    refine mul_mem (bL _) (prod_mem fun i _ => mem_of_is_algebraic (is_algebraic_of_subalgebra_inclusion (coordinate_field_le_of_ratios_mem (algebraic_closure_le_factor_field L) fun c c' => ?_) (al _ (h2 i).1 _ _)))
    rw [← div_div_div_cancel_right₀ (hι _ _ ▸ (h2 i).2 : co M (p' i) c₀ ≠ 0)]
    exact div_mem (period_pair_function i _) (period_pair_function i _)
  rw [← hL] at mem
  have := elliptic_relation_descent h1 mem
  simp only [Fintype.card_sum, Fintype.card_option, Fintype.card_prod (is_admissible_complex_matrix g r M), Fintype.card_prod (Fin j),
    Fintype.card_fun, Fintype.card_fin] at this
  omega

end is_admissible_matrix.period_block_projection
