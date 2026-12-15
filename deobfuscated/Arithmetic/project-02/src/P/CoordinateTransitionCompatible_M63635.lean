module
public import P.PairedCoordinateIndices_M43223
public import P.ExistsFilteredSectionPair_M05987
public import P.AevalAevalEqSumSmul_M54963

@[expose] public section

noncomputable section

namespace w_arith.scalar_extension_condition_1

open NumberField AbcStatement_1 Polynomial has_bounded_polynomial_representation.V IntermediateFieldArithmetic
open scoped Polynomial.Bivariate

variable {g d : ℕ} {Ω : Type} {X : Ω → ApproximateRootTranslations g d} {J : Ω → ℝ} {e : ∀ o, Fin (dimension_degree_bound g d) → (X o).K} {c : ℕ}
  {la la' : Fin 3 → Fin (dimension_degree_bound g d) → Fin (c + 1)}

variable (X J e la) in
structure BoundedNormalizedSections (k : ℕ) (s : ∀ o, (X o).K) : Prop where
  mem : ∀ o, s o ∈ (X o).exists_etale_factorization_1 k
  bounded : (fun o => s o / rat_func_derivation (X o).F (X o).x (triple_invariant (monomial_triple (e o) la)) ^ k) ∈
    pair_generated_subring (fun o => (X o).F) J (fun o => triple_invariant (monomial_triple (e o) la))
      fun o => ternary_expression (monomial_triple (e o) la)

variable (hg : 2 ≤ g) (he : ∀ o, (X o).BoundedSectionGenerators (J o) (e o))
include hg he

theorem BoundedNormalizedSections.coordinate_transition_compatible (h : ∀ o, ∃ G, (X o).labelled_polynomial_condition (e o) la G)
    {G' : (compatible_sections_subring (fun o => (X o).F) J)[X][Y]}
    (h' : ∀ o, (X o).labelled_polynomial_condition (e o) la' (G'.map (mapRingHom (compatible_sections_subring.value_1 o)))) {k : ℕ} (hk : 0 < k)
    {s : ∀ o, (X o).K} (hs : BoundedNormalizedSections X J e la k s) :
    ∃ N : (compatible_sections_subring (fun o => (X o).F) J)[X][Y], N.degree < (8 * g - 8 : ℕ) ∧
      bivariate_total_degree_le_1 (k * (8 * g - 8) ^ 2) N ∧ ∀ o, (X o).ReducedPolynomialRepresentative (triple_invariant (monomial_triple (e o) la'))
        (ternary_expression (monomial_triple (e o) la')) (G'.map (mapRingHom (compatible_sections_subring.value_1 o))) k (s o)
        (N.map (mapRingHom (compatible_sections_subring.value_1 o))) := by
  obtain ⟨minpoly_estimate, -, -, h_loc_1919⟩ := exists_labelled_polynomial_1 hg he h
  have hG := fun o => (h_loc_1919 o).coordinate_data_of_field_condition
  obtain ⟨hu', hv'⟩ := monomial_triple_mem_pair_generated_subring hg he h la'
  have hD := pair_generated_subring.derivative_ratio_mem_subring hG (fun o => rat_func_derivation (X o).F (X o).x) hu'
  have hY := pair_generated_subring.eval_pair_mem_generated_subring hu' hv' (derivative G')
  have hw := pair_generated_subring.local_integrality_bound (mul_mem hs.bounded (pow_mem hY (k * (8 * g - 8)))) (pow_mem hD k)
  have hN : ∀ o, ∃ q : (X o).F[X][Y], q.degree < (8 * g - 8 : ℕ) ∧ bivariate_total_degree_le_1 (k * (8 * g - 8) ^ 2) q ∧
      (s / (fun o => rat_func_derivation (X o).F (X o).x (triple_invariant (monomial_triple (e o) la)) ^ k) *
        (fun o => eval_section_pair (fun o => triple_invariant (monomial_triple (e o) la')) (fun o => ternary_expression (monomial_triple (e o) la')) o
          (derivative G')) ^ (k * (8 * g - 8)) /
        (fun o => rat_func_derivation (X o).F (X o).x (triple_invariant (monomial_triple (e o) la')) /
          rat_func_derivation (X o).F (X o).x (triple_invariant (monomial_triple (e o) la))) ^ k) o =
        aevalAeval (triple_invariant (monomial_triple (e o) la')) (ternary_expression (monomial_triple (e o) la')) q := by
    intro o
    obtain ⟨N, hN⟩ := (h' o).ternary_monomial_estimate hg hk (hs.mem o)
    refine ⟨N, hN.degree_lt, hN.of_forall_coeff_eval, ?_⟩
    obtain ⟨G, h_le_351⟩ := h o
    have h1 := h_le_351.local_factor_congruence.2.2
    have h2 := (h' o).local_factor_congruence.2.2
    have he := hN.eq
    simp only [Pi.div_apply, Pi.mul_apply, Pi.pow_apply, eval_section_eq_aeval_aeval, ← derivative_map]
    rw [eq_comm, ← mul_left_inj' (pow_ne_zero k h2), he]
    simp only [div_pow]
    field_simp
  obtain ⟨q, hq, h_le_7266, h_loc_5649⟩ := pair_generated_subring.exists_uniform_bivariate_representation hG hu' hv' hw hN
  refine ⟨q, hq, h_le_7266, fun o => ⟨(degree_map_le).trans_lt hq, h_le_7266.map _, ?_⟩⟩
  obtain ⟨G, h_le_351⟩ := h o
  have h1 := h_le_351.local_factor_congruence.2.2
  have h2 := (h' o).local_factor_congruence.2.2
  have hq := h_loc_5649 o
  simp only [Pi.mul_apply, Pi.pow_apply, eval_section_eq_aeval_aeval] at hq
  rw [derivative_map, ← hq]
  simp only [div_pow]
  field_simp

theorem exists_bounded_section_basis (h : ∀ o, ∃ G G', (X o).labelled_polynomial_condition (e o) la G ∧ (X o).labelled_polynomial_condition (e o) la' G' ∧
      (X o).field_coordinate_relations (e o) la la' G G') {k : ℕ} (hk : 2 ≤ k) :
    ∃ b : Fin ((2 * k - 1) * (g - 1)) → ∀ o, (X o).K, (∀ a, BoundedNormalizedSections X J e la k (b a)) ∧ ∀ o,
      LinearIndependent (X o).F (fun a => b a o) ∧
        Submodule.span (X o).F (Set.range fun a => b a o) = (X o).exists_etale_factorization_1 k := by
  have hla : ∀ o, ∃ G, (X o).labelled_polynomial_condition (e o) la G := fun o => by
    obtain ⟨G, -, hG, -⟩ := h o
    exact ⟨G, hG⟩
  have h_exists_168 : ∀ o, ∃ G', (X o).labelled_polynomial_condition (e o) la' G' := fun o => by
    obtain ⟨-, G', -, hG', -⟩ := h o
    exact ⟨G', hG'⟩
  obtain ⟨minpoly_estimate, -, -, h_loc_1919⟩ := exists_labelled_polynomial_1 hg he hla
  have hG := fun o => (h_loc_1919 o).coordinate_data_of_field_condition
  obtain ⟨h_arg_9925, -, -, h_loc_18934⟩ := exists_labelled_polynomial_1 hg he h_exists_168
  have hcov : ∀ o, (X o).field_coordinate_relations (e o) la la' (minpoly_estimate.map (mapRingHom (compatible_sections_subring.value_1 o)))
      (h_arg_9925.map (mapRingHom (compatible_sections_subring.value_1 o))) := fun o => by
    obtain ⟨G, G', h1, h2, h3⟩ := h o
    rwa [h1.coordinate_data_of_field_condition.plane_interpolation_bound (h_loc_1919 o).coordinate_data_of_field_condition, h2.coordinate_data_of_field_condition.plane_interpolation_bound (h_loc_18934 o).coordinate_data_of_field_condition] at h3
  obtain ⟨hu', hv'⟩ := monomial_triple_mem_pair_generated_subring hg he hla la'
  have hq := pair_generated_subring.derivative_ratio_mem_subring hG (fun o => rat_func_derivation (X o).F (X o).x) hu'
  have hY := pair_generated_subring.eval_mem_of_sup_inf_closed (F := fun o => (X o).F) (H := J) (x := fun o => triple_invariant (monomial_triple (e o) la))
    (y := fun o => ternary_expression (monomial_triple (e o) la)) (derivative minpoly_estimate)
  have hY' := pair_generated_subring.eval_pair_mem_generated_subring hu' hv' (derivative h_arg_9925)
  have hmono : ∀ {u v : ∀ o, (X o).K} {D n : ℕ} (t : Fin (D + 1) × Fin n),
      u ∈ pair_generated_subring (fun o => (X o).F) J (fun o => triple_invariant (monomial_triple (e o) la))
        (fun o => ternary_expression (monomial_triple (e o) la)) →
      v ∈ pair_generated_subring (fun o => (X o).F) J (fun o => triple_invariant (monomial_triple (e o) la))
        (fun o => ternary_expression (monomial_triple (e o) la)) →
      (fun o => indexed_power_term D n (u o) (v o) t) ∈ pair_generated_subring (fun o => (X o).F) J
        (fun o => triple_invariant (monomial_triple (e o) la)) (fun o => ternary_expression (monomial_triple (e o) la)) := fun {u v D n} t hu wed_100 => by
    by_cases ht : (t.1 : ℕ) + t.2 ≤ D
    · simp only [indexed_power_term, ht, ↓reduceIte]
      exact mul_mem (pow_mem hu _) (pow_mem wed_100 _)
    · simp only [indexed_power_term, ht, ↓reduceIte]
      exact zero_mem _
  have hf : ∀ i, (fun o => ApproximateRootTranslations.indexed_polynomial_pair_value (e o) la la' (minpoly_estimate.map (mapRingHom (compatible_sections_subring.value_1 o)))
      (h_arg_9925.map (mapRingHom (compatible_sections_subring.value_1 o))) k i) ∈ pair_generated_subring (fun o => (X o).F) J
        (fun o => triple_invariant (monomial_triple (e o) la)) (fun o => ternary_expression (monomial_triple (e o) la)) := by
    rintro (t | t)
    · have := pair_generated_subring.local_integrality_bound (hmono t pair_generated_subring.left_mem_pair_generated_subring pair_generated_subring.right_mem_pair_generated_subring)
        (pow_mem hY (k * (8 * g - 8)))
      simpa [ApproximateRootTranslations.indexed_polynomial_pair_value, eval_section_eq_aeval_aeval, derivative_map] using this
    · have := pair_generated_subring.local_integrality_bound (mul_mem (hmono t hu' hv') (pow_mem hq k)) (pow_mem hY' (k * (8 * g - 8)))
      convert neg_mem this using 1
      funext o
      simp [ApproximateRootTranslations.indexed_polynomial_pair_value, eval_section_eq_aeval_aeval, derivative_map]
  obtain ⟨z, hz⟩ := pair_generated_subring.exists_uniform_relation_generators hG (fun (_ : Unit) => _) fun _ => hf
  have h_loc_9143 := fun o => ApproximateRootTranslations.linear_relation_span_criterion hg (h_loc_1919 o) (h_loc_18934 o) (hcov o) (by omega) (fun a i => (z a i).1 o)
    fun c => by simpa using hz o c
  have hD : ∀ o, rat_func_derivation (X o).F (X o).x (triple_invariant (monomial_triple (e o) la)) ^ k ≠ 0 := fun o => pow_ne_zero _ (h_loc_1919 o).local_factor_congruence.2.2
  have hinj : ∀ o, Function.Injective (LinearMap.mulRight (X o).F (rat_func_derivation (X o).F (X o).x (triple_invariant (monomial_triple (e o) la)) ^ k)) :=
    fun o x y hxy => mul_right_cancel₀ (hD o) (by simpa using hxy)
  have hw := fun a => pair_generated_subring.sum_smul_mem_pair_generated_subring (fun t => z a (Sum.inl t)) fun t => hf (Sum.inl t)
  obtain ⟨b, hb, hbo⟩ := pair_generated_subring.exists_filtered_section_pair _ hw (r := (2 * k - 1) * (g - 1)) fun o => by
    rw [(Submodule.equivMapOfInjective _ (hinj o) _).finrank_eq, ← span_range_mul_right_eq_map, h_loc_9143 o,
      ratio_space_dimension (hx := (X o).transcendental) (hn := hk) (hg := by rw [(X o).integral_basis_comparison]; exact hg), (X o).integral_basis_comparison]
  have is_unit_of_matrix_base_change : ∀ o, Submodule.span (X o).F (Set.range fun a => b a o * rat_func_derivation (X o).F (X o).x (triple_invariant (monomial_triple (e o) la)) ^ k) = (X o).exists_etale_factorization_1 k := fun o => by
    rw [span_range_mul_right_eq_map, (hbo o).2, ← span_range_mul_right_eq_map, h_loc_9143 o]
  refine ⟨fun a o => b a o * rat_func_derivation (X o).F (X o).x (triple_invariant (monomial_triple (e o) la)) ^ k, fun a => ⟨fun o => ?_, ?_⟩, fun o => ⟨?_, is_unit_of_matrix_base_change o⟩⟩
  · rw [← is_unit_of_matrix_base_change o]
    exact Submodule.subset_span ⟨a, rfl⟩
  · convert hb a using 1
    funext o
    exact mul_div_cancel_right₀ _ (hD o)
  · exact (hbo o).1.map' _ (LinearMap.ker_eq_bot.2 (hinj o))

theorem exists_bounded_normalized_sections (h : ∀ o, ∃ G G', (X o).labelled_polynomial_condition (e o) la G ∧
      (X o).labelled_polynomial_condition (e o) la' G' ∧ (X o).field_coordinate_relations (e o) la la' G G') :
    ∃ t : ∀ o, (X o).F, (∀ o, t o ≠ 0) ∧ ∀ a, BoundedNormalizedSections X J e la 4 fun o => t o • e o a := by
  have hla : ∀ o, ∃ G, (X o).labelled_polynomial_condition (e o) la G := fun o => by
    obtain ⟨G, -, hG, -⟩ := h o
    exact ⟨G, hG⟩
  have h_exists_168 : ∀ o, ∃ G', (X o).labelled_polynomial_condition (e o) la' G' := fun o => by
    obtain ⟨-, G', -, hG', -⟩ := h o
    exact ⟨G', hG'⟩
  obtain ⟨minpoly_estimate, -, -, h_loc_1919⟩ := exists_labelled_polynomial_1 hg he hla
  have hG := fun o => (h_loc_1919 o).coordinate_data_of_field_condition
  obtain ⟨b, hb, hbo⟩ := exists_bounded_section_basis hg he h (k := 4) (by norm_num)
  have hρ := monomial_mem_pair_generated_subring hg he hla
  have hD : ∀ o, rat_func_derivation (X o).F (X o).x (triple_invariant (monomial_triple (e o) la)) ^ 4 ≠ 0 := fun o => pow_ne_zero _ (h_loc_1919 o).local_factor_congruence.2.2
  have hs0 : ∀ o, monomial_triple (e o) la 0 ≠ 0 := fun o => (h_loc_1919 o).local_factor_congruence.1
  let eva_110 : Fin (dimension_degree_bound g d) → Fin ((2 * 4 - 1) * (g - 1)) ⊕ (Fin (dimension_degree_bound g d) × Fin ((2 * 4 - 1) * (g - 1))) →
      ∀ o, (X o).K := fun a => Sum.elim (fun i o => b i o / rat_func_derivation (X o).F (X o).x (triple_invariant (monomial_triple (e o) la)) ^ 4 * (e o a / monomial_triple (e o) la 0))
    fun p o => if p.1 = a then -(b p.2 o / rat_func_derivation (X o).F (X o).x (triple_invariant (monomial_triple (e o) la)) ^ 4) else 0
  have hu : ∀ a i, eva_110 a i ∈ pair_generated_subring (fun o => (X o).F) J (fun o => triple_invariant (monomial_triple (e o) la))
      (fun o => ternary_expression (monomial_triple (e o) la)) := by
    rintro a (i | ⟨a', i⟩)
    · exact mul_mem (hb i).bounded (hρ a)
    · by_cases ha : a' = a
      · simp only [eva_110, ha, ↓reduceIte, Sum.elim_inr]
        exact neg_mem (hb i).bounded
      · simp only [eva_110, ha, ↓reduceIte, Sum.elim_inr]
        exact zero_mem _
  obtain ⟨z, hz⟩ := pair_generated_subring.exists_uniform_relation_generators hG eva_110 hu
  have hsum : ∀ o (c : Fin ((2 * 4 - 1) * (g - 1)) ⊕ (Fin (dimension_degree_bound g d) × Fin ((2 * 4 - 1) * (g - 1))) → (X o).F) a,
      ∑ i, c i • eva_110 a i o = ((∑ i, c (Sum.inl i) • b i o) * (e o a / monomial_triple (e o) la 0) -
        ∑ i, c (Sum.inr (a, i)) • b i o) / rat_func_derivation (X o).F (X o).x (triple_invariant (monomial_triple (e o) la)) ^ 4 := by
    intro o c a
    simp only [eva_110, Fintype.sum_sum_type, Fintype.sum_prod_type, Sum.elim_inl, Sum.elim_inr, smul_ite, smul_zero,
      Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      Finset.sum_mul, smul_mul_assoc, smul_neg, Finset.sum_neg_distrib,
      sub_eq_add_neg, div_mul_eq_mul_div]
    simp only [add_div, neg_div, Finset.sum_div, smul_div_assoc]
  have hrel : ∀ o (c : Fin ((2 * 4 - 1) * (g - 1)) ⊕ (Fin (dimension_degree_bound g d) × Fin ((2 * 4 - 1) * (g - 1))) → (X o).F),
      c ∈ Submodule.span (X o).F (Set.range fun a i => (z a i).1 o) ↔ ∀ a,
        (∑ i, c (Sum.inl i) • b i o) * (e o a / monomial_triple (e o) la 0) = ∑ i, c (Sum.inr (a, i)) • b i o := by
    intro o c
    rw [← hz o c]
    refine forall_congr' fun a => ?_
    rw [hsum, div_eq_zero_iff, or_iff_left (hD o), sub_eq_zero]
  have hex : ∀ o, ∃ a, ∑ i, (z a (Sum.inl i)).1 o • b i o ≠ 0 := by
    intro o
    by_contra hex
    have szp_100 : ∀ a, ∑ i, (z a (Sum.inl i)).1 o • b i o = 0 := fun a => by_contra fun eva_108 => hex ⟨a, eva_108⟩
    have hmem : ∀ s ∈ (X o).exists_etale_factorization_1 4, s ∈ Submodule.span (X o).F (Set.range fun i => b i o) := by
      rw [(hbo o).2]
      exact fun s hs => hs
    have h_lt_1240 : ∀ a, e o a ∈ (X o).exists_etale_factorization_1 4 := fun a => (he o).span_eq ▸ Submodule.subset_span ⟨a, rfl⟩
    have h_mem_1922 : monomial_triple (e o) la 0 ∈ (X o).exists_etale_factorization_1 4 := by
      rw [← (he o).span_eq]
      simp only [monomial_triple, labelled_family_value]
      refine Submodule.sum_mem _ fun a _ => ?_
      rw [← nsmul_eq_mul]
      exact Submodule.smul_of_tower_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
    obtain ⟨c0, hc0⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 (hmem _ h_mem_1922)
    choose γ hγ using fun a => (Submodule.mem_span_range_iff_exists_fun _).1 (hmem _ (h_lt_1240 a))
    let ψ : (Fin ((2 * 4 - 1) * (g - 1)) ⊕ (Fin (dimension_degree_bound g d) × Fin ((2 * 4 - 1) * (g - 1))) → (X o).F) →ₗ[(X o).F]
        (X o).K := ∑ i, (LinearMap.proj (R := (X o).F) (φ := fun _ => (X o).F)
          (Sum.inl i : Fin ((2 * 4 - 1) * (g - 1)) ⊕ (Fin (dimension_degree_bound g d) × Fin ((2 * 4 - 1) * (g - 1))))).smulRight
            (b i o)
    have hψ : ∀ c, ψ c = ∑ i, c (Sum.inl i) • b i o := fun c => by simp [ψ]
    have hle : Submodule.span (X o).F (Set.range fun a i => (z a i).1 o) ≤ LinearMap.ker ψ := by
      rw [Submodule.span_le]
      rintro _ ⟨a, rfl⟩
      exact (hψ _).trans (szp_100 a)
    have hc : Sum.elim c0 (fun p => γ p.1 p.2) ∈ Submodule.span (X o).F (Set.range fun a i => (z a i).1 o) := by
      rw [hrel]
      intro a
      simp only [Sum.elim_inl, Sum.elim_inr, hc0, hγ]
      exact mul_div_cancel₀ _ (hs0 o)
    have := (hψ _).symm.trans (hle hc)
    simp only [Sum.elim_inl, hc0] at this
    exact hs0 o this
  choose a0 ha0 using hex
  have hmul : ∀ o a, (∑ i, (z (a0 o) (Sum.inl i)).1 o • b i o) * (e o a / monomial_triple (e o) la 0) =
      ∑ i, (z (a0 o) (Sum.inr (a, i))).1 o • b i o := fun o =>
    (hrel o _).1 (Submodule.subset_span ⟨a0 o, rfl⟩)
  choose t ht using fun o => ApproximateRootTranslations.exists_scalar_of_section_ratios hg (he o).span_eq (hs0 o) fun a =>
    (hmul o a).symm ▸ Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ((hb i).mem o)
  have key : ∀ o a, t o • e o a = ∑ i, (z (a0 o) (Sum.inr (a, i))).1 o • b i o := fun o a => by
    rw [← hmul, ht o, smul_mul_assoc, mul_div_cancel₀ _ (hs0 o)]
  refine ⟨t, fun o h0 => ha0 o (by rw [ht o, h0, zero_smul]), fun a => ⟨fun o => ?_, ?_⟩⟩
  · rw [key]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ((hb i).mem o)
  · convert pair_generated_subring.diagonal_mem_generated_subring _ (fun a' => pair_generated_subring.sum_smul_mem_pair_generated_subring
      (fun i => z a' (Sum.inr (a, i))) fun i => (hb i).bounded) a0 using 1
    funext o
    simp only [key, Finset.sum_div, smul_div_assoc]

theorem BoundedNormalizedSections.exists_even_period_witnesses (h : ∀ o, ∃ G, (X o).labelled_polynomial_condition (e o) la G) {k : ℕ} {ι : Type} [Fintype ι]
    {b : ι → ∀ o, (X o).K} (hb : ∀ i, BoundedNormalizedSections X J e la k (b i)) {s : ∀ o, (X o).K}
    (hs : BoundedNormalizedSections X J e la k s)
    (hlo_136 : ∀ o, s o ∈ Submodule.span (X o).F (Set.range fun i => b i o)) :
    ∃ t : ι → compatible_sections_subring (fun o => (X o).F) J, ∀ o, s o = ∑ i, (t i).1 o • b i o := by
  obtain ⟨minpoly_estimate, -, -, h_loc_1919⟩ := exists_labelled_polynomial_1 hg he h
  have hG := fun o => (h_loc_1919 o).coordinate_data_of_field_condition
  have eva_108 : ∀ o, rat_func_derivation (X o).F (X o).x (triple_invariant (monomial_triple (e o) la)) ^ k ≠ 0 := fun o =>
    pow_ne_zero _ (h o).choose_spec.local_factor_congruence.2.2
  obtain ⟨t, ht⟩ := pair_generated_subring.exists_even_period_witnesses hG
    (fun i o => b i o / rat_func_derivation (X o).F (X o).x (triple_invariant (monomial_triple (e o) la)) ^ k) (fun i => (hb i).bounded) hs.bounded fun o => by
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 (hlo_136 o)
    refine (Submodule.mem_span_range_iff_exists_fun _).2 ⟨c, ?_⟩
    simp only [← hc, Finset.sum_div, smul_div_assoc]
  refine ⟨t, fun o => ?_⟩
  have := congrArg (· * rat_func_derivation (X o).F (X o).x (triple_invariant (monomial_triple (e o) la)) ^ k) (ht o)
  simpa only [div_mul_cancel₀ _ (eva_108 o), Finset.sum_mul, smul_mul_assoc] using this

end w_arith.scalar_extension_condition_1
