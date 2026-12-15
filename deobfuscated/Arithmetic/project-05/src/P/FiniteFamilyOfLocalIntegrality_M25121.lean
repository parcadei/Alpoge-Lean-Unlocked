module
public import P.Bounded_M83086
public import P.FgAdjoinAndIsTranscendenceBasis_M43165
public import P.MixedEmbeddingNormLeDegreeMulHouse_M30752
public import P.NormRootLeDegreeMul_M33713

@[expose] public section

open scoped BigOperators
noncomputable section
namespace w_arith.exists_symplectic_action_with_shift.Loc.Sized_1
open Polynomial NumberField IsDedekindDomain w_arith.exists_symplectic_action_with_shift.Core CommonModulusApproximation_1

def specialization_denominator_and_house_bound {γ ι : Type} (m a : (MvPolynomial (γ ⊕ ι) ℤ)[X]) (k e : ℕ) : Prop :=
  ∀ (J : ℝ) (c : γ → ℤ) (t : ι → ℚ), 1 ≤ J → (∀ g, derivation_finset_prod (c g) ≤ J) → (∀ l, Height.logHeight₁ (t l) ≤ k * J) →
    ∃ V : ℕ, 0 < V ∧ Real.log V ≤ e * J ∧ ∀ (L : Type) [Field L] [NumberField L] (x : L),
      residue_weighted_subobject c (fun l => (t l : L)) x m = 0 → IsIntegral ℤ (V * residue_weighted_subobject c (fun l => (t l : L)) x a) ∧
        house (V * residue_weighted_subobject c (fun l => (t l : L)) x a) ≤ Real.exp (e * J)

def denominator_bound (G : ℕ) : ℕ := arithmetic_complexity_bound G G G G G (2 ^ G) (2 ^ G)

theorem integrality_bound_of_card_le {γ ι : Type} [Fintype γ] [Fintype ι] {m a : (MvPolynomial (γ ⊕ ι) ℤ)[X]} {k G : ℕ} (hm : m.Monic)
    (h₁ : four_term_bounds.height_polynomial_bound G m) (h₂ : four_term_bounds.height_polynomial_bound G a) (hk : k ≤ G) (hι : Fintype.card ι ≤ G) :
    specialization_denominator_and_house_bound m a k (denominator_bound G) := by
  intro J c t blo_104 hc ht
  obtain ⟨V, h0, hl, h⟩ := monic_polynomial_coeff_bounds γ ι m a k G (2 ^ G) (2 ^ G) hm (fun i => (h₁.2 i).1) (fun i => (h₂.2 i).1)
    (fun i => (h₁.2 i).2) (fun i => (h₂.2 i).2) J c t blo_104 hc ht
  have le : (arithmetic_complexity_bound (Fintype.card ι) k G m.natDegree a.natDegree (2 ^ G) (2 ^ G) : ℝ) * J ≤ denominator_bound G * J := by
    refine mul_le_mul_of_nonneg_right (Nat.cast_le.2 ?_) (zero_le_one.trans blo_104)
    have := h₁.1
    have := h₂.1
    unfold denominator_bound arithmetic_complexity_bound
    gcongr
  exact ⟨V, h0, hl.trans le, fun L _ _ x hx => ⟨(h L x hx).1, (h L x hx).2.trans (Real.exp_le_exp.2 le)⟩⟩

theorem integrality_bound_of_polynomial_list (hNB : algebraic_integer_property) (h_arg_187 : domain_vector_of_integral_multiple) {γ σ ν η ζ φ : Type} [Fintype η] [Fintype ζ]
    (𝒜 : NaturalScalarFamilyCondition γ (σ ⊕ ν) η ζ φ) (δ k : ℕ) (g : φ) {residue_coordinate_1 lie_derivation_defects eB E e : ℕ} {split_variable_equiv : η → ℕ} {projection_relations_vanish eZ : ζ → ℕ}
    (hX : specialization_denominator_and_house_bound 𝒜.W X k residue_coordinate_1) (hD : specialization_denominator_and_house_bound 𝒜.W (C 𝒜.D) k lie_derivation_defects) (hB : specialization_denominator_and_house_bound 𝒜.W (𝒜.be g) k eB)
    (hY : ∀ j, specialization_denominator_and_house_bound 𝒜.W (𝒜.y g j) k (split_variable_equiv j)) (hR : ∀ i, specialization_denominator_and_house_bound (𝒜.prime_ideal_matrix_lift g i) X k (projection_relations_vanish i))
    (int_109 : ∀ i, specialization_denominator_and_house_bound (𝒜.prime_ideal_matrix_lift g i) (𝒜.adjoint_conjugate_bracket_coordinates g i) k (eZ i)) (hE : E = residue_coordinate_1 + lie_derivation_defects + eB + ∑ j, split_variable_equiv j + ∑ i, projection_relations_vanish i + ∑ i, eZ i)
    (he : E + (3 + δ ^ 2 + Fintype.card ζ * δ ^ 2) * δ * (E + 1) ≤ e) : parametric_coefficient_condition 𝒜 δ k g e := by
  classical
  intro J c t L _ _ _ ϑ exists_ad_nilpotent_eigenvector_of_row_pairings
  obtain ⟨blo_104, hc, ht⟩ := exists_ad_nilpotent_eigenvector_of_row_pairings.size
  obtain ⟨h_arg_6804, hWs, h_arg_5096, theta_pos_1⟩ := exists_ad_nilpotent_eigenvector_of_row_pairings.field
  obtain ⟨h_arg_197, hD0, hsep⟩ := exists_ad_nilpotent_eigenvector_of_row_pairings.statement_proved_2
  have hfin : Module.finrank ℚ L ≤ δ := by rw [← IsGalois.card_aut_eq_finrank ℚ L]; exact h_arg_6804
  have h_loc_16021 : (0 : ℝ) ≤ J := by linarith
  obtain ⟨VX, h_arg_14726, h_arg_7108, h_le_6203⟩ := hX J c t blo_104 hc ht
  obtain ⟨vector_field_derivation_commutator, h_ne_zero_378, h_arg_10859, h_loc_10553⟩ := hD J c t blo_104 hc ht
  obtain ⟨fiber_reduction_term, h_arg_803, h_arg_8168, h_loc_5647⟩ := hB J c t blo_104 hc ht
  choose h_arg_7383 h_arg_7609 h_arg_9151 h_le_924 using fun j => hY j J c t blo_104 hc ht
  choose h_loc_12788 h_arg_13207 h_arg_9877 h_loc_18732 using fun i => hR i J c t blo_104 hc ht
  choose h_loc_14942 h_arg_6538 h_arg_10040 h_le_6061 using fun i => int_109 i J c t blo_104 hc ht
  have h_le_6417 : normalized_residue_map c (NaturalScalarFamilyCondition.field_range_le_of_ratios_generate t L) 𝒜.D = ((normalized_residue_map c t 𝒜.D : ℚ) : L) := normalized_residue_map_cast c t 𝒜.D
  have h_loc_985 : ((normalized_residue_map c t 𝒜.D : ℚ) : L) ≠ 0 := Rat.cast_ne_zero.2 hD0
  have iX : ∀ y : L, residue_weighted_subobject c (NaturalScalarFamilyCondition.field_range_le_of_ratios_generate t L) y 𝒜.W = 0 →
      IsIntegral ℤ ((VX : L) * y) ∧ house ((VX : L) * y) ≤ Real.exp (residue_coordinate_1 * J) := by
    intro y hy
    have h := h_le_6203 L y hy
    rwa [show residue_weighted_subobject c (fun l => (t l : L)) y (X : (MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ)[X]) = y from eval₂_X _ _] at h
  have iR : ∀ i (y : L), residue_weighted_subobject c (NaturalScalarFamilyCondition.field_range_le_of_ratios_generate t L) y (𝒜.prime_ideal_matrix_lift g i) = 0 →
      IsIntegral ℤ ((h_loc_12788 i : L) * y) ∧ house ((h_loc_12788 i : L) * y) ≤ Real.exp (projection_relations_vanish i * J) := by
    intro i y hy
    have h := h_loc_18732 i L y hy
    rwa [show residue_weighted_subobject c (fun l => (t l : L)) y (X : (MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ)[X]) = y from eval₂_X _ _] at h
  have finite_configuration_data : IsIntegral ℤ ((vector_field_derivation_commutator : L) * ((normalized_residue_map c t 𝒜.D : ℚ) : L)) ∧
      house ((vector_field_derivation_commutator : L) * ((normalized_residue_map c t 𝒜.D : ℚ) : L)) ≤ Real.exp (lie_derivation_defects * J) := by
    have h := h_loc_10553 L ϑ theta_pos_1
    rwa [show residue_weighted_subobject c (fun l => (t l : L)) ϑ (C 𝒜.D) = ((normalized_residue_map c t 𝒜.D : ℚ) : L) from
      (eval₂_C _ _).trans (normalized_residue_map_cast c t 𝒜.D)] at h
  obtain ⟨auxiliary_coefficient_polynomial, h_loc_19122⟩ : ∃ P : L[X], P = 𝒜.W.map (normalized_residue_map c (NaturalScalarFamilyCondition.field_range_le_of_ratios_generate t L)) := ⟨_, rfl⟩
  obtain ⟨theta_conjugation_relation, h_loc_14038⟩ : ∃ P : ζ → L[X], P = fun i => (𝒜.prime_ideal_matrix_lift g i).map (normalized_residue_map c (NaturalScalarFamilyCondition.field_range_le_of_ratios_generate t L)) := ⟨_, rfl⟩
  have h_monic_24 : auxiliary_coefficient_polynomial.Monic := by rw [h_loc_19122]; exact 𝒜.monic.1.map _
  have h_monic_6 : ∀ i, (theta_conjugation_relation i).Monic := fun i => by rw [h_loc_14038]; exact (𝒜.monic.2 g i).map _
  have h_loc_14172 : auxiliary_coefficient_polynomial.Splits := by rw [h_loc_19122]; exact hWs
  have h_loc_14591 : ∀ i, (theta_conjugation_relation i).Splits := fun i => by rw [h_loc_14038]; exact h_arg_5096 g i
  have h_iff_33 : ∀ y, y ∈ auxiliary_coefficient_polynomial.roots ↔ residue_weighted_subobject c (NaturalScalarFamilyCondition.field_range_le_of_ratios_generate t L) y 𝒜.W = 0 := by
    intro y; rw [mem_roots h_monic_24.ne_zero, IsRoot.def, h_loc_19122, eval_map]; rfl
  have h_iff_16 : ∀ i y, y ∈ (theta_conjugation_relation i).roots ↔ residue_weighted_subobject c (NaturalScalarFamilyCondition.field_range_le_of_ratios_generate t L) y (𝒜.prime_ideal_matrix_lift g i) = 0 := by
    intro i y; rw [mem_roots (h_monic_6 i).ne_zero, IsRoot.def, h_loc_14038, eval_map]; rfl
  have h_loc_7797 : IsUnit (normalized_residue_map c (NaturalScalarFamilyCondition.field_range_le_of_ratios_generate t L) 𝒜.D) := by rw [h_le_6417]; exact isUnit_iff_ne_zero.2 h_loc_985
  have h_loc_9501 : auxiliary_coefficient_polynomial.roots.Nodup := by
    refine roots_nodup_of_derivative_ne_zero h_monic_24.ne_zero fun y hy => ?_
    have hy' : residue_weighted_subobject c (NaturalScalarFamilyCondition.field_range_le_of_ratios_generate t L) y 𝒜.W = 0 := (h_iff_33 y).1 ((mem_roots h_monic_24.ne_zero).2 hy)
    rw [h_loc_19122, derivative_map, eval_map]
    exact ((h_arg_197 L (NaturalScalarFamilyCondition.field_range_le_of_ratios_generate t L) y h_loc_7797 hy').1).ne_zero
  have h_loc_11056 : ∀ i, (theta_conjugation_relation i).roots.Nodup := by
    intro i
    refine nodup_roots ?_
    have h := Polynomial.Separable.map (f := algebraMap ℚ L) (hsep g i)
    rw [normalized_residue_map_base_change] at h
    rw [h_loc_14038]; exact h
  obtain ⟨A, hA⟩ : ∃ s : Finset L, s = auxiliary_coefficient_polynomial.roots.toFinset := ⟨_, rfl⟩
  obtain ⟨adjoin_complex_parameters, h_mem_2178⟩ : ∃ s : ζ → Finset L, s = fun i => (theta_conjugation_relation i).roots.toFinset := ⟨_, rfl⟩
  have h_iff_13 : ∀ y, y ∈ A ↔ residue_weighted_subobject c (NaturalScalarFamilyCondition.field_range_le_of_ratios_generate t L) y 𝒜.W = 0 := by
    intro y; simp only [hA, Multiset.mem_toFinset, h_iff_33]
  have h_loc_12020 : ∀ i y, y ∈ adjoin_complex_parameters i ↔ residue_weighted_subobject c (NaturalScalarFamilyCondition.field_range_le_of_ratios_generate t L) y (𝒜.prime_ideal_matrix_lift g i) = 0 := by
    intro i y; simp only [h_mem_2178, Multiset.mem_toFinset, h_iff_16]
  have h_loc_7619 : Fintype.card A ≤ δ := by
    rw [Fintype.card_coe, hA]
    refine (distinct_roots_card_le_nat_degree auxiliary_coefficient_polynomial).trans ?_
    rw [h_loc_19122]; exact natDegree_map_le.trans exists_ad_nilpotent_eigenvector_of_row_pairings.deg.1
  have h_loc_22474 : ∀ i, Fintype.card (adjoin_complex_parameters i) ≤ δ := by
    intro i
    rw [Fintype.card_coe, h_mem_2178]
    refine (distinct_roots_card_le_nat_degree (theta_conjugation_relation i)).trans ?_
    rw [h_loc_14038]; exact natDegree_map_le.trans (exists_ad_nilpotent_eigenvector_of_row_pairings.deg.2 g i)
  have h_le_6582 : ∀ i (a : A), residue_weighted_subobject c (NaturalScalarFamilyCondition.field_range_le_of_ratios_generate t L) (a : L) (𝒜.exists_rational_intertwiner_of_weight_vanishing g i) ∈ adjoin_complex_parameters i := fun i a =>
    (h_loc_12020 i _).2 ((h_arg_197 L (NaturalScalarFamilyCondition.field_range_le_of_ratios_generate t L) a h_loc_7797 ((h_iff_13 a).1 a.2)).2 g i)
  obtain ⟨S, h_loc_9853, h_arg_5523⟩ : ∃ S : (exists_finite_lie_representatives 𝒜 g c t).WeightFiltrationSplitting (algebraMap ℚ L) A (fun i => adjoin_complex_parameters i),
      (∀ a, S.Θ a = a) ∧ (∀ i σ', S.ρ i σ' = σ') := by
    refine ⟨⟨(fun a => (a : L)), (fun i σ' => (σ' : L)), (fun i a => ⟨_, h_le_6582 i a⟩),
      ⟨Subtype.val_injective, fun i => Subtype.val_injective⟩, ⟨?_, fun i => ?_⟩,
      (fun i a => evaluation_residue_compatibility c t (𝒜.exists_rational_intertwiner_of_weight_vanishing g i) (a : L))⟩, fun _ => rfl, fun _ _ => rfl⟩
    · exact ((normalized_residue_map_base_change c t 𝒜.W).trans h_loc_19122.symm).trans (by subst hA; exact eq_prod_linear_of_roots_nodup h_monic_24 h_loc_14172 h_loc_9501)
    · exact ((normalized_residue_map_base_change c t (𝒜.prime_ideal_matrix_lift g i)).trans (congrFun h_loc_14038 i).symm).trans
        (by subst h_mem_2178; exact eq_prod_linear_of_roots_nodup (h_monic_6 i) (h_loc_14591 i) (h_loc_11056 i))
  obtain ⟨H, hH⟩ : ∃ H : ℝ, H = ((E : ℝ) + 1) * J := ⟨_, rfl⟩
  have h_ne_zero_173 : 0 ≤ H := by rw [hH]; exact mul_nonneg (by positivity) h_loc_16021
  have hK0 : 0 ≤ (δ : ℝ) * H := mul_nonneg (Nat.cast_nonneg _) h_ne_zero_173
  have h_le_6873 : ∀ a : ℕ, a ≤ E → (a : ℝ) * J ≤ E * J := fun a ha =>
    mul_le_mul_of_nonneg_right (by exact_mod_cast ha) h_loc_16021
  have h_loc_21137 : ∀ a : ℕ, a ≤ E → Real.exp (a * J) + Real.exp (a * J) ≤ Real.exp H := by
    intro a ha
    have h2 : (2 : ℝ) ≤ Real.exp J := by linarith [Real.add_one_le_exp J]
    have h3 : Real.exp (a * J) * Real.exp J ≤ Real.exp H := by
      rw [← Real.exp_add, Real.exp_le_exp, hH]; linarith [h_le_6873 a ha]
    nlinarith [Real.exp_pos (a * J)]
  have h_loc_13055 : ∀ a : ℕ, a ≤ E → Real.exp (a * J) ≤ Real.exp H := fun a ha =>
    le_trans (by linarith [Real.exp_pos (a * J)]) (h_loc_21137 a ha)
  have hYE : ∀ j, split_variable_equiv j + lie_derivation_defects ≤ E := fun j => by
    have h : split_variable_equiv j ≤ ∑ j, split_variable_equiv j := Finset.single_le_sum (fun j _ => Nat.zero_le _) (Finset.mem_univ j)
    omega
  have hRE : ∀ i, projection_relations_vanish i ≤ E := fun i => by
    have h : projection_relations_vanish i ≤ ∑ i, projection_relations_vanish i := Finset.single_le_sum (fun i _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  have h_loc_11651 : ∀ i, eZ i + lie_derivation_defects ≤ E := fun i => by
    have h : eZ i ≤ ∑ i, eZ i := Finset.single_le_sum (fun i _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  have h_mem_1609 : ∀ p : A × A, ∃ N : ℕ, 0 < N ∧ Real.log N ≤ δ * H ∧ (p.1 ≠ p.2 →
      IsIntegral ℤ ((N : L) / ((VX : L) * ((p.1 : L) - p.2))) ∧
      ∀ τ : L →+* ℂ, Real.exp (-(δ * H)) ≤ ‖τ ((VX : L) * ((p.1 : L) - p.2))‖) := by
    intro p
    by_cases hp : p.1 = p.2
    · exact ⟨1, one_pos, by rw [Nat.cast_one, Real.log_one]; exact hK0, fun h => absurd hp h⟩
    · have h1 := iX p.1 ((h_iff_13 _).1 p.1.2)
      have h2 := iX p.2 ((h_iff_13 _).1 p.2.2)
      have hint : IsIntegral ℤ ((VX : L) * ((p.1 : L) - p.2)) := by rw [mul_sub]; exact h1.1.sub h2.1
      have eva_108 : (VX : L) * ((p.1 : L) - p.2) ≠ 0 :=
        mul_ne_zero (Nat.cast_ne_zero.2 h_arg_14726.ne') (sub_ne_zero.2 fun h => hp (Subtype.ext h))
      have h_loc_2362 : house ((VX : L) * ((p.1 : L) - p.2)) ≤ Real.exp H := by
        refine house_le_of_forall_norm_le (Real.exp_pos _).le fun φ => ?_
        rw [mul_sub, map_sub]
        refine (norm_sub_le _ _).trans ((add_le_add ((mixed_embedding_norm_le_degree_mul_house _ φ).trans h1.2)
          ((mixed_embedding_norm_le_degree_mul_house _ φ).trans h2.2)).trans (h_loc_21137 residue_coordinate_1 (by omega)))
      obtain ⟨N, lie_103, h_loc_6076, h_loc_11437, h_lt_1106⟩ := hNB L δ _ H hfin hint eva_108 h_ne_zero_173 h_loc_2362
      exact ⟨N, lie_103, h_loc_6076, fun _ => ⟨h_loc_11437, h_lt_1106⟩⟩
  choose is_double_indexing h_ne_zero_411 h_arg_4279 h_mem_1609 using h_mem_1609
  have h_loc_19003 : ∀ i (p : adjoin_complex_parameters i × adjoin_complex_parameters i), ∃ N : ℕ, 0 < N ∧ Real.log N ≤ δ * H ∧ (p.1 ≠ p.2 →
      IsIntegral ℤ ((N : L) / ((h_loc_12788 i : L) * ((p.1 : L) - p.2))) ∧
      ∀ τ : L →+* ℂ, Real.exp (-(δ * H)) ≤ ‖τ ((h_loc_12788 i : L) * ((p.1 : L) - p.2))‖) := by
    intro i p
    by_cases hp : p.1 = p.2
    · exact ⟨1, one_pos, by rw [Nat.cast_one, Real.log_one]; exact hK0, fun h => absurd hp h⟩
    · have h1 := iR i p.1 ((h_loc_12020 i _).1 p.1.2)
      have h2 := iR i p.2 ((h_loc_12020 i _).1 p.2.2)
      have hint : IsIntegral ℤ ((h_loc_12788 i : L) * ((p.1 : L) - p.2)) := by rw [mul_sub]; exact h1.1.sub h2.1
      have eva_108 : (h_loc_12788 i : L) * ((p.1 : L) - p.2) ≠ 0 :=
        mul_ne_zero (Nat.cast_ne_zero.2 (h_arg_13207 i).ne') (sub_ne_zero.2 fun h => hp (Subtype.ext h))
      have h_loc_2362 : house ((h_loc_12788 i : L) * ((p.1 : L) - p.2)) ≤ Real.exp H := by
        refine house_le_of_forall_norm_le (Real.exp_pos _).le fun φ => ?_
        rw [mul_sub, map_sub]
        refine (norm_sub_le _ _).trans ((add_le_add ((mixed_embedding_norm_le_degree_mul_house _ φ).trans h1.2)
          ((mixed_embedding_norm_le_degree_mul_house _ φ).trans h2.2)).trans (h_loc_21137 (projection_relations_vanish i) (hRE i)))
      obtain ⟨N, lie_103, h_loc_6076, h_loc_11437, h_lt_1106⟩ := hNB L δ _ H hfin hint eva_108 h_ne_zero_173 h_loc_2362
      exact ⟨N, lie_103, h_loc_6076, fun _ => ⟨h_loc_11437, h_lt_1106⟩⟩
  choose analytic_function_subring h_le_4224 h_arg_10263 h_loc_19003 using h_loc_19003
  obtain ⟨polynomial_witness_bound, h_arg_6210, h_arg_6880, h_arg_1910, h_arg_6276⟩ := hNB L δ _ H hfin finite_configuration_data.1
    (mul_ne_zero (Nat.cast_ne_zero.2 h_ne_zero_378.ne') h_loc_985) h_ne_zero_173 (finite_configuration_data.2.trans (h_loc_13055 lie_derivation_defects (by omega)))
  have mem_period_index_set := h_loc_5647 L ϑ theta_pos_1
  have h_ne_zero_1175 : residue_weighted_subobject c (NaturalScalarFamilyCondition.field_range_le_of_ratios_generate t L) ϑ (𝒜.be g) ≠ 0 := fun h => exists_ad_nilpotent_eigenvector_of_row_pairings.ne g (by
    show residue_weighted_subobject c (NaturalScalarFamilyCondition.field_range_le_of_ratios_generate t L) ϑ (𝒜.be g) / normalized_residue_map c (NaturalScalarFamilyCondition.field_range_le_of_ratios_generate t L) 𝒜.D = 0
    rw [h, zero_div])
  have h_loc_768 : (vector_field_derivation_commutator : ℝ) ≤ Real.exp (lie_derivation_defects * J) := le_exp_of_log_le_2 h_ne_zero_378 h_arg_10859
  have h_loc_11823 : (fiber_reduction_term : ℝ) ≤ Real.exp (eB * J) := le_exp_of_log_le_2 h_arg_803 h_arg_8168
  have h_loc_16744 : ∀ φ : L →+* ℂ, ‖φ ((vector_field_derivation_commutator : L) * ((fiber_reduction_term : L) * residue_weighted_subobject c (NaturalScalarFamilyCondition.field_range_le_of_ratios_generate t L) ϑ (𝒜.be g)))‖ ≤
      Real.exp ((lie_derivation_defects + eB : ℕ) * J) := by
    intro φ
    rw [norm_embedding_nat_mul, Nat.cast_add, add_mul, Real.exp_add]
    exact mul_le_mul h_loc_768 ((mixed_embedding_norm_le_degree_mul_house _ φ).trans mem_period_index_set.2) (norm_nonneg _) (Real.exp_pos _).le
  obtain ⟨mul_pair_matrix_eq_mul_single, h_le_5380, h_arg_13814, h_arg_1038, h_arg_7852⟩ := hNB L δ _ H hfin ((isIntegral_natCast vector_field_derivation_commutator : IsIntegral ℤ (vector_field_derivation_commutator : L)).mul mem_period_index_set.1)
    (mul_ne_zero (Nat.cast_ne_zero.2 h_ne_zero_378.ne') (mul_ne_zero (Nat.cast_ne_zero.2 h_arg_803.ne') h_ne_zero_1175)) h_ne_zero_173
    (house_le_of_forall_norm_le (Real.exp_pos _).le fun φ => (h_loc_16744 φ).trans (h_loc_13055 _ (by omega)))
  obtain ⟨V, hV⟩ : ∃ V : ℕ, V = VX * vector_field_derivation_commutator * fiber_reduction_term * (∏ j, h_arg_7383 j) * (∏ i, h_loc_12788 i) * (∏ i, h_loc_14942 i) *
      (polynomial_witness_bound * mul_pair_matrix_eq_mul_single * (∏ p, is_double_indexing p) * ∏ i, ∏ p, analytic_function_subring i p) := ⟨_, rfl⟩
  have self_adjoint_lie_projection_reindex : 0 < ∏ j, h_arg_7383 j := Finset.prod_pos fun j _ => h_arg_7609 j
  have exists_bounded_power_majorant : 0 < ∏ i, h_loc_12788 i := Finset.prod_pos fun i _ => h_arg_13207 i
  have h_lt_1165 : 0 < ∏ i, h_loc_14942 i := Finset.prod_pos fun i _ => h_arg_6538 i
  have is_term_of_coordinate_selection : 0 < ∏ p, is_double_indexing p := Finset.prod_pos fun p _ => h_ne_zero_411 p
  have h_lt_166 : ∀ i, 0 < ∏ p, analytic_function_subring i p := fun i => Finset.prod_pos fun p _ => h_le_4224 i p
  have h_lt_1194 : 0 < ∏ i, ∏ p, analytic_function_subring i p := Finset.prod_pos fun i _ => h_lt_166 i
  have p1 : 0 < VX * vector_field_derivation_commutator := Nat.mul_pos h_arg_14726 h_ne_zero_378
  have p2 : 0 < VX * vector_field_derivation_commutator * fiber_reduction_term := Nat.mul_pos p1 h_arg_803
  have projection_eq_of_bracket_eq_zero : 0 < VX * vector_field_derivation_commutator * fiber_reduction_term * (∏ j, h_arg_7383 j) := Nat.mul_pos p2 self_adjoint_lie_projection_reindex
  have transpose_mul_form_eq_form_mul : 0 < VX * vector_field_derivation_commutator * fiber_reduction_term * (∏ j, h_arg_7383 j) * (∏ i, h_loc_12788 i) := Nat.mul_pos projection_eq_of_bracket_eq_zero exists_bounded_power_majorant
  have closed_pair_orbit_bound : 0 < VX * vector_field_derivation_commutator * fiber_reduction_term * (∏ j, h_arg_7383 j) * (∏ i, h_loc_12788 i) * (∏ i, h_loc_14942 i) := Nat.mul_pos transpose_mul_form_eq_form_mul h_lt_1165
  have bracket_quadratic_form_le : 0 < polynomial_witness_bound * mul_pair_matrix_eq_mul_single := Nat.mul_pos h_arg_6210 h_le_5380
  have definable_formula_exists_arrays : 0 < polynomial_witness_bound * mul_pair_matrix_eq_mul_single * (∏ p, is_double_indexing p) := Nat.mul_pos bracket_quadratic_form_le is_term_of_coordinate_selection
  have eva_104 : 0 < polynomial_witness_bound * mul_pair_matrix_eq_mul_single * (∏ p, is_double_indexing p) * ∏ i, ∏ p, analytic_function_subring i p := Nat.mul_pos definable_formula_exists_arrays h_lt_1194
  have hV0 : 0 < V := by rw [hV]; exact Nat.mul_pos closed_pair_orbit_bound eva_104
  have dX : VX ∣ V := ⟨vector_field_derivation_commutator * fiber_reduction_term * (∏ j, h_arg_7383 j) * (∏ i, h_loc_12788 i) * (∏ i, h_loc_14942 i) *
      (polynomial_witness_bound * mul_pair_matrix_eq_mul_single * (∏ p, is_double_indexing p) * ∏ i, ∏ p, analytic_function_subring i p), by rw [hV]; ring⟩
  have h_le_1636 : fiber_reduction_term * polynomial_witness_bound ∣ V := ⟨VX * vector_field_derivation_commutator * (∏ j, h_arg_7383 j) * (∏ i, h_loc_12788 i) * (∏ i, h_loc_14942 i) *
      (mul_pair_matrix_eq_mul_single * (∏ p, is_double_indexing p) * ∏ i, ∏ p, analytic_function_subring i p), by rw [hV]; ring⟩
  have h_loc_18577 : mul_pair_matrix_eq_mul_single ∣ V := ⟨VX * vector_field_derivation_commutator * fiber_reduction_term * (∏ j, h_arg_7383 j) * (∏ i, h_loc_12788 i) * (∏ i, h_loc_14942 i) *
      (polynomial_witness_bound * (∏ p, is_double_indexing p) * ∏ i, ∏ p, analytic_function_subring i p), by rw [hV]; ring⟩
  have lift_radius : ∀ j, h_arg_7383 j * polynomial_witness_bound ∣ V := fun j => by
    obtain ⟨m, hm⟩ : h_arg_7383 j ∣ ∏ j, h_arg_7383 j := Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
    exact ⟨VX * vector_field_derivation_commutator * fiber_reduction_term * m * (∏ i, h_loc_12788 i) * (∏ i, h_loc_14942 i) * (mul_pair_matrix_eq_mul_single * (∏ p, is_double_indexing p) * ∏ i, ∏ p, analytic_function_subring i p),
      by rw [hV, hm]; ring⟩
  have hypersurface_presentation_inr : ∀ i, h_loc_12788 i ∣ V := fun i => by
    obtain ⟨m, hm⟩ : h_loc_12788 i ∣ ∏ i, h_loc_12788 i := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    exact ⟨VX * vector_field_derivation_commutator * fiber_reduction_term * (∏ j, h_arg_7383 j) * m * (∏ i, h_loc_14942 i) * (polynomial_witness_bound * mul_pair_matrix_eq_mul_single * (∏ p, is_double_indexing p) * ∏ i, ∏ p, analytic_function_subring i p),
      by rw [hV, hm]; ring⟩
  have hermitian_coordinate_derivation : ∀ i, h_loc_14942 i * polynomial_witness_bound ∣ V := fun i => by
    obtain ⟨m, hm⟩ : h_loc_14942 i ∣ ∏ i, h_loc_14942 i := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    exact ⟨VX * vector_field_derivation_commutator * fiber_reduction_term * (∏ j, h_arg_7383 j) * (∏ i, h_loc_12788 i) * m * (mul_pair_matrix_eq_mul_single * (∏ p, is_double_indexing p) * ∏ i, ∏ p, analytic_function_subring i p),
      by rw [hV, hm]; ring⟩
  have h_loc_24185 : ∀ p, is_double_indexing p ∣ V := fun p => by
    obtain ⟨m, hm⟩ : is_double_indexing p ∣ ∏ p, is_double_indexing p := Finset.dvd_prod_of_mem _ (Finset.mem_univ p)
    exact ⟨VX * vector_field_derivation_commutator * fiber_reduction_term * (∏ j, h_arg_7383 j) * (∏ i, h_loc_12788 i) * (∏ i, h_loc_14942 i) * (polynomial_witness_bound * mul_pair_matrix_eq_mul_single * m * ∏ i, ∏ p, analytic_function_subring i p),
      by rw [hV, hm]; ring⟩
  have h_loc_10265 : ∀ i p, analytic_function_subring i p ∣ V := fun i p => by
    obtain ⟨m₁, hm₁⟩ : (∏ p, analytic_function_subring i p) ∣ ∏ i, ∏ p, analytic_function_subring i p := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    obtain ⟨m₂, hm₂⟩ : analytic_function_subring i p ∣ ∏ p, analytic_function_subring i p := Finset.dvd_prod_of_mem _ (Finset.mem_univ p)
    exact ⟨VX * vector_field_derivation_commutator * fiber_reduction_term * (∏ j, h_arg_7383 j) * (∏ i, h_loc_12788 i) * (∏ i, h_loc_14942 i) * (polynomial_witness_bound * mul_pair_matrix_eq_mul_single * (∏ p, is_double_indexing p) * (m₂ * m₁)),
      by rw [hV, hm₁, hm₂]; ring⟩
  have hsq : ∀ s : Finset L, Fintype.card s ≤ δ → ∑ _p : s × s, (δ : ℝ) * H ≤ δ ^ 2 * (δ * H) := by
    intro s hs
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ hK0
    rw [sq]; exact_mod_cast Nat.mul_le_mul hs hs
  have submodule_independence : ∑ i, ∑ _p : adjoin_complex_parameters i × adjoin_complex_parameters i, (δ : ℝ) * H ≤ Fintype.card ζ * δ ^ 2 * (δ * H) := by
    calc ∑ i, ∑ _p : adjoin_complex_parameters i × adjoin_complex_parameters i, (δ : ℝ) * H ≤ ∑ _i : ζ, (δ : ℝ) ^ 2 * (δ * H) :=
          Finset.sum_le_sum fun i _ => hsq (adjoin_complex_parameters i) (h_loc_22474 i)
      _ = Fintype.card ζ * δ ^ 2 * (δ * H) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have h_loc_23715 : (E : ℝ) * J = residue_coordinate_1 * J + lie_derivation_defects * J + eB * J + ∑ j, (split_variable_equiv j : ℝ) * J + ∑ i, (projection_relations_vanish i : ℝ) * J +
      ∑ i, (eZ i : ℝ) * J := by
    rw [hE, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul]; push_cast; ring
  have h_le_4389 : Real.log V ≤ E * J + (2 + δ ^ 2 + Fintype.card ζ * δ ^ 2) * (δ * H) := by
    have l1 := log_mul_le_add_log transpose_mul_form_eq_form_mul h_lt_1165 (log_mul_le_add_log projection_eq_of_bracket_eq_zero exists_bounded_power_majorant (log_mul_le_add_log p2 self_adjoint_lie_projection_reindex (log_mul_le_add_log p1 h_arg_803
      (log_mul_le_add_log h_arg_14726 h_ne_zero_378 h_arg_7108 h_arg_10859) h_arg_8168) (log_prod_nat_le_sum Finset.univ h_arg_7609 h_arg_9151))
      (log_prod_nat_le_sum Finset.univ h_arg_13207 h_arg_9877)) (log_prod_nat_le_sum Finset.univ h_arg_6538 h_arg_10040)
    have exists_square_decomposition_of_quartic := log_mul_le_add_log definable_formula_exists_arrays h_lt_1194 (log_mul_le_add_log bracket_quadratic_form_le is_term_of_coordinate_selection (log_mul_le_add_log h_arg_6210 h_le_5380 h_arg_6880 h_arg_13814)
      (log_prod_nat_le_sum Finset.univ h_ne_zero_411 h_arg_4279))
      (log_prod_nat_le_sum Finset.univ h_lt_166 fun i => log_prod_nat_le_sum Finset.univ (h_le_4224 i) (h_arg_10263 i))
    have l := log_mul_le_add_log closed_pair_orbit_bound eva_104 l1 exists_square_decomposition_of_quartic
    rw [← hV] at l
    have hA2 := hsq A h_loc_7619
    linarith
  have h_loc_991 : E * J + (3 + δ ^ 2 + Fintype.card ζ * δ ^ 2) * (δ * H) ≤ (e : ℝ) * J := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (Nat.cast_le.2 he) h_loc_16021)
    rw [hH]; push_cast; ring
  have h_loc_16179 : (1 : ℝ) ≤ 3 + δ ^ 2 + Fintype.card ζ * δ ^ 2 := by
    have h1 : (0 : ℝ) ≤ Fintype.card ζ * δ ^ 2 := by positivity
    nlinarith [sq_nonneg (δ : ℝ)]
  have h_loc_3471 : ∀ a : ℕ, a ≤ E → (a : ℝ) * J + δ * H ≤ e * J := by
    intro a ha
    have := mul_le_mul_of_nonneg_right h_loc_16179 hK0
    linarith [h_le_6873 a ha]
  have h_loc_10070 : ∀ τ : L →+* ℂ, Real.exp (-(δ * H + lie_derivation_defects * J)) ≤ ‖τ ((normalized_residue_map c t 𝒜.D : ℚ) : L)‖ :=
    fun τ => exp_lower_bound_of_scaled h_loc_768 τ (h_arg_6276 τ)
  refine ⟨A, fun i => adjoin_complex_parameters i, inferInstance, fun i => inferInstance, fun i => inferInstance, S,
    ⟨ϑ, (h_iff_13 ϑ).2 theta_pos_1⟩, V, h_loc_9853 _, h_loc_7619, h_loc_22474, hV0, ?_, ?_, ?_⟩
  · linarith [h_le_4389]
  · intro w q hw
    dsimp only [exists_finite_lie_representatives, Bounded_1]
    simp only [h_loc_9853, h_arg_5523, map_residue_weighted_subobject_1]
    refine ⟨⟨fun a => ?_, fun a a' h_le_8769 => ?_⟩, fun i => ⟨fun σ' => ?_, fun σ' σ'' hσ => ?_⟩,
      fun a => ⟨?_, fun j => ?_⟩, fun i σ' => ?_, ?_⟩
    · exact h_arg_187 L w q V _ hw hV0 (is_integral_mul_of_dvd dX (iX a ((h_iff_13 _).1 a.2)).1)
    · exact (valuation_prime_pow_le hw (h_ne_zero_411 (a, a')) hV0 (h_loc_24185 (a, a'))
        (mul_ne_zero (Nat.cast_ne_zero.2 h_arg_14726.ne') (sub_ne_zero.2 fun h => h_le_8769 (Subtype.ext h)))
        (h_mem_1609 (a, a') h_le_8769).1).trans (valuation_mul_le_of_mem (isIntegral_natCast VX : IsIntegral ℤ (VX : L)) _)
    · exact h_arg_187 L w q V _ hw hV0 (is_integral_mul_of_dvd (hypersurface_presentation_inr i) (iR i σ' ((h_loc_12020 i _).1 σ'.2)).1)
    · exact (valuation_prime_pow_le hw (h_le_4224 i (σ', σ'')) hV0 (h_loc_10265 i (σ', σ''))
        (mul_ne_zero (Nat.cast_ne_zero.2 (h_arg_13207 i).ne') (sub_ne_zero.2 fun h => hσ (Subtype.ext h)))
        (h_loc_19003 i (σ', σ'') hσ).1).trans
        (valuation_mul_le_of_mem (isIntegral_natCast (h_loc_12788 i) : IsIntegral ℤ (h_loc_12788 i : L)) _)
    · exact h_arg_187 L w q V _ hw hV0 (is_integral_mul_of_dvd h_le_1636
        (integral_scaled_quotient h_ne_zero_378 h_loc_985 (h_loc_5647 L a ((h_iff_13 _).1 a.2)).1 h_arg_1910))
    · exact h_arg_187 L w q V _ hw hV0 (is_integral_mul_of_dvd (lift_radius j)
        (integral_scaled_quotient h_ne_zero_378 h_loc_985 (h_le_924 j L a ((h_iff_13 _).1 a.2)).1 h_arg_1910))
    · exact h_arg_187 L w q V _ hw hV0 (is_integral_mul_of_dvd (hermitian_coordinate_derivation i)
        (integral_scaled_quotient h_ne_zero_378 h_loc_985 (h_le_6061 i L σ' ((h_loc_12020 i _).1 σ'.2)).1 h_arg_1910))
    · have h := valuation_prime_pow_le hw h_le_5380 hV0 h_loc_18577
        (mul_ne_zero (Nat.cast_ne_zero.2 h_ne_zero_378.ne') (mul_ne_zero (Nat.cast_ne_zero.2 h_arg_803.ne') h_ne_zero_1175)) h_arg_1038
      have e1 : (vector_field_derivation_commutator : L) * ((fiber_reduction_term : L) * residue_weighted_subobject c (NaturalScalarFamilyCondition.field_range_le_of_ratios_generate t L) ϑ (𝒜.be g)) =
          ((fiber_reduction_term : L) * ((vector_field_derivation_commutator : L) * ((normalized_residue_map c t 𝒜.D : ℚ) : L))) *
            (residue_weighted_subobject c (NaturalScalarFamilyCondition.field_range_le_of_ratios_generate t L) ϑ (𝒜.be g) / ((normalized_residue_map c t 𝒜.D : ℚ) : L)) := by
        rw [mul_div_assoc', eq_div_iff h_loc_985]; ring
      rw [e1] at h
      exact h.trans (valuation_mul_le_of_mem ((isIntegral_natCast fiber_reduction_term : IsIntegral ℤ (fiber_reduction_term : L)).mul finite_configuration_data.1) _)
  · intro τ
    dsimp only [exists_finite_lie_representatives]
    simp only [h_loc_9853, h_arg_5523, map_residue_weighted_subobject_1]
    refine ⟨fun a => ⟨?_, ?_, fun j => ?_, fun a' ha' => ?_⟩, fun i σ' => ⟨?_, ?_, fun σ'' hσ => ?_⟩, ?_⟩
    · exact (norm_embedding_le_of_house_mul_le h_arg_14726 (iX a ((h_iff_13 _).1 a.2)).2 τ).trans
        (Real.exp_le_exp.2 ((le_add_of_nonneg_right hK0).trans (h_loc_3471 residue_coordinate_1 (by omega))))
    · rw [map_div₀, norm_div]
      refine (div_le_exp_add (norm_embedding_le_of_house_mul_le h_arg_803 (h_loc_5647 L a ((h_iff_13 _).1 a.2)).2 τ) (h_loc_10070 τ)).trans
        (Real.exp_le_exp.2 ?_)
      have := h_loc_3471 (eB + lie_derivation_defects) (by omega); push_cast at this; linarith
    · rw [map_div₀, norm_div]
      refine (div_le_exp_add (norm_embedding_le_of_house_mul_le (h_arg_7609 j) (h_le_924 j L a ((h_iff_13 _).1 a.2)).2 τ)
        (h_loc_10070 τ)).trans (Real.exp_le_exp.2 ?_)
      have := h_loc_3471 (split_variable_equiv j + lie_derivation_defects) (hYE j); push_cast at this; linarith
    · have eva_108 : a ≠ a' := fun h => ha' h.symm
      refine le_trans (Real.exp_le_exp.2 ?_)
        (exp_lower_bound_of_scaled (le_exp_of_log_le_2 h_arg_14726 h_arg_7108) τ ((h_mem_1609 (a, a') eva_108).2 τ))
      have := h_loc_3471 residue_coordinate_1 (by omega); linarith
    · exact (norm_embedding_le_of_house_mul_le (h_arg_13207 i) (iR i σ' ((h_loc_12020 i _).1 σ'.2)).2 τ).trans
        (Real.exp_le_exp.2 ((le_add_of_nonneg_right hK0).trans (h_loc_3471 (projection_relations_vanish i) (hRE i))))
    · rw [map_div₀, norm_div]
      refine (div_le_exp_add (norm_embedding_le_of_house_mul_le (h_arg_6538 i) (h_le_6061 i L σ' ((h_loc_12020 i _).1 σ'.2)).2 τ)
        (h_loc_10070 τ)).trans (Real.exp_le_exp.2 ?_)
      have := h_loc_3471 (eZ i + lie_derivation_defects) (h_loc_11651 i); push_cast at this; linarith
    · have eva_108 : σ' ≠ σ'' := fun h => hσ h.symm
      refine le_trans (Real.exp_le_exp.2 ?_)
        (exp_lower_bound_of_scaled (le_exp_of_log_le_2 (h_arg_13207 i) (h_arg_9877 i)) τ ((h_loc_19003 i (σ', σ'') eva_108).2 τ))
      have := h_loc_3471 (projection_relations_vanish i) (hRE i); linarith
    · have hden : (fiber_reduction_term : L) * ((vector_field_derivation_commutator : L) * ((normalized_residue_map c t 𝒜.D : ℚ) : L)) ≠ 0 :=
        mul_ne_zero (Nat.cast_ne_zero.2 h_arg_803.ne') (mul_ne_zero (Nat.cast_ne_zero.2 h_ne_zero_378.ne') h_loc_985)
      have height_cons_one_le_sum : 0 < ‖τ ((fiber_reduction_term : L) * ((vector_field_derivation_commutator : L) * ((normalized_residue_map c t 𝒜.D : ℚ) : L)))‖ :=
        norm_pos_iff.2 ((map_ne_zero τ).2 hden)
      have wed_100 : ‖τ ((fiber_reduction_term : L) * ((vector_field_derivation_commutator : L) * ((normalized_residue_map c t 𝒜.D : ℚ) : L)))‖ ≤ Real.exp ((eB + lie_derivation_defects : ℕ) * J) := by
        rw [norm_embedding_nat_mul, Nat.cast_add, add_mul, Real.exp_add]
        exact mul_le_mul h_loc_11823 ((mixed_embedding_norm_le_degree_mul_house _ τ).trans finite_configuration_data.2) (norm_nonneg _) (Real.exp_pos _).le
      have e2 : residue_weighted_subobject c (NaturalScalarFamilyCondition.field_range_le_of_ratios_generate t L) ϑ (𝒜.be g) / ((normalized_residue_map c t 𝒜.D : ℚ) : L) =
          (vector_field_derivation_commutator : L) * ((fiber_reduction_term : L) * residue_weighted_subobject c (NaturalScalarFamilyCondition.field_range_le_of_ratios_generate t L) ϑ (𝒜.be g)) /
            ((fiber_reduction_term : L) * ((vector_field_derivation_commutator : L) * ((normalized_residue_map c t 𝒜.D : ℚ) : L))) := by
        rw [div_eq_div_iff h_loc_985 hden]; ring
      show Real.exp (-(e * J)) ≤ ‖τ (residue_weighted_subobject c (NaturalScalarFamilyCondition.field_range_le_of_ratios_generate t L) ϑ (𝒜.be g) / ((normalized_residue_map c t 𝒜.D : ℚ) : L))‖
      rw [e2, map_div₀, norm_div]
      refine le_trans (Real.exp_le_exp.2 ?_) (exp_neg_add_le_div (h_arg_7852 τ) height_cons_one_le_sum wed_100)
      have := h_loc_3471 (eB + lie_derivation_defects) (by omega); push_cast at this ⊢; linarith

def ideal_count_bound_1 (G : ℕ) : ℕ :=
  (3 + 3 * G) * denominator_bound (G + 1) + (3 + G ^ 2 + G * G ^ 2) * G * ((3 + 3 * G) * denominator_bound (G + 1) + 1)

theorem finite_family_of_local_integrality (hNB : algebraic_integer_property) (h_arg_187 : domain_vector_of_integral_multiple) : admissible_exponent_sequence ideal_count_bound_1 := by
  rintro γ σ ν η ζ φ _ _ _ _ _ 𝒜 δ k G g ⟨hecke_transform, auxiliary_coefficient_bound, h_arg_3524, h_loc_18709, -, h_arg_9670, h_arg_8658⟩ hG
  have up : ∀ {q : (MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ)[X]}, four_term_bounds.height_polynomial_bound G q → four_term_bounds.height_polynomial_bound (G + 1) q := fun h =>
    ⟨h.1.trans G.le_succ, fun i => (int_mvpoly_bifiltration _).mono (h.2 i) G.le_succ⟩
  have variable_degree_and_coeff_sum_le : four_term_bounds.height_polynomial_bound (G + 1) (X : (MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ)[X]) :=
    ⟨natDegree_X_le.trans (by omega), fun i => (int_mvpoly_bifiltration _).mono ((int_mvpoly_bifiltration _).filtration_X.2 i) (by omega)⟩
  have bounded_constant : four_term_bounds.height_polynomial_bound G (C 𝒜.D) := ⟨by simp, fun i => by
    rw [coeff_C]
    split_ifs
    exacts [hecke_transform, (int_mvpoly_bifiltration _).exists_bounded_local_ideal_expansion G]⟩
  have val : ∀ {m a : (MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ)[X]}, m.Monic → four_term_bounds.height_polynomial_bound G m → four_term_bounds.height_polynomial_bound (G + 1) a →
      specialization_denominator_and_house_bound m a k (denominator_bound (G + 1)) := fun hm h₁ h₂ =>
    integrality_bound_of_card_le hm (up h₁) h₂ (by omega) (by rw [Fintype.card_sum]; omega)
  refine integrality_bound_of_polynomial_list hNB h_arg_187 𝒜 δ k g (val 𝒜.monic.1 auxiliary_coefficient_bound variable_degree_and_coeff_sum_le) (val 𝒜.monic.1 auxiliary_coefficient_bound (up bounded_constant)) (val 𝒜.monic.1 auxiliary_coefficient_bound (up (h_arg_3524 g)))
    (fun j => val 𝒜.monic.1 auxiliary_coefficient_bound (up (h_loc_18709 g j))) (fun i => val (𝒜.monic.2 g i) (h_arg_9670 g i) variable_degree_and_coeff_sum_le)
    (fun i => val (𝒜.monic.2 g i) (h_arg_9670 g i) (up (h_arg_8658 g i))) rfl ?_
  have h₁ : δ ≤ G := by omega
  have h₂ : Fintype.card ζ ≤ G := by omega
  have h₃ := Nat.mul_le_mul_right (denominator_bound (G + 1)) h₂
  have h₄ := Nat.mul_le_mul_right (denominator_bound (G + 1)) (by omega : Fintype.card η ≤ G)
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, ideal_count_bound_1]
  gcongr <;> linarith

end w_arith.exists_symplectic_action_with_shift.Loc.Sized_1
