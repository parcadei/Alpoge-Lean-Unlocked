import P.MeasureBoundOfPrimeDecomposition_M57609

open scoped BigOperators
noncomputable section
namespace w_arith.PrimeSumEstimates
open Ari_102 Ari_102.Fin_101 Ari_102.int_102
open Ari_102.Pri_101 (BoundedLatticePairs)
open Ari_102.Pri_101.prime_power_bound_condition (preserves_product_and_polynomial MonodromySubspaceConditions exists_field_extension_of_integral transform_germ_unique)
open Ari_102.Pri_101.PolynomialElimination_2 (Mat_100 RelationTerm Pol_101 weighted_span_value weighted_filtration weight_filtration_submodule_1 coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero)

section CMFieldProperties_1
variable {ι V : Type} {L : Type*} [Lattice L]

private theorem constraint_le_lattice_eval (f : SevenIndexConstraint ι V → L) (w : V) (ws : List V) (T : Finset ι)
    (θ : ℝ) :
    ∀ v ∈ w :: ws, f (.t v T θ) ≤ (seven_index_lattice_pairs w ws T θ).eval f := by
  intro v wed_100
  unfold seven_index_lattice_pairs BoundedLatticePairs.fold_lattice_pairs
  induction ws with
  | nil =>
    rw [List.mem_singleton] at wed_100
    subst wed_100
    rfl
  | cons u us ih =>
    simp only [List.map_cons, List.foldr_cons, BoundedLatticePairs.eval]
    rcases List.mem_cons.1 wed_100 with rfl | hv'
    · exact (ih List.mem_cons_self).trans le_sup_right
    · rcases List.mem_cons.1 hv' with rfl | hv''
      · exact le_sup_left
      · exact (ih (List.mem_cons_of_mem _ hv'')).trans le_sup_right

private theorem lattice_pairs_box_of_forall (q : SevenIndexConstraint ι V → Prop) (w : V) (ws : List V) (T : Finset ι)
    (θ : ℝ) (h : ∀ v, q (.t v T θ)) : (seven_index_lattice_pairs w ws T θ).box_parametrization_principle q := by
  unfold seven_index_lattice_pairs BoundedLatticePairs.fold_lattice_pairs
  induction ws with
  | nil => exact h w
  | cons u us ih =>
    simp only [List.map_cons, List.foldr_cons, BoundedLatticePairs.box_parametrization_principle]
    exact ⟨h u, ih⟩
end CMFieldProperties_1

section Cells
variable {p : ℕ} {ι : Type} {dep : ι → ℕ}

private theorem transform_submodule_le_of_support [Fact p.Prime] {N : Fin_101.{0} (preserves_product_and_polynomial p)} {κ : Type} (G : MonodromySubspaceConditions N κ)
    (f : N.toint_102.admissible_endomorphisms) {s s' : Set κ}
    (h : ∀ u t, t ∈ s → G.π u * f * G.π t ≠ 0 → u ∈ s') :
    (G.fg_adjoin_and_is_transcendence_basis s).transform_submodule f ≤ G.fg_adjoin_and_is_transcendence_basis s' := by
  classical
  refine G.transform_le_of_singletons fun t ht => ?_
  have house_zero_2 : G.thi_100 s'ᶜ * f * G.π t = 0 := by
    simp only [MonodromySubspaceConditions.thi_100, Finsupp.sum, Finset.sum_mul]
    refine Finset.sum_eq_zero fun u _ => ?_
    split_ifs with hu
    · by_contra eva_108
      exact hu (h u t ht eva_108)
    · simp
  have hsplit : f * G.π t = G.thi_100 s' * (f * G.π t) := by
    have h1 : G.thi_100 s' + G.thi_100 s'ᶜ = 1 := by
      rw [← G.frame_matrix_disjoint_union disjoint_compl_right, Set.union_compl_self, G.frame_measure_univ]
    calc f * G.π t = (G.thi_100 s' + G.thi_100 s'ᶜ) * (f * G.π t) := by rw [h1, one_mul]
      _ = G.thi_100 s' * (f * G.π t) := by rw [add_mul, ← mul_assoc      (G.thi_100 s'ᶜ), house_zero_2, add_zero]
  change (Sub.transform_submodule (G.thi_100 {t}) ⊤).transform_submodule f ≤ Sub.transform_submodule (G.thi_100 s') ⊤
  rw [← Sub.transform_submodule_mul, G.frame_matrix_singleton, hsplit, Sub.transform_submodule_mul]
  exact Sub.transform_submodule_mono _ le_top

private theorem relation_weight_constant_on_support [Fact p.Prime] [Fintype ι] [DecidableEq ι]
    (shift : analytic_measure_condition_3) (Z : PolynomialMonodromyData p dep) (ω : ι → ℝ) (φ : Pol_101 (preserves_product_and_polynomial p) dep)
    {s s' : Set (RelationTerm dep → ℕ)}
    (h : ∀ a ∈ φ.support, ∀ u t, t ∈ s →
      relation_term_multiplicity_weight p ω u = relation_term_multiplicity_weight p ω t + weighted_span_value p ω a → u ∈ s') :
    (Z.G.fg_adjoin_and_is_transcendence_basis s).transform_submodule (Z.ϱ φ) ≤ Z.G.fg_adjoin_and_is_transcendence_basis s' := by
  refine transform_submodule_le_of_support Z.G _ fun u t ht eva_108 => ?_
  obtain ⟨a, ha, hne'⟩ :
      ∃ a ∈ φ.support, Z.G.π u * Z.ϱ (MvPolynomial.monomial a 1) * Z.G.π t ≠ 0 := by
    by_contra szp_100
    simp only [not_exists, not_and, ne_eq, not_not] at szp_100
    apply eva_108
    conv_lhs => rw [φ.as_sum]
    simp only [map_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_eq_zero fun a ha => ?_
    have hm : MvPolynomial.monomial a (φ.coeff a) =
        φ.coeff a • MvPolynomial.monomial a (1 : preserves_product_and_polynomial p) := by
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    rw [hm, map_smul, mul_smul_comm, smul_mul_assoc, szp_100 a ha, smul_zero]
  exact h a ha u t ht ((shift p ι dep Z).1 a t u hne' ω)

private theorem degree_weight_eq_sum_relations [Fintype ι] [DecidableEq ι] (T : Finset ι)
    (t : RelationTerm dep → ℕ) :
    relation_term_multiplicity_weight p (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero T) t = ∑ β ∈ exists_field_extension_of_integral dep T, relation_multiplicity_div_pow p t β := by
  simp only [relation_term_multiplicity_weight, coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero, exists_field_extension_of_integral, Finset.sum_filter, ite_mul, one_mul, zero_mul]

private theorem relation_weight_nonneg_1 (t : RelationTerm dep → ℕ) (β : RelationTerm dep) : 0 ≤ relation_multiplicity_div_pow p t β := by
  unfold relation_multiplicity_div_pow
  positivity

private theorem relation_weight_one_nonneg [Fintype ι] (t : RelationTerm dep → ℕ) :
    0 ≤ relation_term_multiplicity_weight p (1 : ι → ℝ) t :=
  Finset.sum_nonneg fun β _ => by
    rw [Pi.one_apply, one_mul]
    exact relation_weight_nonneg_1 t β
end Cells

theorem core_hypotheses_hold : core_hypotheses_1 := by
  intro scale shift len nonproportional_of_distinct_unit_residues mab_100 word point p _ ι _ _ dep n a e σ S z w ws T T' x x' hT hTT' hz
  set P := idempotent_glue_mul (Fintype.card (RelationTerm dep)) n a e σ
  obtain ⟨hΔ, h_loc_6648, heN, h_le_5838, -, -, hσ, -⟩ := scale _ n a e σ P S.sizes rfl
  set b : ℝ := (Fintype.card (RelationTerm dep) : ℝ) with hb
  have hb1 : (1 : ℝ) ≤ b := by
    rw [hb]
    exact_mod_cast S.sizes.blocks
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast S.sizes.order
  have he := S.sizes.field_tower_derivation_property_of_uniformity
  have hσ1 : 1 ≤ σ := by nlinarith
  have h_le_1770 : σ ≤ p := (le_self_pow₀ hσ1 (by norm_num : (3 : ℕ) ≠ 0)).trans S.prime
  have h_le_1119 : 0 < P.N := by linarith
  have h_le_4660 : (1 + e) * P.N ≤ p := by nlinarith
  obtain ⟨π, hπ⟩ := S.dist
  have hE :=
    point p ι dep π S.E hπ ((1 + e) * P.N) (x * P.N) z (w :: ws) T (mul_pos (by linarith) h_le_1119)
      h_le_4660 hz
  have hT' : T'.Nonempty := hT.mono hTT'
  have h_loc_8242 := nonproportional_of_distinct_unit_residues p ι dep n a e σ S
  have hW := word p ι dep n a e σ S (seven_index_lattice_pairs w ws T (x + x' + e))
    (lattice_pairs_box_of_forall _ w ws T _ fun _ => hT)
  have h_loc_25078 := mab_100 p ι dep n a e σ S z T' x' hT'
  set coordinate_relation_set := (seven_index_lattice_pairs w ws T (x + x' + e)).eval S.Z.lifted_constraint_subspace
  have h_loc_3054 : ∀ v ∈ w :: ws, S.Z.lifted_constraint_subspace (.t v T (x + x' + e)) ≤ coordinate_relation_set :=
    constraint_le_lattice_eval S.Z.lifted_constraint_subspace w ws T _
  have h_le_8733 : S.Z.L.lift (S.X.Pol_101 P) ≤ coordinate_relation_set := le_sup_right.trans (h_loc_3054 w List.mem_cons_self)
  set sz : Set (RelationTerm dep → ℕ) :=
    {t | ∑ β ∈ exists_field_extension_of_integral dep T', (relation_multiplicity_div_pow p t β - P.Δ + 6) ≤ x' * P.N} with log_height_le_of_size_bound
  have house_zero_2 : (S.Z.G.fg_adjoin_and_is_transcendence_basis sz).transform_submodule (S.Z.ϱ 0) ≤ coordinate_relation_set := by
    rw [map_zero, Sub.transform_zero]
    exact bot_le
  have log_height_add_le_of_finrank_le : ∀ f g, (S.Z.G.fg_adjoin_and_is_transcendence_basis sz).transform_submodule (S.Z.ϱ f) ≤ coordinate_relation_set →
      (S.Z.G.fg_adjoin_and_is_transcendence_basis sz).transform_submodule (S.Z.ϱ g) ≤ coordinate_relation_set → (S.Z.G.fg_adjoin_and_is_transcendence_basis sz).transform_submodule (S.Z.ϱ (f + g)) ≤ coordinate_relation_set :=
    fun f g hf hg => by
    rw [map_add]
    exact (Sub.transform_add_le_sup _ _ _).trans (sup_le hf hg)
  have hsub : exists_field_extension_of_integral dep T ⊆ exists_field_extension_of_integral dep T' := fun β hβ => by
    simp only [exists_field_extension_of_integral, Finset.mem_filter] at hβ ⊢
    exact ⟨hβ.1, hTT' hβ.2⟩
  have hcard : ((exists_field_extension_of_integral dep T').card : ℝ) ≤ b := by
    rw [hb]
    exact_mod_cast Finset.card_le_univ _
  have hei_109 : ∀ v ∈ w :: ws, ∀ φ ∈ weighted_filtration p dep (preserves_product_and_polynomial p) (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero T) (x * P.N),
      (S.Z.G.fg_adjoin_and_is_transcendence_basis sz).transform_submodule (S.Z.ϱ (S.E v * φ)) ≤ coordinate_relation_set := by
    intro v wed_100 φ hφ
    rw [map_mul, Sub.transform_submodule_mul]
    refine (Sub.transform_submodule_mono _ (relation_weight_constant_on_support shift S.Z.toPolynomialMonodromyData (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero T) φ
      (s' := {t | ∑ β ∈ exists_field_extension_of_integral dep T, (relation_multiplicity_div_pow p t β - P.Δ + 6) ≤ (x + x' + e) * P.N})
      ?_)).trans
      (le_sup_left.trans (h_loc_3054 v wed_100))
    intro c hc u t ht hut
    have hc' : weighted_span_value p (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero T) c ≤ x * P.N := ((MvPolynomial.mem_restrictSupport_iff _).1 hφ) hc
    rw [degree_weight_eq_sum_relations, degree_weight_eq_sum_relations] at hut
    have hmono :
        ∑ β ∈ exists_field_extension_of_integral dep T, relation_multiplicity_div_pow p t β ≤ ∑ β ∈ exists_field_extension_of_integral dep T', relation_multiplicity_div_pow p t β :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun β _ _ => relation_weight_nonneg_1 t β
    rw [log_height_le_of_size_bound] at ht
    simp only [Set.mem_ofPred_eq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      nsmul_eq_mul] at ht ⊢
    have h1 : ((exists_field_extension_of_integral dep T').card : ℝ) * P.Δ ≤ b * P.Δ :=
      mul_le_mul_of_nonneg_right hcard (by linarith)
    have h2 : 0 ≤ ((exists_field_extension_of_integral dep T).card : ℝ) * (P.Δ - 6) :=
      mul_nonneg (Nat.cast_nonneg _) (by linarith)
    nlinarith
  have h_loc_13721 : ∀ χ ∈ weight_filtration_submodule_1 p dep (preserves_product_and_polynomial p) 1 ((1 + e) * P.N),
      (S.Z.G.fg_adjoin_and_is_transcendence_basis sz).transform_submodule (S.Z.ϱ χ) ≤ coordinate_relation_set := by
    intro χ hχ
    refine (relation_weight_constant_on_support shift S.Z.toPolynomialMonodromyData 1 χ ?_).trans
      (h_loc_8242.2.2.1.trans h_le_8733)
    intro c hc u t _ hut
    have hc' : (1 + e) * P.N ≤ weighted_span_value p 1 c := ((MvPolynomial.mem_restrictSupport_iff _).1 hχ) hc
    have := relation_weight_one_nonneg (p := p) t
    simp only [Set.mem_ofPred_eq]
    linarith
  have h_le_1494 : S.Z.lifted_constraint_subspace (.t z T' x') ≤ coordinate_relation_set := by
    refine sup_le ?_ h_le_8733
    obtain ⟨y, hy, χ, hχ, h_arg_682⟩ := Submodule.mem_sup.1 hE
    rw [← h_arg_682]
    refine log_height_add_le_of_finrank_le y χ ?_ (h_loc_13721 χ hχ)
    refine Submodule.iSup_induction _ (motive := fun f => (S.Z.G.fg_adjoin_and_is_transcendence_basis sz).transform_submodule (S.Z.ϱ f) ≤ coordinate_relation_set) hy
      (fun v f hf => ?_) house_zero_2 log_height_add_le_of_finrank_le
    refine Submodule.iSup_induction _ (motive := fun f => (S.Z.G.fg_adjoin_and_is_transcendence_basis sz).transform_submodule (S.Z.ϱ f) ≤ coordinate_relation_set) hf
      (fun wed_100 g hg => ?_) house_zero_2 log_height_add_le_of_finrank_le
    obtain ⟨φ, hφ, rfl⟩ := hg
    exact hei_109 v wed_100 φ hφ
  set to_laurent_series := thr_101 S.X.toTranslatedThresholdFamily P (.t z T' x')
  set J := (seven_index_lattice_pairs w ws T (x + x' + e)).eval (thr_101 S.X.toTranslatedThresholdFamily P)
  have h_le_509 : to_laurent_series ≤ S.X.M P := sup_le inf_le_left h_loc_8242.2.1
  have h_le_3493 : S.X.matrix_submodule P ≤ to_laurent_series := h_loc_8242.1.trans le_sup_right
  have hlen := ((len p (RelationTerm dep) (transform_germ_unique dep) S.Ω S.Z.N (σ ^ 2) (1 / (4 * σ)) 3 S.X.toTranslatedThresholdFamily P S.Z.G
    (relation_multiplicity_div_pow p) S.Z.L to_laurent_series J h_le_509).1 h_le_3493 (h_loc_8242.1.trans hW.1.1) hW.1.2).1
  have hrel : Con_101.rel (S.Z.L.lift to_laurent_series) (S.Z.L.lift J) ≤
      Con_101.rel (S.Z.L.lift to_laurent_series) (S.Z.lifted_constraint_subspace (.t z T' x')) :=
    sub_le_sub_left (Con_101.strict.monotone (inf_le_inf_left _ (h_le_1494.trans hW.2.1))) _
  have h_lt_439 : 0 < σ := by linarith
  have hsum : (18 / 5 * b + 3 / 4) / σ + 1 / (4 * σ) = (18 / 5 * b + 1) / σ := by
    field_simp
    ring
  calc Con_101.rel to_laurent_series J ≤ Con_101.rel (S.Z.L.lift to_laurent_series) (S.Z.L.lift J) + 1 / (4 * σ) := by
        linarith [(abs_le.1 hlen).2]
    _ ≤ (18 / 5 * b + 3 / 4) / σ + 1 / (4 * σ) := by linarith [h_loc_25078.2]
    _ = (18 / 5 * b + 1) / σ := hsum
    _ ≤ 5 * b / σ := div_le_div_of_nonneg_right (by linarith) h_lt_439.le

end w_arith.PrimeSumEstimates
