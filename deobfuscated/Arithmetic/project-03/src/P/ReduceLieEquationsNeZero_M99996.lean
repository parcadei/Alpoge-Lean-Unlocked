module

public import P.ExistsBoundedAnnihilatorOfAeval_M42762
public import P.ExistsFiniteFiberOffExceptionalSet_M81284

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.PrimeIndexedMeasures
open MetricCone Had_100
variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} {j : ℕ}

theorem two_le_prime_pow_succ (p j : ℕ) [Fact p.Prime] : 2 ≤ p ^ (j + 1) :=
  (Fact.out : p.Prime).two_le.trans (Nat.le_self_pow (Nat.succ_ne_zero j) p)

theorem siegel_uniformization_linear_combination {R : Type} [CommRing R] [Fintype R] {E₁ E₂ : characteristic_locus → R} (h : siegel_uniformization_1 (exi_114 E₁ E₂))
    {g : Matrix (Fin 2) (Fin 2) R} (hg : IsUnit g) : siegel_uniformization_1 (exi_114 (polynomial_expression_bound_map_of_monomials (g 0) ![E₁, E₂]) (polynomial_expression_bound_map_of_monomials (g 1) ![E₁, E₂])) := by
  have bij : Function.Bijective g.mulVec :=
    Finite.injective_iff_bijective.1 (Matrix.mulVec_injective_of_isUnit hg)
  exact (uniform_comp_bijective (siegel_uniformization_pair h) bij).comp (uniform_fibers_of_equiv (finTwoArrowEquiv R))

section AnalyticLocalSection
variable [W.IsDense] (D : CommonMeasureFamily W) {E₁ E₂ : characteristic_locus → ZMod (p ^ (j + 1))}
theorem chart_ratio_unit_and_transition (hp : 3 ≤ p) (h : siegel_uniformization_1 (exi_114 E₁ E₂)) {g : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (j + 1)))}
    (hg : IsUnit g) {γ γ' : ℕ → ℝ → ℝ≥0} (hγ : ∀ i, measurable_bounded_on_fundamental_interval p (γ i)) (hγ' : ∀ i, measurable_bounded_on_fundamental_interval p (γ' i)) :
    SquareCornerBounds (invariant_form_matrix W (j + 1) E₁ ⊞₂ invariant_form_matrix W (j + 1) E₂)
      (residue_profile_mem D (j + 1) γ (polynomial_expression_bound_map_of_monomials (g 0) ![E₁, E₂]) ⊞₂ residue_profile_mem D (j + 1) γ' (polynomial_expression_bound_map_of_monomials (g 1) ![E₁, E₂]))
      (residue_profile_mem D (j + 1) γ (exi_101 (admissible_ray_of_local_bounds p 0 (g 0 0)) (admissible_ray_of_local_bounds p 0 (g 0 1)) E₁ E₂) ⊞₂
        residue_profile_mem D (j + 1) γ' (exi_101 (admissible_ray_of_local_bounds p 0 (g 1 0)) (admissible_ray_of_local_bounds p 0 (g 1 1)) E₁ E₂)) := by
  obtain ⟨u, u', -⟩ := uniform_pair_iff.1 (siegel_uniformization_linear_combination h hg)
  have frame_vanishing_and_independence : ∀ α i, measurable_bounded_on_fundamental_interval p (![γ, γ'] α i) := Fin.forall_fin_two.2 ⟨hγ, hγ'⟩
  have := exists_chart_for_parameter_fiber (D := D) (siegel_uniformization_pair h) g hg ![γ, γ'] frame_vanishing_and_independence
    (fun α => residue_profile_mem D (j + 1) (![γ, γ'] α) (polynomial_expression_bound_map_of_monomials (g α) ![E₁, E₂]))
    (fun α => (residue_profile_equivariant (frame_vanishing_and_independence α)).eqv.exists_base_coordinates_of_galois_stable_line ((Fin.forall_fin_two (p := fun α => siegel_uniformization_1 (polynomial_expression_bound_map_of_monomials (g α) ![E₁, E₂]))).2
      ⟨u, u'⟩ α)) (fun _ => square_corner_refl _ _) hp
  rw [observable_family_value, sum_eq_pair_add_sum_erase, sum_eq_pair_add_sum_erase, sum_eq_pair_add_sum_erase] at this
  have e : ∀ α (γ : ℕ → ℝ → ℝ≥0), (prime_power_fiber_scaling_finset_sum (Finset.range (j + 1)) fun i => D.indicator_transform_at_six (γ i) (linear_combination_digit i (g α) ![E₁, E₂])) =
      residue_profile_mem D (j + 1) γ (exi_101 (admissible_ray_of_local_bounds p 0 (g α 0)) (admissible_ray_of_local_bounds p 0 (g α 1)) E₁ E₂) := fun α γ => finset_sum_character_congr_1 fun i hi => by
    rw [digit_comp_linear_combination _ _ _ _ (Finset.mem_range.1 hi)]
    congr 1
    funext ω
    simp [linear_combination_digit, polynomial_expression_bound_map_of_monomials]
  rwa [e, e] at this

theorem valuation_matrix_add (hp : 3 ≤ p) (h : siegel_uniformization_1 (exi_114 E₁ E₂)) : SquareCornerBounds (invariant_form_matrix W (j + 1) E₁ ⊞₂ invariant_form_matrix W (j + 1) E₂)
    (witt_lift_matrix_condition W fun ω => E₁ ω + E₂ ω) (witt_lift_matrix_condition W (exi_101 1 1 E₁ E₂)) := by
  obtain ⟨D⟩ := exists_indep_uniform_split (W := W)
  have hg : IsUnit (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (j + 1)))) := by
    rw [Matrix.isUnit_iff_isUnit_det]; simp
  have one : admissible_ray_of_local_bounds p 0 (1 : ZMod (p ^ (j + 1))) = 1 := by
    have : Fact (1 < p ^ (j + 1)) := ⟨two_le_prime_pow_succ p j⟩
    simp [admissible_ray_of_local_bounds, ZMod.val_one]
  have zero : admissible_ray_of_local_bounds p 0 (0 : ZMod (p ^ (j + 1))) = 0 := by simp [admissible_ray_of_local_bounds]
  obtain ⟨u, u', -⟩ := uniform_pair_iff.1 (siegel_uniformization_linear_combination h hg)
  have := chart_ratio_unit_and_transition D hp h hg (γ := fun _ => 1) (γ' := 0) (fun _ => measurable_bounded_on_fundamental_interval.const 1) fun _ => measurable_bounded_on_fundamental_interval.const 0
  have e : exi_101 0 1 E₁ E₂ = E₂ := funext fun ω => by simp [exi_101]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    one, zero, e] at this
  rw [residue_profile_zero D u', residue_profile_zero D (uniform_pair_iff.1 h).2.1, box_zero_eq_top, box_zero_eq_top, residue_profile_one u,
    residue_profile_one (uniform_pair_iff.1 (uniformization_affine_change one_ne_zero 1 h)).1] at this
  convert this using 2
  funext ω
  simp [polynomial_expression_bound_map_of_monomials]
end AnalyticLocalSection

abbrev prime_power_coordinate_2 (p j l : ℕ) : prime_measure_index := sum_sq_norm_inner_matrix_mul_vec_eq (p ^ (j + 1)) (even_embedding l)
abbrev prime_power_residue_family (p j l : ℕ) : characteristic_locus → ZMod (p ^ (j + 1)) := even_coordinate_form (lie_preservation_equations l : weighted_polynomial_submodule_of_lattice_pairs p j)
def prime_index_block (p j a b : ℕ) : Finset prime_measure_index := {prime_power_coordinate_2 p j a} ∪ {prime_power_coordinate_2 p j b}

omit [Fact p.Prime] in
theorem log_index_eq_iff {a b : ℕ} : prime_power_coordinate_2 p j a = prime_power_coordinate_2 p j b ↔ a = b :=
  ⟨fun h => even_embedding.injective (congrArg Prod.snd h), fun h => h ▸ rfl⟩
omit [Fact p.Prime] in
theorem even_embedding_generator_bound (l : ℕ) : prime_power_residue_family p j l = exists_geometric_bound_of_generators _ (even_embedding l) := gram_single_eq _ l
theorem reduce_lie_equation (l : ℕ) : reduce_finsupp_mod_prime (lie_preservation_equations l : weighted_polynomial_submodule_of_lattice_pairs p j) = Finsupp.single l 1 := by
  have : Fact (1 < p ^ (j + 1)) := ⟨two_le_prime_pow_succ p j⟩
  simp [reduce_finsupp_mod_prime, admissible_ray_of_local_bounds, ZMod.val_one]
theorem reduce_lie_equations_ne_zero (l : ℕ) : reduce_finsupp_mod_prime (lie_preservation_equations l : weighted_polynomial_submodule_of_lattice_pairs p j) ≠ 0 := by simp [reduce_lie_equation]
theorem prime_power_residues_general_position (l : ℕ) : GeneralPosition_1 {prime_power_coordinate_2 p j l} (prime_power_residue_family p j l) :=
  ⟨uniformization_of_reduction_ne_zero (reduce_lie_equations_ne_zero l), even_embedding_generator_bound (p := p) (j := j) l ▸ factorial_exp_bound_spec (two_le_prime_pow_succ p j) _⟩
theorem general_position_of_ne_1 {a b : ℕ} (h : a ≠ b) : GeneralPosition_1 (prime_index_block p j a b) (exi_114 (prime_power_residue_family p j a) (prime_power_residue_family p j b)) :=
  (prime_power_residues_general_position a).exi_114 (prime_power_residues_general_position b) (by simpa [log_index_eq_iff] using h)
omit [Fact p.Prime] in
theorem disjoint_of_pairwise_ne {a b c d : ℕ} (h : a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d) : Disjoint (prime_index_block p j a b) (prime_index_block p j c d) := by
  simp only [prime_index_block, Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_singleton, ne_eq, log_index_eq_iff]
  tauto

structure InvariantOrthogonalityConditions (W : prime_measure_space_2 p) (j d : ℕ) (Ξ h_arg_3910 : W.M.F) : Prop where
  adj_100 : Mri_100.compatible_ring_filtrations Ξ h_arg_3910
  inv : ∀ x : W.M.F, admissible_point x → Mri_100.weighted_witt_matrix_condition Ξ h_arg_3910 x ∧ matrix_family_bilinear_form Ξ x = 0
  two : ∀ a < d, ∀ b < d, a ≠ b → ∀ x y : W.M.F, supported_on_variables (prime_index_block p j a b) x → supported_on_variables (prime_index_block p j a b) y →
    weighted_pairing Ξ x y = weighted_pairing (invariant_form_matrix W (j + 1) (prime_power_residue_family p j a) ⊞₂ invariant_form_matrix W (j + 1) (prime_power_residue_family p j b)) x y
  admissible_ray_of_local_bounds : ∀ (D : CommonMeasureFamily W) (γ : ℕ → ℝ → ℝ≥0), (∀ i, measurable_bounded_on_fundamental_interval p (γ i)) → ∀ L, siegel_uniformization_1 L →
    (∀ i < j + 1, observable_relation (admissible_ray_of_local_bounds p i ∘ L) fun ω (α : Fin d) => admissible_ray_of_local_bounds p i (prime_power_residue_family p j α ω)) →
    Mri_100.weighted_witt_matrix_condition Ξ h_arg_3910 (residue_profile_mem D (j + 1) γ L)
  neg : ∀ I ⊆ prime_measure_indices (p ^ (j + 1)) even_embedding d, Mri_100.weighted_witt_matrix_condition Ξ h_arg_3910 (finite_coordinate_element W I)

variable [W.IsDense]
theorem polar_and_bounded_of_uniformization {n : ℕ} {E : characteristic_locus → ZMod (p ^ n)} (hE : siegel_uniformization_1 E) : mem_polar_cone_1 (invariant_form_matrix W n E) ∧ bou_100 E (invariant_form_matrix W n E) := by
  obtain ⟨D⟩ := exists_indep_uniform_split (W := W)
  obtain ⟨E', -, i⟩ := exists_independent_subset_rank_bound Unit hE.1
  obtain ⟨B, hB, -⟩ := hE.periodic_relation_of_coefficients i.symm
  exact (compatible_pair_and_cone_bounds (D := D) hE hB).2.1

theorem exists_invariant_orthogonality_data (W : prime_measure_space_2 p) [W.IsDense] (j d : ℕ) : ∃ Ξ h_arg_3910, InvariantOrthogonalityConditions W j d Ξ h_arg_3910 := by
  have hE : siegel_uniformization_1 fun ω (α : Fin d) => prime_power_residue_family p j α ω := uniformization_even_coordinates (1 : fib_100 p j) Fin.valEmbedding
  have hB : (FilteredNilpotentGenerators.extract_weighted_indices (prime_measure_indices (p ^ (j + 1)) even_embedding d)).Is fun ω (α : Fin d) => prime_power_residue_family p j α ω := by
    simpa only [even_embedding_generator_bound] using weighted_indices_spec even_embedding (two_le_prime_pow_succ p j) d
  obtain ⟨h_arg_3910, adj_100, h_loc_23822, h_loc_5954, -, admissible_ray_of_local_bounds⟩ := observable_family_satisfies_evaluation (W := W) hE hB
  have hermitian_pairing_eq_twice_norm_sq : ∀ l, mem_polar_cone_1 (invariant_form_matrix W (j + 1) (prime_power_residue_family p j l)) ∧ bou_100 (prime_power_residue_family p j l) (invariant_form_matrix W (j + 1) (prime_power_residue_family p j l)) := fun l =>
    polar_and_bounded_of_uniformization (prime_power_residues_general_position l).eventually_norm_sub_fderiv_le_second_variable
  have h_loc_21148 : ∀ (D : CommonMeasureFamily W) (γ : ℕ → ℝ → ℝ≥0), (∀ i, measurable_bounded_on_fundamental_interval p (γ i)) → ∀ L, siegel_uniformization_1 L →
      (∀ i < j + 1, observable_relation (PrimeLocalAnalysis.admissible_ray_of_local_bounds p i ∘ L) fun ω (α : Fin d) => PrimeLocalAnalysis.admissible_ray_of_local_bounds p i (prime_power_residue_family p j α ω)) →
      Mri_100.weighted_witt_matrix_condition (observable_family_value W (j + 1) fun α : Fin d => prime_power_residue_family p j α) h_arg_3910 (residue_profile_mem D (j + 1) γ L) := fun D γ hγ L hL h =>
    (box_cone_of_compatible_pair adj_100).prime_power_fiber_scaling_finset_sum fun i hi => admissible_ray_of_local_bounds i (Finset.mem_range.1 hi) _
      (((D.eqv _ (hγ i)).exists_base_coordinates_of_galois_stable_line (hL.comp (admissible_ray_prime_power (Finset.mem_range.1 hi)))).mono (h i (Finset.mem_range.1 hi)))
  refine ⟨_, h_arg_3910, adj_100, fun x hx => ?_, fun a ha b hb hab x y hx hy => ?_, h_loc_21148, fun I hI => ?_⟩
  · have := exists_common_orthogonal_point adj_100 ⟨h_loc_23822.1, h_loc_23822.2.parameter_condition_of_loc⟩ ⟨h_loc_5954.1, h_loc_5954.2.parameter_condition_of_loc⟩ hx
    exact ⟨this.1, this.2.1⟩
  · obtain ⟨𝒦, flat, mem, preserved_under_nonneg_shift⟩ := exists_pairing_cone_subset_polar (joint_iff_marginals_and_independence.1 hE).2 fun α : Fin d => hermitian_pairing_eq_twice_norm_sq α
    let s : Finset (Fin d) := (Finset.univ.erase ⟨a, ha⟩).erase ⟨b, hb⟩
    have cone : BoxCone 𝒦 := ⟨flat.zero, flat.smul, flat.box⟩
    have eva_108 : (⟨b, hb⟩ : Fin d) ≠ ⟨a, ha⟩ := by simpa using hab.symm
    have e : Finset.univ = insert ⟨a, ha⟩ (insert ⟨b, hb⟩ s) := by
      rw [Finset.insert_erase (by simpa using eva_108), Finset.insert_erase (Finset.mem_univ _)]
    rw [observable_family_value, e, uniformized_polar_family_bound flat (by simp [s, eva_108.symm]) fun i _ => mem i,
      uniformized_polar_family_bound flat (by simp [s]) fun i _ => mem i,
      ← flat.indep_pair_reassoc (mem _) (mem _) (cone.prime_power_fiber_scaling_finset_sum fun i _ => mem i)]
    refine weighted_pairing_disjoint_support (J := s.image fun α : Fin d => prime_power_coordinate_2 p j α) ?_ (preserved_under_nonneg_shift _ (cone.prime_power_fiber_scaling_finset_sum fun i _ => mem i))
      ((supported_box_cone_and_closed _).1.prime_power_fiber_scaling_finset_sum fun α hα => ((prime_power_residues_general_position α).supported_on_of_depends_on (hermitian_pairing_eq_twice_norm_sq α).2).mono
        (Finset.singleton_subset_iff.2 (Finset.mem_image_of_mem _ hα)))
      ((supported_box_cone_and_closed _).1.box _ (((prime_power_residues_general_position a).supported_on_of_depends_on (hermitian_pairing_eq_twice_norm_sq a).2).mono Finset.subset_union_left) _
        (((prime_power_residues_general_position b).supported_on_of_depends_on (hermitian_pairing_eq_twice_norm_sq b).2).mono Finset.subset_union_right)) hx hy
    simp +contextual [log_index_eq_iff, s, Fin.ext_iff]
  · obtain ⟨D⟩ := exists_indep_uniform_split (W := W)
    have all : Mri_100.weighted_witt_matrix_condition _ h_arg_3910 (finite_coordinate_element W (prime_measure_indices (p ^ (j + 1)) even_embedding d)) := (adj_100.filtration_split_iff _).2 (by
      rw [← extract_coordinates_eq, ← MetricCone.HomogeneousEliminationData.pairing_add_of_complementary (boundary_add_top_eq_zero _) (elimination_of_disjoint h_loc_23822.2).symm (elimination_of_disjoint h_loc_5954.2).symm, adj_100,
        bilinear_form_zero_right])
    have step : ∀ J ⊆ prime_measure_indices (p ^ (j + 1)) even_embedding d, Disjoint I J →
        Mri_100.weighted_witt_matrix_condition (observable_family_value W (j + 1) fun α : Fin d => prime_power_residue_family p j α) h_arg_3910 (finite_coordinate_element W (I ∪ J)) →
        Mri_100.weighted_witt_matrix_condition (observable_family_value W (j + 1) fun α : Fin d => prime_power_residue_family p j α) h_arg_3910 (finite_coordinate_element W I) := fun J => by
      induction J using Finset.induction_on with
      | empty => simp
      | insert n J hn ih =>
        intro sub hd h
        obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 (sub (Finset.mem_insert_self _ _))
        rw [Finset.disjoint_insert_right] at hd
        refine ih ((Finset.subset_insert _ _).trans sub) hd.2 ?_
        rw [(prime_power_residues_general_position (p := p) (j := j) l).finite_coordinate_union_eq (by simp [hn, hd.1]), ← residue_profile_one (D := D) (prime_power_residues_general_position l).eventually_norm_sub_fderiv_le_second_variable]
        refine (box_cone_of_compatible_pair adj_100).box _ (h_loc_21148 D _ (fun _ => measurable_bounded_on_fundamental_interval.const 1) _ (prime_power_residues_general_position l).eventually_norm_sub_fderiv_le_second_variable
          fun i _ _ _ e => congrFun e ⟨l, Finset.mem_range.1 hl⟩) _ ?_
        rwa [Finset.union_assoc, Finset.union_comm J, ← Finset.insert_eq]
    exact step (_ \ I) Finset.sdiff_subset Finset.disjoint_sdiff (by rwa [Finset.union_sdiff_of_subset hI])

end Ari_102.PrimeLocalAnalysis.PrimeIndexedMeasures
