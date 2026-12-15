module

public import P.ExistsBoundedAnnihilatorOfAeval_M11961
public import P.ExistsFiniteFiberOffExceptionalSet_M11855

namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.PrimeIndexedMeasures
export _root_.Ari_102.PrimeLocalAnalysis.PrimeIndexedMeasures (GeneralPosition_1 sum_eq_pair_add_sum_erase weighted_pairing_disjoint_support box_cone_of_compatible_pair square_corner_refl extract_coordinates_eq)
export _root_.Ari_102.PrimeLocalAnalysis.PrimeIndexedMeasures (elimination_data_of_compatible_pair)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.PrimeIndexedMeasures
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.FiniteMeasureModels
export _root_.Ari_102.PrimeLocalAnalysis.FiniteMeasureModels (is_iff_ker_eq loc_finite_coordinate_projection)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.FiniteMeasureModels
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
export _root_.Ari_102.PrimeLocalAnalysis (exists_common_orthogonal_point exists_pairing_cone_subset_polar uniformized_polar_family_bound supported_box_cone_and_closed weighted_pairing exists_independent_subset_rank_bound)
export _root_.Ari_102.PrimeLocalAnalysis (factorial_exp_bound_spec weighted_indices_spec finite_projection_uniformization joint_iff_marginals_and_independence)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.PrimeIndexedMeasures
open _root_.Ari_102 _root_.Ari_102.PrimeLocalAnalysis _root_.Ari_102.PrimeLocalAnalysis.PrimeIndexedMeasures
open MetricCone Had_100
variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} {j : ℕ}

theorem two_le_prime_pow_succ (p j : ℕ) [Fact p.Prime] : 2 ≤ p ^ (j + 1) :=
  (Fact.out : p.Prime).two_le.trans (Nat.le_self_pow j.succ_ne_zero p)
theorem siegel_uniformization_linear_combination {R : Type} [CommRing R] [Fintype R] {E₁ E₂ : characteristic_locus → R} (h : siegel_uniformization_1 (exi_114 E₁ E₂))
    {g : Matrix (Fin 2) (Fin 2) R} (hg : IsUnit g) :
    siegel_uniformization_1 (exi_114 (polynomial_expression_bound_map_of_monomials (g 0) ![E₁, E₂]) (polynomial_expression_bound_map_of_monomials (g 1) ![E₁, E₂])) := by
  convert uniform_comp_bijective h (f := fun x => (g.mulVec ![x.1, x.2] 0, g.mulVec ![x.1, x.2] 1))
    (Finite.injective_iff_bijective.1 fun x y e => by
      have := Matrix.mulVec_injective_of_isUnit hg (funext fun i => by
        fin_cases i; exacts [congrArg Prod.fst e, congrArg Prod.snd e])
      exact Prod.ext (congrFun this 0) (congrFun this 1)) using 1
  funext ω
  simp [polynomial_expression_bound_map_of_monomials, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
private theorem ray_zero_one : admissible_ray_of_local_bounds p 0 (1 : ZMod (p ^ (j + 1))) = 1 := by
  haveI : Fact (1 < p ^ (j + 1)) := ⟨two_le_prime_pow_succ p j⟩
  simp [admissible_ray_of_local_bounds, ZMod.val_one]
section AnalyticLocalSection
variable [W.IsDense] (D : CommonMeasureFamily W) {E₁ E₂ : characteristic_locus → ZMod (p ^ (j + 1))}
theorem chart_ratio_unit_and_transition (hp : 3 ≤ p) (h : siegel_uniformization_1 (exi_114 E₁ E₂))
    {g : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (j + 1)))}
    (hg : IsUnit g) {γ γ' : ℕ → ℝ → ℝ≥0} (hγ : ∀ i, measurable_bounded_on_fundamental_interval p (γ i)) (hγ' : ∀ i, measurable_bounded_on_fundamental_interval p (γ' i)) :
    SquareCornerBounds (invariant_form_matrix W (j + 1) E₁ ⊞₂ invariant_form_matrix W (j + 1) E₂)
      (residue_profile_mem D (j + 1) γ (polynomial_expression_bound_map_of_monomials (g 0) ![E₁, E₂]) ⊞₂ residue_profile_mem D (j + 1) γ' (polynomial_expression_bound_map_of_monomials (g 1) ![E₁, E₂]))
      (residue_profile_mem D (j + 1) γ (exi_101 (admissible_ray_of_local_bounds p 0 (g 0 0)) (admissible_ray_of_local_bounds p 0 (g 0 1)) E₁ E₂) ⊞₂
        residue_profile_mem D (j + 1) γ' (exi_101 (admissible_ray_of_local_bounds p 0 (g 1 0)) (admissible_ray_of_local_bounds p 0 (g 1 1)) E₁ E₂)) := by
  obtain ⟨u₀, u₁, -⟩ := uniform_pair_iff.1 (siegel_uniformization_linear_combination h hg)
  have := exists_chart_for_parameter_fiber (D := D) (siegel_uniformization_pair h) g hg ![γ, γ'] (fun α => by fin_cases α <;> assumption)
    (fun α => residue_profile_mem D (j + 1) (![γ, γ'] α) (polynomial_expression_bound_map_of_monomials (g α) ![E₁, E₂]))
    (fun α => by fin_cases α; exacts [(residue_profile_equivariant hγ).eqv.exists_base_coordinates_of_galois_stable_line u₀, (residue_profile_equivariant hγ').eqv.exists_base_coordinates_of_galois_stable_line u₁])
    (fun α => square_corner_refl _ _) hp
  simp [observable_family_value, sum_eq_pair_add_sum_erase] at this
  convert this using 2 <;>
  · unfold residue_profile_mem
    refine finset_sum_character_congr_1 fun i hi => ?_
    rw [digit_comp_linear_combination _ _ _ _ (Finset.mem_range.1 hi)]
    congr 1
    funext ω
    simp [linear_combination_digit, polynomial_expression_bound_map_of_monomials, Fin.sum_univ_two]
theorem valuation_matrix_add (hp : 3 ≤ p) (h : siegel_uniformization_1 (exi_114 E₁ E₂)) : SquareCornerBounds (invariant_form_matrix W (j + 1) E₁ ⊞₂ invariant_form_matrix W (j + 1) E₂)
    (witt_lift_matrix_condition W fun ω => E₁ ω + E₂ ω) (witt_lift_matrix_condition W (exi_101 1 1 E₁ E₂)) := by
  obtain ⟨D⟩ := exists_indep_uniform_split (W := W)
  have d₀ : admissible_ray_of_local_bounds p 0 (0 : ZMod (p ^ (j + 1))) = 0 := by simp [admissible_ray_of_local_bounds]
  have hg : IsUnit (!![1, 1; 1, 0] : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (j + 1)))) := by
    simp [Matrix.isUnit_iff_isUnit_det]
  obtain ⟨u₀, u₁, -⟩ := uniform_pair_iff.1 (siegel_uniformization_linear_combination h hg)
  have v₀ := (uniform_pair_iff.1 (uniformization_affine_change one_ne_zero 1 h)).1
  have v₁ := (uniform_pair_iff.1 (uniformization_affine_change one_ne_zero 0 h)).1
  have := chart_ratio_unit_and_transition D hp h hg (γ := fun _ => 1) (γ' := 0) (fun _ => measurable_bounded_on_fundamental_interval.const 1)
    (fun _ => measurable_bounded_on_fundamental_interval.const 0)
  simp [ray_zero_one, d₀] at this u₀ u₁
  rw [residue_profile_zero D u₁, residue_profile_zero D v₁, box_zero_eq_top, box_zero_eq_top, residue_profile_one u₀, residue_profile_one v₀] at this
  convert this using 2
  funext ω
  simp [polynomial_expression_bound_map_of_monomials, Fin.sum_univ_two]
end AnalyticLocalSection

abbrev prime_power_coordinate_2 (p j l : ℕ) : prime_measure_index := sum_sq_norm_inner_matrix_mul_vec_eq (p ^ (j + 1)) (even_embedding l)
abbrev prime_power_residue_family (p j l : ℕ) : characteristic_locus → ZMod (p ^ (j + 1)) := even_coordinate_form (lie_preservation_equations l : weighted_polynomial_submodule_of_lattice_pairs p j)
def prime_index_block (p j a b : ℕ) : Finset prime_measure_index := {prime_power_coordinate_2 p j a} ∪ {prime_power_coordinate_2 p j b}

omit [Fact p.Prime] in
theorem log_index_eq_iff {a b : ℕ} : prime_power_coordinate_2 p j a = prime_power_coordinate_2 p j b ↔ a = b :=
  ⟨fun e => even_embedding.injective (congrArg Prod.snd e :), fun e => e ▸ rfl⟩
omit [Fact p.Prime] in
theorem even_embedding_generator_bound (l : ℕ) : prime_power_residue_family p j l = exists_geometric_bound_of_generators _ (even_embedding l) := gram_single_eq even_embedding l
theorem reduce_lie_equation (l : ℕ) : reduce_finsupp_mod_prime (lie_preservation_equations l : weighted_polynomial_submodule_of_lattice_pairs p j) = Finsupp.single l 1 := by
  rw [reduce_finsupp_mod_prime, Finsupp.mapRange_single, ray_zero_one]
theorem reduce_lie_equations_ne_zero (l : ℕ) : reduce_finsupp_mod_prime (lie_preservation_equations l : weighted_polynomial_submodule_of_lattice_pairs p j) ≠ 0 := by
  rw [reduce_lie_equation]
  exact Finsupp.single_ne_zero.2 one_ne_zero
theorem prime_power_residues_general_position (l : ℕ) : GeneralPosition_1 {prime_power_coordinate_2 p j l} (prime_power_residue_family p j l) := by
  refine ⟨uniformization_of_reduction_ne_zero (reduce_lie_equations_ne_zero l), ?_⟩
  rw [even_embedding_generator_bound]
  exact factorial_exp_bound_spec (two_le_prime_pow_succ p j) _
theorem general_position_of_ne_1 {a b : ℕ} (h : a ≠ b) : GeneralPosition_1 (prime_index_block p j a b) (exi_114 (prime_power_residue_family p j a) (prime_power_residue_family p j b)) :=
  (prime_power_residues_general_position a).exi_114 (prime_power_residues_general_position b) (Finset.disjoint_singleton.2 fun e => h (log_index_eq_iff.1 e))
omit [Fact p.Prime] in
theorem disjoint_of_pairwise_ne {a b c d : ℕ} (h : a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d) :
    Disjoint (prime_index_block p j a b) (prime_index_block p j c d) := by
  simp [prime_index_block, log_index_eq_iff]
  tauto
structure InvariantOrthogonalityConditions (W : prime_measure_space_2 p) (j d : ℕ) (Ξ h_arg_3910 : W.M.F) : Prop where
  adj_100 : Mri_100.compatible_ring_filtrations Ξ h_arg_3910
  inv : ∀ x : W.M.F, admissible_point x → Mri_100.weighted_witt_matrix_condition Ξ h_arg_3910 x ∧ matrix_family_bilinear_form Ξ x = 0
  two : ∀ a < d, ∀ b < d, a ≠ b → ∀ x y : W.M.F, supported_on_variables (prime_index_block p j a b) x →
    supported_on_variables (prime_index_block p j a b) y →
    weighted_pairing Ξ x y = weighted_pairing (invariant_form_matrix W (j + 1) (prime_power_residue_family p j a) ⊞₂ invariant_form_matrix W (j + 1) (prime_power_residue_family p j b)) x y
  admissible_ray_of_local_bounds : ∀ (D : CommonMeasureFamily W) (γ : ℕ → ℝ → ℝ≥0), (∀ i, measurable_bounded_on_fundamental_interval p (γ i)) → ∀ L, siegel_uniformization_1 L →
    (∀ i < j + 1, observable_relation (admissible_ray_of_local_bounds p i ∘ L) fun ω (α : Fin d) => admissible_ray_of_local_bounds p i (prime_power_residue_family p j α ω)) →
    Mri_100.weighted_witt_matrix_condition Ξ h_arg_3910 (residue_profile_mem D (j + 1) γ L)
  neg : ∀ I ⊆ prime_measure_indices (p ^ (j + 1)) even_embedding d, Mri_100.weighted_witt_matrix_condition Ξ h_arg_3910 (finite_coordinate_element W I)

variable [W.IsDense]
theorem polar_and_bounded_of_uniformization {n : ℕ} {E : characteristic_locus → ZMod (p ^ n)} (hE : siegel_uniformization_1 E) :
    mem_polar_cone_1 (invariant_form_matrix W n E) ∧ bou_100 E (invariant_form_matrix W n E) := by
  obtain ⟨E', -, ind⟩ := exists_independent_subset_rank_bound Unit hE.1
  obtain ⟨B, hB, -⟩ := hE.periodic_relation_of_coefficients ind.symm
  exact (compatible_pair_and_cone_bounds (D := exists_indep_uniform_split.some) hE hB).2.1
theorem exists_invariant_orthogonality_data (W : prime_measure_space_2 p) [W.IsDense] (j d : ℕ) : ∃ Ξ h_arg_3910, InvariantOrthogonalityConditions W j d Ξ h_arg_3910 := by
  classical
  have hq := two_le_prime_pow_succ p j
  haveI : NeZero (p ^ (j + 1)) := ⟨by omega⟩
  have hE : siegel_uniformization_1 fun ω (α : Fin d) => prime_power_residue_family p j α ω := by
    simpa [even_embedding_generator_bound] using uniformization_row_sum hq (Fin.valEmbedding.trans even_embedding)
  obtain ⟨h_arg_3910, adj_100, ⟨h_loc_13316, h_arg_10053⟩, ⟨h_arg_11462, h_arg_3771⟩, -, h_arg_9426⟩ :=
    observable_family_satisfies_evaluation (W := W) hE (by simpa [even_embedding_generator_bound] using weighted_indices_spec even_embedding hq d)
  have integral_matrix_hypotheses_of_growth := fun (y : W.M.F) => exists_common_orthogonal_point (p := y) adj_100 ⟨h_loc_13316, h_arg_10053.parameter_condition_of_loc⟩ ⟨h_arg_11462, h_arg_3771.parameter_condition_of_loc⟩
  obtain ⟨D⟩ := exists_indep_uniform_split (W := W)
  have coordinate_valuation_data : ∀ I, GeneralPosition_1 I (fin_110 I) := fun I => ⟨finite_projection_uniformization I, FiniteMeasureModels.is_iff_ker_eq.2 (ker_finite_coordinate_projection I)⟩
  have trace_ad_mul_ad_eq_dot_product : ∀ I ⊆ prime_measure_indices (p ^ (j + 1)) even_embedding d,
      Mri_100.weighted_witt_matrix_condition (observable_family_value W (j + 1) fun α : Fin d => prime_power_residue_family p j α) h_arg_3910 (witt_lift_matrix_condition W (fin_110 I)) := by
    intro I
    induction I using Finset.induction_on with
    | empty => exact fun _ => (integral_matrix_hypotheses_of_growth _ fun g => bounded_parameter_set_of_loc
        (FiniteMeasureModels.loc_finite_coordinate_projection ∅) g (funext fun _ => funext fun ⟨_, h⟩ => absurd h (by simp))).1
    | insert n I hn ih =>
      intro hI
      obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 (hI (Finset.mem_insert_self _ _))
      have admissible_polynomial_family_estimate := prime_power_residues_general_position (p := p) (j := j) l
      have hd := Finset.disjoint_singleton_left.2 hn
      rw [Finset.insert_eq, show witt_lift_matrix_condition W (fin_110 ({prime_power_coordinate_2 p j l} ∪ I)) = _ from
        (admissible_polynomial_family_estimate.exi_114 (coordinate_valuation_data I) hd).is.top.trans (independent_sum_and_orthogonality (admissible_polynomial_family_estimate.alg_100 (coordinate_valuation_data I) hd)).1]
      exact (box_cone_of_compatible_pair adj_100).box _ (residue_profile_one (D := D) admissible_polynomial_family_estimate.eventually_norm_sub_fderiv_le_second_variable ▸ (box_cone_of_compatible_pair adj_100).prime_power_fiber_scaling_finset_sum
        fun i hi => by
          rw [Finset.mem_range] at hi
          exact h_arg_9426 i hi _ (((D.eqv _ (measurable_bounded_on_fundamental_interval.const 1)).exists_base_coordinates_of_galois_stable_line (admissible_polynomial_family_estimate.eventually_norm_sub_fderiv_le_second_variable.comp (admissible_ray_prime_power hi))).mono
            fun _ _ e => congrFun e ⟨l, Finset.mem_range.1 hl⟩)) _
        (ih fun m hm => hI (Finset.mem_insert_of_mem hm))
  have support_condition : ∀ α : ℕ, supported_on_variables {prime_power_coordinate_2 p j α} (invariant_form_matrix W (j + 1) (prime_power_residue_family p j α)) := fun α =>
    (prime_power_residues_general_position α).supported_on_of_depends_on (polar_and_bounded_of_uniformization (prime_power_residues_general_position α).eventually_norm_sub_fderiv_le_second_variable).2
  refine ⟨_, h_arg_3910, adj_100, fun x hx => (integral_matrix_hypotheses_of_growth x hx).imp_right And.left,
    fun a ha b hb hab x y hx hy => ?_, fun D γ hγ L hL h_loc_10909 => (box_cone_of_compatible_pair adj_100).prime_power_fiber_scaling_finset_sum
      fun i hi => by
        rw [Finset.mem_range] at hi
        exact h_arg_9426 i hi _ (((D.eqv _ (hγ i)).exists_base_coordinates_of_galois_stable_line (hL.comp (admissible_ray_prime_power hi))).mono (h_loc_10909 i hi)),
    fun I hI => ?_⟩
  · obtain ⟨𝒦, flat, mem, preserved_under_nonneg_shift⟩ := exists_pairing_cone_subset_polar (joint_iff_marginals_and_independence.1 hE).2
      (x := fun α : Fin d => invariant_form_matrix W (j + 1) (prime_power_residue_family p j α)) fun α => polar_and_bounded_of_uniformization ((joint_iff_marginals_and_independence.1 hE).1 α)
    have cone : BoxCone 𝒦 := ⟨flat.zero, flat.smul, flat.box⟩
    have := AdditivePairingCone.cone_add_add_swap flat (mem ⟨a, ha⟩) flat.zero (mem ⟨b, hb⟩)
      (cone.prime_power_fiber_scaling_finset_sum (s := (Finset.univ.erase ⟨a, ha⟩).erase ⟨b, hb⟩) fun α _ => mem α)
    rw [box_zero_eq_top, zero_box_add_1] at this
    rw [observable_family_value, ← Finset.insert_erase (Finset.mem_univ (⟨a, ha⟩ : Fin d)), ← Finset.insert_erase
      (Finset.mem_erase.2 ⟨fun e => hab (congrArg Fin.val e).symm,
        Finset.mem_univ (⟨b, hb⟩ : Fin d)⟩),
      uniformized_polar_family_bound flat (by simp [Fin.ext_iff, hab]) fun i _ => mem i,
      uniformized_polar_family_bound flat (by simp) fun i _ => mem i]
    refine (congrArg (weighted_pairing · x y) this).trans (weighted_pairing_disjoint_support
      (J := ((Finset.univ.erase ⟨a, ha⟩).erase ⟨b, hb⟩).image fun α : Fin d => prime_power_coordinate_2 p j (α : ℕ)) ?_
      (preserved_under_nonneg_shift _ (cone.prime_power_fiber_scaling_finset_sum fun α _ => mem α)) ((supported_box_cone_and_closed _).1.prime_power_fiber_scaling_finset_sum fun α hα =>
        (support_condition α).mono (Finset.singleton_subset_iff.2 (Finset.mem_image_of_mem _ hα)))
      ((supported_box_cone_and_closed _).1.box _ ((support_condition a).mono Finset.subset_union_left) _
        ((support_condition b).mono Finset.subset_union_right)) hx hy)
    simp only [Finset.disjoint_left, Finset.mem_image, Finset.mem_erase, prime_index_block, Finset.mem_union,
      Finset.mem_singleton]
    rintro _ ⟨α, ⟨h₁, h₂, -⟩, rfl⟩ (e | e)
    exacts [h₂ (Fin.ext (log_index_eq_iff.1 e)), h₁ (Fin.ext (log_index_eq_iff.1 e))]
  ·
    rw [(coordinate_valuation_data (prime_measure_indices (p ^ (j + 1)) even_embedding d \ I)).finite_coordinate_union_eq Finset.disjoint_sdiff,
      Finset.union_sdiff_of_subset hI]
    refine (box_cone_of_compatible_pair adj_100).box _ (trace_ad_mul_ad_eq_dot_product _ Finset.sdiff_subset) _ ?_
    have top := (adj_100.filtration_split_iff _).1 (trace_ad_mul_ad_eq_dot_product _ subset_rfl)
    have p₁ := elimination_data_of_compatible_pair (FilteredNilpotentGenerators.adj_100 _) (FilteredNilpotentGenerators.weighted_condition_of_power_series (W := W) h_arg_10053)
    have p₂ := elimination_data_of_compatible_pair (FilteredNilpotentGenerators.adj_100 _) (FilteredNilpotentGenerators.weighted_condition_of_power_series (W := W) h_arg_3771)
    simp only [MetricCone.HomogeneousEliminationData, extract_coordinates_eq,
      show ∀ I, (FilteredNilpotentGenerators.extract_weighted_indices I).top W = witt_lift_matrix_condition W (fin_110 I) from fun _ => rfl] at p₁ p₂
    rw [Set.mem_setOf_eq, adj_100.filtration_split_iff, matrix_family_pairing_comm (finite_coordinate_element W _), matrix_family_pairing_comm (finite_coordinate_element W _)]
    rw [matrix_family_pairing_comm (witt_lift_matrix_condition W _), matrix_family_pairing_comm (witt_lift_matrix_condition W _)] at top
    linarith
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.PrimeIndexedMeasures
