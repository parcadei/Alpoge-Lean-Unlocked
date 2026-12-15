module
public import P.PairingOfLeFg_M95491
public import P.AdjointRelationOfTraceSqEq_M12741
import P.LieEquationsUniformization_M95453
import P.DistLeOfRareResidueError_M99724

@[expose] public section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.Pri_101
open MetricCone PrimeLocalAnalysis
variable {p m : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} {D : CommonMeasureFamily W}

structure AffineRelationSystem (p : ℕ) [Fact p.Prime] (γ : ℝ → ℝ≥0) (lam : ℝ≥0) : Prop where
  pf : InseparableResidueComparison p γ
  le : ∀ μ, γ μ ≤ lam
  pos : 0 < pri_101 p γ γ

namespace DerivationEmbeddingInvariance
variable (S : DerivationEmbeddingInvariance D) (γ : ℝ → ℝ≥0) (lam : ℝ≥0) (ι : ℕ ↪ ℕ)

def prime_model_element (m d : ℕ) : W.M.F :=
  prime_power_fiber_scaling_finset_sum (Finset.range d) (fun l => S.co γ lam (m + 1) (exists_valuation_comparison_family ι (lie_preservation_equations l : weighted_polynomial_submodule_of_lattice_pairs p m))) ⊞₂
    lam • finite_coordinate_element W (prime_measure_indices (p ^ (m + 1)) ι d)

open Classical in
def blo_106 (N : WeightedIrreducibilityBounds p m) : W.M.F :=
  if N.FG then S.irreducibility_scalar γ ι N else
    if h : ∃ d, ∀ l, d ≤ l → lie_preservation_equations l ∈ N then S.irreducibility_scalar γ ι (N ⊓ low p m h.choose) ⊞₂ S.prime_model_element γ lam ι m h.choose else 0

variable {γ lam ι} {N C : WeightedIrreducibilityBounds p m} {d : ℕ}
theorem submodule_constructions_eq_of_fg (h : N.FG) : S.blo_106 γ lam ι N = S.irreducibility_scalar γ ι N := ite_eq_left h

variable [W.IsDense] (ok : AffineRelationSystem p γ lam)
include ok

open PrimeMeasureTheory_1 PrimeMass_5

omit ok in
private theorem sum_mem_polar_cone (hγ : InseparableResidueComparison p γ) (m d : ℕ) :
    mem_polar_cone_1 (prime_power_fiber_scaling_finset_sum (Finset.range d) fun l => S.co γ lam (m + 1) (exists_valuation_comparison_family ι (lie_preservation_equations l : weighted_polynomial_submodule_of_lattice_pairs p m))) ∧
      bou_100 (fin_110 (prime_measure_indices (p ^ (m + 1)) ι d)) (prime_power_fiber_scaling_finset_sum (Finset.range d) fun l => S.co γ lam (m + 1) (exists_valuation_comparison_family ι (lie_preservation_equations l : weighted_polynomial_submodule_of_lattice_pairs p m))) :=
  bounded_partial_sums (fun l => rat_linear_map_mem_lie_subalgebra S hγ (lie_equations_uniformization l) lam) d

private theorem prime_model_support (m d : ℕ) : Mri_100.compatible_ring_filtrations (S.irreducibility_scalar γ ι (low p m d)) (S.prime_model_element γ lam ι m d) ∧
    mem_polar_cone_1 (S.prime_model_element γ lam ι m d) ∧ supported_on_variables (prime_measure_indices (p ^ (m + 1)) ι d) (S.prime_model_element γ lam ι m d) ∧
    ∀ u, supported_on_variables (prime_measure_indices (p ^ (m + 1)) ι d) u → lam * matrix_family_bilinear_form u (witt_lift_matrix_condition W (fin_110 (prime_measure_indices (p ^ (m + 1)) ι d))) ≤
      matrix_family_bilinear_form u (S.irreducibility_scalar γ ι (low p m d)) +
        matrix_family_bilinear_form u (prime_power_fiber_scaling_finset_sum (Finset.range d) fun l => S.co γ lam (m + 1) (exists_valuation_comparison_family ι (lie_preservation_equations l : weighted_polynomial_submodule_of_lattice_pairs p m))) →
      Mri_100.weighted_witt_matrix_condition (S.irreducibility_scalar γ ι (low p m d)) (S.prime_model_element γ lam ι m d) u := by
  obtain ⟨cN, cF⟩ := S.sum_mem_polar_cone (lam := lam) (ι := ι) ok.pf m d
  have := polar_cone_membership_pair (B := .extract_weighted_indices (prime_measure_indices (p ^ (m + 1)) ι d)) ⟨cN, evaluation_iff_supported_on_variables.2 (cF.supported_on_of_depends_on (finite_coordinate_projection_depends_on _))⟩
    (evaluation_iff_supported_on_variables.2 (scalar_supported_of_le_low S ok.pf le_rfl)) (evaluation_matrix_condition_of_weight_le S ok.pf ok.le d)
  simpa only [prime_model_element, extracted_element_eq_coordinate, evaluation_iff_supported_on_variables, top_eq_projection_matrix] using this

theorem low_degree_compatible_and_mem_polar (m d : ℕ) : Mri_100.compatible_ring_filtrations (S.irreducibility_scalar γ ι (low p m d)) (S.prime_model_element γ lam ι m d) ∧ mem_polar_cone_1 (S.prime_model_element γ lam ι m d) ∧
    supported_on_variables (prime_measure_indices (p ^ (m + 1)) ι d) (S.prime_model_element γ lam ι m d) :=
  (S.prime_model_support ok m d).imp_right fun h => h.imp_right And.left

theorem low_submodule_compatibility (h : N ≤ low p m d) :
    Mri_100.weighted_witt_matrix_condition (S.irreducibility_scalar γ ι (low p m d)) (S.prime_model_element γ lam ι m d) (S.irreducibility_scalar γ ι N) := by
  refine (S.prime_model_support ok m d).2.2.2 _ (scalar_supported_of_le_low S ok.pf h) ?_
  rw [matrix_family_pairing_comm, S.irreducible_weight_eq ok.pf h, S.irreducibility_pairing_low ok.pf ok.pf h, ← mul_assoc, ← profile_pairing_smul_sub_1 ok.pf ok.le, add_mul]
  exact add_le_add_right (coefficient_sum_identity S ok.pf h) _

private theorem growth_sum_bound (h : lie_preservation_equations d ∈ C) : S.irreducibility_scalar γ ι (C ⊓ low p m (d + 1)) ⊞₂ S.prime_model_element γ lam ι m (d + 1) =
    S.irreducibility_scalar γ ι (C ⊓ low p m d) ⊞₂ S.prime_model_element γ lam ι m d := by
  have h_loc_17109 := admissible_polar_pair S ok.pf ok.le (lie_equations_uniformization (ι := ι) (m := m) d)
  have f₁ := bounded_coordinate_projection (ι := ι) S ok.pf (inf_le_right : C ⊓ low p m d ≤ _)
  have f₂ := (S.sum_mem_polar_cone (lam := lam) (ι := ι) ok.pf m d).2
  have h_loc_3098 := scalar_supported_of_le_low (ι := ι) S ok.pf (inf_le_right : C ⊓ low p m (d + 1) ≤ _)
  have h_loc_11235 := (S.sum_mem_polar_cone (lam := lam) (ι := ι) ok.pf m (d + 1)).2.supported_on_of_depends_on (finite_coordinate_projection_depends_on _)
  have flat : finite_family_measure_condition (insert d (Finset.range d)) fun l => S.co γ lam (m + 1) (exists_valuation_comparison_family ι (lie_preservation_equations l : weighted_polynomial_submodule_of_lattice_pairs p m)) :=
    polar_family_of_bounded_parameters (Z := fun l => exists_valuation_comparison_family ι (lie_preservation_equations l : weighted_polynomial_submodule_of_lattice_pairs p m)) (joint_observable_family _) fun l _ => rat_linear_map_mem_lie_subalgebra S ok.pf (lie_equations_uniformization l) lam
  have h_loc_22367 := (((box_cone_and_is_closed_of_bounded_parameters _).1.box _ f₁ _ f₂).supported_on_of_depends_on (finite_coordinate_projection_depends_on _)).mono
    ((prime_measure_indices_succ _ d).ge.trans' Finset.subset_union_left)
  have h_loc_22934 := ((supported_box_cone_and_closed _).1.smul lam _ ((bounded_parameter_set_of_loc (W := W) ⟨_, finite_coordinate_projection_depends_on _⟩).supported_on_of_depends_on (finite_coordinate_projection_depends_on _))).mono
    ((prime_measure_indices_succ (ι := ι) (p ^ (m + 1)) d).ge.trans' Finset.subset_union_right)
  rw [prime_model_element, prime_model_element, coordinate_smul_add_assoc h_loc_3098 h_loc_11235, coordinate_smul_add_assoc (f₁.supported_on_of_depends_on (finite_coordinate_projection_depends_on _)) (f₂.supported_on_of_depends_on (finite_coordinate_projection_depends_on _)),
    inf_low_succ h, irreducible_decomposition S ok.pf inf_le_right, Finset.range_add_one, flat.insert_least_update Finset.notMem_range_self,
    (polar_cone_of_indep (independent_coordinate_projection d) h_loc_17109.preserved_under_nonneg_shift h_loc_17109.mem_polar_cone h_loc_17109.box h_loc_17109.fix h_loc_17109.fix' f₁ f₂).2.2,
    S.add_complement_eq_smul ok.pf ok.le (lie_equations_uniformization d), prime_power_projection_condition, binary_sum_comm (lam • witt_lift_matrix_condition W _), ← coordinate_smul_add_assoc h_loc_22367 h_loc_22934, ← smul_metric_cone_box,
    prime_measure_indices_succ, ← finite_coordinate_union_eq (disjoint_prime_embedded_indices _ d)]

private theorem prime_model_change_cutoff (h : ∀ l, d ≤ l → lie_preservation_equations l ∈ C) {d' : ℕ} (hd : d ≤ d') :
    S.irreducibility_scalar γ ι (C ⊓ low p m d') ⊞₂ S.prime_model_element γ lam ι m d' = S.irreducibility_scalar γ ι (C ⊓ low p m d) ⊞₂ S.prime_model_element γ lam ι m d := by
  induction d', hd using Nat.le_induction with
  | base => rfl
  | succ d' hd ih => rw [S.growth_sum_bound ok (h d' hd), ih]

theorem decompose_at_filtration_cut (h : ∀ l, d ≤ l → lie_preservation_equations l ∈ C) :
    S.blo_106 γ lam ι C = S.irreducibility_scalar γ ι (C ⊓ low p m d) ⊞₂ S.prime_model_element γ lam ι m d := by
  have ex : ∃ d, ∀ l, d ≤ l → lie_preservation_equations l ∈ C := ⟨d, h⟩
  rw [blo_106, ite_eq_right (FiniteIndexStabilizerSubgroup.not_fg_of_finite_index_stabilizer (eventually_atTop.2 ex)), dite_eq_left ex,
    ← S.prime_model_change_cutoff ok ex.choose_spec (le_max_left _ d), S.prime_model_change_cutoff ok h (le_max_right _ d)]

theorem witt_lift_supported_on_prime_indices (h : weighted_bound_condition N) :
    mem_polar_cone_1 (S.blo_106 γ lam ι N) ∧ ∃ d, supported_on_variables (prime_measure_indices (p ^ (m + 1)) ι d) (S.blo_106 γ lam ι N) := by
  rcases h with h | h
  · obtain ⟨d, hd⟩ := fg_iff_le_low.1 h
    rw [S.submodule_constructions_eq_of_fg h]
    exact ⟨(S.prime_profile_mem_and_norm_sq ok.pf h).1, d, scalar_supported_of_le_low S ok.pf hd⟩
  · obtain ⟨d, hd⟩ := eventually_atTop.1 h
    obtain ⟨adj_100, preserved_under_nonneg_shift, on⟩ := S.low_degree_compatible_and_mem_polar (ι := ι) ok m d
    rw [S.decompose_at_filtration_cut ok hd]
    refine ⟨?_, d, (supported_box_cone_and_closed _).1.box _ (scalar_supported_of_le_low S ok.pf inf_le_right) _ on⟩
    simpa using (polar_cone_add_smul_pair adj_100 ⟨(S.prime_profile_mem_and_norm_sq ok.pf (low_fg d)).1, _, scalar_supported_of_le_low S ok.pf le_rfl⟩ ⟨preserved_under_nonneg_shift, _, on⟩
      (S.prime_profile_mem_and_norm_sq ok.pf (fg_of_le_1 (low_fg d) inf_le_right)).1 (S.low_submodule_compatibility ok inf_le_right) 1).2

private theorem low_term_cancel (m d : ℕ) : S.prime_model_element γ lam ι m d ⊞₂ S.irreducibility_scalar γ ι (low p m d) = 0 := (S.low_degree_compatible_and_mem_polar ok m d).1.symm

private theorem irreducibility_scalar_comparison (h : N ≤ low p m d) :
    MetricCone.HomogeneousEliminationData (S.prime_model_element γ lam ι m d) (S.irreducibility_scalar γ ι (low p m d)) (S.irreducibility_scalar γ ι N) :=
  ((S.low_degree_compatible_and_mem_polar ok m d).1.weighted_condition_iff_elimination.1 (S.low_submodule_compatibility ok h)).symm

private theorem pairing_scalar_prime_model (h : N ≤ low p m d) : matrix_family_bilinear_form (S.irreducibility_scalar γ ι N) (S.prime_model_element γ lam ι m d) = -(pri_101 p γ γ * weighted_pair_bound N ⊥) := by
  rw [← S.irreducibility_pairing_low ok.pf ok.pf h]
  exact eq_neg_of_add_eq_zero_left (S.irreducibility_scalar_comparison ok h)

omit ok [W.IsDense] in
private theorem exists_stabilizer_cutoff (hN : N.FG) (hC : FiniteIndexStabilizerSubgroup C) : ∃ d, N ≤ low p m d ∧ ∀ l, d ≤ l → lie_preservation_equations l ∈ C := by
  obtain ⟨d, hd⟩ := fg_iff_le_low.1 hN
  obtain ⟨d', hd'⟩ := eventually_atTop.1 hC
  exact ⟨max d d', hd.trans (polynomial_subspace_condition_mono (le_max_left _ _)), fun l hl => hd' l (le_of_max_le_right hl)⟩

omit ok [Fact p.Prime] [W.IsDense] in
private theorem exists_common_stabilizer_cutoff {C' : WeightedIrreducibilityBounds p m} (hC : FiniteIndexStabilizerSubgroup C) (hC' : FiniteIndexStabilizerSubgroup C') :
    ∃ d, (∀ l, d ≤ l → lie_preservation_equations l ∈ C) ∧ ∀ l, d ≤ l → lie_preservation_equations l ∈ C' :=
  (eventually_atTop.1 (hC.and hC')).imp fun _ hd => ⟨fun l hl => (hd l hl).1, fun l hl => (hd l hl).2⟩

private theorem block_witt_lift_modular (hN : N.FG) (hC : FiniteIndexStabilizerSubgroup C) :
    S.blo_106 γ lam ι N ⊞₂ S.blo_106 γ lam ι C = S.blo_106 γ lam ι (N ⊔ C) ⊞₂ S.blo_106 γ lam ι (N ⊓ C) := by
  obtain ⟨d, hd, nonproportional_of_distinct_unit_residues⟩ := exists_stabilizer_cutoff hN hC
  have inf : N ⊓ (C ⊓ low p m d) = N ⊓ C := by rw [← inf_assoc, inf_eq_left.2 (inf_le_left.trans hd)]
  have sup : N ⊔ C ⊓ low p m d ≤ low p m d := sup_le hd inf_le_right
  rw [S.submodule_constructions_eq_of_fg hN, S.submodule_constructions_eq_of_fg (fg_of_le_1 hN inf_le_left), S.decompose_at_filtration_cut ok nonproportional_of_distinct_unit_residues,
    S.decompose_at_filtration_cut ok fun l hl => Submodule.mem_sup_right (nonproportional_of_distinct_unit_residues l hl), sup_inf_assoc_of_le _ hd,
    ← MetricCone.HomogeneousEliminationData.indep_pair_reassoc (S.low_term_cancel ok m d) (S.irreducibility_scalar_comparison ok hd) (S.irreducibility_scalar_comparison ok inf_le_right),
    S.scalar_join_meet_identity ok.pf hN (fg_of_le_1 (low_fg d) inf_le_right), inf, binary_sum_comm (S.irreducibility_scalar γ ι (N ⊔ _)),
    MetricCone.HomogeneousEliminationData.indep_pair_reassoc (S.low_term_cancel ok m d) (S.irreducibility_scalar_comparison ok (inf_le_left.trans hd)) (S.irreducibility_scalar_comparison ok sup), binary_sum_comm]

private theorem block_weight_join_meet {C' : WeightedIrreducibilityBounds p m} (hC : FiniteIndexStabilizerSubgroup C) (hC' : FiniteIndexStabilizerSubgroup C') :
    S.blo_106 γ lam ι C ⊞₂ S.blo_106 γ lam ι C' = S.blo_106 γ lam ι (C ⊔ C') ⊞₂ S.blo_106 γ lam ι (C ⊓ C') := by
  obtain ⟨d, nonproportional_of_distinct_unit_residues, h_mem_2207⟩ := exists_common_stabilizer_cutoff hC hC'
  have adj_100 := S.low_term_cancel (ι := ι) ok m d
  have two : ∀ {A A' : WeightedIrreducibilityBounds p m}, A ≤ low p m d → A' ≤ low p m d →
      (S.irreducibility_scalar γ ι A ⊞₂ S.prime_model_element γ lam ι m d) ⊞₂ (S.irreducibility_scalar γ ι A' ⊞₂ S.prime_model_element γ lam ι m d) =
        (S.irreducibility_scalar γ ι A ⊞₂ S.irreducibility_scalar γ ι A') ⊞₂ (S.prime_model_element γ lam ι m d ⊞₂ S.prime_model_element γ lam ι m d) := fun hA hA' =>
    (FiniteWeights_1.pair_add_interchange adj_100 adj_100 (S.irreducibility_scalar_comparison ok hA) (S.irreducibility_scalar_comparison ok hA') (S.irreducibility_scalar_comparison ok hA) (S.irreducibility_scalar_comparison ok hA')
      (elimination_data_of_sum_eq_zero adj_100)).symm
  rw [S.decompose_at_filtration_cut ok nonproportional_of_distinct_unit_residues, S.decompose_at_filtration_cut ok h_mem_2207, S.decompose_at_filtration_cut ok fun l hl => Submodule.mem_sup_left (nonproportional_of_distinct_unit_residues l hl),
    S.decompose_at_filtration_cut ok fun l hl => Submodule.mem_inf.2 ⟨nonproportional_of_distinct_unit_residues l hl, h_mem_2207 l hl⟩, two inf_le_right inf_le_right,
    two inf_le_right inf_le_right, sup_inf_low_eq nonproportional_of_distinct_unit_residues h_mem_2207, inf_inf_distrib_right,
    S.scalar_join_meet_identity ok.pf (fg_of_le_1 (low_fg d) inf_le_right) (fg_of_le_1 (low_fg d) inf_le_right)]

private theorem bilinear_form_prime_submodules (hN : N.FG) (hC : FiniteIndexStabilizerSubgroup C) :
    matrix_family_bilinear_form (S.blo_106 γ lam ι N) (S.blo_106 γ lam ι C) = -(pri_101 p γ γ * weighted_pair_bound N C) := by
  obtain ⟨d, hd, nonproportional_of_distinct_unit_residues⟩ := exists_stabilizer_cutoff hN hC
  rw [S.submodule_constructions_eq_of_fg hN, S.decompose_at_filtration_cut ok nonproportional_of_distinct_unit_residues,
    MetricCone.HomogeneousEliminationData.pairing_box_add_of_opposite (S.low_term_cancel ok m d) (S.irreducibility_scalar_comparison ok inf_le_right) (S.irreducibility_scalar_comparison ok hd), S.pairing_scalar_prime_model ok hd,
    S.pairing_scalars_eq_weight_inf ok.pf hN (fg_of_le_1 (low_fg d) inf_le_right), weighted_pair_bound_eq_sub hN C, ← inf_assoc,
    inf_eq_left.2 (inf_le_left.trans hd)]
  ring

private theorem bilinear_form_eq_profile_mul_join {C' : WeightedIrreducibilityBounds p m} (hC : FiniteIndexStabilizerSubgroup C) (hC' : FiniteIndexStabilizerSubgroup C') :
    matrix_family_bilinear_form (S.blo_106 γ lam ι C) (S.blo_106 γ lam ι C') = pri_101 p γ γ * weighted_pair_bound ⊤ (C ⊔ C') := by
  obtain ⟨d, nonproportional_of_distinct_unit_residues, h_mem_2207⟩ := exists_common_stabilizer_cutoff hC hC'
  have adj_100 := S.low_term_cancel (ι := ι) ok m d
  have fg : ∀ A : WeightedIrreducibilityBounds p m, (A ⊓ low p m d).FG := fun _ => fg_of_le_1 (low_fg d) inf_le_right
  have par : ∀ A : WeightedIrreducibilityBounds p m, MetricCone.HomogeneousEliminationData (S.prime_model_element γ lam ι m d) (S.irreducibility_scalar γ ι (low p m d)) (S.irreducibility_scalar γ ι (A ⊓ low p m d)) :=
    fun _ => S.irreducibility_scalar_comparison ok inf_le_right
  have self : matrix_family_bilinear_form (S.prime_model_element γ lam ι m d) (S.prime_model_element γ lam ι m d) = pri_101 p γ γ * weighted_pair_bound (low p m d) ⊥ := by
    rw [eq_neg_of_add_eq_zero_left (elimination_data_of_sum_eq_zero adj_100), matrix_family_pairing_comm, S.pairing_scalar_prime_model ok le_rfl, neg_neg]
  rw [S.decompose_at_filtration_cut ok nonproportional_of_distinct_unit_residues, S.decompose_at_filtration_cut ok h_mem_2207, MetricCone.HomogeneousEliminationData.pairing_box_add_of_opposite adj_100 (par C') ((par C).box adj_100 (elimination_data_of_sum_eq_zero adj_100)),
    matrix_family_pairing_comm, matrix_family_pairing_comm (_ ⊞₂ _), MetricCone.HomogeneousEliminationData.pairing_box_add_of_opposite adj_100 (par C) (par C'), MetricCone.HomogeneousEliminationData.pairing_box_add_of_opposite adj_100 (par C) (elimination_data_of_sum_eq_zero adj_100),
    self, matrix_family_pairing_comm (S.prime_model_element γ lam ι m d), S.pairing_scalar_prime_model ok inf_le_right, S.pairing_scalar_prime_model ok inf_le_right,
    S.pairing_scalars_eq_weight_inf ok.pf (fg C') (fg C), weight_top_eq_sub fun l hl => Submodule.mem_sup_left (nonproportional_of_distinct_unit_residues l hl), sup_inf_low_eq nonproportional_of_distinct_unit_residues h_mem_2207,
    inf_comm (C' ⊓ _), eq_sub_of_add_eq (sup_inf_bound_eq_sum (fg C) (fg C'))]
  ring

theorem normalized_weight_of_witt_lift : NormalizedWeightHypotheses m (pri_101 p γ γ) (S.blo_106 γ lam ι) where
  mass := W.mass
  pos := ok.pos
  bot := (S.submodule_constructions_eq_of_fg Submodule.fg_bot).trans (S.irreducibility_scalar_bot ok.pf)
  top := by
    rw [S.decompose_at_filtration_cut ok (d := 0) fun _ _ => Submodule.mem_top, top_inf_eq]
    exact (S.low_degree_compatible_and_mem_polar ok m 0).1
  mod N N' hN hN' := by
    rcases hN with hN | hN <;> rcases hN' with hN' | hN'
    · rw [S.submodule_constructions_eq_of_fg hN, S.submodule_constructions_eq_of_fg hN', S.submodule_constructions_eq_of_fg (hN.sup hN'), S.submodule_constructions_eq_of_fg (fg_of_le_1 hN inf_le_left), S.scalar_join_meet_identity ok.pf hN hN']
    · exact S.block_witt_lift_modular ok hN hN'
    · rw [binary_sum_comm, sup_comm, inf_comm, S.block_witt_lift_modular ok hN' hN]
    · exact S.block_weight_join_meet ok hN hN'
  pairing_eq_scaled_inf N N' hN hN' := by rw [S.submodule_constructions_eq_of_fg hN, S.submodule_constructions_eq_of_fg hN', S.pairing_scalars_eq_weight_inf ok.pf hN hN']
  bilinear_form_prime_submodules N C hN hC := S.bilinear_form_prime_submodules ok hN hC
  bilinear_form_eq_profile_mul_join C C' hC hC' := S.bilinear_form_eq_profile_mul_join ok hC hC'

end DerivationEmbeddingInvariance
end Ari_102.Pri_101
