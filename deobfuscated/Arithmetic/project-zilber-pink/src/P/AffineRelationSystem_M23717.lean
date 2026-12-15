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
    if h : ∃ d, ∀ l, d ≤ l → lie_preservation_equations l ∈ N then
      S.irreducibility_scalar γ ι (N ⊓ low p m h.choose) ⊞₂ S.prime_model_element γ lam ι m h.choose else 0

variable {γ lam ι} {N C : WeightedIrreducibilityBounds p m} {d : ℕ}

theorem submodule_constructions_eq_of_fg (h : N.FG) : S.blo_106 γ lam ι N = S.irreducibility_scalar γ ι N := by
  simp [blo_106, h]

variable [W.IsDense] (ok : AffineRelationSystem p γ lam)
include ok

open PrimeMeasureTheory_1 PrimeMass_5

private theorem prime_model_support (m d : ℕ) : Mri_100.compatible_ring_filtrations (S.irreducibility_scalar γ ι (low p m d)) (S.prime_model_element γ lam ι m d) ∧
    mem_polar_cone_1 (S.prime_model_element γ lam ι m d) ∧ supported_on_variables (prime_measure_indices (p ^ (m + 1)) ι d) (S.prime_model_element γ lam ι m d) ∧
    ∀ u, supported_on_variables (prime_measure_indices (p ^ (m + 1)) ι d) u → lam * matrix_family_bilinear_form u (witt_lift_matrix_condition W (fin_110 (prime_measure_indices (p ^ (m + 1)) ι d))) ≤
      matrix_family_bilinear_form u (S.irreducibility_scalar γ ι (low p m d)) +
        matrix_family_bilinear_form u (prime_power_fiber_scaling_finset_sum (Finset.range d) fun l => S.co γ lam (m + 1) (exists_valuation_comparison_family ι (lie_preservation_equations l : weighted_polynomial_submodule_of_lattice_pairs p m))) →
      Mri_100.weighted_witt_matrix_condition (S.irreducibility_scalar γ ι (low p m d)) (S.prime_model_element γ lam ι m d) u := by
  obtain ⟨hN, hF⟩ := bounded_partial_sums (fun l => rat_linear_map_mem_lie_subalgebra S ok.pf (lie_equations_uniformization (ι := ι) (m := m) l) lam) d
  have c := polar_cone_membership_pair (B := FilteredNilpotentGenerators.extract_weighted_indices (prime_measure_indices (p ^ (m + 1)) ι d))
    ⟨hN, evaluation_iff_supported_on_variables.2 (hF.supported_on_of_depends_on (finite_coordinate_projection_depends_on _))⟩ (evaluation_iff_supported_on_variables.2 (scalar_supported_of_le_low S ok.pf le_rfl))
    (evaluation_matrix_condition_of_weight_le S ok.pf ok.le d)
  simp only [evaluation_iff_supported_on_variables, extracted_element_eq_coordinate] at c
  exact c

theorem low_degree_compatible_and_mem_polar (m d : ℕ) : Mri_100.compatible_ring_filtrations (S.irreducibility_scalar γ ι (low p m d)) (S.prime_model_element γ lam ι m d) ∧
    mem_polar_cone_1 (S.prime_model_element γ lam ι m d) ∧ supported_on_variables (prime_measure_indices (p ^ (m + 1)) ι d) (S.prime_model_element γ lam ι m d) :=
  let ⟨o, n, l, _⟩ := S.prime_model_support ok m d
  ⟨o, n, l⟩

theorem low_submodule_compatibility (h : N ≤ low p m d) :
    Mri_100.weighted_witt_matrix_condition (S.irreducibility_scalar γ ι (low p m d)) (S.prime_model_element γ lam ι m d) (S.irreducibility_scalar γ ι N) := by
  refine (S.prime_model_support ok m d).2.2.2 _ (scalar_supported_of_le_low S ok.pf h) ?_
  have e := profile_pairing_smul_sub_1 ok.pf ok.le
  have hc := coefficient_sum_identity S ok.pf (lam := lam) (ι := ι) h
  rw [matrix_family_pairing_comm, irreducible_weight_eq S ok.pf h, pairing_scalars_eq_weight_inf S ok.pf (fg_of_le_1 (low_fg d) h) (low_fg d),
    inf_eq_left.2 h]
  linarith [congrArg (· * weighted_pair_bound N ⊥) e]

private theorem growth_sum_bound (h : lie_preservation_equations d ∈ C) :
    S.irreducibility_scalar γ ι (C ⊓ low p m (d + 1)) ⊞₂ S.prime_model_element γ lam ι m (d + 1) =
      S.irreducibility_scalar γ ι (C ⊓ low p m d) ⊞₂ S.prime_model_element γ lam ι m d := by
  have hγ := ok.pf
  have e := prime_measure_indices_succ (ι := ι) (p ^ (m + 1)) d
  have sub : prime_measure_indices (p ^ (m + 1)) ι d ⊆ prime_measure_indices (p ^ (m + 1)) ι (d + 1) := e ▸ Finset.subset_union_left
  have h_loc_6510 : supported_on_variables (prime_measure_indices (p ^ (m + 1)) ι (d + 1)) (witt_lift_matrix_condition W (fin_110 (embedded_prime_indices (p ^ (m + 1)) ι {d}))) :=
    (evaluation_iff_supported_on_variables.1 (FilteredNilpotentGenerators.power_series_evaluation_conditions (FilteredNilpotentGenerators.extract_weighted_indices _)).1).mono (e ▸ Finset.subset_union_right)
  have h_loc_18455 := scalar_supported_of_le_low S hγ (ι := ι) (inf_le_right : C ⊓ low p m d ≤ _)
  have valuation_det_le_of_span := bounded_partial_sums (fun l => rat_linear_map_mem_lie_subalgebra S hγ (lie_equations_uniformization (ι := ι) (m := m) l) lam)
  have h_loc_17459 := (valuation_det_le_of_span d).2.supported_on_of_depends_on (finite_coordinate_projection_depends_on _)
  unfold prime_model_element
  rw [coordinate_smul_add_assoc (scalar_supported_of_le_low S hγ inf_le_right) ((valuation_det_le_of_span (d + 1)).2.supported_on_of_depends_on
      (finite_coordinate_projection_depends_on _)), coordinate_smul_add_assoc h_loc_18455 h_loc_17459, finite_coordinate_union_eq (disjoint_prime_embedded_indices _ d), ← prime_measure_indices_succ,
    smul_metric_cone_box, coordinate_smul_add_assoc (((supported_box_cone_and_closed _).1.box _ (h_loc_18455.mono sub) _ (h_loc_17459.mono sub)))
      ((supported_box_cone_and_closed _).1.smul _ _ h_loc_6510)]
  congr 1
  have du := admissible_polar_pair S hγ ok.le (lie_equations_uniformization (ι := ι) (m := m) d)
  obtain ⟨𝒦, hK, mem⟩ := polar_family_of_bounded_parameters (s := Finset.range (d + 1))
    (Z := fun l => exists_valuation_comparison_family ι (lie_preservation_equations l : weighted_polynomial_submodule_of_lattice_pairs p m)) (joint_observable_family _) fun l _ => rat_linear_map_mem_lie_subalgebra S hγ (lie_equations_uniformization l) lam
  rw [inf_low_succ h, irreducible_decomposition S hγ inf_le_right, Finset.range_add_one,
    uniformized_polar_family_bound hK Finset.notMem_range_self (Finset.range_add_one ▸ mem),
    (polar_cone_of_indep (independent_coordinate_projection d) du.preserved_under_nonneg_shift du.mem_polar_cone du.box du.fix du.fix' (bounded_coordinate_projection S hγ inf_le_right)
      (valuation_det_le_of_span d).2).2.2,
    S.add_complement_eq_smul hγ ok.le (lie_equations_uniformization d), prime_power_projection_condition, binary_sum_comm]

private theorem prime_model_change_cutoff (h : ∀ l, d ≤ l → lie_preservation_equations l ∈ C) {d' : ℕ} (hd : d ≤ d') :
    S.irreducibility_scalar γ ι (C ⊓ low p m d') ⊞₂ S.prime_model_element γ lam ι m d' =
      S.irreducibility_scalar γ ι (C ⊓ low p m d) ⊞₂ S.prime_model_element γ lam ι m d := by
  induction d', hd using Nat.le_induction with
  | base => rfl
  | succ k hk ih => exact (S.growth_sum_bound ok (h k hk)).trans ih

theorem decompose_at_filtration_cut (h : ∀ l, d ≤ l → lie_preservation_equations l ∈ C) :
    S.blo_106 γ lam ι C = S.irreducibility_scalar γ ι (C ⊓ low p m d) ⊞₂ S.prime_model_element γ lam ι m d := by
  have hex : ∃ d, ∀ l, d ≤ l → lie_preservation_equations l ∈ C := ⟨d, h⟩
  unfold blo_106
  split_ifs with h₁
  · exact absurd h₁ (FiniteIndexStabilizerSubgroup.not_fg_of_finite_index_stabilizer (eventually_atTop.2 hex))
  rw [← S.prime_model_change_cutoff ok hex.choose_spec (le_max_left _ d), S.prime_model_change_cutoff ok h (le_max_right _ d)]

theorem witt_lift_supported_on_prime_indices (h : weighted_bound_condition N) :
    mem_polar_cone_1 (S.blo_106 γ lam ι N) ∧ ∃ d, supported_on_variables (prime_measure_indices (p ^ (m + 1)) ι d) (S.blo_106 γ lam ι N) := by
  rcases h with h | h
  · obtain ⟨d, hd⟩ := fg_iff_le_low.1 h
    rw [S.submodule_constructions_eq_of_fg h]
    exact ⟨(S.prime_profile_mem_and_norm_sq ok.pf h).1, d, scalar_supported_of_le_low S ok.pf hd⟩
  obtain ⟨d, hd⟩ := eventually_atTop.1 h
  obtain ⟨adj_100, preserved_under_nonneg_shift, on⟩ := S.low_degree_compatible_and_mem_polar ok (ι := ι) m d
  have s := polar_cone_add_smul_pair adj_100 ⟨(S.prime_profile_mem_and_norm_sq ok.pf (low_fg d)).1, _, scalar_supported_of_le_low S ok.pf le_rfl⟩
    ⟨preserved_under_nonneg_shift, _, on⟩ (S.prime_profile_mem_and_norm_sq ok.pf (fg_of_le_1 (low_fg d) inf_le_right)).1
    (S.low_submodule_compatibility ok (N := N ⊓ low p m d) inf_le_right) 1
  simp only [one_smul] at s
  rw [S.decompose_at_filtration_cut ok hd]
  exact ⟨s.2, d, (supported_box_cone_and_closed _).1.box _ (scalar_supported_of_le_low S ok.pf inf_le_right) _ on⟩

private theorem low_term_cancel (m d : ℕ) : S.prime_model_element γ lam ι m d ⊞₂ S.irreducibility_scalar γ ι (low p m d) = 0 :=
  (binary_sum_comm _ _).trans (S.low_degree_compatible_and_mem_polar ok m d).1

private theorem irreducibility_scalar_comparison (h : N ≤ low p m d) :
    MetricCone.HomogeneousEliminationData (S.prime_model_element γ lam ι m d) (S.irreducibility_scalar γ ι (low p m d)) (S.irreducibility_scalar γ ι N) :=
  HomogeneousEliminationData.symm (((S.low_degree_compatible_and_mem_polar ok m d).1.filtration_split_iff _).1 (S.low_submodule_compatibility ok h))

private theorem pairing_scalar_prime_model (h : N ≤ low p m d) :
    matrix_family_bilinear_form (S.irreducibility_scalar γ ι N) (S.prime_model_element γ lam ι m d) = -(pri_101 p γ γ * weighted_pair_bound N ⊥) := by
  have := S.irreducibility_scalar_comparison ok (ι := ι) h
  rw [MetricCone.HomogeneousEliminationData, irreducibility_pairing_low S ok.pf ok.pf h] at this
  linarith

omit ok [W.IsDense] in
private theorem exists_stabilizer_cutoff (hN : N.FG) (hC : FiniteIndexStabilizerSubgroup C) :
    ∃ d, N ≤ low p m d ∧ ∀ l, d ≤ l → lie_preservation_equations l ∈ C := by
  obtain ⟨d, hd⟩ := fg_iff_le_low.1 hN
  obtain ⟨d', hd'⟩ := eventually_atTop.1 hC
  exact ⟨max d d', hd.trans (polynomial_subspace_condition_mono (le_max_left _ _)),
    fun l hl => hd' l ((le_max_right _ _).trans hl)⟩

omit ok [Fact p.Prime] [W.IsDense] in
private theorem exists_common_stabilizer_cutoff {C' : WeightedIrreducibilityBounds p m} (hC : FiniteIndexStabilizerSubgroup C) (hC' : FiniteIndexStabilizerSubgroup C') :
    ∃ d, (∀ l, d ≤ l → lie_preservation_equations l ∈ C) ∧ ∀ l, d ≤ l → lie_preservation_equations l ∈ C' := by
  obtain ⟨d, hd⟩ := eventually_atTop.1 (hC.and hC')
  exact ⟨d, fun l hl => (hd l hl).1, fun l hl => (hd l hl).2⟩

private theorem block_witt_lift_modular (hN : N.FG) (hC : FiniteIndexStabilizerSubgroup C) :
    S.blo_106 γ lam ι N ⊞₂ S.blo_106 γ lam ι C = S.blo_106 γ lam ι (N ⊔ C) ⊞₂ S.blo_106 γ lam ι (N ⊓ C) := by
  obtain ⟨d, h_loc_1758, h_loc_18780⟩ := exists_stabilizer_cutoff hN hC
  have o := S.low_term_cancel ok (ι := ι) m d
  have par := fun {B : WeightedIrreducibilityBounds p m} (hB : B ≤ low p m d) => S.irreducibility_scalar_comparison ok (ι := ι) hB
  have hA : C ⊓ low p m d ≤ low p m d := inf_le_right
  have e : N ⊓ (C ⊓ low p m d) = N ⊓ C := by
    rw [← inf_assoc, inf_eq_left.2 (inf_le_left.trans h_loc_1758)]
  rw [S.submodule_constructions_eq_of_fg hN, S.decompose_at_filtration_cut ok h_loc_18780, S.decompose_at_filtration_cut ok fun l hl => le_sup_right (a := N) (h_loc_18780 l hl),
    S.submodule_constructions_eq_of_fg (fg_of_le_1 hN inf_le_left), sup_inf_assoc_of_le _ h_loc_1758, ← HomogeneousEliminationData.indep_pair_reassoc o (par h_loc_1758) (par hA),
    scalar_join_meet_identity S ok.pf hN (fg_of_le_1 (low_fg d) hA), e]
  conv_rhs => rw [binary_sum_comm, ← HomogeneousEliminationData.indep_pair_reassoc o (par (inf_le_left.trans h_loc_1758)) (par (sup_le h_loc_1758 hA))]
  rw [binary_sum_comm (S.irreducibility_scalar γ ι (N ⊓ C))]

private theorem block_weight_join_meet {C' : WeightedIrreducibilityBounds p m} (hC : FiniteIndexStabilizerSubgroup C) (hC' : FiniteIndexStabilizerSubgroup C') :
    S.blo_106 γ lam ι C ⊞₂ S.blo_106 γ lam ι C' = S.blo_106 γ lam ι (C ⊔ C') ⊞₂ S.blo_106 γ lam ι (C ⊓ C') := by
  obtain ⟨d, h, h'⟩ := exists_common_stabilizer_cutoff hC hC'
  have o := S.low_term_cancel ok (ι := ι) m d
  have par := fun {B : WeightedIrreducibilityBounds p m} (hB : B ≤ low p m d) => S.irreducibility_scalar_comparison ok (ι := ι) hB
  have level_seven_fiber_relations := fun {A A' : WeightedIrreducibilityBounds p m} (hA : A ≤ low p m d) (hA' : A' ≤ low p m d) =>
    FiniteWeights_1.pair_add_interchange o o (par hA) (par hA') (par hA) (par hA') (elimination_data_of_sum_eq_zero o)
  rw [S.decompose_at_filtration_cut ok h, S.decompose_at_filtration_cut ok h', S.decompose_at_filtration_cut ok fun l hl => le_sup_left (b := C') (h l hl),
    S.decompose_at_filtration_cut ok fun l hl => Submodule.mem_inf.2 ⟨h l hl, h' l hl⟩, sup_inf_low_eq h h',
    inf_inf_distrib_right,
    ← level_seven_fiber_relations inf_le_right inf_le_right,
    scalar_join_meet_identity S ok.pf (fg_of_le_1 (low_fg d) inf_le_right) (fg_of_le_1 (low_fg d) inf_le_right),
    level_seven_fiber_relations (sup_le inf_le_right inf_le_right) (inf_le_left.trans inf_le_right)]

private theorem bilinear_form_prime_submodules (hN : N.FG) (hC : FiniteIndexStabilizerSubgroup C) :
    matrix_family_bilinear_form (S.blo_106 γ lam ι N) (S.blo_106 γ lam ι C) = -(pri_101 p γ γ * weighted_pair_bound N C) := by
  obtain ⟨d, h_loc_1758, h_loc_18780⟩ := exists_stabilizer_cutoff hN hC
  have hA : C ⊓ low p m d ≤ low p m d := inf_le_right
  rw [S.submodule_constructions_eq_of_fg hN, S.decompose_at_filtration_cut ok h_loc_18780, HomogeneousEliminationData.pairing_box_add_of_opposite (S.low_term_cancel ok m d) (S.irreducibility_scalar_comparison ok hA)
      (S.irreducibility_scalar_comparison ok h_loc_1758), pairing_scalars_eq_weight_inf S ok.pf hN (fg_of_le_1 (low_fg d) hA), S.pairing_scalar_prime_model ok h_loc_1758,
    weighted_pair_bound_eq_sub hN C, ← inf_assoc,
    inf_eq_left.2 (inf_le_left.trans h_loc_1758)]
  ring

omit ok [W.IsDense] in
private theorem pairing_add_add_self {n n' x y : W.M.F} (o : n ⊞₂ n' = 0) (hx : HomogeneousEliminationData n n' x) (hy : HomogeneousEliminationData n n' y) :
    matrix_family_bilinear_form (x ⊞₂ n) (y ⊞₂ n) = matrix_family_bilinear_form x y + matrix_family_bilinear_form x n + matrix_family_bilinear_form y n + matrix_family_bilinear_form n n := by
  rw [HomogeneousEliminationData.pairing_box_add_of_opposite o hy (hx.box o (elimination_data_of_sum_eq_zero o)), matrix_family_pairing_comm (x ⊞₂ n) y, HomogeneousEliminationData.pairing_box_add_of_opposite o hx hy,
    matrix_family_pairing_comm (x ⊞₂ n) n, HomogeneousEliminationData.pairing_box_add_of_opposite o hx (elimination_data_of_sum_eq_zero o), matrix_family_pairing_comm n x, matrix_family_pairing_comm y x]
  ring

private theorem bilinear_form_eq_profile_mul_join {C' : WeightedIrreducibilityBounds p m} (hC : FiniteIndexStabilizerSubgroup C) (hC' : FiniteIndexStabilizerSubgroup C') :
    matrix_family_bilinear_form (S.blo_106 γ lam ι C) (S.blo_106 γ lam ι C') = pri_101 p γ γ * weighted_pair_bound ⊤ (C ⊔ C') := by
  obtain ⟨d, h, h'⟩ := exists_common_stabilizer_cutoff hC hC'
  have o := S.low_term_cancel ok (ι := ι) m d
  have par := fun {B : WeightedIrreducibilityBounds p m} (hB : B ≤ low p m d) => S.irreducibility_scalar_comparison ok (ι := ι) hB
  have hA : C ⊓ low p m d ≤ low p m d := inf_le_right
  have hA' : C' ⊓ low p m d ≤ low p m d := inf_le_right
  have fg := fun {B : WeightedIrreducibilityBounds p m} (hB : B ≤ low p m d) => fg_of_le_1 (low_fg d) hB
  have mod := congrArg (pri_101 p γ γ * ·) (sup_inf_bound_eq_sum (fg hA) (fg hA'))
  rw [S.decompose_at_filtration_cut ok h, S.decompose_at_filtration_cut ok h', pairing_add_add_self o (par hA) (par hA'), pairing_scalars_eq_weight_inf S ok.pf (fg hA) (fg hA'),
    S.pairing_scalar_prime_model ok hA, S.pairing_scalar_prime_model ok hA', pairing_self_eq_norm_sq, ← (norm_pairing_dist_of_sum_eq_zero o).1, (S.prime_profile_mem_and_norm_sq ok.pf (low_fg d)).2.2,
    weight_top_eq_sub fun l hl => le_sup_left (b := C') (h l hl), sup_inf_low_eq h h']
  linarith

theorem normalized_weight_of_witt_lift : NormalizedWeightHypotheses m (pri_101 p γ γ) (S.blo_106 γ lam ι) where
  mass := W.mass
  pos := ok.pos
  bot := (S.submodule_constructions_eq_of_fg Submodule.fg_bot).trans (S.irreducibility_scalar_bot ok.pf)
  top := by
    rw [S.decompose_at_filtration_cut ok (d := 0) fun _ _ => Submodule.mem_top, top_inf_eq, binary_sum_comm]
    exact S.low_term_cancel ok m 0
  mod N N' hN hN' := by
    rcases hN with hN | hN <;> rcases hN' with hN' | hN'
    · rw [S.submodule_constructions_eq_of_fg hN, S.submodule_constructions_eq_of_fg hN', S.submodule_constructions_eq_of_fg (hN.sup hN'), S.submodule_constructions_eq_of_fg (fg_of_le_1 hN inf_le_left)]
      exact scalar_join_meet_identity S ok.pf hN hN'
    · exact S.block_witt_lift_modular ok hN hN'
    · rw [binary_sum_comm, sup_comm, inf_comm]
      exact S.block_witt_lift_modular ok hN' hN
    · exact S.block_weight_join_meet ok hN hN'
  pairing_eq_scaled_inf N N' hN hN' := by rw [S.submodule_constructions_eq_of_fg hN, S.submodule_constructions_eq_of_fg hN', pairing_scalars_eq_weight_inf S ok.pf hN hN']
  bilinear_form_prime_submodules _ _ := S.bilinear_form_prime_submodules ok
  bilinear_form_eq_profile_mul_join _ _ := S.bilinear_form_eq_profile_mul_join ok

end DerivationEmbeddingInvariance
end Ari_102.Pri_101
