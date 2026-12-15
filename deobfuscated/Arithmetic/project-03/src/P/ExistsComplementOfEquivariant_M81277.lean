module
public import P.AffineRelationSystem_M23717
public import P.ExistsSimultaneousValuationWitness_M33960
public import P.CoordinateFunctionalCondition_M47848
import P.PowMulMemOfSpanMulLe_M04117
import P.CompareLocalMeasureProfiles_M75316
import P.FgAdjoinAndIsTranscendenceBasis_M64297

@[expose] public section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.Pri_101
open MetricCone PrimeLocalAnalysis
variable {p m : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} {D : CommonMeasureFamily W} [W.IsDense] (S : DerivationEmbeddingInvariance D) {γ : ℝ → ℝ≥0} {lam : ℝ≥0}
  {ι : ℕ ↪ ℕ} (ok : AffineRelationSystem p γ lam)
namespace DerivationEmbeddingInvariance
include ok

theorem additive_pairing_cone_of_witt_image (g : fib_100 p m) : AdditivePairingCone {y | Cone (S.blo_106 γ lam ι '' {N | MatrixSplittingConditions g N}) y} := by
  refine ⟨.zero, fun c _ hx => .smul c hx, fun _ hx _ hy => .box hx hy, fun x hx y hy z hz => ?_⟩
  obtain ⟨d, lie_representation_subquotient, hx, hy, hz⟩ := ((eventually_auxiliary_size_bounds g).and ((S.eventually_mem_filtered_image ok hx).and
    ((S.eventually_mem_filtered_image ok hy).and (S.eventually_mem_filtered_image ok hz)))).exists
  exact (S.filtered_piece_additive_cone ok lie_representation_subquotient).add x hx y hy z hz

theorem related_images_of_cone (g : fib_100 p m) (y : W.M.F) (h : Cone (S.blo_106 γ lam ι '' {N | MatrixSplittingConditions g N}) y) : RelatedMatrixImages y :=
  let ⟨_, lie_representation_subquotient, hy⟩ := ((eventually_auxiliary_size_bounds g).and (S.eventually_mem_filtered_image ok h)).exists
  S.related_images_of_filtered_mem ok lie_representation_subquotient hy

theorem exists_complement_of_equivariant (l : ℕ) {j : ℕ} (hj : j ≤ m + 1) : ∃ o, Mri_100.compatible_ring_filtrations (S.blo_106 γ lam ι (homogeneous_gluing_base_change (PrimeLocalAnalysis.exists_fraction_of_adjoin_eq (1 : fib_100 p m) l) j)) o ∧
    ∀ N, (∃ j' ≤ j, N = homogeneous_gluing_base_change (PrimeLocalAnalysis.exists_fraction_of_adjoin_eq (1 : fib_100 p m) l) j') ∨ fiber_irreducibility_condition 1 l N →
      Mri_100.weighted_witt_matrix_condition (S.blo_106 γ lam ι (homogeneous_gluing_base_change (PrimeLocalAnalysis.exists_fraction_of_adjoin_eq (1 : fib_100 p m) l) j)) o (S.blo_106 γ lam ι N) := by
  have line : ∀ j' ≤ j, S.blo_106 γ lam ι (homogeneous_gluing_base_change (PrimeLocalAnalysis.exists_fraction_of_adjoin_eq (1 : fib_100 p m) l) j') = S.G γ (m + 1) j' (exists_valuation_comparison_family ι (lie_preservation_equations l : weighted_polynomial_submodule_of_lattice_pairs p m)) :=
    fun j' h => (S.submodule_constructions_eq_of_fg (homogeneous_base_change_fg _ _)).trans (S.gluing_component_eq_comparison ok.pf weighted_integer_admissible (h.trans hj))
  obtain ⟨o, adj_100, hN, on, the_104⟩ := S.exists_compatible_filtration_pair (ι := ι) ok l hj
  rw [line j le_rfl]
  refine ⟨o, adj_100, ?_⟩
  rintro N (⟨j', h, rfl⟩ | off)
  · exact line j' h ▸ the_104 j' h
  · obtain ⟨d, hd⟩ := S.exists_support_omit_coordinate (ι := ι) ok off
    have equivariant_filtration_assignment_of_approx := S.equivariant_filtration_of_le ok.pf hj
    have h_le_3056 := (equivariant_filtration_assignment_of_approx.eqv.exists_base_coordinates_of_galois_stable_line (lie_equations_uniformization (ι := ι) (l := l))).supported_on_of_depends_on (depends_on_of_index_mem (Finset.mem_singleton_self _))
    rw [adj_100.filtration_split_iff, matrix_family_pairing_comm, bilinear_eq_zero_of_disjoint_support disjoint_signed_term_omit (equivariant_filtration_assignment_of_approx.preserved_under_nonneg_shift _ lie_equations_uniformization) h_le_3056 hd, matrix_family_pairing_comm,
      bilinear_eq_zero_of_disjoint_support disjoint_signed_term_omit hN on hd, add_zero]

open Classical in
private theorem prime_model_split_low {N : WeightedIrreducibilityBounds p m} (h : weighted_bound_condition N) : ∀ᶠ d in atTop, S.blo_106 γ lam ι N =
    if N.FG then S.irreducibility_scalar γ ι (N ⊓ low p m d) else S.irreducibility_scalar γ ι (N ⊓ low p m d) ⊞₂ S.prime_model_element γ lam ι m d := by
  rcases h with fg | cof
  · obtain ⟨d₀, le⟩ := fg_iff_le_low.1 fg
    filter_upwards [eventually_ge_atTop d₀] with d hd
    have mono : low p m d₀ ≤ low p m d := Finsupp.supported_mono (Set.Iio_subset_Iio hd)
    rw [ite_eq_left fg, S.submodule_constructions_eq_of_fg fg, inf_eq_left.2 (le.trans mono)]
  · filter_upwards [eventually_forall_ge_atTop.2 cof] with d nonproportional_of_distinct_unit_residues
    rw [ite_eq_right cof.not_fg_of_finite_index_stabilizer, S.decompose_at_filtration_cut ok nonproportional_of_distinct_unit_residues]

theorem action_on_indexed_lifts : LocalPrimeMeasures_1.equivariant_family_condition_1 (fun N : {N : WeightedIrreducibilityBounds p m // weighted_bound_condition N} => S.blo_106 γ lam ι N.1)
    fun (g : fib_100 p m) N => ⟨aeval_preserves_congruence g N.1, N.2.aeval_preserves_congruence g⟩ := by
  classical
  intro g σ κ _ _ t a α
  obtain ⟨d, ⟨fix, -⟩, exp_bound_of_based_comparison⟩ := ((diagonal_eq_low g).and (eventually_all.2 fun i =>
    (S.prime_model_split_low (ι := ι) ok (a i).2).and (S.prime_model_split_low (ι := ι) ok ((a i).2.aeval_preserves_congruence g)))).exists
  have move : ∀ N : WeightedIrreducibilityBounds p m, lie_representation_of_adjoint_generation _ ι g • S.irreducibility_scalar γ ι (N ⊓ low p m d) = S.irreducibility_scalar γ ι (aeval_preserves_congruence g N ⊓ low p m d) := fun N => by
    rw [S.irreducibility_scalar_smul ok.pf (fg_of_le_1 (low_fg d) inf_le_right), action_inf, fix]
  have top : lie_representation_of_adjoint_generation _ ι g • S.irreducibility_scalar γ ι (low p m d) = S.irreducibility_scalar γ ι (low p m d) := by rw [S.irreducibility_scalar_smul ok.pf (low_fg d), fix]
  have the_104 := fun N : WeightedIrreducibilityBounds p m => S.low_submodule_compatibility (ι := ι) (N := N ⊓ low p m d) ok inf_le_right
  simp only [fun i => (exp_bound_of_based_comparison i).1, fun i => (exp_bound_of_based_comparison i).2, aeval_fg_iff]
  exact LocalPrimeMeasures_1.submodule_hom_comparison_of_bounds (W.act.hom (lie_representation_of_adjoint_generation _ ι g)) (W.ratio_multiplier_eq _) (S.low_degree_compatible_and_mem_polar ok m d).1 top
    (fun i => move _) (fun i => move _)
    (fun i => ⟨the_104 _, the_104 _⟩) (fun i => ⟨the_104 _, the_104 _⟩) _ t α

end DerivationEmbeddingInvariance
end Ari_102.Pri_101
