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
variable {p m : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} {D : CommonMeasureFamily W} [W.IsDense] (S : DerivationEmbeddingInvariance D)
  {γ : ℝ → ℝ≥0} {lam : ℝ≥0} {ι : ℕ ↪ ℕ} (ok : AffineRelationSystem p γ lam)
namespace DerivationEmbeddingInvariance
include ok

theorem additive_pairing_cone_of_witt_image (g : fib_100 p m) : AdditivePairingCone {y | Cone (S.blo_106 γ lam ι '' {N | MatrixSplittingConditions g N}) y} where
  zero := .zero
  smul c _ h := .smul c h
  box _ h _ h' := .box h h'
  add x hx y hy z hz := by
    obtain ⟨d, lie_representation_subquotient, hx, hy, hz⟩ := ((eventually_auxiliary_size_bounds g).and ((S.eventually_mem_filtered_image ok hx).and
      ((S.eventually_mem_filtered_image ok hy).and (S.eventually_mem_filtered_image ok hz)))).exists
    exact (S.filtered_piece_additive_cone ok lie_representation_subquotient).add x hx y hy z hz

theorem related_images_of_cone (g : fib_100 p m) (y : W.M.F) (h : Cone (S.blo_106 γ lam ι '' {N | MatrixSplittingConditions g N}) y) :
    RelatedMatrixImages y := by
  obtain ⟨d, lie_representation_subquotient, hy⟩ := ((eventually_auxiliary_size_bounds g).and (S.eventually_mem_filtered_image ok h)).exists
  exact S.related_images_of_filtered_mem ok lie_representation_subquotient hy

theorem exists_complement_of_equivariant (l : ℕ) {j : ℕ} (hj : j ≤ m + 1) :
    ∃ o, Mri_100.compatible_ring_filtrations (S.blo_106 γ lam ι (homogeneous_gluing_base_change (PrimeLocalAnalysis.exists_fraction_of_adjoin_eq (1 : fib_100 p m) l) j)) o ∧
    ∀ N, (∃ j' ≤ j, N = homogeneous_gluing_base_change (PrimeLocalAnalysis.exists_fraction_of_adjoin_eq (1 : fib_100 p m) l) j') ∨ fiber_irreducibility_condition 1 l N →
      Mri_100.weighted_witt_matrix_condition (S.blo_106 γ lam ι (homogeneous_gluing_base_change (PrimeLocalAnalysis.exists_fraction_of_adjoin_eq (1 : fib_100 p m) l) j)) o (S.blo_106 γ lam ι N) := by
  have line : ∀ {i}, i ≤ m + 1 → S.blo_106 γ lam ι (homogeneous_gluing_base_change (PrimeLocalAnalysis.exists_fraction_of_adjoin_eq (1 : fib_100 p m) l) i) =
      S.G γ (m + 1) i (exists_valuation_comparison_family ι (lie_preservation_equations l : weighted_polynomial_submodule_of_lattice_pairs p m)) := fun hi =>
      (S.submodule_constructions_eq_of_fg (homogeneous_base_change_fg _ _)).trans (S.gluing_component_eq_comparison ok.pf weighted_integer_admissible hi)
  obtain ⟨o, adj_100, preserved_under_nonneg_shift, on, the_104⟩ := S.exists_compatible_filtration_pair ok (ι := ι) l hj
  refine ⟨o, line hj ▸ adj_100, fun N hN => line hj ▸ ?_⟩
  rcases hN with ⟨j', hj', rfl⟩ | off
  · exact line (hj'.trans hj) ▸ the_104 j' hj'
  obtain ⟨d, reindex_coefficients⟩ := S.exists_support_omit_coordinate (ι := ι) ok off
  have z := (S.witt_lift_supported_on_prime_indices (ι := ι) ok (off.imp (·.1) (·.1))).1
  have h_le_3056 := ((S.equivariant_filtration_of_le ok.pf hj).eqv.exists_base_coordinates_of_galois_stable_line lie_equations_uniformization).supported_on_of_depends_on 
    (depends_on_of_index_mem (Finset.mem_singleton_self (signed_matrix_term p m ι l)))
  rw [adj_100.filtration_split_iff, bilinear_eq_zero_of_disjoint_support disjoint_signed_term_omit.symm z reindex_coefficients h_le_3056,
    bilinear_eq_zero_of_disjoint_support disjoint_signed_term_omit.symm z reindex_coefficients on, add_zero]

open Classical in
private theorem prime_model_split_low {N : WeightedIrreducibilityBounds p m} (h : weighted_bound_condition N) : ∀ᶠ d in atTop, S.blo_106 γ lam ι N =
    if N.FG then S.irreducibility_scalar γ ι (N ⊓ low p m d) else S.irreducibility_scalar γ ι (N ⊓ low p m d) ⊞₂ S.prime_model_element γ lam ι m d := by
  by_cases fg : N.FG
  · obtain ⟨d, hd⟩ := fg_iff_le_low.1 fg
    filter_upwards [eventually_ge_atTop d] with e he
    rw [ite_eq_left fg, S.submodule_constructions_eq_of_fg fg,
      inf_eq_left (b := low p m e).2 (hd.trans (Finsupp.supported_mono (Set.Iio_subset_Iio he)))]
  · obtain ⟨d, hd⟩ := eventually_atTop.1 (h.resolve_left fg)
    filter_upwards [eventually_ge_atTop d] with e he
    rw [ite_eq_right fg, S.decompose_at_filtration_cut ok fun l hl => hd l (he.trans hl)]

open Classical in
theorem action_on_indexed_lifts : LocalPrimeMeasures_1.equivariant_family_condition_1 (fun N : {N : WeightedIrreducibilityBounds p m // weighted_bound_condition N} => S.blo_106 γ lam ι N.1)
    fun (g : fib_100 p m) N => ⟨aeval_preserves_congruence g N.1, N.2.aeval_preserves_congruence g⟩ := by
  intro g _ _ _ _ t a α
  obtain ⟨d, ⟨keep, -⟩, hz⟩ := ((diagonal_eq_low g).and (eventually_all.2 fun i =>
    (S.prime_model_split_low (ι := ι) ok (a i).2).and (S.prime_model_split_low (ι := ι) ok ((a i).2.aeval_preserves_congruence g)))).exists
  simp only [fun i => (hz i).1, fun i => (hz i).2, aeval_fg_iff]
  have move : ∀ N : WeightedIrreducibilityBounds p m, Fin_101.map_mem_cone_of_maps_generators (W.act.hom (lie_representation_of_adjoint_generation _ ι g)) (W.ratio_multiplier_eq _ Unit)
      (S.irreducibility_scalar γ ι (N ⊓ low p m d)) = S.irreducibility_scalar γ ι (aeval_preserves_congruence g N ⊓ low p m d) := fun N => by
    rw [← NormalizedMeasureAction.aeval_preserves_congruence, ← W.smul_eq_left_mul_matrix, S.irreducibility_scalar_smul ok.pf (fg_of_le_1 (low_fg d) inf_le_right), action_inf,
      keep]
  exact LocalPrimeMeasures_1.submodule_hom_comparison_of_bounds _ (W.ratio_multiplier_eq _) (S.low_degree_compatible_and_mem_polar ok m d).1
    (by simpa [keep] using move (low p m d)) (fun _ => move _) (fun _ => move _)
    (fun _ => ⟨S.low_submodule_compatibility ok inf_le_right, S.low_submodule_compatibility ok inf_le_right⟩)
    (fun _ => ⟨S.low_submodule_compatibility ok inf_le_right, S.low_submodule_compatibility ok inf_le_right⟩) _ t α

end DerivationEmbeddingInvariance
end Ari_102.Pri_101
