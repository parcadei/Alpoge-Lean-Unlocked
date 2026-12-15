module

public import P.ExistsAnnihilatorModPrincipal_M91504
public import P.Core_M99929
public import P.NumField_Measure_M01237
public import P.ResidueFrobeniusPowSmul_M13864
public import P.NondivisibilityIndexBound_M49432
public import P.PolynomialListPairBound_M86260
public import P.GaloisFieldMeasureCondition_M09036
public import P.WeightBoundOfPointwiseLe_M11702
public import P.FinitePolynomialSystemEstimate_M26091

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.GaloisMeasure_3
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]


private theorem residue_transform_equivariant {h : MaskedCoefficientBounds L} {c : LocallyPermutationInducedMap h.toExt} {p : PadicComplexValuation L} (S : EquivariantResidueModel h c p) (g : configuration_permutation_subgroup prime_measure_index)
    (y : h.W.M.F) : S.dist_le_of_rare_residue_error (g • y) = g • S.dist_le_of_rare_residue_error y := by
  refine Mri_100.filtration_ext_of_dense (D := Set.univ) dense_univ fun a _ => ?_
  show (Mri_100.ultraproduct_order_hom_transfer _ _ _ _).step a = (Fin_101.map_mem_cone_of_maps_generators (S.siegel_transform_1.hom g) (S.siegel_transform_1.eta_100 g Unit) (Mri_100.ultraproduct_order_hom_transfer _ _ _ _)).step a
  rw [Mri_100.map_filtration_step, NormalizedMeasureAction.smul_eq_left_mul_matrix, NormalizedMeasureAction.action_step, Fin_101.map_filtration_step_2, Mri_100.map_filtration_step]
  exact S.specialize_action g (y.step a)

private theorem prime_local_tests_smul {h : MaskedCoefficientBounds L} {c : LocallyPermutationInducedMap h.toExt} {p : PadicComplexValuation L} (S : EquivariantResidueModel h c p) (g : configuration_permutation_subgroup prime_measure_index)
    (z : S.R.F) : isi_100 (g • z) = isi_100 z := by
  have h0 : g • (0 : S.R.F) = 0 := Fin_101.cone_map_zero (S.siegel_transform_1.hom g) (S.siegel_transform_1.eta_100 g Unit)
  unfold isi_100
  conv_lhs => rw [← h0]
  exact _root_.dist_smul g z 0

private theorem bilinear_form_smul_invariant_2 {h : MaskedCoefficientBounds L} {c : LocallyPermutationInducedMap h.toExt} {p : PadicComplexValuation L} (S : EquivariantResidueModel h c p) (g : configuration_permutation_subgroup prime_measure_index)
    (z z' : S.R.F) : matrix_family_bilinear_form (g • z) (g • z') = matrix_family_bilinear_form z z' := by
  unfold matrix_family_bilinear_form
  rw [prime_local_tests_smul, prime_local_tests_smul, _root_.dist_smul]

omit [NumberField L] [IsGalois ℚ L] in
private theorem permutation_smul_finset_sum_character (A : NormalizedMeasureAction L) {σ : Type} (g : configuration_permutation_subgroup prime_measure_index) (s : Finset σ) (u : σ → A.M.F) :
    g • prime_power_fiber_scaling_finset_sum s u = prime_power_fiber_scaling_finset_sum s fun i => g • u i := by
  unfold prime_power_fiber_scaling_finset_sum
  induction s.toList with
  | nil => simp only [List.map_nil, List.foldr_nil]; rw [NormalizedMeasureAction.smul_eq_left_mul_matrix, NormalizedMeasureAction.eventually_bounded_scaled_displacement]
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons]
    rw [NormalizedMeasureAction.smul_eq_left_mul_matrix, NormalizedMeasureAction.action_map_add, ← NormalizedMeasureAction.smul_eq_left_mul_matrix, ← NormalizedMeasureAction.smul_eq_left_mul_matrix, ih]

open Classical in
theorem mat_109 (hH : Quantitative_1.galois_field_measure_condition L) : ∀ κ : ℕ, ∃ c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r₁ r₂ : ℕ) (F F' : ℕ → PolynomialListBounds L) (t : ι → ℕ × ℕ) (x y : ι)
      (i j Q : ℕ) (q : ι → ℕ) [∀ z, NeZero (q z)] (X : ∀ z, characteristic_locus → mem_of_coordinate_extension E.w.D (q z))
      (τ τ' : L ≃ₐ[ℚ] L) (j₁ j₂ : ℕ),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → ((r₁ + r₂ : ℕ) : ℝ) ≤ E.Z ^ 3 →
      E.filtered_submodule_condition m r₁ F → E.filtered_submodule_condition m r₂ F' → E.compatible_polynomial_bounds (F r₁) (F' r₂) → x ≠ y → t x = (i + 1, j + 1) →
      t y = (i, j) → (∀ z, (t z).1 ≤ r₁ ∧ (t z).2 ≤ r₂) → (∃ e, Q = E.P ^ e) → E.RelativeDifferentialPointData m (r₁ + r₂) Q →
      E.RelativeDifferentialPointData m (r₁ + r₂) (Q * E.Υ ^ 2) → E.RelativeDifferentialPointData m (r₁ + r₂) (Q * E.Υ ^ 4) → q x = Q * E.Υ ^ 2 → (∀ z, z ≠ x → q z = Q) →
      (∀ z, SmallRangeSequence E.w E.sc m (q z)) → E.coordinate_extension_condition X → j₁ < E.preserves_product_and_polynomial → j₂ < E.preserves_product_and_polynomial →
      F (i + 1) = Function.update (F i) τ (Function.update (F i τ) j₁ (F i τ j₁ + 1)) →
      F' (j + 1) = Function.update (F' j) τ' (Function.update (F' j τ') j₂ (F' j τ' j₂ + 1)) →
      ¬ RingHom.ker (E.p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ)) =
        RingHom.ker (E.p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ')) →
    (E.w.galois_translate 1 (X x) fun o => (0 : 𝓞 L) * E.w.conjugate_integer_family 1 (X y) o) = X x ∧ ∀ u : 𝓞 L,
      isi_100 (E.S.dist_le_of_rare_residue_error (E.residue_family_element (fun z => E.exists_multiple_of_eigenvalue_mem (F (t z).1)) q (Function.update X x (E.w.galois_translate 1 (X x) fun o => u * E.w.conjugate_integer_family 1 (X y) o)))) = isi_100 (E.S.dist_le_of_rare_residue_error (E.residue_family_element (fun z => E.exists_multiple_of_eigenvalue_mem (F (t z).1)) q X)) ∧
      isi_100 (E.S.dist_le_of_rare_residue_error (E.residue_family_element (fun z => E.exists_multiple_of_eigenvalue_mem (F' (t z).2)) q (Function.update X x (E.w.galois_translate 1 (X x) fun o => u * E.w.conjugate_integer_family 1 (X y) o)))) = isi_100 (E.S.dist_le_of_rare_residue_error (E.residue_family_element (fun z => E.exists_multiple_of_eigenvalue_mem (F' (t z).2)) q X)) ∧
      matrix_family_bilinear_form (E.S.dist_le_of_rare_residue_error (E.residue_family_element (fun z => E.exists_multiple_of_eigenvalue_mem (F (t z).1)) q (Function.update X x (E.w.galois_translate 1 (X x) fun o => u * E.w.conjugate_integer_family 1 (X y) o)))) (E.S.dist_le_of_rare_residue_error (E.residue_family_element (fun z => E.exists_multiple_of_eigenvalue_mem (F' (t z).2)) q (Function.update X x (E.w.galois_translate 1 (X x) fun o => u * E.w.conjugate_integer_family 1 (X y) o)))) =
        matrix_family_bilinear_form (E.S.dist_le_of_rare_residue_error (E.residue_family_element (fun z => E.exists_multiple_of_eigenvalue_mem (F (t z).1)) q X)) (E.S.dist_le_of_rare_residue_error (E.residue_family_element (fun z => E.exists_multiple_of_eigenvalue_mem (F' (t z).2)) q X)) := by
  intro κ
  refine ⟨0, ?_⟩
  intro E _ ι _ _ m r₁ r₂ F F' t x y i j Q q _ X τ τ' j₁ j₂ _ hm1 _ hmn _ hF hF' _ hxy _ _ ht _ _ _ _ _ _ h_loc_5708 blo_104 _ _
    _ _ _
  refine ⟨?_, fun u => ?_⟩
  · funext o
    simp only [zero_mul, translate_coordinates, basis_coordinates_mod_zero, add_zero]
  let b := E.w.is_transcendence_basis_sum_elim 1
  let Φ : (∀ z, mem_of_coordinate_extension E.w.D (q z)) ≃ (∀ z, mem_of_coordinate_extension E.w.D (q z)) :=
    { toFun := fun v => Function.update v x (v x + basis_coordinates_mod b (q x) (u * exists_uniform_adjoint_residual_bound b (v y)))
      invFun := fun v => Function.update v x (v x - basis_coordinates_mod b (q x) (u * exists_uniform_adjoint_residual_bound b (v y)))
      left_inv := fun v => by
        funext z
        by_cases hz : z = x
        · subst hz; simp [Function.update_of_ne (Ne.symm hxy)]
        · simp [Function.update_of_ne hz]
      right_inv := fun v => by
        funext z
        by_cases hz : z = x
        · subst hz; simp [Function.update_of_ne (Ne.symm hxy)]
        · simp [Function.update_of_ne hz] }
  set X' := Function.update X x (E.w.galois_translate 1 (X x) fun o => u * E.w.conjugate_integer_family 1 (X y) o) with hX'
  have hW : (fun o z => X' z o) = fun o => Φ (fun z => X z o) := by
    funext o z
    by_cases hz : z = x
    · subst hz; simp [X', Φ, translate_coordinates, b]
    · simp [X', Φ, Function.update_of_ne hz]
  have hJ' : siegel_uniformization_1 (fun o z => X' z o) := by
    rw [hW]; exact FiniteMeasureModels.siegel_uniformization_comp_equiv blo_104 Φ
  obtain ⟨g, hg⟩ := siegel_uniformization_1.conj blo_104 hJ'
  have h_ne_zero_105 : ∀ z, prime_power_lift_condition_reindex g (X z) = X' z := fun z => by
    funext o
    exact congrFun (congrFun hg o) z
  have hU : ∀ z, siegel_uniformization_1 (X z) := (joint_iff_marginals_and_independence.1 blo_104).1
  have hsum : ∀ a : ι → galois_weight_type L, (∀ z, SublatticeShiftAndTailConditions E.w E.sc E.nat_matrix_to_real E.B m (a z)) → E.residue_family_element a q X' = g • E.residue_family_element a q X := by
    intro a ha
    unfold BlowupSequenceOpenCover.residue_family_element
    rw [permutation_smul_finset_sum_character]
    congr 1
    funext z
    rw [← h_ne_zero_105 z]
    exact (E.ℛ.eqv (ha z) (h_loc_5708 z) g (X z) (hU z)).symm
  have h_loc_3113 : ∀ f : PolynomialListBounds L, (∀ τ j, f τ j ≤ m) → SublatticeShiftAndTailConditions E.w E.sc E.nat_matrix_to_real E.B m (E.exists_multiple_of_eigenvalue_mem f) := fun f hf =>
    ⟨hm1, hmn, E.g, E.log_terms_le_fractional_powers, E.scaled_weight_le_bound, NumberFieldMeasure_10.weight_bound_of_pointwise_le E hf⟩
  have h1 := hsum (fun z => E.exists_multiple_of_eigenvalue_mem (F (t z).1)) fun z => h_loc_3113 _ (hF.2.2 _ (ht z).1)
  have h2 := hsum (fun z => E.exists_multiple_of_eigenvalue_mem (F' (t z).2)) fun z => h_loc_3113 _ (hF'.2.2 _ (ht z).2)
  rw [h1, h2, residue_transform_equivariant, residue_transform_equivariant, prime_local_tests_smul, prime_local_tests_smul, bilinear_form_smul_invariant_2]
  exact ⟨rfl, rfl, rfl⟩

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.GaloisMeasure_3

end
