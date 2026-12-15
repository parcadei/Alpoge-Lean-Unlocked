module
public import P.ExistsMultipleOfEigenvalueMem_M18644
public import P.AffineRelationSystem_M23717
public import P.ExistsValuationComparisonFamily_M93186
public import P.CompatibleProjectiveFiltrations_M90152
public import P.PrimeSignRelationBound_M82914
public import P.FactorialBoundUniformization_M57454
public import P.LowCoordinateEstimate_M33499
public import P.ResidueWeightPairOfOpenSet_M41881
public import P.OpenSetRatioComparison_M31794
public import P.FiberValueSqEqSumSqMulPairing_M99073
public import P.DistinctFiberSignBound_M59003
public import P.LocalAffineRelation_M66395

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.PrimeMeasureTheory
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Had_100 weighted_atlas_transform

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D) {r : ℕ}

def residue_sample_1 (ι : ℕ ↪ ℕ) (r : ℕ) : characteristic_locus → Fin (r + 1) → ZMod (p ^ 1) :=
  fun ω l => exists_valuation_comparison_family ι (lie_preservation_equations (l : ℕ) : weighted_polynomial_submodule_of_lattice_pairs p 0) ω

def padic_marked_fiber_field (U : Set ℝ) (lam : ℝ≥0) (ι : ℕ ↪ ℕ) (r : ℕ) (ℓ : OnePoint (ZMod p) → marked_geometric_fiber)
    (s : OnePoint (padic_matrix_set_transform p)) : W.M.F :=
  optional_residue_weight S 1 (sign_order_data r 1 (recursive_weight_bound U)) (residue_sample_1 ι r) (ℓ (Function.invFun (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) s)) ⊞₂
    ((r : ℝ≥0) / 2) • S.prime_model_element (recursive_weight_bound U) lam ι 0 (r + 1)

variable {U : Set ℝ} {lam : ℝ≥0} {ι : ℕ ↪ ℕ} {ℓ : OnePoint (ZMod p) → marked_geometric_fiber}

omit [W.IsDense] in
theorem cartier_image_zero : exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p ((0 : ZMod p) : OnePoint (ZMod p)) = ((0 : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p)) := by
  simp [exists_intermediate_field_with_indep_generators]

omit [W.IsDense] in
theorem exists_fixed_frame_representative : exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p ((1 : ZMod p) : OnePoint (ZMod p)) = ((1 : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p)) := by
  simp [exists_intermediate_field_with_indep_generators]

omit [W.IsDense] in
theorem exists_invariant_frame_representative : exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p (OnePoint.infty : OnePoint (ZMod p)) = OnePoint.infty := rfl

omit [W.IsDense] in
theorem residue_frame_estimate (s : OnePoint (ZMod p)) :
    padic_marked_fiber_field S U lam ι r ℓ (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p s) = PrimeUltrascale.field_range_le_of_ratios_generate S U lam ι r (ℓ s) := by
  unfold padic_marked_fiber_field
  rw [Function.leftInverse_invFun (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p).injective s]
  rfl

theorem projective_filtration_compatible (hW : com_125.pri_102) (hUo : IsOpen U) (hUI : U ⊆ ima_100 p) (h_loc_2816 : AffineRelationSystem p (recursive_weight_bound U) lam)
    (hℓ : ∀ v, (ℓ v).exists_multiple_of_eigenvalue_mem p = v) : CompatibleProjectiveFiltrations p (padic_marked_fiber_field S U lam ι r ℓ) := by
  classical
  have hb := PrimeUltrascale.sign_order_of_open (r := r) hW hUo hUI
  refine ⟨fun s s' h => ?_, fun s => ?_⟩
  · rw [residue_frame_estimate, residue_frame_estimate]
    exact PrimeUltrascale.open_set_ratio_comparison S hW hUo hUI h_loc_2816 (by rw [hℓ, hℓ]; exact h)
  · have hN : ({((0 : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p)), ((1 : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p)), OnePoint.infty} :
          Finset (OnePoint (padic_matrix_set_transform p))) =
        ({((0 : ZMod p) : OnePoint (ZMod p)), ((1 : ZMod p) : OnePoint (ZMod p)), OnePoint.infty} :
          Finset (OnePoint (ZMod p))).map (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) := by
      simp [Finset.map_insert, cartier_image_zero, exists_fixed_frame_representative, exists_invariant_frame_representative]
    rw [hN, residue_frame_estimate]
    rw [finite_point_modification_congr (p := p) (z := padic_marked_fiber_field S U lam ι r ℓ)
      (z' := fun w => PrimeUltrascale.field_range_le_of_ratios_generate S U lam ι r (ℓ (Function.invFun (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) w)))
      (h := fun w hw => by
        obtain ⟨v, -, rfl⟩ := Finset.mem_map.1 hw
        rw [residue_frame_estimate, Function.leftInverse_invFun (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p).injective v])]
    have h_loc_8599 := (S.low_degree_compatible_and_mem_polar (ι := ι) h_loc_2816 0 (r + 1)).1.symm
    have e := finite_modification_add_smul (p := p)
      (N := ({((0 : ZMod p) : OnePoint (ZMod p)), ((1 : ZMod p) : OnePoint (ZMod p)), OnePoint.infty} :
        Finset (OnePoint (ZMod p))).map (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p))
      (z := fun w => optional_residue_weight S 1 (sign_order_data r 1 (recursive_weight_bound U)) (PrimeUltrascale.sum_sq_norm_inner_matrix_mul_vec_eq ι r) (ℓ (Function.invFun (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) w)))
      (s := exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p s) h_loc_8599 (fun w _ => PrimeUltrascale.low_coordinate_estimate S hW hUo hUI h_loc_2816 _)
      (fun _ => (r : ℝ≥0) / 2)
    refine e.trans ?_
    have hei_103 : ((0 : ZMod p) : OnePoint (ZMod p)) ≠ ((1 : ZMod p) : OnePoint (ZMod p)) := by simp
    have h0 : ((0 : ZMod p) : OnePoint (ZMod p)) ∉ ({OnePoint.infty} : Finset (OnePoint (ZMod p))) := by simp
    have h1 : ((1 : ZMod p) : OnePoint (ZMod p)) ∉ ({OnePoint.infty} : Finset (OnePoint (ZMod p))) := by simp
    have h2 := prime_sign_relation_bound S hW le_rfl (PrimeUltrascale.factorial_bound_uniformization (ι := ι)) hUo hUI h_loc_2816 hb PrimeUltrascale.prime_sign_of_recursive_bound
      PrimeUltrascale.recursive_sign_data_prime_condition PrimeUltrascale.sign_order_zero_outside hei_103 h0 h1 ℓ hℓ s
    have core_of_structural_hypotheses : signed_marked_fiber_field S U (sign_order_data r 1 (recursive_weight_bound U)) (PrimeUltrascale.sum_sq_norm_inner_matrix_mul_vec_eq ι r) ((0 : ZMod p) : OnePoint (ZMod p))
        ((1 : ZMod p) : OnePoint (ZMod p)) ℓ = fun v => optional_residue_weight S 1 (sign_order_data r 1 (recursive_weight_bound U)) (PrimeUltrascale.sum_sq_norm_inner_matrix_mul_vec_eq ι r) (ℓ v) := by
      funext v; unfold signed_marked_fiber_field; split_ifs <;> rfl
    rw [core_of_structural_hypotheses] at h2
    have hc : ({((0 : ZMod p) : OnePoint (ZMod p)), ((1 : ZMod p) : OnePoint (ZMod p)), OnePoint.infty} :
        Finset (OnePoint (ZMod p))).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton] <;> simp
    show real_place_factor p {((0 : ZMod p) : OnePoint (ZMod p)), ((1 : ZMod p) : OnePoint (ZMod p)), OnePoint.infty}
      (fun v => optional_residue_weight S 1 (sign_order_data r 1 (recursive_weight_bound U)) (PrimeUltrascale.sum_sq_norm_inner_matrix_mul_vec_eq ι r) (ℓ v)) s ⊞₂ _ = _
    rw [h2, Finset.card_singleton, Nat.cast_one, one_smul]
    simp only [Finset.sum_const, Finset.card_map, hc, nsmul_eq_mul, Nat.cast_ofNat]
    exact PrimeUltrascale.residue_weight_pair_of_open_set S hW hUo hUI h_loc_2816 _

theorem integral_of_residue_tests (hW : com_125.pri_102) (hUo : IsOpen U) (hUI : U ⊆ ima_100 p) (h_loc_2816 : AffineRelationSystem p (recursive_weight_bound U) lam)
    (hℓ : ∀ v, (ℓ v).exists_multiple_of_eigenvalue_mem p = v) (s : OnePoint (ZMod p)) :
    isi_100 (padic_marked_fiber_field S U lam ι r ℓ (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p s)) ^ 2 = (∑ i, lie_representation_of_adjoint_generation r i ^ 2) * pri_101 p (recursive_weight_bound U) (recursive_weight_bound U) := by
  rw [residue_frame_estimate]
  exact PrimeUltrascale.fiber_value_sq_eq_sum_sq_mul_pairing S hW hUo hUI h_loc_2816 _

theorem filtration_family_of_components (hℓ : ∀ v, (ℓ v).exists_multiple_of_eigenvalue_mem p = v) {y : W.M.F}
    (hk : ∀ u v : OnePoint (ZMod p), u ≠ v →
      Mri_100.weighted_witt_matrix_condition (PrimeUltrascale.field_range_le_of_ratios_generate S U lam ι r (ℓ u)) (PrimeUltrascale.field_range_le_of_ratios_generate S U lam ι r (ℓ v)) y) :
    filtration_family_condition (padic_marked_fiber_field S U lam ι r ℓ) y := by
  unfold filtration_family_condition
  rw [← cartier_image_zero, ← exists_fixed_frame_representative, ← exists_invariant_frame_representative, residue_frame_estimate, residue_frame_estimate, residue_frame_estimate]
  exact ⟨hk _ _ (by simp), hk _ _ (by simp), hk _ _ (by simp)⟩

theorem fiber_weight_of_vanishing (hW : com_125.pri_102) (hUo : IsOpen U) (hUI : U ⊆ ima_100 p) (h_loc_2816 : AffineRelationSystem p (recursive_weight_bound U) lam)
    (hℓ : ∀ v, (ℓ v).exists_multiple_of_eigenvalue_mem p = v) {a : SignOrderData r} (ha : sign_order_condition_1 1 a) (haU : ∀ i j, ∀ μ ∈ U, a i j μ = 0)
    (v : marked_geometric_fiber) : filtration_family_condition (padic_marked_fiber_field S U lam ι r ℓ) (optional_residue_weight S 1 a (residue_sample_1 ι r) v) :=
  filtration_family_of_components S hℓ fun u w h =>
    PrimeUltrascale.distinct_fiber_sign_bound S hW hUo hUI h_loc_2816 (by rw [hℓ, hℓ]; exact h) ha haU v

theorem uniform_polynomial_fiber_bound (hW : com_125.pri_102) (hUo : IsOpen U) (hUI : U ⊆ ima_100 p) (h_loc_2816 : AffineRelationSystem p (recursive_weight_bound U) lam)
    (hℓ : ∀ v, (ℓ v).exists_multiple_of_eigenvalue_mem p = v) {y : W.M.F} (hy : (FilteredNilpotentGenerators.extract_weighted_indices (prime_measure_indices (p ^ (0 + 1)) ι (r + 1))).uniform_polynomial_criterion W y) :
    filtration_family_condition (padic_marked_fiber_field S U lam ι r ℓ) y :=
  filtration_family_of_components S hℓ fun u w h =>
    PrimeUltrascale.local_affine_relation S hW hUo hUI h_loc_2816 (by rw [hℓ, hℓ]; exact h) hy

end ExtendedRiemannHypothesis_1.PrimeMeasureTheory
