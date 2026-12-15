module
public import P.CompatibleProjectiveFiltrations_M90152
public import P.EnergyGapLePerturbedNormSq_M20230
public import P.UltraproductOrderHomTransfer_M96664

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.ModularMatrixActions
open MetricCone weighted_atlas_transform int_102 Fin_101
variable {K : Type} [Field K] {M : Fin_101.{0} K}

theorem independent_subspace_product {𝒰 𝒰' : Set (M.Sub Unit)} (h : Indep 𝒰 𝒰') {S T : M.Sub Unit} (hS : S ∈ 𝒰) (hT : T ∈ 𝒰') :
    eta_100 (S ⊓ T) = eta_100 S * eta_100 T := by
  have e : S.sum_bilinear_columns_mul_transpose T = (S ⊓ T).map (Matrix.of fun (_ : Unit × Unit) (_ : Unit) => (1 : K)) := by
    refine int_102.Sub.ext fun x => ⟨fun hx => ?_, fun hx => ?_⟩
    · obtain ⟨h1, h2⟩ := hx
      refine ⟨fun _ => x ((), ()), ⟨int_102.Sub.mem_weighted_product_iff.1 h1 (), ?_⟩, funext fun _ => by simp [binary_map_apply_eq_sum]⟩
      simpa [arithmeticAction_1, Fintype.sum_prod_type] using int_102.Sub.mem_weighted_product_iff.1 (int_102.Sub.mem_matrix_preimage_iff.1 h2) ()
    · obtain ⟨y, ⟨h1, h2⟩, rfl⟩ := hx
      exact ⟨int_102.Sub.mem_weighted_product_iff.2 fun _ => by simpa [binary_map_apply_eq_sum] using h1,
        int_102.Sub.mem_matrix_preimage_iff.2 (int_102.Sub.mem_weighted_product_iff.2 fun _ => by simpa [arithmeticAction_1, Fintype.sum_prod_type] using h2)⟩
  rw [← h S T (.gen hS) (.gen hT), e, measure_map_of_injective]
  intro x hx
  funext u
  simpa [binary_map_apply_eq_sum] using congrFun hx ((), ())

theorem subspace_filtration_bound (U : M.Sub Unit) : is_bounded_integral_filtration (Mri_100.algebraic_independent_of_adjoin_eq_top U : M.F) 1 := by
  refine ⟨fun a => ?_, by norm_num [Mri_100.single_step_apply], by norm_num [Mri_100.single_step_apply]⟩
  have key (n : ℤ) : ((⌈a⌉ : ℤ) : ℝ) ≤ n ↔ a ≤ n := by exact_mod_cast Int.ceil_le
  simp only [Mri_100.single_step_apply, Int.cast_nonpos, Int.ceil_le, Int.cast_zero, by simpa using key 1]

theorem symmetric_square_action_constant (v : OnePoint K) : ∃ c : K, c ≠ 0 ∧ ∀ y : Fin 2 → M.W,
    arithmeticAction_1 M.W (binary_monomial_row (field_range_le_of_ratios_generate v) 2) (arithmeticAction_1 M.W (symmetric_power_matrix (projective_point_matrix v) 2) y) = fun _ => c • y 0 := by
  induction v using OnePoint.rec <;> [refine ⟨-1, by simp, ?_⟩; refine ⟨1, one_ne_zero, ?_⟩] <;>
    exact fun y => funext fun _ => by
      simp [binary_map_apply_eq_sum, binary_monomial_row, symmetric_power_matrix, matrix_row_polynomial, projective_point_matrix, field_range_le_of_ratios_generate, Fin.sum_univ_two, Polynomial.coeff_X,
        Polynomial.coeff_one]

theorem symmetric_square_filtration_map {X : M.Sub (Fin 2)} {U : M.Sub Unit} {v : OnePoint K} (h : X.map (binary_monomial_row (field_range_le_of_ratios_generate v) 2) ≤ U) :
    X ≤ (deriv_eq_sum_of_weighted_sum fun j : Fin 2 => (Mri_100.algebraic_independent_of_adjoin_eq_top U).step ((1 : ℕ) - j)).map (symmetric_power_matrix (projective_point_matrix v) 2) := by
  obtain ⟨c, hc, exi_115⟩ := symmetric_square_action_constant (M := M) v
  have hs : symmetric_power_matrix (projective_point_matrix v) 2 * (symmetric_power_matrix (projective_point_matrix v) 2)⁻¹ = 1 := by
    refine Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 ?_)
    induction v using OnePoint.rec <;> simp [Matrix.det_fin_two, symmetric_power_matrix, matrix_row_polynomial, projective_point_matrix,
        Polynomial.coeff_one]
  calc X = (X.map (symmetric_power_matrix (projective_point_matrix v) 2)⁻¹).map (symmetric_power_matrix (projective_point_matrix v) 2) := by
        rw [int_102.Sub.ring_map_comp_compatible, hs, int_102.Sub.map_one_1]
    _ ≤ _ := int_102.Sub.map_monomial_1 _ (le_iInf fun j => ?_)
  refine int_102.Sub.map_le_iff_le_comap_2.1 ?_
  fin_cases j
  · intro y hy
    obtain ⟨_, ⟨x, hx, rfl⟩, rfl⟩ := hy
    have key : arithmeticAction_1 M.W (symmetric_power_matrix (projective_point_matrix v) 2)⁻¹ x 0 = c⁻¹ • arithmeticAction_1 M.W (binary_monomial_row (field_range_le_of_ratios_generate v) 2) x () := by
      have e := congrFun (exi_115 (arithmeticAction_1 M.W (symmetric_power_matrix (projective_point_matrix v) 2)⁻¹ x)) ()
      rw [matrix_action_comp_1 (symmetric_power_matrix (projective_point_matrix v) 2), hs, one_matrix_action] at e
      rw [e, smul_smul, inv_mul_cancel₀ hc, one_smul]
    convert U.1.smul_mem c⁻¹ (h ⟨x, hx, rfl⟩) using 1
    · norm_num [Mri_100.single_step_apply]
    · funext u
      simpa [arithmeticAction_1, Fin.sum_univ_two] using key
  · simp [Mri_100.single_step_apply]

variable (p : ℕ) [Fact p.Prime] [CharP K p] [Infinite K] [PerfectRing K p]

theorem lattice_filtration_compatibility (N : Finset (OnePoint K)) (Λ : OnePoint K → M.Sub Unit) {X : M.Sub (Fin 2)}
    (h : ∀ v ∈ N, X.map (binary_monomial_row (field_range_le_of_ratios_generate v) 2) ≤ Λ v) (s : OnePoint K) :
    X.map (binary_monomial_row (field_range_le_of_ratios_generate s) 2) ≤ (finite_point_modification p N (fun v => Mri_100.algebraic_independent_of_adjoin_eq_top (Λ v)) s).step (N.card - 1) := by
  let D : Data_1 M N.card :=
    { g := fun i => projective_point_matrix (N.equivFin.symm i).1
      det := fun i => by induction (N.equivFin.symm i).1 using OnePoint.rec <;> simp [projective_point_matrix,
          Matrix.det_fin_two_of]
      exists_uniform_weight_relation := projective_minor_eq N
      z := fun i => Mri_100.algebraic_independent_of_adjoin_eq_top (Λ (N.equivFin.symm i).1)
      R := fun _ => 1
      int := fun _ => subspace_filtration_bound _ }
  have hN : ∀ v, v ∈ N ↔ v ∈ Set.range fun i => (N.equivFin.symm i).1 := fun v =>
    ⟨fun wed_100 => ⟨N.equivFin ⟨v, wed_100⟩, by simp⟩, fun ⟨i, e⟩ => e ▸ (N.equivFin.symm i).2⟩
  have hg : ∀ i, D.polynomial_expression_bound_map_of_monomials i (field_range_le_of_ratios_generate (N.equivFin.symm i).1) = 0 := fun i => by
    simp only [Data_1.polynomial_expression_bound_map_of_monomials, D]
    induction (N.equivFin.symm i).1 using OnePoint.rec <;> simp [projective_point_matrix, field_range_le_of_ratios_generate]
  have hidx : D.exists_common_coordinate_indexing (N.card - 1) = 2 := by
    simp [Data_1.exists_common_coordinate_indexing, Data_1.arithmetic_compatibility_of_three_comparisons, D]
  have hs : field_range_le_of_ratios_generate s ≠ 0 := by induction s using OnePoint.rec <;> simp [field_range_le_of_ratios_generate, Prod.ext_iff]
  rw [finite_point_modification_eq_data p N _ s D _ hN hg (fun _ => rfl), Data_1.binary_monomial_pushforward, hidx, Data_1.fiber_eq_map_binary_monomial_1 D 2 hs]
  exact int_102.Sub.map_monomial_1 _ (le_trans (le_iInf fun i => symmetric_square_filtration_map (h _ (N.equivFin.symm i).2)) (D.degree_piece_le_of_le le_rfl))

omit [Infinite K] [PerfectRing K p] [CharP K p] [Fact p.Prime]

def binary_measure_subspace (M : Fin_101.{0} K) : (energy_gap_le_perturbed_norm_sq M).Sub (Fin 2) :=
  (flat (M := M.toint_102)).symm (Sub.homogeneous_gradient_estimate (fun q : Fin 2 × Fin 2 => if q.1 = q.2 then 1 else 0) ⊤)

def exists_branched_fibers_and_pullback (M : Fin_101.{0} K) (s : OnePoint K) : (energy_gap_le_perturbed_norm_sq M).Sub Unit := (binary_measure_subspace M).map (binary_monomial_row (field_range_le_of_ratios_generate s) 2)

def exi_110 (s : OnePoint K) : Fin 2 → K := ![(field_range_le_of_ratios_generate s).2, (field_range_le_of_ratios_generate s).1]

private theorem binary_reduction_gradient_estimate (s : OnePoint K) : flat (exists_branched_fibers_and_pullback M s : (M.toint_102.exists_joint_modular_model (Fin 2)).Sub Unit) =
    (⊤ : M.Sub Unit).homogeneous_gradient_estimate fun q : Unit × Fin 2 => exi_110 s q.2 := by
  refine (int_102.derivation_compatibility_of_basis (M := M.toint_102) (binary_monomial_row (field_range_le_of_ratios_generate s) 2) (binary_measure_subspace M)).trans ?_
  rw [binary_measure_subspace, flat.apply_symm_apply, int_102.Sub.gradient_map_eq_gradient_mul_vec]
  congr 1
  funext ⟨u, k⟩
  fin_cases k <;> simp [Matrix.mulVec, dotProduct, tensor_identity, binary_monomial_row, exi_110, Fintype.sum_prod_type]

theorem mem_kernel_iff_exists_scalar_vector {s : OnePoint K} {x : Unit → Fin 2 → M.W} :
    x ∈ (exists_branched_fibers_and_pullback M s).1 ↔ ∃ w : M.W, x = fun _ k => exi_110 s k • w := by
  show (fun p : Unit × Fin 2 => x p.1 p.2) ∈ (flat (exists_branched_fibers_and_pullback M s : (M.toint_102.exists_joint_modular_model (Fin 2)).Sub Unit)).1 ↔ _
  rw [binary_reduction_gradient_estimate, int_102.Sub.mem_scalar_family_iff]
  simp [funext_iff]

theorem determinant_ne_zero_of_distinct_points {s s' : OnePoint K} (h : s ≠ s') : exi_110 s 0 * exi_110 s' 1 - exi_110 s 1 * exi_110 s' 0 ≠ 0 := by
  induction s using OnePoint.rec <;> induction s' using OnePoint.rec <;> simp_all [exi_110, field_range_le_of_ratios_generate,
      sub_eq_zero, eq_comm]

theorem distinct_fibers_inf_eq_bot {s s' : OnePoint K} (h : s ≠ s') : exists_branched_fibers_and_pullback M s ⊓ exists_branched_fibers_and_pullback M s' = ⊥ := by
  refine eq_bot_iff.2 fun x hx => ?_
  obtain ⟨w, rfl⟩ := mem_kernel_iff_exists_scalar_vector.1 hx.1
  obtain ⟨w', hw'⟩ := mem_kernel_iff_exists_scalar_vector.1 hx.2
  have e0 := congrFun (congrFun hw' ()) 0
  have e1 := congrFun (congrFun hw' ()) 1
  have hw : (exi_110 s 0 * exi_110 s' 1 - exi_110 s 1 * exi_110 s' 0) • w = 0 := by
    rw [sub_smul, mul_smul, mul_smul, smul_comm (exi_110 s 0), smul_comm (exi_110 s 1), e0, e1,
      smul_comm (exi_110 s' 1), sub_self]
  rw [smul_eq_zero_iff_right (determinant_ne_zero_of_distinct_points h)] at hw
  exact int_102.Sub.mem_bot_of_empty_variables.2 (by simp [hw]; rfl)

theorem fiber_measure_eq_half (hM : M.paired_integrals_eq_diagonal = 1) (s : OnePoint K) : eta_100 (exists_branched_fibers_and_pullback M s) = 1 / 2 := by
  obtain ⟨k, hk⟩ : ∃ k, exi_110 s k = 1 := by
    induction s using OnePoint.rec <;> simp [exi_110, field_range_le_of_ratios_generate, Fin.exists_fin_two]
  rw [show eta_100 (M := energy_gap_le_perturbed_norm_sq M) (exists_branched_fibers_and_pullback M s) = eta_100 (M := M) (flat (exists_branched_fibers_and_pullback M s : (M.toint_102.exists_joint_modular_model (Fin 2)).Sub Unit)) / 2
    from joint_model_multiplier_bound _, binary_reduction_gradient_estimate, int_102.Sub.homogeneous_gradient_estimate, measure_map_of_injective, Fin_101.rank_top_eq_card, hM]
  · norm_num
  · intro x hx
    funext u
    simpa [binary_map_apply_eq_sum, hk] using congrFun hx ((), k)

theorem energy_gap_preserves_normalization (hM : M.paired_integrals_eq_diagonal = 1) : (energy_gap_le_perturbed_norm_sq M).paired_integrals_eq_diagonal = 1 := by
  rw [Fin_101.paired_integrals_eq_diagonal, show eta_100 (M := energy_gap_le_perturbed_norm_sq M) (⊤ : (energy_gap_le_perturbed_norm_sq M).Sub Unit) =
    eta_100 (M := M) (flat (⊤ : (M.toint_102.exists_joint_modular_model (Fin 2)).Sub Unit)) / 2 from joint_model_multiplier_bound _, OrderIso.map_top, Fin_101.rank_top_eq_card, hM]
  norm_num

theorem fiber_uniform_test_bounds (f : Module.End K M.W) (s : OnePoint K) : (exists_branched_fibers_and_pullback M s).UniformTestBounds (f.compLeft (Fin 2)) := by
  intro x hx
  obtain ⟨w, rfl⟩ := mem_kernel_iff_exists_scalar_vector.1 hx
  exact mem_kernel_iff_exists_scalar_vector.2 ⟨f w, funext fun _ => funext fun k => map_smul f (exi_110 s k) w⟩
end Ari_102.PrimeLocalAnalysis.ModularMatrixActions
