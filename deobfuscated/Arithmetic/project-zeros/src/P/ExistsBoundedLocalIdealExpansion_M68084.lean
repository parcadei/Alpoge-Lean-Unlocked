module
public import P.AlgebraicRelationOfCofiniteSpecializat_M77685
public import P.FrobeniusScalingOfPowMemSubring_M14359

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
open MetricCone Had_100 int_102 int_102.Sub
namespace weighted_atlas_transform.PolynomialDistribution_1
variable {K : Type} [Field K] [Infinite K] {Λ : ThresholdIndexedPath K} {M : Fin_101.{0} K}

theorem hom_generator {N : Fin_101.{0} K} (φ : M.toint_102.Hom N.toint_102)
    (hφ : ∀ A : M.Sub Unit, Fin_101.eta_100 (M := N) (φ.app Unit A) = Fin_101.eta_100 A) (f : ℕ) (𝔟 : SaturatedSiegelFamilyData M) (h : 𝔟.polynomial_measure_principle) :
    IterateGrowthBounds.hom φ hφ (IterateGrowthBounds.gen Λ f 𝔟 h) = IterateGrowthBounds.gen Λ f (𝔟.hom φ) ((𝔟.coefficient_bound_invariant_1 φ hφ).2.1.2 h) :=
  IterateGrowthBounds.ext fun _ => (𝔟.hom_apply_fiber φ hφ _).symm

section h_arg_11298
variable [DecidableEq K] (γ : GL (Fin 2) K)

omit [Infinite K] in
theorem specialization_equivariant (f : ℕ) : ∃ γ' : GL (Fin 2) K, ∀ s, Λ.coordinate_derivative_of_simple_root f (γ • s) = γ' • Λ.coordinate_derivative_of_simple_root f s := by
  refine ⟨Matrix.GeneralLinearGroup.map ((Λ.φ.symm : K →+* K) ^ f) γ, fun s => ?_⟩
  have e := OnePoint.map_smul ((Λ.φ.symm : K →+* K) ^ f) γ s
  simp only [RingHom.coe_pow, RingEquiv.coe_toRingHom] at e
  exact e

theorem growth_generator_mobius_transform {f : ℕ} {γ' : GL (Fin 2) K} (hγ : ∀ s, Λ.coordinate_derivative_of_simple_root f (γ • s) = γ' • Λ.coordinate_derivative_of_simple_root f s) (𝔟 : SaturatedSiegelFamilyData M)
    (h : 𝔟.polynomial_measure_principle) : IterateGrowthBounds.exists_polynomial_mobius_transform γ (IterateGrowthBounds.gen Λ f 𝔟 h) = IterateGrowthBounds.gen Λ f (𝔟.exists_polynomial_mobius_transform γ') ((𝔟.mobius_preserves_coefficient_bound γ').2.1.2 h) := by
  refine IterateGrowthBounds.ext fun t => ?_
  show 𝔟.exi_113 (field_range_le_of_ratios_generate (Λ.coordinate_derivative_of_simple_root f (γ • t))) = (𝔟.exists_polynomial_mobius_transform γ').exi_113 (field_range_le_of_ratios_generate (Λ.coordinate_derivative_of_simple_root f t))
  obtain ⟨a, ha, e⟩ := exists_smul_projective_repr γ' (Λ.coordinate_derivative_of_simple_root f t)
  rw [hγ, SaturatedSiegelFamilyData.finite_fiber_matrix_action, e, SaturatedSiegelFamilyData.polynomial_criterion_smul _ _ ha]
end h_arg_11298

omit [Infinite K] in
theorem irreducible_map_pow_ne_zero (i : ℕ) : Λ.q ^ i ≠ 0 := pow_ne_zero i Λ.q_pos.ne'

namespace GeneratorPreservingMap
variable {j : ℕ} {s : OnePoint K} {c c' : CoreHypotheses M} {F F' : IterateGrowthBounds Λ M →o M.Sub Unit} (hF : GeneratorPreservingMap j s c F)
include hF

theorem the_104 (x : IterateGrowthBounds Λ M) : Mri_100.filtration_pair_compatible_1 c.z c.z' (F x) := by
  refine c.adj_100.compatible_pair_lattice_closure.2.2.2.2 (show F x ∈ Con_101.is_algebraic_of_mem_adjoin_1 _ from fun ε hε => ?_)
  obtain ⟨_, ⟨i, 𝔟, h, rfl⟩, hy⟩ := mem_growth_lift j x ε hε
  refine ⟨_, ?_, (hF.log_estimate_of_parameter_bounds _ _).trans_lt hy⟩
  have hk := SaturatedSiegelFamilyData.matrix_action_filtration_compatible (g := projective_point_matrix (Λ.coordinate_derivative_of_simple_root (j + i) s)) (interpolation_bound_of_height _) 𝔟 (c.smul (Λ.q ^ i))
  rw [smul_z, scaled_core_coordinate] at hk
  unfold Mri_100.filtration_pair_compatible_1 at hk
  rw [matrix_family_bilinear_form_smul_right, matrix_family_bilinear_form_smul_right, ← mul_add] at hk
  show Mri_100.filtration_pair_compatible_1 c.z c.z' (F (IterateGrowthBounds.gen Λ (j + i) 𝔟 h))
  rw [hF.gen]
  exact (mul_eq_zero.1 hk).resolve_left (by exact_mod_cast irreducible_map_pow_ne_zero i)

theorem exists_bounded_local_ideal_expansion (hz : c.z = 0) (x : IterateGrowthBounds Λ M) : F x = x.1 s :=
  equality_of_agreement_on_generators j F.monotone (fun _ _ h => h s) hF.val (fun y => IterateGrowthBounds.eval_aeval_eq s y) (fun i 𝔟 h => by
    rw [hF.gen]
    show 𝔟.matrix_action_value (projective_point_matrix (Λ.coordinate_derivative_of_simple_root (j + i) s)) (c.smul (Λ.q ^ i)) = 𝔟.exi_113 (field_range_le_of_ratios_generate (Λ.coordinate_derivative_of_simple_root (j + i) s))
    rw [SaturatedSiegelFamilyData.matrix_action_eq_coordinate_value (interpolation_bound_of_height _) _ _ (by rw [smul_z, hz, MetricCone.smul_zero_1])]
    rcases projective_matrix_coordinates (Λ.coordinate_derivative_of_simple_root (j + i) s) with e | e
    · rw [e]
    · rw [e, ← neg_one_smul K (field_range_le_of_ratios_generate _), SaturatedSiegelFamilyData.polynomial_criterion_smul _ _ (neg_ne_zero.2 one_ne_zero)]) x

theorem resolution_step_of_smooth : GeneratorPreservingMap (j + 1) s (c.smul Λ.q) F where
  val := hF.val
  gen i 𝔟 h := by
    rw [show j + 1 + i = j + (i + 1) by omega, hF.gen (i + 1)]
    exact (backward_orbit_subspace_congr 𝔟 (by rw [smul_smul_z, pow_succ]) (by rw [smul_smul_z_prime, pow_succ])).symm

theorem congr (m : ℤ) (hz : c'.z = c.z.represents_ultralimit_scalar_action m) (hz' : c'.z' = c.z'.represents_ultralimit_scalar_action (-m)) : GeneratorPreservingMap j s c' F where
  val := hF.val
  gen i 𝔟 h := by
    rw [hF.gen]
    refine (SaturatedSiegelFamilyData.matrix_action_shift_invariant (g := projective_point_matrix (Λ.coordinate_derivative_of_simple_root (j + i) s)) (interpolation_bound_of_height _) 𝔟 (c.smul (Λ.q ^ i)) (interpolation_bound_of_height _)
      (a := 1) (one_smul K _).symm (c'.smul (Λ.q ^ i)) ((Λ.q ^ i : ℕ) * m) ?_ ?_).symm
    · rw [smul_z, smul_z, hz, scalar_action_rescale (irreducible_map_pow_ne_zero i)]; congr 1; push_cast; ring
    · rw [scaled_core_coordinate, scaled_core_coordinate, hz', scalar_action_rescale (irreducible_map_pow_ne_zero i)]; congr 1; push_cast; ring

theorem plane_interpolation_bound (hF' : GeneratorPreservingMap j s c F') (x : IterateGrowthBounds Λ M) : F x = F' x :=
  equality_of_agreement_on_generators j F.monotone F'.monotone hF.val hF'.val (fun i 𝔟 h => by rw [hF.gen, hF'.gen]) x

theorem exists_polynomial_mobius_transform [DecidableEq K] (γ : GL (Fin 2) K) {t : OnePoint K} (hF' : GeneratorPreservingMap j t c F') (e : s = γ • t) (x : IterateGrowthBounds Λ M) :
    F' (IterateGrowthBounds.exists_polynomial_mobius_transform γ x) = F x := by
  refine equality_of_agreement_on_generators j (F'.monotone.comp (IterateGrowthBounds.exists_polynomial_mobius_transform γ).monotone) F.monotone
    (fun y => (hF'.val _).trans (IterateGrowthBounds.val_mobius_transform γ y)) hF.val (fun i 𝔟 h => ?_) x
  obtain ⟨γ', hγ⟩ := specialization_equivariant (Λ := Λ) γ (j + i)
  simp only [Function.comp_apply]
  rw [growth_generator_mobius_transform γ hγ 𝔟 h, hF'.gen, hF.gen, e]
  unfold backward_orbit_subspace
  rw [hγ, matrix_action_equivariant]

theorem hom {N : Fin_101.{0} K} (φ : M.toint_102.Hom N.toint_102)
    (hφ : ∀ A : M.Sub Unit, Fin_101.eta_100 (M := N) (φ.app Unit A) = Fin_101.eta_100 A) {d : CoreHypotheses N} {G : IterateGrowthBounds Λ N →o N.Sub Unit}
    (hG : GeneratorPreservingMap j s d G) (hz : d.z = Fin_101.map_mem_cone_of_maps_generators φ hφ c.z) (hz' : d.z' = Fin_101.map_mem_cone_of_maps_generators φ hφ c.z') (x : IterateGrowthBounds Λ M) :
    G (IterateGrowthBounds.hom φ hφ x) = φ.app Unit (F x) := by
  refine equality_of_agreement_on_generators j (G.monotone.comp (IterateGrowthBounds.hom φ hφ).monotone) ((OrderHomClass.mono (φ.app Unit)).comp F.monotone)
    (fun y => (hG.val _).trans (IterateGrowthBounds.map_mem_valuation_subring_of_integral φ hφ y)) (fun y => (hφ (F y)).trans (hF.val y)) (fun i 𝔟 h => ?_) x
  simp only [Function.comp_apply]
  rw [hom_generator φ hφ, hG.gen, hF.gen]
  exact SaturatedSiegelFamilyData.measure_preserving_hom_extension (interpolation_bound_of_height _) 𝔟 _ φ hφ _ (by rw [smul_z, smul_z, hz, Fin_101.map_cone_smul])
    (by rw [scaled_core_coordinate, scaled_core_coordinate, hz', Fin_101.map_cone_smul])

theorem generator_maps_agree_on_summand (hF' : GeneratorPreservingMap j s c' F') {A B : M.Sub Unit} (hAB : IsCompl A B)
    (hs : ∀ a, finite_lattice_configuration A B (c.z.step a) ∧ finite_lattice_configuration A B (c.z'.step a) ∧ finite_lattice_configuration A B (c'.z.step a) ∧
      finite_lattice_configuration A B (c'.z'.step a))
    (he : ∀ a, c.z.step a ⊓ A = c'.z.step a ⊓ A ∧ c.z'.step a ⊓ A = c'.z'.step a ⊓ A) (x : IterateGrowthBounds Λ M) :
    Con_101.is_term_conditional_prod (F x) (F' x) ≤ 4 * Fin_101.eta_100 B := by
  have key : ∀ y ∈ exists_field_extension_of_integral Λ M j, Con_101.is_term_conditional_prod (F y) (F' y) ≤ 4 * Fin_101.eta_100 B := by
    rintro _ ⟨i, 𝔟, h, rfl⟩
    have hn : ((Λ.q ^ i : ℕ) : ℝ≥0) ≠ 0 := by exact_mod_cast irreducible_map_pow_ne_zero i
    rw [hF.gen, hF'.gen]
    refine SaturatedSiegelFamilyData.filtration_eq_of_compl_steps (interpolation_bound_of_height _) 𝔟 _ _ hAB (fun a => ?_) (fun a => ?_)
    · simp only [smul_z, scaled_core_coordinate, Mri_100.smul_step_bounds hn]; exact hs _
    · simp only [smul_z, scaled_core_coordinate, Mri_100.smul_step_bounds hn]; exact he _
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨y, hy, hxy⟩ := mem_growth_lift j x (ε / 2) (half_pos hε)
  linarith [key y hy, Con_101.symm_rel_triangle (F x) (F y) (F' x), Con_101.symm_rel_triangle (F y) (F' y) (F' x),
    hF.log_estimate_of_parameter_bounds x y, hF'.log_estimate_of_parameter_bounds y x, Con_101.controlled_product_with_indicator_comm y x]

end GeneratorPreservingMap

end weighted_atlas_transform.PolynomialDistribution_1
end Ari_102
