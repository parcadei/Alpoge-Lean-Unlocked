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
  let ψ : K →+* K := (Λ.φ.symm : K →+* K) ^ f
  have e : Λ.coordinate_derivative_of_simple_root f = OnePoint.map ψ := by rw [ThresholdIndexedPath.coordinate_derivative_of_simple_root, RingHom.coe_pow]; rfl
  exact ⟨_, fun s => by rw [e, OnePoint.map_smul]⟩

theorem growth_generator_mobius_transform {f : ℕ} {γ' : GL (Fin 2) K} (hγ : ∀ s, Λ.coordinate_derivative_of_simple_root f (γ • s) = γ' • Λ.coordinate_derivative_of_simple_root f s) (𝔟 : SaturatedSiegelFamilyData M)
    (h : 𝔟.polynomial_measure_principle) : IterateGrowthBounds.exists_polynomial_mobius_transform γ (IterateGrowthBounds.gen Λ f 𝔟 h) = IterateGrowthBounds.gen Λ f (𝔟.exists_polynomial_mobius_transform γ') ((𝔟.mobius_preserves_coefficient_bound γ').2.1.2 h) := IterateGrowthBounds.ext fun s => by
  change 𝔟.exi_113 (field_range_le_of_ratios_generate (Λ.coordinate_derivative_of_simple_root f (γ • s))) = (𝔟.exists_polynomial_mobius_transform γ').exi_113 (field_range_le_of_ratios_generate (Λ.coordinate_derivative_of_simple_root f s))
  obtain ⟨u, hu, e⟩ := exists_smul_projective_repr γ' (Λ.coordinate_derivative_of_simple_root f s)
  rw [𝔟.finite_fiber_matrix_action, e, 𝔟.polynomial_criterion_smul _ hu, hγ]
end h_arg_11298

omit [Infinite K] in
theorem irreducible_map_pow_ne_zero (i : ℕ) : Λ.q ^ i ≠ 0 := (pow_pos Λ.q_pos i).ne'

namespace GeneratorPreservingMap
variable {j : ℕ} {s : OnePoint K} {c c' : CoreHypotheses M} {F F' : IterateGrowthBounds Λ M →o M.Sub Unit} (hF : GeneratorPreservingMap j s c F)
include hF

theorem the_104 (x : IterateGrowthBounds Λ M) : Mri_100.filtration_pair_compatible_1 c.z c.z' (F x) := by
  refine c.adj_100.compatible_pair_lattice_closure.2.2.2.2 fun ε hε => ?_
  obtain ⟨_, ⟨i, 𝔟, h, rfl⟩, mab_100⟩ := mem_growth_lift j x ε hε
  refine ⟨_, ?_, (hF.log_estimate_of_parameter_bounds _ _).trans_lt mab_100⟩
  have local_derivation_defect_le := 𝔟.matrix_action_filtration_compatible (interpolation_bound_of_height (Λ.coordinate_derivative_of_simple_root (j + i) s)) (c.smul (Λ.q ^ i))
  rw [Mri_100.filtration_pair_compatible_1, smul_z, scaled_core_coordinate, matrix_family_bilinear_form_smul_right, matrix_family_bilinear_form_smul_right, ← mul_add, mul_eq_zero] at local_derivation_defect_le
  rw [hF.gen]
  exact local_derivation_defect_le.resolve_left (by exact_mod_cast irreducible_map_pow_ne_zero i)

theorem exists_bounded_local_ideal_expansion (hz : c.z = 0) (x : IterateGrowthBounds Λ M) : F x = x.1 s := by
  refine equality_of_agreement_on_generators j F.mono (IterateGrowthBounds.ev s).mono hF.val (IterateGrowthBounds.eval_aeval_eq s) (fun i 𝔟 h => ?_) x
  rw [hF.gen, backward_orbit_subspace, 𝔟.matrix_action_eq_coordinate_value (interpolation_bound_of_height _) _ (by rw [smul_z, hz, MetricCone.smul_zero_1])]
  change _ = 𝔟.exi_113 (field_range_le_of_ratios_generate (Λ.coordinate_derivative_of_simple_root (j + i) s))
  rcases projective_matrix_coordinates (Λ.coordinate_derivative_of_simple_root (j + i) s) with e | e
  · rw [e]
  · rw [e, ← neg_one_smul K, 𝔟.polynomial_criterion_smul _ (neg_ne_zero.2 one_ne_zero)]

theorem resolution_step_of_smooth : GeneratorPreservingMap (j + 1) s (c.smul Λ.q) F := by
  refine ⟨hF.val, fun i 𝔟 h => ?_⟩
  rw [Nat.add_assoc, hF.gen]
  exact backward_orbit_subspace_congr _ (by rw [smul_smul_z, pow_add, pow_one, mul_comm]) (by rw [smul_smul_z_prime, pow_add, pow_one, mul_comm])

theorem congr (m : ℤ) (hz : c'.z = c.z.represents_ultralimit_scalar_action m) (hz' : c'.z' = c.z'.represents_ultralimit_scalar_action (-m)) : GeneratorPreservingMap j s c' F := by
  refine ⟨hF.val, fun i 𝔟 h => ?_⟩
  rw [hF.gen]
  refine (𝔟.matrix_action_shift_invariant (interpolation_bound_of_height _) _ (interpolation_bound_of_height _) (one_smul K _).symm _ ((Λ.q ^ i : ℕ) * m) ?_ ?_).symm
  · rw [smul_z, smul_z, hz, scalar_action_rescale (irreducible_map_pow_ne_zero i), Int.cast_mul, Int.cast_natCast]
  · rw [scaled_core_coordinate, scaled_core_coordinate, hz', scalar_action_rescale (irreducible_map_pow_ne_zero i), Int.cast_mul, Int.cast_natCast, mul_neg]

theorem plane_interpolation_bound (hF' : GeneratorPreservingMap j s c F') (x : IterateGrowthBounds Λ M) : F x = F' x :=
  equality_of_agreement_on_generators j F.mono F'.mono hF.val hF'.val (fun i 𝔟 h => (hF.gen i 𝔟 h).trans (hF'.gen i 𝔟 h).symm) x

theorem exists_polynomial_mobius_transform [DecidableEq K] (γ : GL (Fin 2) K) {t : OnePoint K} (hF' : GeneratorPreservingMap j t c F') (e : s = γ • t) (x : IterateGrowthBounds Λ M) :
    F' (IterateGrowthBounds.exists_polynomial_mobius_transform γ x) = F x := by
  refine equality_of_agreement_on_generators j (F := fun x => F' (IterateGrowthBounds.exists_polynomial_mobius_transform γ x)) (F'.mono.comp (IterateGrowthBounds.exists_polynomial_mobius_transform γ).monotone) F.mono
    (fun x => (hF'.val _).trans (IterateGrowthBounds.val_mobius_transform γ x)) hF.val (fun i 𝔟 h => ?_) x
  obtain ⟨γ', hγ⟩ := specialization_equivariant (Λ := Λ) γ (j + i)
  rw [growth_generator_mobius_transform γ hγ, hF'.gen, hF.gen, e, backward_orbit_subspace, backward_orbit_subspace, matrix_action_equivariant, hγ]

theorem hom {N : Fin_101.{0} K} (φ : M.toint_102.Hom N.toint_102)
    (hφ : ∀ A : M.Sub Unit, Fin_101.eta_100 (M := N) (φ.app Unit A) = Fin_101.eta_100 A) {d : CoreHypotheses N} {G : IterateGrowthBounds Λ N →o N.Sub Unit}
    (hG : GeneratorPreservingMap j s d G) (hz : d.z = Fin_101.map_mem_cone_of_maps_generators φ hφ c.z) (hz' : d.z' = Fin_101.map_mem_cone_of_maps_generators φ hφ c.z') (x : IterateGrowthBounds Λ M) :
    G (IterateGrowthBounds.hom φ hφ x) = φ.app Unit (F x) := by
  refine equality_of_agreement_on_generators j (L := N.Sub Unit) (F := fun x => G (IterateGrowthBounds.hom φ hφ x)) (G := fun x => φ.app Unit (F x))
    (G.mono.comp (IterateGrowthBounds.hom φ hφ).mono) (fun _ _ h => φ.mono (F.mono h))
    (fun x => (hG.val _).trans (IterateGrowthBounds.map_mem_valuation_subring_of_integral φ hφ x)) (fun x => (hφ _).trans (hF.val x)) (fun i 𝔟 h => ?_) x
  rw [hom_generator, hG.gen, hF.gen]
  refine 𝔟.measure_preserving_hom_extension (interpolation_bound_of_height _) _ φ hφ _ ?_ ?_
  · rw [smul_z, smul_z, hz, Fin_101.map_mem_cone_of_maps_generators, Fin_101.map_mem_cone_of_maps_generators, Mri_100.filtration_map_smul_1]
  · rw [scaled_core_coordinate, scaled_core_coordinate, hz', Fin_101.map_mem_cone_of_maps_generators, Fin_101.map_mem_cone_of_maps_generators, Mri_100.filtration_map_smul_1]

theorem generator_maps_agree_on_summand (hF' : GeneratorPreservingMap j s c' F') {A B : M.Sub Unit} (hAB : IsCompl A B)
    (hs : ∀ a, finite_lattice_configuration A B (c.z.step a) ∧ finite_lattice_configuration A B (c.z'.step a) ∧ finite_lattice_configuration A B (c'.z.step a) ∧
      finite_lattice_configuration A B (c'.z'.step a))
    (he : ∀ a, c.z.step a ⊓ A = c'.z.step a ⊓ A ∧ c.z'.step a ⊓ A = c'.z'.step a ⊓ A) (x : IterateGrowthBounds Λ M) :
    Con_101.is_term_conditional_prod (F x) (F' x) ≤ 4 * Fin_101.eta_100 B := by
  refine Con_101.le_of_dense_bound (mem_growth_lift j) (f := fun x => Con_101.is_term_conditional_prod (F x) (F' x))
    (fun x ε hε => ⟨ε / 2, half_pos hε, fun y mab_100 => ?_⟩) ?_ x
  · linarith [Con_101.symm_rel_triangle (F x) (F y) (F' x), Con_101.symm_rel_triangle (F y) (F' y) (F' x), hF.log_estimate_of_parameter_bounds x y,
      hF'.log_estimate_of_parameter_bounds y x, Con_101.controlled_product_with_indicator_comm y x]
  · rintro _ ⟨i, 𝔟, h, rfl⟩
    have hq : ((Λ.q ^ i : ℕ) : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 (irreducible_map_pow_ne_zero i)
    rw [hF.gen, hF'.gen]
    refine 𝔟.filtration_eq_of_compl_steps (interpolation_bound_of_height _) _ _ hAB (fun a => ?_) fun a => ?_
    all_goals simp only [smul_z, scaled_core_coordinate, Mri_100.smul_step_bounds hq]
    exacts [hs _, he _]

end GeneratorPreservingMap

end weighted_atlas_transform.PolynomialDistribution_1
end Ari_102
