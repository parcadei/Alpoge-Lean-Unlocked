module
public import P.DisjointAverageNormDistBounds_M17296
public import P.ExistsAdjoinCoeffsOfValuationCover_M41085

@[expose] public section

noncomputable section
namespace Ari_102.PrimeLocalAnalysis
open int_102 weighted_atlas_transform Matrix
variable {K : Type} [Field K] {M : Fin_101.{0} K} {O : M.Sub Unit}

namespace SquareSummableGrading
variable (G : SquareSummableGrading M) (h : ∀ i, Stab (G.π i) O)

def exists_factor_cyclic_quotient : SquareSummableGrading (weighted_atlas_transform.sq_le_sum_norm_pow_sq ⊤ O le_top) where
  π i := to_admissible_endomorphisms O ⟨G.π i, h i⟩
  idem i := by rw [← map_mul]; exact congrArg _ (Subtype.ext (G.idem i))
  ske_100 i j hij := by rw [← map_mul, ← map_zero (to_admissible_endomorphisms O)]; exact congrArg _ (Subtype.ext (G.ske_100 i j hij))
  total := by simp only [residue_specialization_restrict, ← residue_specialization_isup, G.total, residue_specialization_top]
  sq := G.sq.of_nonneg_of_le (fun _ => mul_nonneg (sq_nonneg _) (Fin_101.subspace_measure_nonneg_1 _)) fun i =>
    mul_le_mul_of_nonneg_left (by rw [residue_specialization_restrict]; exact specialization_measure_le _) (sq_nonneg _)

theorem cyclic_quotient_projection_apply (i : ℤ) : (G.exists_factor_cyclic_quotient h).π i = to_admissible_endomorphisms O ⟨G.π i, h i⟩ := rfl

theorem local_contribution_eq_specialization (i : ℤ) : (G.exists_factor_cyclic_quotient h).finrank_le_sum_local_contributions i = exists_residue_specialization ⊤ O le_top Unit (G.finrank_le_sum_local_contributions i) := by
  show ⨆ l ≥ i, res_100 (to_admissible_endomorphisms O ⟨G.π l, h l⟩) = exists_residue_specialization ⊤ O le_top Unit (⨆ l ≥ i, res_100 (G.π l))
  simp only [residue_specialization_restrict, residue_specialization_isup]

theorem boundary_weight_specialization (i : ℤ) : (G.exists_factor_cyclic_quotient h).weight_lt_of_boundary_bound i = exists_residue_specialization ⊤ O le_top Unit (G.weight_lt_of_boundary_bound i) := by
  show ⨆ l < i, res_100 (to_admissible_endomorphisms O ⟨G.π l, h l⟩) = exists_residue_specialization ⊤ O le_top Unit (⨆ l < i, res_100 (G.π l))
  simp only [residue_specialization_restrict, residue_specialization_isup]

theorem cyclic_quotient_apply (φ : ℤ → K) (hφ : Stab (G.fif_100 φ) O) : to_admissible_endomorphisms O ⟨G.fif_100 φ, hφ⟩ = (G.exists_factor_cyclic_quotient h).fif_100 φ :=
  (G.exists_factor_cyclic_quotient h).ext_of_mul_proj_eq fun i => by
    rw [spectral_sum_mul_projection, cyclic_quotient_projection_apply, ← map_mul, ← map_smul]
    exact congrArg _ (Subtype.ext (G.spectral_sum_mul_projection φ i))

theorem cyclic_quotient_comparison {n : ℕ} (h₁ : G.finrank_le_sum_local_contributions n ≤ O) (h₂ : G.weight_lt_of_boundary_bound (-n) ≤ O) : (G.exists_factor_cyclic_quotient h).DifferentialComparisonFamily n := fun i hi => by
  rw [cyclic_quotient_projection_apply]
  exact admissible_endomorphism_eq_zero_of_le (hi.elim (fun hl => (G.representation_le_weight_of_lt hl).trans h₂) fun hg => (G.restrict_representation_le hg).trans h₁)
end SquareSummableGrading

namespace GradedOperatorFamilies
variable {S : GradedOperatorFamilies M} {T : M.Sub Unit}

theorem UniformTestBounds.stab_upper_unipotent (h : S.UniformTestBounds T) (α : K) : Stab (S.u α) T :=
  S.graded_shift_relations_of_family.trace_span_of_paired_scalars h.1 (fun l => (h.2 l).1) α

theorem UniformTestBounds.stab_lower_unipotent (h : S.UniformTestBounds T) (β : K) : Stab (S.v β) T :=
  S.finite_cover_of_zero_mem.trace_span_of_paired_scalars h.1 (fun l => (h.2 l).2) β

def exists_factor_cyclic_quotient (S : GradedOperatorFamilies M) (h : S.UniformTestBounds O) : GradedOperatorFamilies (weighted_atlas_transform.sq_le_sum_norm_pow_sq ⊤ O le_top) where
  toSquareSummableGrading := S.toSquareSummableGrading.exists_factor_cyclic_quotient h.1
  U l := to_admissible_endomorphisms O ⟨S.U l, (h.2 l).1⟩
  V l := to_admissible_endomorphisms O ⟨S.V l, (h.2 l).2⟩
  u α := to_admissible_endomorphisms O ⟨S.u α, h.stab_upper_unipotent α⟩
  v β := to_admissible_endomorphisms O ⟨S.v β, h.stab_lower_unipotent β⟩
  U_zero := (congrArg _ (Subtype.ext S.U_zero)).trans (map_one _)
  value_zero_1 := (congrArg _ (Subtype.ext S.value_zero_1)).trans (map_one _)
  nat_degree_le_of_embedding i l := by
    simp only [SquareSummableGrading.cyclic_quotient_projection_apply, ← map_mul]
    exact congrArg _ (Subtype.ext (S.nat_degree_le_of_embedding i l))
  projection_mul_eq_mul_projection i l := by
    simp only [SquareSummableGrading.cyclic_quotient_projection_apply, ← map_mul]
    exact congrArg _ (Subtype.ext (S.projection_mul_eq_mul_projection i l))
  proj_mul_u_mul_proj α i l := by
    simp only [SquareSummableGrading.cyclic_quotient_projection_apply, ← map_mul, ← map_smul]
    exact congrArg _ (Subtype.ext (S.proj_mul_u_mul_proj α i l))
  update_mem_of_im_gt α i j hij := by
    simp only [SquareSummableGrading.cyclic_quotient_projection_apply, ← map_mul]
    exact (congrArg _ (Subtype.ext (S.update_mem_of_im_gt α i j hij))).trans (map_zero _)
  proj_mul_v_mul_proj β i l := by
    simp only [SquareSummableGrading.cyclic_quotient_projection_apply, ← map_mul, ← map_smul]
    exact congrArg _ (Subtype.ext (S.proj_mul_v_mul_proj β i l))
  off_diagonal_vanishes β i j hij := by
    simp only [SquareSummableGrading.cyclic_quotient_projection_apply, ← map_mul]
    exact (congrArg _ (Subtype.ext (S.off_diagonal_vanishes β i j hij))).trans (map_zero _)
  map_add_eq_mul_2 α β := (congrArg _ (Subtype.ext (S.map_add_eq_mul_2 α β))).trans (map_mul _ _ _)
  map_add_1 α β := (congrArg _ (Subtype.ext (S.map_add_1 α β))).trans (map_mul _ _ _)
  join i := by
    rw [SquareSummableGrading.local_contribution_eq_specialization, SquareSummableGrading.boundary_weight_specialization, specialization_endomorphism_eq, specialization_endomorphism_eq]
    exact congrArg _ (S.join i)

theorem UniformTestBounds.exists_factor_cyclic_quotient (h : S.UniformTestBounds O) (hT : S.UniformTestBounds T) : (S.exists_factor_cyclic_quotient h).UniformTestBounds (exists_residue_specialization ⊤ O le_top Unit T) :=
  ⟨fun i => Stab.disjoint_average_norm_dist_bounds (f := ⟨S.π i, h.1 i⟩) (hT.1 i),
    fun l => ⟨Stab.disjoint_average_norm_dist_bounds (f := ⟨S.U l, (h.2 l).1⟩) (hT.2 l).1, Stab.disjoint_average_norm_dist_bounds (f := ⟨S.V l, (h.2 l).2⟩) (hT.2 l).2⟩⟩
end GradedOperatorFamilies

namespace SpecialLinearAction
variable (S : SpecialLinearAction M) (h : S.UniformTestBounds O) (hρ : ∀ g, Stab (S.ρ g).1 O)

def special_linear_representation : SpecialLinearGroup (Fin 2) K →* stabilizer_subalgebra O :=
  ((Units.coeHom _).comp S.ρ).codRestrict (stabilizer_subalgebra O) hρ

def exists_factor_cyclic_quotient : SpecialLinearAction (weighted_atlas_transform.sq_le_sum_norm_pow_sq ⊤ O le_top) where
  toGradedOperatorFamilies := S.toGradedOperatorFamilies.exists_factor_cyclic_quotient h
  ρ := ((to_admissible_endomorphisms O).toRingHom.toMonoidHom.comp (S.special_linear_representation hρ)).toHomUnits
  representation_eq_sum_smul α := congrArg (to_admissible_endomorphisms O) (Subtype.ext (S.representation_eq_sum_smul α))
  unipotent_expansion β := congrArg (to_admissible_endomorphisms O) (Subtype.ext (S.unipotent_expansion β))
  torus_weight_expansion t := (congrArg (to_admissible_endomorphisms O) (Subtype.ext (S.torus_weight_expansion t))).trans
    (S.toSquareSummableGrading.cyclic_quotient_apply h.1 _ (S.torus_weight_expansion t ▸ hρ (diagonal_unit t)))

theorem expansion_coeff_specialization (s : OnePoint K) : (S.exists_factor_cyclic_quotient h hρ).exists_compatible_valuation_family s = constant_coeff_mem_range_of_expansion ⊤ O le_top (S.exists_compatible_valuation_family s) := by
  refine Mri_100.ext (funext fun a => ?_)
  show (exists_generic_factorization _ _).step a = exists_residue_specialization ⊤ O le_top Unit ((exists_generic_factorization _ _).step a)
  rw [step_transform, step_transform, SquareSummableGrading.coordinate_weight_step_eq_ceil, SquareSummableGrading.coordinate_weight_step_eq_ceil]
  show Sub.transform_submodule (to_admissible_endomorphisms O (S.special_linear_representation hρ (projective_point_representative s))) ((S.toSquareSummableGrading.exists_factor_cyclic_quotient h.1).finrank_le_sum_local_contributions _) = _
  rw [SquareSummableGrading.local_contribution_eq_specialization, specialization_endomorphism_eq]
  rfl
end SpecialLinearAction
end Ari_102.PrimeLocalAnalysis
