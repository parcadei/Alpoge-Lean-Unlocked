module
public import P.Bounded_M57040
public import P.ResidueCharacterPowPeriod_M78028
public import P.AevalScaledAlgebraMapOfHomogeneous_M28587

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1.RankOneRootRelations

open Matrix Complex w_arith.AnalyticHypotheses

variable {g M : ℕ}

def modular_polynomial_index (κ : height_frame_type g M) (a : Der_100 g M) : polynomial_index_space_1 g :=
  residue_character_component M ^ (κ.2.1 a).val • theta_constant M (κ.1 a)

def characteristic_polynomial_index (κ : height_frame_type g M) (E : Fin g → Der_100 g M) : polynomial_index_space_1 g :=
  residue_character_component M ^ (κ.2.2.1 + ∑ i, κ.2.1 (E i)).val • rank_index_polynomial M (κ.1 ∘ E)

def twist_frame (κ : height_frame_type g M) (f : Frame g M) : polynomial_index_space_1 g :=
  residue_character_component M ^ (κ.2.2.2 + ∑ s, κ.2.1 (f s)).val • frame_index M (κ.1 ∘ f)

private theorem residue_character_pow_period {M : ℕ} (hM : 0 < M) : residue_character_component M ^ (8 * M ^ 2) = 1 := by
  rw [residue_character_component, ← Complex.exp_nat_mul]
  have h : ((8 * M ^ 2 : ℕ) : ℂ) * (2 * Real.pi * I / (8 * M ^ 2)) = 2 * Real.pi * I := by
    have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
    push_cast
    field_simp
  rw [h, Complex.exp_two_pi_mul_I]

private theorem residue_character_pow_val {M : ℕ} (hM : 0 < M) (k : ℕ) :
    residue_character_component M ^ (k : ZMod (8 * M ^ 2)).val = residue_character_component M ^ k := by
  rw [ZMod.val_natCast]
  conv_rhs => rw [← Nat.div_add_mod k (8 * M ^ 2), pow_add, pow_mul, residue_character_pow_period hM, one_pow, one_mul]

private theorem combine_polynomial_indices_smul (c : polynomial_grid g → ℂ) (F : polynomial_grid g → polynomial_index_space_1 g) :
    combine_polynomial_indices (fun s => c s • F s) = (∏ s, c s) • combine_polynomial_indices F := by
  have h : holomorphic_subalgebra.complement_jacobian (fun s => c s • F s) =
      algebraMap ℂ (polynomial_index_space_1 g) (∏ s, c s) * holomorphic_subalgebra.complement_jacobian F := by
    unfold holomorphic_subalgebra.complement_jacobian
    rw [map_prod, ← Matrix.det_mul_column]
    congr 1
    refine Matrix.ext fun s t => ?_
    simp only [Matrix.of_apply]
    rw [Derivation.map_smul, Algebra.smul_def]
  unfold combine_polynomial_indices
  rw [h]
  simp only [Algebra.smul_def]
  ring

theorem theta_constant_transform (hM : 0 < M) (Γ : SmoothDomainSurjection g M) (a : Der_100 g M) :
    Γ.torus_approximation_of_linear_maps (modular_polynomial_index Γ.modular_permutation_data a) = theta_constant M a := by
  rw [modular_polynomial_index, SmoothDomainSurjection.modular_permutation_data, residue_character_pow_val hM, map_smul, ← Γ.theta_constant_transformation a]

theorem modular_rank_eq_index_polynomial (hM : 0 < M) (Γ : SmoothDomainSurjection g M) (E : Fin g → Der_100 g M) :
    Γ.torus_approximation_of_linear_maps (characteristic_polynomial_index Γ.modular_permutation_data E) = rank_index_polynomial M E := by
  have hk : ((Γ.determinant_correction_eq : ZMod (8 * M ^ 2)) + ∑ i, (Γ.exponent (E i) : ZMod (8 * M ^ 2))) =
      ((Γ.determinant_correction_eq + ∑ i, Γ.exponent (E i) : ℕ) : ZMod (8 * M ^ 2)) := by
    push_cast
    rfl
  change Γ.torus_approximation_of_linear_maps (residue_character_component M ^ ((Γ.determinant_correction_eq : ZMod (8 * M ^ 2)) +
    ∑ i, (Γ.exponent (E i) : ZMod (8 * M ^ 2))).val • rank_index_polynomial M (Γ.perm ∘ E)) = _
  rw [hk, residue_character_pow_val hM, map_smul, ← Γ.rank_polynomial_permutation E]

theorem modular_frame_eq_index (hM : 0 < M) (Γ : SmoothDomainSurjection g M) (f : Frame g M) :
    Γ.torus_approximation_of_linear_maps (twist_frame Γ.modular_permutation_data f) = frame_index M f := by
  have key : frame_index M f = residue_character_component M ^ (Γ.det_cases_1 + ∑ s, Γ.exponent (f s)) •
      Γ.torus_approximation_of_linear_maps (frame_index M (Γ.perm ∘ f)) := by
    have hθ : (fun s => theta_constant M (f s)) =
        fun s => residue_character_component M ^ Γ.exponent (f s) • Γ.torus_approximation_of_linear_maps (theta_constant M (Γ.perm (f s))) :=
      funext fun s => Γ.theta_constant_transformation (f s)
    rw [frame_index, hθ, combine_polynomial_indices_smul, Γ.action_combined_polynomial_indices, smul_smul,
      Finset.prod_pow_eq_pow_sum, ← pow_add, add_comm]
    rfl
  have hk : ((Γ.det_cases_1 : ZMod (8 * M ^ 2)) + ∑ s, (Γ.exponent (f s) : ZMod (8 * M ^ 2))) =
      ((Γ.det_cases_1 + ∑ s, Γ.exponent (f s) : ℕ) : ZMod (8 * M ^ 2)) := by
    push_cast
    rfl
  change Γ.torus_approximation_of_linear_maps (residue_character_component M ^ ((Γ.det_cases_1 : ZMod (8 * M ^ 2)) +
    ∑ s, (Γ.exponent (f s) : ZMod (8 * M ^ 2))).val • frame_index M (Γ.perm ∘ f)) = _
  rw [hk, residue_character_pow_val hM, map_smul, ← key]

end w_arith.AbelianHeights_1.RankOneRootRelations
