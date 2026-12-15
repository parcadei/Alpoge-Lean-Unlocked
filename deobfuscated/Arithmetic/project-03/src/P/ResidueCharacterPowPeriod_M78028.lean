module
public import P.TruncatedPolynomialDegree_M78228
public import P.AevalScaledAlgebraMapOfHomogeneous_M28587

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Matrix Complex

variable {g : ℕ}

open w_arith.AnalyticHypotheses

def SmoothDomainSurjection.modular_permutation_data {M : ℕ} (Γ : SmoothDomainSurjection g M) : Equiv.Perm (Der_100 g M) ×
    (Der_100 g M → ZMod (8 * M ^ 2)) × ZMod (8 * M ^ 2) × ZMod (8 * M ^ 2) :=
  (Γ.perm, fun a => (Γ.exponent a : ZMod (8 * M ^ 2)), (Γ.determinant_correction_eq : ZMod (8 * M ^ 2)),
    (Γ.det_cases_1 : ZMod (8 * M ^ 2)))

private theorem residue_character_ne_zero_1 (M : ℕ) : residue_character_component M ≠ 0 := exp_ne_zero _

private theorem residue_character_pow_period {M : ℕ} (hM : 0 < M) : residue_character_component M ^ (8 * M ^ 2) = 1 := by
  have hN : ((8 * M ^ 2 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : 8 * M ^ 2 ≠ 0)
  rw [residue_character_component, ← Complex.exp_nat_mul]
  have h : ((8 * M ^ 2 : ℕ) : ℂ) * (2 * Real.pi * I / (8 * M ^ 2)) = 2 * Real.pi * I := by
    have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
    push_cast
    field_simp
  rw [h, Complex.exp_two_pi_mul_I]

private theorem residue_character_pow_eq_of_congr {M : ℕ} (hM : 0 < M) {n m : ℕ}
    (h : (n : ZMod (8 * M ^ 2)) = m) : residue_character_component M ^ n = residue_character_component M ^ m := by
  rw [ZMod.natCast_eq_natCast_iff'] at h
  rw [← Nat.div_add_mod n (8 * M ^ 2), ← Nat.div_add_mod m (8 * M ^ 2), pow_add, pow_add,
    pow_mul (residue_character_component M) (8 * M ^ 2), pow_mul (residue_character_component M) (8 * M ^ 2), residue_character_pow_period hM, one_pow, one_pow, h]

private theorem residue_character_pow_smul_cancel {M n : ℕ} {F G : polynomial_index_space_1 g}
    (h : residue_character_component M ^ n • F = residue_character_component M ^ n • G) : F = G := by
  have hc : residue_character_component M ^ n ≠ 0 := pow_ne_zero n (residue_character_ne_zero_1 M)
  have h' := congrArg (fun H : polynomial_index_space_1 g => (residue_character_component M ^ n)⁻¹ • H) h
  simpa only [smul_smul, inv_mul_cancel₀ hc, one_smul] using h'

private theorem theta_constant_approximation_eq {M : ℕ} (hM : 0 < M) {Γ Γ' : SmoothDomainSurjection g M}
    (h : Γ.modular_permutation_data = Γ'.modular_permutation_data) (b : Der_100 g M) :
    Γ.torus_approximation_of_linear_maps (theta_constant M b) = Γ'.torus_approximation_of_linear_maps (theta_constant M b) := by
  have h_le_562 : Γ.perm = Γ'.perm := congrArg Prod.fst h
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : ∀ a, (Γ.exponent a : ZMod (8 * M ^ 2)) = Γ'.exponent a := fun a =>
    congrFun (congrArg (fun k => k.2.1) h) a
  set a := Γ.perm.symm b
  have h1 := Γ.theta_constant_transformation a
  have h2 := Γ'.theta_constant_transformation a
  have hb : Γ.perm a = b := Γ.perm.apply_symm_apply b
  have hb' : Γ'.perm a = b := h_le_562 ▸ hb
  rw [hb] at h1
  rw [hb', ← residue_character_pow_eq_of_congr hM (parabolic_lie_automorphism_exp_of_nilpotent_ad a)] at h2
  exact residue_character_pow_smul_cancel (h1.symm.trans h2)

private theorem torus_approximation_congr {M : ℕ} (hM : 0 < M) {Γ Γ' : SmoothDomainSurjection g M}
    (h : Γ.modular_permutation_data = Γ'.modular_permutation_data) (E : Fin g → Der_100 g M) :
    Γ.torus_approximation_of_linear_maps (rank_index_polynomial M E) = Γ'.torus_approximation_of_linear_maps (rank_index_polynomial M E) := by
  have h_le_562 : Γ.perm = Γ'.perm := congrArg Prod.fst h
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : ∀ a, (Γ.exponent a : ZMod (8 * M ^ 2)) = Γ'.exponent a := fun a =>
    congrFun (congrArg (fun k => k.2.1) h) a
  have h_loc_14348 : (Γ.determinant_correction_eq : ZMod (8 * M ^ 2)) = Γ'.determinant_correction_eq := congrArg (fun k => k.2.2.1) h
  set E' := Γ.perm.symm ∘ E
  have h1 := Γ.rank_polynomial_permutation E'
  have h2 := Γ'.rank_polynomial_permutation E'
  have hb : Γ.perm ∘ E' = E := funext fun j => Γ.perm.apply_symm_apply (E j)
  have hb' : Γ'.perm ∘ E' = E := h_le_562 ▸ hb
  have hsum : ((Γ.determinant_correction_eq + ∑ i, Γ.exponent (E' i) : ℕ) : ZMod (8 * M ^ 2)) =
      ((Γ'.determinant_correction_eq + ∑ i, Γ'.exponent (E' i) : ℕ) : ZMod (8 * M ^ 2)) := by
    push_cast
    rw [h_loc_14348]
    simp only [parabolic_lie_automorphism_exp_of_nilpotent_ad]
  rw [hb] at h1
  rw [hb', ← residue_character_pow_eq_of_congr hM hsum] at h2
  exact residue_character_pow_smul_cancel (h1.symm.trans h2)

theorem SmoothDomainSurjection.torus_approximation_eq {M : ℕ} (hM : 0 < M) {Γ Γ' : SmoothDomainSurjection g M}
    (h : Γ.modular_permutation_data = Γ'.modular_permutation_data) {F : polynomial_index_space_1 g} (hF : F ∈ rational_polynomial_subalgebra g M) : Γ.torus_approximation_of_linear_maps F = Γ'.torus_approximation_of_linear_maps F := by
  have hvol : (Γ.det_cases_1 : ZMod (8 * M ^ 2)) = Γ'.det_cases_1 := congrArg (fun k => k.2.2.2) h
  refine rational_polynomial_subalgebra_induction (p := fun F => Γ.torus_approximation_of_linear_maps F = Γ'.torus_approximation_of_linear_maps F) ?_ ?_ ?_ ?_ ?_ ?_ ?_ F hF
  · rw [AlgHom.commutes, AlgHom.commutes]
  · intro q
    rw [IsScalarTower.algebraMap_apply ℚ ℂ (polynomial_index_space_1 g), AlgHom.commutes, AlgHom.commutes]
  · exact theta_constant_approximation_eq hM h
  · exact torus_approximation_congr hM h
  · intro F G _ _ hF hG
    simp only [map_add, hF, hG]
  · intro F G _ _ hF hG
    simp only [map_mul, hF, hG]
  · intro F _ hF f i
    set v := Function.update (fun s => theta_constant M (f s)) i F
    have wed_100 : (fun s => Γ.torus_approximation_of_linear_maps (v s)) = fun s => Γ'.torus_approximation_of_linear_maps (v s) := by
      funext s
      rcases eq_or_ne s i with rfl | hs
      · simp only [v, Function.update_self, hF]
      · simp only [v, Function.update_of_ne hs]
        exact theta_constant_approximation_eq hM h (f s)
    have h1 := Γ.action_combined_polynomial_indices v
    have h2 := Γ'.action_combined_polynomial_indices v
    rw [wed_100, h2, residue_character_pow_eq_of_congr hM hvol] at h1
    exact residue_character_pow_smul_cancel h1.symm

end w_arith.AbelianHeights_1
