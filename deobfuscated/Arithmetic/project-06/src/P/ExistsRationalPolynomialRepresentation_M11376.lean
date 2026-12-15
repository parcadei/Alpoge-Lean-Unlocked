module

public import P.NatDegreeUpperHalfPlanePolynomial_M28899
public import P.HeckePowerSumEval_M83248
public import P.ExistsPolynomialWithCoeffsInIdeal_M80859
public import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
public import Mathlib.RingTheory.Polynomial.Vieta

@[expose] public section

open UpperHalfPlane Polynomial ModularForm

open scoped MatrixGroups

noncomputable section

namespace PolynomialMinor

private def modular_function_algebra : Subalgebra ℚ (ℍ → ℂ) :=
  (Polynomial.aeval (R := ℚ) (upper_half_plane_value_2 : ℍ → ℂ)).range

private theorem exists_rational_polynomial_representation {f : ℍ → ℂ} :
    f ∈ modular_function_algebra ↔ ∃ P : ℚ[X], ∀ τ, f τ = (P.map (algebraMap ℚ ℂ)).eval (upper_half_plane_value_2 τ) := by
  refine ⟨fun ⟨P, hP⟩ ↦ ⟨P, fun τ ↦ ?_⟩, fun ⟨P, hP⟩ ↦ ⟨P, funext fun τ ↦ ?_⟩⟩
  · rw [← hP, eval_map_algebraMap]
    exact (aeval_algHom_apply (Pi.evalAlgHom ℚ (fun _ : ℍ ↦ ℂ) τ) upper_half_plane_value_2 P).symm
  · rw [hP, eval_map_algebraMap]
    exact (aeval_algHom_apply (Pi.evalAlgHom ℚ (fun _ : ℍ ↦ ℂ) τ) upper_half_plane_value_2 P).symm

private def iterate_growth_step_1 (m : ℕ) (x : hecke_representatives m) : ℍ → ℂ := fun τ ↦ upper_half_plane_value_2 (hecke_action x τ)

private theorem eval_function_polynomial_apply_1 (m : ℕ) (p : MvPolynomial (hecke_representatives m) ℚ) (τ : ℍ) :
    MvPolynomial.aeval (iterate_growth_step_1 m) p τ = MvPolynomial.aeval (fun x ↦ iterate_growth_step_1 m x τ) p :=
  MvPolynomial.comp_aeval_apply (f := iterate_growth_step_1 m) (Pi.evalAlgHom ℚ (fun _ : ℍ ↦ ℂ) τ) p

private theorem hecke_power_sum_mem (m r : ℕ) :
    MvPolynomial.aeval (iterate_growth_step_1 m) (MvPolynomial.psum (hecke_representatives m) ℚ r) ∈ modular_function_algebra := by
  have h_loc_24996 : MvPolynomial.aeval (iterate_growth_step_1 m) (MvPolynomial.psum (hecke_representatives m) ℚ r) =
      fun τ ↦ ∑ x ∈ hecke_representatives m, upper_half_plane_value_2 (hecke_action x τ) ^ r := by
    funext τ
    rw [eval_function_polynomial_apply_1, ← Finset.sum_coe_sort (hecke_representatives m)]
    simp [MvPolynomial.psum, iterate_growth_step_1]
  rw [h_loc_24996]
  obtain ⟨c, hc⟩ := hecke_power_sum_eval m r
  have hinv : ∀ (γ : SL(2, ℤ)) (τ : ℍ),
      ∑ x ∈ hecke_representatives m, upper_half_plane_value_2 (hecke_action x (γ • τ)) ^ r =
        ∑ x ∈ hecke_representatives m, upper_half_plane_value_2 (hecke_action x τ) ^ r := by
    intro γ τ
    obtain ⟨e, he⟩ := hecke_action_equivariant_up_to_perm m γ
    rw [← Finset.sum_coe_sort (hecke_representatives m), ← Finset.sum_coe_sort (hecke_representatives m)]
    refine Fintype.sum_equiv e _ _ fun x ↦ ?_
    obtain ⟨δ, hδ⟩ := he x
    rw [hδ, modular_value_smul]
  obtain ⟨P, -, -, hP⟩ :=
    exists_polynomial_with_coeffs_in_ideal (⊤ : Ideal ℤ) one_pos hinv (fun _ ↦ Submodule.mem_top) hc
  refine exists_rational_polynomial_representation.mpr ⟨P.map (algebraMap ℤ ℚ), fun τ ↦ (hP τ).trans ?_⟩
  rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq, eval_map_algebraMap]

private theorem hecke_esymm_mem (m k : ℕ) :
    MvPolynomial.aeval (iterate_growth_step_1 m) (MvPolynomial.esymm (hecke_representatives m) ℚ k) ∈ modular_function_algebra := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  rcases k.eq_zero_or_pos with rfl | hk
  · simp [modular_function_algebra.one_mem]
  have h := congrArg (MvPolynomial.aeval (iterate_growth_step_1 m))
    (MvPolynomial.mul_esymm_eq_sum (hecke_representatives m) ℚ k)
  simp only [map_mul, map_natCast, map_pow, map_neg, map_one, map_sum] at h
  have hmem : (k : ℍ → ℂ) *
      MvPolynomial.aeval (iterate_growth_step_1 m) (MvPolynomial.esymm (hecke_representatives m) ℚ k) ∈ modular_function_algebra := by
    rw [h]
    refine mul_mem (pow_mem (neg_mem (one_mem _)) _) (sum_mem fun a ha ↦ ?_)
    exact mul_mem (mul_mem (pow_mem (neg_mem (one_mem _)) _) (ih _ (Finset.mem_filter.mp ha).2))
      (hecke_power_sum_mem m a.2)
  rw [← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℚ] at hmem
  have hk' : (k : ℚ) ≠ 0 := by exact_mod_cast hk.ne'
  simpa [smul_smul, inv_mul_cancel₀ hk'] using modular_function_algebra.smul_mem hmem (k : ℚ)⁻¹

theorem hecke_polynomial_coeff_eval (m k : ℕ) :
    ∃ P : ℚ[X], ∀ τ,
      (upper_half_plane_polynomial m τ).coeff k = (P.map (algebraMap ℚ ℂ)).eval (upper_half_plane_value_2 τ) := by
  refine exists_rational_polynomial_representation (f := fun τ ↦ (upper_half_plane_polynomial m τ).coeff k) |>.mp ?_
  rcases le_or_gt k (hecke_representatives m).card with hk | hk
  · have h : (fun τ ↦ (upper_half_plane_polynomial m τ).coeff k) = (-1) ^ ((hecke_representatives m).card - k) *
        MvPolynomial.aeval (iterate_growth_step_1 m)
          (MvPolynomial.esymm (hecke_representatives m) ℚ ((hecke_representatives m).card - k)) := by
      funext τ
      have height_bound_prod : upper_half_plane_polynomial m τ = ((Finset.univ.val.map fun x : hecke_representatives m ↦
          upper_half_plane_value_2 (hecke_action x τ)).map fun t ↦ X - C t).prod := by
        rw [upper_half_plane_polynomial, ← Finset.prod_coe_sort, Finset.prod_eq_multiset_prod, Multiset.map_map]
        rfl
      have hcard : Multiset.card (Finset.univ.val.map fun x : hecke_representatives m ↦
          upper_half_plane_value_2 (hecke_action x τ)) = (hecke_representatives m).card := by
        rw [Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_coe]
      rw [height_bound_prod, Multiset.prod_X_sub_C_coeff _ (hcard ▸ hk), hcard]
      simp only [Pi.mul_apply, Pi.pow_apply, Pi.neg_apply, Pi.one_apply]
      rw [eval_function_polynomial_apply_1, MvPolynomial.aeval_esymm_eq_multiset_esymm]
      rfl
    rw [h]
    exact mul_mem (pow_mem (neg_mem (one_mem _)) _) (hecke_esymm_mem m _)
  · have h : (fun τ ↦ (upper_half_plane_polynomial m τ).coeff k) = 0 := funext fun τ ↦
      coeff_eq_zero_of_natDegree_lt (by rw [nat_degree_upper_half_plane_polynomial]; exact hk)
    rw [h]
    exact zero_mem _

end PolynomialMinor
