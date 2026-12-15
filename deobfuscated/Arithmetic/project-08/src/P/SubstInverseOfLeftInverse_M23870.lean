module

public import P.WeierstrassCompletionCondition_M78359

@[expose] public section

namespace Corollaries_1

open PowerSeries

private theorem subst_inverse_of_left_inverse {K : Type} [Field K] {φ ψ : K⟦X⟧}
    (h0 : constantCoeff φ = 0) (h1 : coeff 1 φ ≠ 0) (h : PowerSeries.subst φ ψ = X) :
    PowerSeries.subst ψ φ = X := by
  have hu : IsUnit (coeff 1 φ) := h1.isUnit
  have hχ : HasSubst (φ.substInvOfIsUnit hu) := HasSubst.substInvOfIsUnit φ hu
  have hr : PowerSeries.subst (φ.substInvOfIsUnit hu) φ = X :=
    φ.subst_substInvOfIsUnit_right h0 hu
  have key := subst_comp_subst_apply (R := K) (HasSubst.of_constantCoeff_zero' h0) hχ ψ
  rw [h, subst_X hχ, hr, X_subst] at key
  rw [← key]
  exact hr

private theorem schwarzian_j_cross_identity {K : Type} [Field K] (x y a b c p q r : K⟦X⟧)
    (H : (2 * a * c - 3 * b ^ 2) * (y ^ 2 * (y - 1728) ^ 2 * (x ^ 2 * (x - 1728) ^ 2)) +
        a ^ 4 * (x ^ 2 - 1968 * x + 2654208) * (y ^ 2 * (y - 1728) ^ 2) =
        a ^ 2 * (y ^ 2 - 1968 * y + 2654208) * (x ^ 2 * (x - 1728) ^ 2))
    (h1 : a * p = 1) (h2 : b * p ^ 3 = -q) (h3 : c * p ^ 4 + 3 * b * p ^ 2 * q = -r) :
    (2 * p * r - 3 * q ^ 2) * (x ^ 2 * (x - 1728) ^ 2 * (y ^ 2 * (y - 1728) ^ 2)) +
        p ^ 4 * (y ^ 2 - 1968 * y + 2654208) * (x ^ 2 * (x - 1728) ^ 2) =
      p ^ 2 * (x ^ 2 - 1968 * x + 2654208) * (y ^ 2 * (y - 1728) ^ 2) := by
  linear_combination (-p ^ 6) * H +
    (2 * c * p ^ 5 * (x ^ 2 * (x - 1728) ^ 2 * (y ^ 2 * (y - 1728) ^ 2)) +
      p ^ 2 * (a * p + 1) * (a ^ 2 * p ^ 2 + 1) *
        ((x ^ 2 - 1968 * x + 2654208) * (y ^ 2 * (y - 1728) ^ 2)) -
      p ^ 4 * (a * p + 1) * ((y ^ 2 - 1968 * y + 2654208) * (x ^ 2 * (x - 1728) ^ 2))) * h1 +
    2 * p * (x ^ 2 * (x - 1728) ^ 2 * (y ^ 2 * (y - 1728) ^ 2)) * h3 -
    3 * (b * p ^ 3 + q) * (x ^ 2 * (x - 1728) ^ 2 * (y ^ 2 * (y - 1728) ^ 2)) * h2

theorem field_differential_identity : weierstrass_extension_condition_1 := by
  intro K _ _ j₀ u φ ψ _ hu hφ h_ne_zero_999 hψφ
  obtain ⟨h_le_170, hφ1, h_loc_13238⟩ := hφ
  have hψ : HasSubst ψ := HasSubst.of_constantCoeff_zero' h_ne_zero_999
  have hφψ : PowerSeries.subst ψ φ = X := subst_inverse_of_left_inverse h_le_170 (hφ1 ▸ hu) hψφ
  set σ := substAlgHom (R := K) hψ with hσ
  have h_loc_23633 : ∀ f : K⟦X⟧, σ f = PowerSeries.subst ψ f := fun f => by
    rw [hσ, coe_substAlgHom]
  have chain : ∀ f : K⟦X⟧, derivative (σ f) = σ (derivative f) * derivative ψ := fun f => by
    rw [h_loc_23633, h_loc_23633, derivative_subst hψ]
  have h1 : σ (derivative φ) * derivative ψ = 1 := by
    rw [← chain, h_loc_23633, hφψ, derivative_X]
  have hb : derivative (σ (derivative φ)) = σ (derivative (derivative φ)) * derivative ψ :=
    chain _
  have hc : derivative (σ (derivative (derivative φ))) =
      σ (derivative (derivative (derivative φ))) * derivative ψ := chain _
  have h2 : σ (derivative (derivative φ)) * derivative ψ ^ 3 = -derivative (derivative ψ) := by
    have e := congrArg derivative h1
    rw [Derivation.leibniz, hb, Derivation.map_one_eq_zero, smul_eq_mul, smul_eq_mul] at e
    linear_combination derivative ψ * e - derivative (derivative ψ) * h1
  have h3 : σ (derivative (derivative (derivative φ))) * derivative ψ ^ 4 +
      3 * σ (derivative (derivative φ)) * derivative ψ ^ 2 * derivative (derivative ψ) =
      -derivative (derivative (derivative ψ)) := by
    have e := congrArg derivative h2
    rw [Derivation.leibniz, Derivation.leibniz_pow, hc, map_neg, smul_eq_mul, smul_eq_mul,
      nsmul_eq_mul] at e
    linear_combination e
  have hX : σ X = ψ := by rw [h_loc_23633, subst_X hψ]
  have h_loc_6306 : σ φ = X := by rw [h_loc_23633, hφψ]
  have hC : σ (C (j₀ : K)) = C (j₀ : K) := by rw [h_loc_23633, subst_C]; rfl
  have H := congrArg σ (h_loc_13238 _ _ rfl rfl)
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, hX, h_loc_6306, hC] at H
  have hcc : ∀ f : K⟦X⟧, constantCoeff (σ f) = constantCoeff f := fun f => by
    rw [h_loc_23633]
    exact constantCoeff_subst_of_constantCoeff_zero h_ne_zero_999 f
  have hd : ∀ f : K⟦X⟧, constantCoeff (derivative f) = coeff 1 f := fun f => by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_derivative]
    simp
  have hu1 : u * coeff 1 ψ = 1 := by
    have e := congrArg constantCoeff h1
    rwa [map_mul, hcc, hd, hd, hφ1, map_one] at e
  refine ⟨h_ne_zero_999, eq_inv_of_mul_eq_one_right hu1, fun x y hx hy => ?_⟩
  subst hx hy
  exact schwarzian_j_cross_identity _ _ _ _ _ _ _ _ H h1 h2 h3

end Corollaries_1
