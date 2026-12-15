module

public import P.SomeMemNonsingularPointsIff_M46548

@[expose] public section

namespace Corollaries_1

open WeierstrassCurve

variable {p : ℕ} [Fact p.Prime]

private theorem padic_reduction_eq_zero_iff_dvd (z : ℤ_[p]) : PadicInt.toZMod z = 0 ↔ ‖z‖ < 1 := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal, PadicInt.mem_nonunits]

private theorem norm_y_le_one_of_norm_x_le_one (W : WeierstrassCurve ℤ_[p]) {x y : ℚ_[p]}
    (h : (W.baseChange ℚ_[p]).toAffine.Equation x y) (hx : ‖x‖ ≤ 1) : ‖y‖ ≤ 1 := by
  set X : ℤ_[p] := ⟨x, hx⟩
  have hX : x = X := rfl
  by_contra! hy
  have hc : ‖((W.a₁ * X + W.a₃ : ℤ_[p]) : ℚ_[p])‖ < ‖y‖ := (PadicInt.norm_le_one _).trans_lt hy
  have log_height_add_le_of_finrank_le : ‖y + ((W.a₁ * X + W.a₃ : ℤ_[p]) : ℚ_[p])‖ = ‖y‖ := by
    rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hc.ne', max_eq_left hc.le]
  have hr : y * (y + ((W.a₁ * X + W.a₃ : ℤ_[p]) : ℚ_[p])) =
      ((X ^ 3 + W.a₂ * X ^ 2 + W.a₄ * X + W.a₆ : ℤ_[p]) : ℚ_[p]) := by
    rw [Affine.equation_iff, hX] at h
    simp only [baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆, PadicInt.algebraMap_apply] at h
    push_cast
    linear_combination h
  have hb : ‖((X ^ 3 + W.a₂ * X ^ 2 + W.a₄ * X + W.a₆ : ℤ_[p]) : ℚ_[p])‖ ≤ 1 :=
    PadicInt.norm_le_one _
  have := congrArg norm hr
  rw [norm_mul, log_height_add_le_of_finrank_le] at this
  nlinarith

private theorem prime_dvd_discriminant_of_singular_reduction (W : WeierstrassCurve ℤ_[p]) {x y : ℚ_[p]}
    (h : (W.baseChange ℚ_[p]).toAffine.Equation x y) (hs : padic_point_condition_1 W x y) :
    (p : ℤ_[p]) ∣ W.Δ := by
  obtain ⟨hx, h_lt_369, h_ne_zero_818⟩ := hs
  set X : ℤ_[p] := ⟨x, hx⟩
  set Y : ℤ_[p] := ⟨y, norm_y_le_one_of_norm_x_le_one W h hx⟩
  have hX : x = algebraMap ℤ_[p] ℚ_[p] X := rfl
  have hY : y = algebraMap ℤ_[p] ℚ_[p] Y := rfl
  rw [hX, hY, baseChange, Affine.map_equation _ (FaithfulSMul.algebraMap_injective _ _)] at h
  have h_loc_17150 : PadicInt.toZMod (2 * Y + W.a₁ * X + W.a₃) = 0 := by
    rw [padic_reduction_eq_zero_iff_dvd, PadicInt.norm_def]
    push_cast
    exact h_lt_369
  have h_loc_24208 : PadicInt.toZMod (W.a₁ * Y - (3 * X ^ 2 + 2 * W.a₂ * X + W.a₄)) = 0 := by
    rw [padic_reduction_eq_zero_iff_dvd, PadicInt.norm_def]
    push_cast
    exact h_ne_zero_818
  by_contra hΔ
  have h_loc_21985 : (W.map PadicInt.toZMod).Δ ≠ 0 := by
    rw [map_Δ, Ne, padic_reduction_eq_zero_iff_dvd, PadicInt.norm_lt_one_iff_dvd]
    exact hΔ
  have hns := ((W.map PadicInt.toZMod).toAffine.equation_iff_nonsingular_of_Δ_ne_zero h_loc_21985).1
    (h.map PadicInt.toZMod)
  rw [Affine.nonsingular_iff'] at hns
  simp only [map_a₁, map_a₂, map_a₃, map_a₄] at hns
  simp only [map_sub, map_add, map_mul, map_pow, map_ofNat] at h_loc_17150 h_loc_24208
  exact hns.2.elim (· h_loc_24208) (· h_loc_17150)

open Classical in
theorem singular_reduction_criterion : local_discriminant_condition_4 := by
  intro p _ W hΔ
  have huniv : nonsingularPoints_1 W = Set.univ :=
    Set.eq_univ_of_forall fun _ _ _ h hP ↦ fun hs ↦ hΔ (prime_dvd_discriminant_of_singular_reduction W h.1 hs)
  rw [localIndex_1, huniv, AddSubgroup.closure_univ, AddSubgroup.index_top]

end Corollaries_1
