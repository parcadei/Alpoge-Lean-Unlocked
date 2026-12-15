module

public import P.SomeMemNonsingularPointsIff_M46548

@[expose] public section

namespace Corollaries_1

open Corollaries_1.ConductorCount_1 WeierstrassCurve

variable {p : ℕ} [Fact p.Prime]

private theorem padic_pow_dvd_iff_norm_le (z : ℤ_[p]) (k : ℕ) :
    (p : ℤ_[p]) ^ k ∣ z ↔ ‖(z : ℚ_[p])‖ ≤ (p : ℝ) ^ (-(k : ℤ)) := by
  rw [← PadicInt.norm_def, PadicInt.norm_le_pow_iff_mem_span_pow, Ideal.mem_span_singleton]

private theorem norm_ge_of_not_padic_pow_dvd {z : ℤ_[p]} {k : ℕ}
    (h : ¬ (p : ℤ_[p]) ^ (k + 1) ∣ z) : (p : ℝ) ^ (-(k : ℤ)) ≤ ‖(z : ℚ_[p])‖ := by
  rw [padic_pow_dvd_iff_norm_le, ← PadicInt.norm_def] at h
  rw [← PadicInt.norm_def, ← not_lt, PadicInt.norm_lt_pow_iff_norm_le_pow_sub_one]
  convert h using 3
  push_cast
  ring

private def padic_points_over_set (W : WeierstrassCurve ℤ_[p]) (A : Set ℤ_[p]) :
    Set (W.baseChange ℚ_[p]).toAffine.Point :=
  {P | ∃ x y : ℤ_[p], padic_point_condition W x y ∧ x ∈ A ∧ ∃ h, P = .some (x : ℚ_[p]) (y : ℚ_[p]) h}

private theorem padic_point_condition_neg {W : WeierstrassCurve ℤ_[p]}
    (hW : HasCoefficientOrders_1 W 1 1 1 1 1) {x y : ℤ_[p]} (hc : padic_point_condition W x y)
    (h : (W.baseChange ℚ_[p]).toAffine.Nonsingular x y) :
    padic_point_condition W x (-y - W.a₁ * x - W.a₃) ∧ ∃ h',
      -(.some (x : ℚ_[p]) (y : ℚ_[p]) h : (W.baseChange ℚ_[p]).toAffine.Point) =
        .some (x : ℚ_[p]) ((-y - W.a₁ * x - W.a₃ : ℤ_[p]) : ℚ_[p]) h' := by
  obtain ⟨ha₁, -, ha₃, -, -⟩ := hW
  rw [pow_one] at ha₁ ha₃
  have hy : (W.baseChange ℚ_[p]).toAffine.negY x y = ((-y - W.a₁ * x - W.a₃ : ℤ_[p]) : ℚ_[p]) := by
    simp [Affine.negY, PadicInt.algebraMap_apply]
  refine ⟨⟨(Affine.equation_neg x y).2 hc.1, hc.2.1,
    ((dvd_neg.2 hc.2.2).sub (dvd_mul_of_dvd_left ha₁ _)).sub ha₃⟩,
    hy ▸ (Affine.nonsingular_neg _ _).2 h, ?_⟩
  rw [Affine.Point.neg_some]
  congr 1

open Classical in
theorem weierstrass_prime_ideal_theorem : weierstrass_prime_condition_18 := by
  intro h_le_5208 h_loc_23042 h_loc_8475 p _ W m hW ⟨S, T, hS, hT, hcov, hlen⟩
  have hsub : nonsingularPoints_1 W ⊆ AddSubgroup.closure (nonsingularPoints_1 W) :=
    AddSubgroup.subset_closure
  have hr (k : ℕ) : (0 : ℝ) < (p : ℝ) ^ (-(k : ℤ)) :=
    zpow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _
  have hlt {x y : ℤ_[p]} (hc : padic_point_condition W x y) : ‖(x : ℚ_[p])‖ < 1 :=
    (PadicInt.norm_lt_one_iff_dvd x).2 hc.2.1
  refine (h_le_5208 _ (AddSubgroup.closure (nonsingularPoints_1 W)) (S.map (padic_points_over_set W))
    (T.map (padic_points_over_set W)) ?_ ?_ ?_).imp_right fun h ↦ h.trans ?_
  · simp only [List.mem_map]
    rintro _ ⟨A, hA, rfl⟩ _ ⟨x₁, y₁, hc₁, hx₁, h₁, rfl⟩ _ ⟨x₂, y₂, hc₂, hx₂, h₂, rfl⟩
    obtain ⟨h_le_3537, h₂', he⟩ := padic_point_condition_neg hW hc₂ h₂
    obtain ⟨k, hD, hN⟩ := hS A hA _ _ _ _ hc₁ h_le_3537 hx₁ hx₂
    rw [sub_eq_add_neg, he]
    refine hsub (h_loc_8475 p W _ _ _ _ h₁ h₂' _ hW (hlt hc₁) (hlt hc₂) (hr k) (Or.inr ⟨?_, ?_⟩))
    · exact_mod_cast (padic_pow_dvd_iff_norm_le _ k).1 hD
    · exact_mod_cast norm_ge_of_not_padic_pow_dvd hN
  · simp only [List.mem_map]
    rintro _ ⟨B, hB, rfl⟩ _ ⟨x₁, y₁, hc₁, hx₁, h₁, rfl⟩ _ ⟨x₂, y₂, hc₂, hx₂, h₂, rfl⟩
    obtain ⟨k, hk⟩ := hT B hB
    obtain ⟨-, h₂', he⟩ := padic_point_condition_neg hW hc₂ h₂
    have hx : ‖(x₁ : ℚ_[p]) - x₂‖ ≤ (p : ℝ) ^ (-(k : ℤ)) := by
      exact_mod_cast (padic_pow_dvd_iff_norm_le _ k).1 (dvd_sub (hk x₁ y₁ hc₁ hx₁).1 (hk x₂ y₂ hc₂ hx₂).1)
    by_cases hy : (p : ℤ_[p]) ^ (k + 1) ∣ y₁ - y₂
    · left
      have hy' : ¬ (p : ℤ_[p]) ^ (k + 1) ∣ y₁ - (-y₂ - W.a₁ * x₂ - W.a₃) := fun h =>
        (hk x₂ y₂ hc₂ hx₂).2 (by convert dvd_sub h hy using 1; ring)
      rw [sub_eq_add_neg, he]
      refine hsub (h_loc_8475 p W _ _ _ _ h₁ h₂' _ hW (hlt hc₁) (hlt hc₂) (hr k) (Or.inl ⟨hx, ?_⟩))
      exact_mod_cast norm_ge_of_not_padic_pow_dvd hy'
    · right
      refine hsub (h_loc_8475 p W _ _ _ _ h₁ h₂ _ hW (hlt hc₁) (hlt hc₂) (hr k) (Or.inl ⟨hx, ?_⟩))
      exact_mod_cast norm_ge_of_not_padic_pow_dvd hy
  · intro g
    by_cases hg : g ∈ nonsingularPoints_1 W
    · exact Or.inl (hsub hg)
    right
    obtain _ | ⟨x, y, h⟩ := g
    · exact absurd (zero_mem_nonsingular_points W) hg
    rw [some_mem_nonsingular_points_iff, not_not] at hg
    obtain ⟨hx, hy⟩ := h_loc_23042 p W x y hW h.1 hg
    obtain ⟨x, rfl⟩ : ∃ x' : ℤ_[p], (x' : ℚ_[p]) = x := ⟨⟨x, hx.le⟩, rfl⟩
    obtain ⟨y, rfl⟩ : ∃ y' : ℤ_[p], (y' : ℚ_[p]) = y := ⟨⟨y, hy.le⟩, rfl⟩
    have hc : padic_point_condition W x y :=
      ⟨(Affine.map_equation W (f := algebraMap ℤ_[p] ℚ_[p])
        (fun a b hab => Subtype.ext (by simpa [PadicInt.algebraMap_apply] using hab)) x y).1 h.1,
        (PadicInt.norm_lt_one_iff_dvd x).1 hx, (PadicInt.norm_lt_one_iff_dvd y).1 hy⟩
    exact (hcov x y hc).imp (fun ⟨A, hA, hxA⟩ => ⟨_, List.mem_map_of_mem hA, x, y, hc, hxA, h, rfl⟩)
      fun ⟨B, hB, hxB⟩ => ⟨_, List.mem_map_of_mem hB, x, y, hc, hxB, h, rfl⟩
  · simp only [List.length_map]
    omega

end Corollaries_1
