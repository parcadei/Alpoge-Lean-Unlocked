module
public import P.TorsionCongruenceTransport_M91382
public import P.TorsionMapMatrixApply_M98977

@[expose] public section

namespace Corollaries_1

open WeierstrassCurve WeierstrassCurve.Affine

theorem quadratic_period_endomorphism_bound (hF : sharp_szpiro_conjecture_3) {W : WeierstrassCurve ℂ}
    {L : PeriodPair} (hL : is_period_pair W L) {p : ℕ} [Fact p.Prime]
    {e : (Fin 2 → ZMod p) →+ W.toAffine.Point} (he : torsion_basis_condition W p e) {ω : ℂ}
    {t n : ℤ} (h_loc_7827 : ω ^ 2 = t * ω - n) (ht : t ^ 2 < 4 * n)
    (h_mem_330 : ∀ γ ∈ root_relation_subgroup L L, ∃ a b : ℤ, γ = a + b * ω)
    {Ψ : W.toAffine.Point →+ W.toAffine.Point}
    (hΨ : ∀ z, Ψ (weierstrass_uniformization_point W L z) = weierstrass_uniformization_point W L (ω * z)) (c : ZMod p) :
    torsion_map_matrix e e Ψ ≠ c • 1 := by
  obtain ⟨m, hm⟩ : ∃ m : ℤ, (m : ZMod p) = c := ⟨(c.val : ℤ), by simp⟩
  intro h
  set h_loc_7724 : W.toAffine.Point →+ W.toAffine.Point := Ψ - m • AddMonoidHom.id _ with h_arg_11920
  have h_loc_20096 : ∀ z, h_loc_7724 (weierstrass_uniformization_point W L z) = weierstrass_uniformization_point W L ((ω - m) * z) := by
    intro z
    have hmul : m • weierstrass_uniformization_point W L z = weierstrass_uniformization_point W L (m * z) := by
      rw [← zsmul_eq_mul]
      exact (map_zsmul (uniformization_hom hF hL) m z).symm
    have hsub : weierstrass_uniformization_point W L (ω * z - m * z) =
        weierstrass_uniformization_point W L (ω * z) - weierstrass_uniformization_point W L (m * z) :=
      map_sub (uniformization_hom hF hL) _ _
    rw [sub_mul, hsub, ← hmul, ← hΨ]
    rfl
  have h_loc_5765 : ∀ a, h_loc_7724 (e a) = 0 := by
    intro a
    have h1 := torsion_map_matrix_apply (e₁ := e) he Ψ a
    rw [h, Matrix.smul_mulVec, Matrix.one_mulVec, ← hm, Int.cast_smul_eq_zsmul] at h1
    rw [h_arg_11920, AddMonoidHom.sub_apply, ← h1, AddMonoidHom.smul_apply, AddMonoidHom.id_apply,
      map_zsmul, sub_self]
  obtain ⟨a, b, hab⟩ := h_mem_330 _ ((vanishes_on_basis_iff_period_ratio hF hL hL he h_loc_20096).1 h_loc_5765)
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have h_loc_5482 : ω - m = p * (a + b * ω) := by
    rw [← hab, mul_div_cancel₀ _ hp0]
  have has_fderiv_at_im_of_has_deriv_at : ω.im * (1 - p * b) = 0 := by
    have := congrArg Complex.im h_loc_5482
    simp only [Complex.sub_im, Complex.intCast_im, sub_zero, Complex.mul_im, Complex.natCast_re,
      Complex.add_im, Complex.intCast_re, zero_mul, add_zero, zero_add, Complex.natCast_im,
      Complex.add_re, Complex.mul_re] at this
    linear_combination this
  rcases mul_eq_zero.1 has_fderiv_at_im_of_has_deriv_at with h0 | h0
  ·
    have twisted_real_part_cosine_bound := congrArg Complex.re h_loc_7827
    simp only [pow_two, Complex.mul_re, h0, mul_zero, sub_zero, Complex.sub_re,
      Complex.intCast_re, Complex.intCast_im] at twisted_real_part_cosine_bound
    have ht' : (t : ℝ) ^ 2 < 4 * n := by exact_mod_cast ht
    nlinarith [sq_nonneg (2 * ω.re - t)]
  ·
    have h1 : (p : ℤ) * b = 1 := by
      have : (p : ℝ) * b = 1 := by linarith
      exact_mod_cast this
    have := Int.eq_one_of_mul_eq_one_right (Int.natCast_nonneg p) h1
    exact (Fact.out : p.Prime).one_lt.ne' (by exact_mod_cast this)

end Corollaries_1
