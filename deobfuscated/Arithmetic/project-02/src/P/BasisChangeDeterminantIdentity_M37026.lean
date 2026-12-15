import P.IntegralFrameRootEstimate_M87253

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.ArithmeticProducts
open Genus_1

variable {A : Subalgebra ℂ ℂ⸨X⸩} {γ k d : ℕ} {φ f : A} {u : GaloisEquivariantPlaneData k d}

theorem basis_change_determinant_identity (hF : differential_field_condition) (hD : laurent_subalgebra_monic_polynomial_condition) (hA : laurent_subalgebra_condition A γ) (hk : 0 < k) (hu : QuadraticAlgebraPresentation φ f u)
    {b e : Fin k → A} (hb : Dua_100 φ b) {M : Matrix (Fin k) (Fin k) ℂ[X]}
    (he : ∀ a, e a = ∑ a', aeval φ (M a a') * b a') {c c' : ℂ} {χ D : ℂ[X]} (hχ : χ.Monic) (hD' : D.Monic)
    (hM : M.det = C c' * χ) (hg : ∀ T, (homogeneous_system_of_integral_extension φ T).ncard = k → sum_100 φ e T = c * D.eval T) {T : ℂ}
    (hT : (u.F T).Separable) : c' ^ 2 * sum_100 φ b T = c * (monic_of_monic_specializations u.2).eval T := by
  obtain ⟨b₀, x, H⟩ := exists_local_branches hF hA hk hu.1 hu.2.1 hu.2.2.1
  obtain ⟨-, h_loc_2973, hbasis, -⟩ := hD A γ k φ f hA hk hu.1 hu.2.1
  obtain ⟨c'', -, combined_constant_le⟩ := hbasis _ b hu.2.2.2 hb
  have h₁ : C (c' ^ 2 * c'') * (χ ^ 2 * monic_of_monic_specializations u.2) = C c * D :=
    eq_of_infinite_eval_eq _ _ <| infinite_of_finite_compl <| H.cofinite.mono fun T hT => by
      have h := h_loc_2973 b e M T he
      rw [hg T (H.homogeneous_system_ncard hT), combined_constant_le T (H.homogeneous_system_ncard hT), hM] at h
      simp only [eval_mul, eval_C, eval_pow] at h ⊢
      linear_combination -h
  have h₂ : c' ^ 2 * c'' = c := by
    have h := congrArg leadingCoeff h₁
    rwa [leadingCoeff_mul_monic ((hχ.pow 2).mul (specialization_monic _)), leadingCoeff_mul_monic hD', leadingCoeff_C,
      leadingCoeff_C] at h
  rw [combined_constant_le T (H.homogeneous_system_ncard hT), ← mul_assoc, h₂]

theorem power_basis_determinant_of_separable (hF : differential_field_condition) (hA : laurent_subalgebra_condition A γ) (hk : 0 < k) (hu : QuadraticAlgebraPresentation φ f u) {b : Fin k → A}
    {N : Matrix (Fin k) (Fin k) ℂ[X]} (hN : ∀ a : Fin k, f ^ (a : ℕ) = ∑ a', aeval φ (N a a') * b a') {T : ℂ}
    (hT : (u.F T).Separable) : N.det.eval T ≠ 0 := by
  obtain ⟨b₀, x, H⟩ := exists_local_branches hF hA hk hu.1 hu.2.1 hu.2.2.1
  obtain ⟨w, hw, hr⟩ := exists_injective_homogeneous_enumeration hk (H.homogeneous_system_ncard hT)
  have hm : ∀ i, w i ∈ homogeneous_system_of_integral_extension φ T := fun i => hr ▸ mem_range_self i
  have hd : (Matrix.vandermonde fun i => w i f).det = _ :=
    Eq.trans (congrArg Matrix.det (Matrix.ext fun i a => (map_pow (w i) f a).symm)) (det_eval_basis_change hm hN)
  exact left_ne_zero_of_mul <| hd ▸ Matrix.det_vandermonde_ne_zero_iff.2
    fun i j hij => hw ((H.bijOn T hT).injOn (hm i) (hm j) hij)

end w_arith.PolynomialLinearAlgebra_1.ArithmeticProducts
