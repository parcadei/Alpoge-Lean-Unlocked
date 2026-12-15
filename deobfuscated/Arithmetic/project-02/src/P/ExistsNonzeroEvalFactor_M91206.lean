import P.EqOfCofiniteEvalEq_M35663

noncomputable section

open Set Filter Polynomial
open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.ArithmeticProducts
open Genus_1

variable {A : Subalgebra ℂ ℂ⸨X⸩} {γ k d : ℕ} {φ f : A} {b : Fin k → A} {u : GaloisEquivariantPlaneData k d}

theorem Dua_100.change_of_basis_det_nonzero_constant (hb : Dua_100 φ b) {h : Fin k → A} (hh : Dua_100 φ h) {M : Matrix (Fin k) (Fin k) ℂ[X]}
    (hM : ∀ a, h a = ∑ a', aeval φ (M a a') * b a') : ∃ c ≠ (0 : ℂ), M.det = C c := by
  obtain ⟨M', hM'⟩ := hh.projective_matrix_descent b
  have h1 : M' * M = 1 := by
    ext1 a a'
    refine congrFun (hb.polynomial_matrix_weight_eq_add_of_gap_bases (q := (M' * M) a) (q' := (1 : Matrix (Fin k) (Fin k) ℂ[X]) a) ?_) a'
    have h2 : ∑ l, aeval φ ((1 : Matrix (Fin k) (Fin k) ℂ[X]) a l) * b l = b a := by
      simp [Matrix.one_apply, apply_ite (aeval φ)]
    rw [h2, hM' a]
    simp only [hM, Matrix.mul_apply, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm
  obtain ⟨c, hc, e⟩ := Polynomial.isUnit_iff.1 (Matrix.isUnit_det_of_left_inverse h1)
  exact ⟨c, hc.ne_zero, e.symm⟩

theorem pair_decomposition_condition.exists_nonzero_eval_factor (hF : differential_field_condition) (hA : laurent_subalgebra_condition A γ) (hk : 0 < k) (hφ : laurent_series_condition k φ.1)
    (hf : laurent_series_condition (k + 1) f.1) {D : ℂ[X]} (hD : pair_decomposition_condition k φ D) (hb : Dua_100 φ b) :
    ∃ c ≠ (0 : ℂ), ∀ T, (homogeneous_system_of_integral_extension φ T).ncard = k → sum_100 φ b T = c * D.eval T := by
  obtain ⟨b₀, c, hb₀, hc, exi_115⟩ := hD
  obtain ⟨M, hM⟩ := hb₀.projective_matrix_descent b
  obtain ⟨c', hc', dif_105⟩ := hb₀.change_of_basis_det_nonzero_constant hb hM
  obtain ⟨G, hG⟩ := hb₀.gram_det_eq_polynomial_eval hk
  obtain rfl : G = C c * D := eq_of_cofinite_eval_eq <| by
    filter_upwards [exi_115, eventually_fiber_card hF hA hk hφ hf] with T h₁ h₂
    rw [← hG T h₂, h₁, eval_C_mul]
  refine ⟨c' ^ 2 * c, mul_ne_zero (pow_ne_zero _ hc') hc, fun T hT => ?_⟩
  rw [inner_product_change_basis (finite_of_ncard_ne_zero (by omega)) hM, hG T hT, dif_105, eval_C, eval_C_mul, mul_assoc]

theorem exists_unique_monic_decomposition (hF : differential_field_condition) (hA : laurent_subalgebra_condition A γ) (hk : 0 < k) (hφ : laurent_series_condition k φ.1)
    (hf : laurent_series_condition (k + 1) f.1) : ∃! D : ℂ[X], D.Monic ∧ pair_decomposition_condition k φ D := by
  obtain ⟨b, hb⟩ := (hF A γ k φ f hA hk hφ hf).1
  have exi_115 := eventually_fiber_card hF hA hk hφ hf
  refine existsUnique_of_exists_of_unique ?_ fun D D' ⟨hm, hD⟩ ⟨hm', hD'⟩ => ?_
  · obtain ⟨G, hG⟩ := hb.gram_det_eq_polynomial_eval hk
    obtain ⟨T, hT⟩ := exi_115.exists
    have hne_106 : G ≠ 0 := fun e => hb.relation_pairing_ne_zero hk hT (by rw [hG T hT, e, eval_zero])
    have hc := leadingCoeff_ne_zero.2 hne_106
    refine ⟨_, monic_mul_leadingCoeff_inv hne_106, b, G.leadingCoeff, hb, hc, exi_115.mono fun T hT => ?_⟩
    rw [hG T hT, eval_mul, eval_C, mul_left_comm, mul_inv_cancel₀ hc, mul_one]
  · obtain ⟨c, hc, h⟩ := hD.exists_nonzero_eval_factor hF hA hk hφ hf hb
    obtain ⟨c', -, h'⟩ := hD'.exists_nonzero_eval_factor hF hA hk hφ hf hb
    have e : C c * D = C c' * D' := eq_of_cofinite_eval_eq <| exi_115.mono fun T hT => by
      rw [eval_C_mul, eval_C_mul, ← h T hT, h' T hT]
    obtain rfl : c = c' := by simpa [hm.leadingCoeff, hm'.leadingCoeff] using congrArg leadingCoeff e
    exact mul_left_cancel₀ (C_ne_zero.2 hc) e

end w_arith.PolynomialLinearAlgebra_1.ArithmeticProducts
