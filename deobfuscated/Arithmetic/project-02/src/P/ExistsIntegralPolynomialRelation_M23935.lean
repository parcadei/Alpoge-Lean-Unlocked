import P.RationalEvalOfProjectiveValuation_M44395
import P.FgAdjoinAndIsTranscendenceBasis_M69025

noncomputable section

open Set Filter Topology Polynomial
open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.ConePolynomialSystem.PolynomialInterpolation_4
open ArithmeticProducts

private def complex_bivariate_polynomial_transform (G : ℂ[X][X]) : ℂ[X][X] := G.sum fun n p => monomial n (derivative p)

private theorem coeff_derivative_add_2 (G H : ℂ[X][X]) : complex_bivariate_polynomial_transform (G + H) = complex_bivariate_polynomial_transform G + complex_bivariate_polynomial_transform H :=
  Polynomial.sum_add_index _ _ _ (fun _ => by simp) (fun _ _ _ => by simp)

private theorem bivariate_transform_monomial (n : ℕ) (p : ℂ[X]) : complex_bivariate_polynomial_transform (monomial n p) = monomial n (derivative p) :=
  Polynomial.sum_monomial_index _ _ (by simp)

private theorem derivation_eval_bivariate (G : ℂ[X][X]) (φ₀ y : ℂ⸨X⸩) :
    aev_100 (G.eval₂ (aeval φ₀).toRingHom y) =
      (complex_bivariate_polynomial_transform G).eval₂ (aeval φ₀).toRingHom y * aev_100 φ₀ +
        (derivative G).eval₂ (aeval φ₀).toRingHom y * aev_100 y := by
  induction G using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [eval₂_add, coeff_derivative_add_2, ← period_derivation_eq_coordinate, map_add] at hp hq ⊢
    rw [hp, hq]; ring
  | monomial n p =>
    simp only [eval₂_monomial, bivariate_transform_monomial, derivative_monomial, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe]
    rw [laurent_deriv_mul, derivation_aeval_chain_rule, ← period_derivation_eq_coordinate, ← period_derivation_eq_coordinate, Derivation.leibniz_pow, period_derivation_eq_coordinate,
      period_derivation_eq_coordinate, map_mul, map_natCast]
    simp only [nsmul_eq_mul, smul_eq_mul]
    ring

private theorem has_deriv_at_eval_of_stationary_coeffs (G : ℂ[X][X]) {h : ℂ → ℂ} {h' t : ℂ} (hh : HasDerivAt h h' t) :
    HasDerivAt (fun s => G.eval₂ (evalRingHom s) (h s))
      ((complex_bivariate_polynomial_transform G).eval₂ (evalRingHom t) (h t) +
        (derivative G).eval₂ (evalRingHom t) (h t) * h') t := by
  induction G using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [eval₂_add, coeff_derivative_add_2, derivative_add]
    convert hp.add hq using 1; ring
  | monomial n p =>
    simp only [eval₂_monomial, bivariate_transform_monomial, derivative_monomial, coe_evalRingHom,
      eval_mul, eval_natCast]
    convert (p.hasDerivAt t).mul (hh.pow n) using 1
    simp only [Pi.pow_apply]; ring

private theorem derivative_eval_along_root_eq_zero (G : ℂ[X][X]) {h : ℂ → ℂ} {h' t : ℂ} (hh : HasDerivAt h h' t)
    (hz : ∀ᶠ s in 𝓝 t, G.eval₂ (evalRingHom s) (h s) = 0) :
    (complex_bivariate_polynomial_transform G).eval₂ (evalRingHom t) (h t) +
      (derivative G).eval₂ (evalRingHom t) (h t) * h' = 0 :=
  (has_deriv_at_eval_of_stationary_coeffs G hh).unique ((hasDerivAt_const t (0 : ℂ)).congr_of_eventuallyEq hz)

private theorem derivation_ratio_of_common_differential {φ₀ ψ ψ' a a' P Q P' Q' ω : ℂ⸨X⸩} {D D' : ℂ[X]} (h0 : aev_100 φ₀ ≠ 0)
    (hr : a * aev_100 ψ = aeval ψ D * ω) (hr' : a' * aev_100 ψ' = aeval ψ' D' * ω)
    (hP : P * aev_100 ψ = Q * aev_100 φ₀) (hP' : P' * aev_100 ψ' = Q' * aev_100 φ₀) :
    a * aeval ψ' D' * P' * Q = a' * aeval ψ D * P * Q' := by
  apply mul_right_cancel₀ h0
  calc a * aeval ψ' D' * P' * Q * aev_100 φ₀ = aeval ψ' D' * P' * P * (a * aev_100 ψ) := by
        rw [mul_assoc _ Q, ← hP]; ring
    _ = aeval ψ D * P * P' * (a' * aev_100 ψ') := by rw [hr, hr']; ring
    _ = a' * aeval ψ D * P * Q' * aev_100 φ₀ := by rw [mul_assoc _ Q', ← hP']; ring

private theorem exists_relation_of_general_position {A : Subalgebra ℂ ℂ⸨X⸩} {k : ℕ} {φ₀ : A} {b : Fin k → A} (hb : Dua_100 φ₀ b)
    (y : A) : ∃ G : ℂ[X][X], G ≠ 0 ∧ G.eval₂ (aeval φ₀.1).toRingHom y.1 = 0 := by
  classical
  choose q hq using fun i : Fin (k + 1) => (hb (y ^ (i : ℕ))).exists
  have hli : ¬ LinearIndependent ℂ[X] q := by
    intro hl
    have := hl.fintype_card_le_finrank
    rw [Module.finrank_fin_fun, Fintype.card_fin] at this
    omega
  obtain ⟨g, hg, i, hi⟩ := Fintype.not_linearIndependent_iff.mp hli
  refine ⟨∑ j : Fin (k + 1), monomial (j : ℕ) (g j), ?_, ?_⟩
  · intro h0
    apply hi
    have := congrArg (fun G : ℂ[X][X] => G.coeff i) h0
    simpa [finsetSum_coeff, coeff_monomial, Fin.val_inj] using this
  · rw [eval₂_finsetSum]
    simp only [eval₂_monomial, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    have e : ∀ j : Fin (k + 1), y.1 ^ (j : ℕ) = ∑ a, aeval φ₀.1 (q j a) * (b a).1 := by
      intro j
      have := congrArg A.val (hq j)
      simp only [map_pow, map_sum, map_mul, ← Polynomial.aeval_algHom_apply] at this
      exact this
    simp_rw [e, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun a _ => ?_
    have ga := congrFun hg a
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at ga
    calc ∑ j, aeval φ₀.1 (g j) * (aeval φ₀.1 (q j a) * (b a).1)
        = aeval φ₀.1 (∑ j, g j * q j a) * (b a).1 := by
          rw [map_sum, Finset.sum_mul]; simp [map_mul, mul_assoc]
      _ = 0 := by rw [ga, map_zero, zero_mul]

private theorem exists_integral_polynomial_relation {A : Subalgebra ℂ ℂ⸨X⸩} {k : ℕ} {φ₀ : A} {b : Fin k → A} (hb : Dua_100 φ₀ b)
    (hφ : φ₀.1.order < 0) (y : A) : ∃ G : ℂ[X][X], G.eval₂ (aeval φ₀.1).toRingHom y.1 = 0 ∧
      (derivative G).eval₂ (aeval φ₀.1).toRingHom y.1 ≠ 0 := by
  classical
  have ex : ∃ n, ∃ G : ℂ[X][X], G ≠ 0 ∧ G.natDegree = n ∧
      G.eval₂ (aeval φ₀.1).toRingHom y.1 = 0 := by
    obtain ⟨G, h1, h2⟩ := exists_relation_of_general_position hb y
    exact ⟨_, G, h1, rfl, h2⟩
  obtain ⟨G, hne_106, h_le_7775, h_loc_10555⟩ := Nat.find_spec ex
  refine ⟨G, h_loc_10555, fun hd => ?_⟩
  have form_nonneg_of_mem : G.natDegree ≠ 0 := by
    intro h0
    rw [eq_C_of_natDegree_eq_zero h0, eval₂_C] at h_loc_10555
    have hc : G.coeff 0 ≠ 0 := by
      intro hc; apply hne_106; rw [eq_C_of_natDegree_eq_zero h0, hc, C_0]
    exact rational_eval_of_projective_valuation hφ hc h_loc_10555
  have hlt := natDegree_derivative_lt form_nonneg_of_mem
  have has_matrix_derivative_at_ratio : derivative G ≠ 0 := by
    rw [Ne, derivative_eq_zero]; exact form_nonneg_of_mem
  have := Nat.find_min' ex ⟨_, has_matrix_derivative_at_ratio, rfl, hd⟩
  omega

private theorem exists_separable_polynomial_relation {A : Subalgebra ℂ ℂ⸨X⸩} {k : ℕ} {φ₀ : A} {b : Fin k → A} (hb : Dua_100 φ₀ b)
    (hφ : φ₀.1.order < 0) (y : A) : ∃ G : ℂ[X][X], G.eval₂ (aeval φ₀.1).toRingHom y.1 = 0 ∧
      (derivative G).eval₂ (aeval φ₀.1).toRingHom y.1 ≠ 0 ∧
      (derivative G).eval₂ (aeval φ₀.1).toRingHom y.1 * aev_100 y.1 =
        -(complex_bivariate_polynomial_transform G).eval₂ (aeval φ₀.1).toRingHom y.1 * aev_100 φ₀.1 := by
  obtain ⟨G, h0, h1⟩ := exists_integral_polynomial_relation hb hφ y
  refine ⟨G, h0, h1, ?_⟩
  have := derivation_eval_bivariate G φ₀.1 y.1
  have hz : aev_100 (0 : ℂ⸨X⸩) = 0 := map_zero (LaurentSeries.derivative ℂ)
  rw [h0, hz] at this
  linear_combination -this

private theorem eval_mem_and_val {A : Subalgebra ℂ ℂ⸨X⸩} (G : ℂ[X][X]) (φ₀ y : A) :
    (G.eval₂ (aeval φ₀).toRingHom y).1 = G.eval₂ (aeval φ₀.1).toRingHom y.1 := by
  induction G using Polynomial.induction_on' with
  | add p q hp hq => simp only [eval₂_add, Subalgebra.coe_add, hp, hq]
  | monomial n p =>
    simp only [eval₂_monomial, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Subalgebra.coe_mul,
      SubmonoidClass.coe_pow, Polynomial.aeval_subalgebra_coe]

private theorem hom_eval₂ {A : Subalgebra ℂ ℂ⸨X⸩} (x : A →ₐ[ℂ] ℂ) (G : ℂ[X][X]) (φ₀ y : A) :
    x (G.eval₂ (aeval φ₀).toRingHom y) = G.eval₂ (evalRingHom (x φ₀)) (x y) := by
  induction G using Polynomial.induction_on' with
  | add p q hp hq => simp only [eval₂_add, map_add, hp, hq]
  | monomial n p =>
    simp only [eval₂_monomial, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, map_pow,
      coe_evalRingHom, ← Polynomial.aeval_algHom_apply, coe_aeval_eq_eval]

private theorem derivation_eval_along_chart {A : Subalgebra ℂ ℂ⸨X⸩} {φ₀ : A} (G : ℂ[X][X]) (y : A)
    (he : G.eval₂ (aeval φ₀.1).toRingHom y.1 = 0) (w : ℂ → A →ₐ[ℂ] ℂ) {t h' : ℂ}
    (hw0 : ∀ᶠ s in 𝓝 t, w s φ₀ = s) (hd : HasDerivAt (fun s => w s y) h' t) :
    w t ((derivative G).eval₂ (aeval φ₀).toRingHom y) * h' =
      -w t ((complex_bivariate_polynomial_transform G).eval₂ (aeval φ₀).toRingHom y) := by
  have hA : G.eval₂ (aeval φ₀).toRingHom y = 0 := Subtype.val_injective (by rw [eval_mem_and_val, he]; rfl)
  have hz : ∀ᶠ s in 𝓝 t, G.eval₂ (evalRingHom s) (w s y) = 0 := by
    filter_upwards [hw0] with s hs
    have := hom_eval₂ (w s) G φ₀ y
    rw [hs, hA, map_zero] at this
    exact this.symm
  have key := derivative_eval_along_root_eq_zero G hd hz
  have ht : w t φ₀ = t := hw0.self_of_nhds
  rw [hom_eval₂, hom_eval₂, ht]
  linear_combination key

theorem aeval_ne_zero_of_order_neg {A : Subalgebra ℂ ℂ⸨X⸩} {ψ : A} (hψ : ψ.1.order < 0) {D : ℂ[X]} (hD : D ≠ 0) :
    aeval ψ D ≠ 0 := fun h => rational_eval_of_projective_valuation hψ hD (by rw [← coe_aeval_intermediate_field, h]; rfl)

theorem periodic_relation_of_dual_tangent_family {A : Subalgebra ℂ ℂ⸨X⸩} {k : ℕ} {φ₀ : A} {b : Fin k → A} (hb : Dua_100 φ₀ b)
    (hφ : φ₀.1.order < 0) {ψ a ψ' a' : A} {D D' : ℂ[X]} {ω : ℂ⸨X⸩} (hψ : ψ.1.order < 0) (hψ' : ψ'.1.order < 0)
    (hr : PeriodicSubmodule ψ a D ω) (hr' : PeriodicSubmodule ψ' a' D' ω) : ∃ P : A, P ≠ 0 ∧
      ∀ (w : ℂ → A →ₐ[ℂ] ℂ) (t J J' : ℂ), (∀ᶠ s in 𝓝 t, w s φ₀ = s) →
        HasDerivAt (fun s => w s ψ) J t → HasDerivAt (fun s => w s ψ') J' t → w t P ≠ 0 →
        J * (w t a / D.eval (w t ψ)) = J' * (w t a' / D'.eval (w t ψ')) := by
  obtain ⟨G, hG, h_loc_7162, h_mem_2016⟩ := exists_separable_polynomial_relation hb hφ ψ
  obtain ⟨G', hG', h_mem_1006, h_arg_13290⟩ := exists_separable_polynomial_relation hb hφ ψ'
  have h0 : aev_100 φ₀.1 ≠ 0 := by
    refine laurent_deriv_ne_zero ?_ hφ.ne
    intro h; rw [h, HahnSeries.order_zero] at hφ; exact lt_irrefl _ hφ
  have e1 : a.1 * aev_100 ψ.1 = aeval ψ.1 D * ω := by
    rw [hr.2, Polynomial.aeval_subalgebra_coe]
  have e2 : a'.1 * aev_100 ψ'.1 = aeval ψ'.1 D' * ω := by
    rw [hr'.2, Polynomial.aeval_subalgebra_coe]
  have hq : ((derivative G).eval₂ (aeval φ₀).toRingHom ψ).1 * aev_100 ψ.1 =
      (-(complex_bivariate_polynomial_transform G).eval₂ (aeval φ₀).toRingHom ψ).1 * aev_100 φ₀.1 := by
    rw [Subalgebra.coe_neg, eval_mem_and_val, eval_mem_and_val]; exact h_mem_2016
  have hq' : ((derivative G').eval₂ (aeval φ₀).toRingHom ψ').1 * aev_100 ψ'.1 =
      (-(complex_bivariate_polynomial_transform G').eval₂ (aeval φ₀).toRingHom ψ').1 * aev_100 φ₀.1 := by
    rw [Subalgebra.coe_neg, eval_mem_and_val, eval_mem_and_val]; exact h_arg_13290
  have local_valuation_transfer_of_variable_family : a * aeval ψ' D' * (derivative G').eval₂ (aeval φ₀).toRingHom ψ' *
      -(complex_bivariate_polynomial_transform G).eval₂ (aeval φ₀).toRingHom ψ =
      a' * aeval ψ D * (derivative G).eval₂ (aeval φ₀).toRingHom ψ *
      -(complex_bivariate_polynomial_transform G').eval₂ (aeval φ₀).toRingHom ψ' := by
    apply Subtype.val_injective
    have := derivation_ratio_of_common_differential h0 e1 e2 hq hq'
    simp only [Subalgebra.coe_mul, Polynomial.aeval_subalgebra_coe] at this ⊢
    exact this
  refine ⟨(derivative G).eval₂ (aeval φ₀).toRingHom ψ * (derivative G').eval₂ (aeval φ₀).toRingHom ψ' *
    (aeval ψ D * aeval ψ' D'), mul_ne_zero (mul_ne_zero ?_ ?_)
      (mul_ne_zero (aeval_ne_zero_of_order_neg hψ hr.1) (aeval_ne_zero_of_order_neg hψ' hr'.1)), ?_⟩
  · intro h; apply h_loc_7162; rw [← eval_mem_and_val, h]; rfl
  · intro h; apply h_mem_1006; rw [← eval_mem_and_val, h]; rfl
  · intro w t J J' hw hd hd' hP
    rw [map_mul, map_mul, map_mul, apply_aeval_eq_eval, apply_aeval_eq_eval, mul_ne_zero_iff, mul_ne_zero_iff, mul_ne_zero_iff] at hP
    obtain ⟨⟨hp, hp'⟩, hD, hD'⟩ := hP
    have blo_104 := derivation_eval_along_chart G ψ hG w hw hd
    have hJ' := derivation_eval_along_chart G' ψ' hG' w hw hd'
    have h_loc_7666 := congrArg (w t) local_valuation_transfer_of_variable_family
    simp only [map_mul, map_neg, ← Polynomial.aeval_algHom_apply, coe_aeval_eq_eval] at h_loc_7666
    rw [mul_div_assoc', mul_div_assoc', div_eq_div_iff hD hD']
    apply mul_left_cancel₀ (mul_ne_zero hp hp')
    linear_combination h_loc_7666 +
      (w t a * D'.eval (w t ψ') * w t ((derivative G').eval₂ (aeval φ₀).toRingHom ψ')) * blo_104 -
      (w t a' * D.eval (w t ψ) * w t ((derivative G).eval₂ (aeval φ₀).toRingHom ψ)) * hJ'

private theorem exists_annihilator_with_nonzero_constant {A : Subalgebra ℂ ℂ⸨X⸩} {k : ℕ} {φ₀ : A} {b : Fin k → A}
    (hb : Dua_100 φ₀ b) (y : A) (hy : y ≠ 0) :
    ∃ G : ℂ[X][X], G.eval₂ (aeval φ₀.1).toRingHom y.1 = 0 ∧ G.coeff 0 ≠ 0 := by
  classical
  have ex : ∃ n, ∃ G : ℂ[X][X], G ≠ 0 ∧ G.natDegree = n ∧
      G.eval₂ (aeval φ₀.1).toRingHom y.1 = 0 := by
    obtain ⟨G, h1, h2⟩ := exists_relation_of_general_position hb y
    exact ⟨_, G, h1, rfl, h2⟩
  obtain ⟨G, hne_106, h_le_7775, h_loc_10555⟩ := Nat.find_spec ex
  refine ⟨G, h_loc_10555, fun hc => ?_⟩
  obtain ⟨G₁, rfl⟩ := X_dvd_iff.mpr hc
  have hG₁ : G₁ ≠ 0 := by rintro rfl; exact hne_106 (mul_zero _)
  have hy1 : y.1 ≠ 0 := fun h => hy (Subtype.val_injective h)
  rw [eval₂_mul, eval₂_X] at h_loc_10555
  have he : G₁.eval₂ (aeval φ₀.1).toRingHom y.1 = 0 := (mul_eq_zero.mp h_loc_10555).resolve_left hy1
  have hd : (X * G₁).natDegree = G₁.natDegree + 1 := by
    rw [natDegree_mul X_ne_zero hG₁, natDegree_X]; ring
  have := Nat.find_min' ex ⟨_, hG₁, rfl, he⟩
  omega

theorem finite_vanishing_hom_set {A : Subalgebra ℂ ℂ⸨X⸩} {k : ℕ} {φ₀ : A} {b : Fin k → A}
    (hb : Dua_100 φ₀ b) (hfin : ∀ T, (homogeneous_system_of_integral_extension φ₀ T).Finite) (y : A) (hy : y ≠ 0) :
    {w : A →ₐ[ℂ] ℂ | w y = 0}.Finite := by
  classical
  obtain ⟨G, he, hc⟩ := exists_annihilator_with_nonzero_constant hb y hy
  have hA : G.eval₂ (aeval φ₀).toRingHom y = 0 :=
    Subtype.val_injective (by rw [eval_mem_and_val, he]; rfl)
  refine ((G.coeff 0).roots.toFinset.finite_toSet.biUnion fun T _ => hfin T).subset ?_
  intro w hw
  have hw : w y = 0 := hw
  have := hom_eval₂ w G φ₀ y
  rw [hA, map_zero, hw, eval₂_at_zero, coe_evalRingHom] at this
  simp only [mem_iUnion, Finset.mem_coe, Multiset.mem_toFinset]
  exact ⟨w φ₀, (mem_roots hc).mpr this.symm, rfl⟩

end w_arith.PolynomialLinearAlgebra_1.ConePolynomialSystem.PolynomialInterpolation_4
