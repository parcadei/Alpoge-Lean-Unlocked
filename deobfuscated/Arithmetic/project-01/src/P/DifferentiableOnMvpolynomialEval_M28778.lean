import Mathlib
import P.NumberFieldCoordinateConditions_M83901
import P.DerivationVanishesOnGenerated_M89722
import P.BetaMemCompatiblePoints_M51130

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace EllipticFunctionArithmetic.I.ContinuousPolynomialFamilies

open MvPolynomial Filter Topology
open scoped MatrixGroups

noncomputable section

theorem cast_special_linear_determinant (g : SL(2, ℤ)) :
    (g 0 0 : ℂ) * (g 1 1 : ℂ) - (g 0 1 : ℂ) * (g 1 0 : ℂ) = 1 := by
  have h := g.det_coe
  rw [Matrix.det_fin_two] at h
  exact_mod_cast h

theorem modular_denominator_ne_zero_3 (g : SL(2, ℤ)) {z : ℂ} (hz : 0 < z.im) :
    (g 1 0 : ℂ) * z + (g 1 1 : ℂ) ≠ 0 := by
  intro h
  have has_fderiv_at_im_of_has_deriv_at : ((g 1 0 : ℤ) : ℝ) * z.im = 0 := by
    have h2 := congrArg Complex.im h
    simpa using h2
  have hc : (g 1 0 : ℂ) = 0 := by
    rcases mul_eq_zero.1 has_fderiv_at_im_of_has_deriv_at with h1 | h1
    · exact_mod_cast h1
    · exact absurd h1 hz.ne'
  have hd : (g 1 1 : ℂ) = 0 := by
    rw [hc, zero_mul, zero_add] at h
    exact h
  have h3 := cast_special_linear_determinant g
  rw [hc, hd] at h3
  simp at h3

theorem differentiable_on_mvpolynomial_eval {n : ℕ} {S0 : Finset (Fin n)} (Q : MvPolynomial S0 ℂ) :
    Differentiable ℂ (fun z : Fin n → ℂ => eval (fun k : S0 => z k) Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    have h_loc_24996 : (fun z : Fin n → ℂ => eval (fun k : S0 => z k) (p + q)) =
        fun z => eval (fun k : S0 => z k) p + eval (fun k : S0 => z k) q := by
      funext z; simp
    rw [h_loc_24996]
    exact hp.add hq
  | mul_X p k hp =>
    have h_loc_24996 : (fun z : Fin n → ℂ => eval (fun k : S0 => z k) (p * X k)) =
        fun z => eval (fun k : S0 => z k) p * z k := by
      funext z; simp
    rw [h_loc_24996]
    exact hp.mul (differentiable_apply (k : Fin n))

theorem eval_zero_iff_mem_ideal {n : ℕ} {α0 : EllipticFunctionArithmetic.FinitePadicDifferentialData n} {α : ℂ → Fin n → ℂ} (hg : EllipticFunctionArithmetic.I.Num_100 α0 α)
    {S0 : Finset (Fin n)} (Q : MvPolynomial S0 ℂ) :
    (∀ u ∈ EllipticFunctionArithmetic.matrix_point_compatibility, eval (fun k : S0 => α u k) Q = 0) ↔ Q ∈ EllipticFunctionArithmetic.I.differential_polynomial_set α0 S0 :=
  hg _ (differentiable_on_mvpolynomial_eval Q).differentiableOn

theorem exists_cleared_rational_evaluation {σ : Type} (Nf HasBoundedRelationComplexity : σ → Polynomial ℂ) (Q : MvPolynomial σ ℂ) :
    ∃ P E : Polynomial ℂ, ∀ s : ℂ, (∀ k, (HasBoundedRelationComplexity k).eval s ≠ 0) →
      E.eval s ≠ 0 ∧ eval (fun k => (Nf k).eval s / (HasBoundedRelationComplexity k).eval s) Q * E.eval s = P.eval s := by
  induction Q using MvPolynomial.induction_on with
  | C a => exact ⟨Polynomial.C a, 1, fun s _ => ⟨by simp, by simp⟩⟩
  | add p q hp hq =>
    obtain ⟨scaled_corrections_mem_valuation_subring, decode_assignment, h1⟩ := hp
    obtain ⟨BinaryPolynomial_1, E2, h2⟩ := hq
    refine ⟨scaled_corrections_mem_valuation_subring * E2 + BinaryPolynomial_1 * decode_assignment, decode_assignment * E2, fun s hs => ?_⟩
    obtain ⟨e1, f1⟩ := h1 s hs
    obtain ⟨e2, f2⟩ := h2 s hs
    refine ⟨by simp [e1, e2], ?_⟩
    simp only [map_add, Polynomial.eval_add, Polynomial.eval_mul, ← f1, ← f2]
    ring
  | mul_X p k hp =>
    obtain ⟨P, E, h⟩ := hp
    refine ⟨P * Nf k, E * HasBoundedRelationComplexity k, fun s hs => ?_⟩
    obtain ⟨e, f⟩ := h s hs
    refine ⟨by simp [e, hs k], ?_⟩
    simp only [map_mul, eval_X, Polynomial.eval_mul, ← f]
    field_simp
    rw [mul_div_assoc, div_self (hs k), mul_one]

theorem has_deriv_at_polynomial_curve {σ : Type} (w : σ → MvPolynomial σ ℂ) (x : ℂ → σ → ℂ) (v : σ → ℂ)
    (s0 : ℂ) (hx : ∀ k, HasDerivAt (fun s => x s k) (v k) s0)
    (hw : ∀ k, eval (x s0) (w k) = v k) (Q : MvPolynomial σ ℂ) :
    HasDerivAt (fun s => eval (x s) Q) (eval (x s0) (MvPolynomial.mkDerivation ℂ w Q)) s0 := by
  induction Q using MvPolynomial.induction_on with
  | C a => simpa [MvPolynomial.derivation_C] using hasDerivAt_const s0 a
  | add p q hp hq =>
    have h_loc_24996 : (fun s => eval (x s) (p + q)) = fun s => eval (x s) p + eval (x s) q := by
      funext s; simp
    rw [h_loc_24996]
    exact (hp.add hq).congr_deriv (by simp [map_add])
  | mul_X p k hp =>
    have h_loc_24996 : (fun s => eval (x s) (p * X k)) = fun s => eval (x s) p * x s k := by
      funext s; simp
    rw [h_loc_24996]
    refine (hp.mul (hx k)).congr_deriv ?_
    rw [Derivation.leibniz, MvPolynomial.mkDerivation_X]
    simp only [map_mul, eval_X, smul_eq_mul, map_add, hw k]
    ring

theorem beta_add_nat {n : ℕ} (P : EllipticFunctionArithmetic.FinitePadicDifferentialData n) (u : ℂ) (k : Fin n) (m : ℕ) :
    P.β (u + m) k = P.β u k + (m : ℂ) * (P.e k : ℂ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h := EllipticFunctionArithmetic.FinitePadicDifferentialData.beta_add_one P (u + m) k
    push_cast
    rw [← add_assoc, h, ih]
    ring

end

end EllipticFunctionArithmetic.I.ContinuousPolynomialFamilies

namespace EllipticFunctionArithmetic.I

open MvPolynomial Filter Topology
open scoped MatrixGroups

theorem elliptic_differential_criterion : EllipticFunctionArithmetic.I.differential_polynomial_condition_4 := by
  intro n X γ P h_arg_3203 hlo_168 Q hQ
  have hQa := (ContinuousPolynomialFamilies.eval_zero_iff_mem_ideal hlo_168 Q).2 hQ
  apply (ContinuousPolynomialFamilies.eval_zero_iff_mem_ideal hlo_168 _).1
  intro u hu
  have h_loc_24426 : ∀ k : Fin n, 0 < (P.β u k).im := fun k => EllipticFunctionArithmetic.P.PolynomialDifferentials_1.beta_mem_compatible_points P hu k
  let Nf : X.S0 → Polynomial ℂ := fun k => Polynomial.C ((γ k 0 0 : ℤ) : ℂ) *
    (Polynomial.C (P.β u k) + Polynomial.X * Polynomial.C (P.e k : ℂ)) + Polynomial.C ((γ k 0 1 : ℤ) : ℂ)
  let HasBoundedRelationComplexity : X.S0 → Polynomial ℂ := fun k => Polynomial.C ((γ k 1 0 : ℤ) : ℂ) *
    (Polynomial.C (P.β u k) + Polynomial.X * Polynomial.C (P.e k : ℂ)) + Polynomial.C ((γ k 1 1 : ℤ) : ℂ)
  have hN : ∀ k s, (Nf k).eval s = (γ k 0 0 : ℂ) * (P.β u k + s * (P.e k : ℂ)) + (γ k 0 1 : ℂ) := by
    intro k s; simp [Nf]
  have hD : ∀ k s, (HasBoundedRelationComplexity k).eval s = (γ k 1 0 : ℂ) * (P.β u k + s * (P.e k : ℂ)) + (γ k 1 1 : ℂ) := by
    intro k s; simp [HasBoundedRelationComplexity]
  have h_loc_14352 : ∀ (m : ℕ) k, (HasBoundedRelationComplexity k).eval (m : ℂ) ≠ 0 := by
    intro m k
    rw [hD]
    apply ContinuousPolynomialFamilies.modular_denominator_ne_zero_3
    simpa using h_loc_24426 k
  obtain ⟨subset_polynomial, E, h_ne_zero_828⟩ := ContinuousPolynomialFamilies.exists_cleared_rational_evaluation Nf HasBoundedRelationComplexity Q
  have h_loc_542 : ∀ m : ℕ, subset_polynomial.eval (m : ℂ) = 0 := by
    intro m
    have hum : u + m ∈ EllipticFunctionArithmetic.matrix_point_compatibility := by
      have hu' : 0 < u.im := hu
      show 0 < (u + m).im
      simpa using hu'
    have h0 := hQa (u + m) hum
    obtain ⟨_, h1⟩ := h_ne_zero_828 m (h_loc_14352 m)
    rw [← h1]
    have h_loc_24996 : (fun k : X.S0 => (Nf k).eval (m : ℂ) / (HasBoundedRelationComplexity k).eval (m : ℂ)) =
        fun k : X.S0 => EllipticFunctionArithmetic.I.modular_coordinate_family γ P (u + m) k := by
      funext k
      simp only [EllipticFunctionArithmetic.I.modular_coordinate_family, EllipticFunctionArithmetic.arithmeticAction_1, EllipticFunctionArithmetic.exists_polynomial_mobius_transform, ContinuousPolynomialFamilies.beta_add_nat, hN, hD]
    rw [h_loc_24996, h0, zero_mul]
  have hP0 : subset_polynomial = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply Set.infinite_of_injective_forall_mem (f := fun m : ℕ => (m : ℂ)) Nat.cast_injective
    intro m
    exact h_loc_542 m
  have exi_115 : ∀ᶠ s in 𝓝 (0 : ℂ), ∀ k, (HasBoundedRelationComplexity k).eval s ≠ 0 := by
    rw [Filter.eventually_all]
    intro k
    exact (Polynomial.continuous (HasBoundedRelationComplexity k)).continuousAt.eventually_ne (by simpa using h_loc_14352 0 k)
  let x : ℂ → X.S0 → ℂ := fun s k => (Nf k).eval s / (HasBoundedRelationComplexity k).eval s
  have eq_zero_of_rat_mul_integral : (fun s => eval (x s) Q) =ᶠ[𝓝 0] fun _ => (0 : ℂ) := by
    filter_upwards [exi_115] with s hs
    obtain ⟨hE, h1⟩ := h_ne_zero_828 s hs
    rw [hP0, Polynomial.eval_zero] at h1
    exact (mul_eq_zero.1 h1).resolve_right hE
  let v : X.S0 → ℂ := fun k => (P.e k : ℂ) / ((γ k 1 0 : ℂ) * P.β u k + (γ k 1 1 : ℂ)) ^ 2
  have hx : ∀ k, HasDerivAt (fun s => x s k) (v k) 0 := by
    intro k
    have hD0 := h_loc_14352 0 k
    have h := (Polynomial.hasDerivAt (Nf k) 0).div (Polynomial.hasDerivAt (HasBoundedRelationComplexity k) 0) (by simpa using hD0)
    refine h.congr_deriv ?_
    have dif_105 := ContinuousPolynomialFamilies.cast_special_linear_determinant (γ k)
    rw [hD] at hD0
    simp only [Nat.cast_zero, zero_mul, add_zero] at hD0
    simp only [v, Nf, HasBoundedRelationComplexity, Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_C,
      Polynomial.derivative_X, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_zero, zero_mul, add_zero, zero_add, one_mul]
    field_simp
    linear_combination (P.e k : ℂ) * dif_105
  have hw : ∀ k, eval (x 0) (EllipticFunctionArithmetic.I.ternary_rational_polynomial (EllipticFunctionArithmetic.I.rational_differential_coordinates γ P X.S0 k) k) = v k := by
    intro k
    have hD0 := h_loc_14352 0 k
    have dif_105 := ContinuousPolynomialFamilies.cast_special_linear_determinant (γ k)
    rw [hD] at hD0
    simp only [Nat.cast_zero, zero_mul, add_zero] at hD0
    simp only [x, v, hN, hD, EllipticFunctionArithmetic.I.ternary_rational_polynomial, EllipticFunctionArithmetic.I.rational_differential_coordinates, EllipticFunctionArithmetic.I.sq_le_sum_norm_pow_sq, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, eval_add, eval_mul, eval_C, eval_X, eval_pow, zero_mul, add_zero]
    push_cast
    field_simp
    linear_combination (P.e k : ℂ) * ((γ k 0 0 : ℂ) * (γ k 1 1 : ℂ) - (γ k 0 1 : ℂ) * (γ k 1 0 : ℂ) + 1) * dif_105
  have has_deriv_at_radial_eval := ContinuousPolynomialFamilies.has_deriv_at_polynomial_curve _ x v 0 hx hw Q
  have h_loc_19828 : HasDerivAt (fun s => eval (x s) Q) 0 0 :=
    (hasDerivAt_const (0 : ℂ) (0 : ℂ)).congr_of_eventuallyEq eq_zero_of_rat_mul_integral
  have com_102 := has_deriv_at_radial_eval.unique h_loc_19828
  have hx0 : x 0 = fun k : X.S0 => EllipticFunctionArithmetic.I.modular_coordinate_family γ P u k := by
    funext k
    simp [x, hN, hD, EllipticFunctionArithmetic.I.modular_coordinate_family, EllipticFunctionArithmetic.arithmeticAction_1, EllipticFunctionArithmetic.exists_polynomial_mobius_transform]
  rw [hx0] at com_102
  exact com_102

end EllipticFunctionArithmetic.I
