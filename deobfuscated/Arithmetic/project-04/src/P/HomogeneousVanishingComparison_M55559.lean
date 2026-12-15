import P.DifferentiableGermTransfer_M68059
import P.DifferentiableOnSubchart_M37499

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w_arith.PolynomialLinearAlgebra_1.GeneratedSubspace.AnalyticCalculus
open Hyperbolic_1 (Space_1 exists_bounded_radical_certificate)

variable {X : Type} [TopologicalSpace X] {n : ℕ} {U : BoundaryClosedFlags X n} {f : Fin n → X → ℂ} {h u H : X → ℂ}

def represents_fraction (U : BoundaryClosedFlags X n) (h φ : X → ℂ) : Prop :=
  ∃ (N : ℕ) (G : X → ℂ), U.is_differentiable_function G ∧ ∀ x ∈ U.Ω, h x ≠ 0 → G x = h x ^ N * φ x

private theorem represents_fraction.norm_satisfies_boundary_condition (hu : U.is_differentiable_function u) : represents_fraction U h u :=
  ⟨0, u, hu, fun x _ _ => by simp⟩

private theorem represents_fraction.add {φ ψ : X → ℂ} (hh : U.is_differentiable_function h) (hφ : represents_fraction U h φ) (hψ : represents_fraction U h ψ) :
    represents_fraction U h fun x => φ x + ψ x := by
  obtain ⟨N, G, hG, e⟩ := hφ
  obtain ⟨N', G', hG', e'⟩ := hψ
  refine ⟨N + N', _, is_differentiable_function_add (admissible_mul_discriminant (differentiable_function_pow hh N') hG) (admissible_mul_discriminant (differentiable_function_pow hh N) hG'),
    fun x hx h₀ => ?_⟩
  rw [e x hx h₀, e' x hx h₀]
  ring

private theorem represents_fraction.mul {φ ψ : X → ℂ} (hφ : represents_fraction U h φ) (hψ : represents_fraction U h ψ) :
    represents_fraction U h fun x => φ x * ψ x := by
  obtain ⟨N, G, hG, e⟩ := hφ
  obtain ⟨N', G', hG', e'⟩ := hψ
  refine ⟨N + N', _, admissible_mul_discriminant hG hG', fun x hx h₀ => ?_⟩
  rw [e x hx h₀, e' x hx h₀]
  ring

theorem represents_fraction_eval_quotients (hf : ∀ i, U.is_differentiable_function (f i)) (hh : U.is_differentiable_function h) (Q : MvPolynomial (Fin n) ℂ) :
    represents_fraction U h fun x => MvPolynomial.eval (fun i => f i x / h x) Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => simpa using represents_fraction.norm_satisfies_boundary_condition (boundary_condition_const a)
  | add P Q hP hQ => simpa only [map_add] using hP.add hh hQ
  | mul_X P i hP =>
    have hi : represents_fraction U h fun x => f i x / h x := ⟨1, f i, hf i, fun x _ h₀ => by field_simp⟩
    simpa only [map_mul, MvPolynomial.eval_X] using hP.mul hi

theorem represents_fraction_eval (hf : ∀ i, U.is_differentiable_function (f i)) (hh : U.is_differentiable_function h) (hu : U.is_differentiable_function u)
    (Q : Polynomial (MvPolynomial (Fin n) ℂ)) :
    represents_fraction U h fun x => Q.eval₂ (MvPolynomial.eval fun i => f i x / h x) (u x) := by
  induction Q using Polynomial.induction_on' with
  | add P Q hP hQ => simpa only [Polynomial.eval₂_add] using hP.add hh hQ
  | monomial k P =>
    simpa only [Polynomial.eval₂_monomial] using
      (represents_fraction_eval_quotients hf hh P).mul (represents_fraction.norm_satisfies_boundary_condition (differentiable_function_pow hu k))

theorem leading_coeff_mul_root_norm_bound (Q : Polynomial (MvPolynomial (Fin n) ℂ)) : ∃ (C : ℝ) (M : ℕ), 0 < C ∧
    ∀ (a : Space_1 n) (s : ℂ), Q.eval₂ (MvPolynomial.eval a) s = 0 →
      ‖MvPolynomial.eval a Q.leadingCoeff‖ * ‖s‖ ≤ C * (1 + exists_bounded_radical_certificate a) ^ M := by
  choose B hB b using fun k => exists_polynomial_norm_bound (Q.coeff k)
  refine ⟨∑ k ∈ Finset.range (Q.natDegree + 1), B k, ∑ k ∈ Finset.range (Q.natDegree + 1), (Q.coeff k).totalDegree,
    Finset.sum_pos (fun k _ => hB k) Finset.nonempty_range_add_one, fun a s hs => ?_⟩
  rw [Polynomial.eval₂_eq_sum_range] at hs
  refine (leading_coeff_mul_root_norm_le (c := fun k => MvPolynomial.eval a (Q.coeff k)) hs).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun k hk => (b k a).trans (mul_le_mul_of_nonneg_left ?_ (hB k).le)
  exact pow_le_pow_right₀ (one_le_one_add_radical_bound a)
    (Finset.single_le_sum (f := fun k => (Q.coeff k).totalDegree) (fun _ _ => Nat.zero_le _) hk)

def valuation_subring_derivation_family_condition (U : BoundaryClosedFlags X n) (H : X → ℂ) (D : MvPolynomial (Fin n) ℂ) (C : ℝ) (M : ℕ) (t : Space_1 n) (x : X) : Prop :=
  (∀ j, ‖MvPolynomial.eval t D‖ * ‖U.p x j‖ ≤ C * (1 + exists_bounded_radical_certificate t) ^ M) ∧
    ‖MvPolynomial.eval t D‖ * ‖(MvPolynomial.eval (U.p x) U.Δ)⁻¹‖ ≤ C * (1 + exists_bounded_radical_certificate t) ^ M ∧
      ‖MvPolynomial.eval t D‖ * ‖(H x)⁻¹‖ ≤ C * (1 + exists_bounded_radical_certificate t) ^ M

omit [TopologicalSpace X] in
private theorem eval_mul_coordinate_norm_bound {ι : Type} [Fintype ι] {S : Set X} {t : X → Space_1 n} {v : ι → X → ℂ}
    (wed_100 : ∀ i, ∃ (P : MvPolynomial (Fin n) ℂ) (C : ℝ) (M : ℕ), P ≠ 0 ∧ 0 < C ∧ ∀ x ∈ S,
      ‖MvPolynomial.eval (t x) P‖ * ‖v i x‖ ≤ C * (1 + exists_bounded_radical_certificate (t x)) ^ M) :
    ∃ (D : MvPolynomial (Fin n) ℂ) (C : ℝ) (M : ℕ), D ≠ 0 ∧ ∀ x ∈ S, ∀ i,
      ‖MvPolynomial.eval (t x) D‖ * ‖v i x‖ ≤ C * (1 + exists_bounded_radical_certificate (t x)) ^ M := by
  classical
  choose P C M hP hC b using wed_100
  choose B hB b' using fun i => exists_polynomial_norm_bound (∏ j ∈ Finset.univ.erase i, P j)
  refine ⟨∏ i, P i, ∑ i, B i * C i, ∑ i, ((∏ j ∈ Finset.univ.erase i, P j).totalDegree + M i),
    Finset.prod_ne_zero_iff.2 fun i _ => hP i, fun x hx i => ?_⟩
  have h₁ := one_le_one_add_radical_bound (t x)
  have hBi := (hB i).le
  have hpos : ∀ j ∈ Finset.univ, 0 ≤ B j * C j := fun j _ => (mul_pos (hB j) (hC j)).le
  calc _ = ‖MvPolynomial.eval (t x) (∏ j ∈ Finset.univ.erase i, P j)‖ *
        (‖MvPolynomial.eval (t x) (P i)‖ * ‖v i x‖) := by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), map_mul, norm_mul]; ring
    _ ≤ B i * (1 + exists_bounded_radical_certificate (t x)) ^ (∏ j ∈ Finset.univ.erase i, P j).totalDegree * (C i * (1 + exists_bounded_radical_certificate (t x)) ^ M i) :=
        mul_le_mul (b' i _) (b i x hx) (by positivity) (by positivity)
    _ = B i * C i * (1 + exists_bounded_radical_certificate (t x)) ^ ((∏ j ∈ Finset.univ.erase i, P j).totalDegree + M i) := by ring
    _ ≤ _ := mul_le_mul (Finset.single_le_sum hpos (Finset.mem_univ i)) (pow_le_pow_right₀ h₁
        (Finset.single_le_sum (f := fun i => (∏ j ∈ Finset.univ.erase i, P j).totalDegree + M i)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))) (by positivity) (Finset.sum_nonneg hpos)

private theorem homogeneous_vanishing_comparison (al : Algebraic_1) (hU : U.radial_contraction_and_connected) (hf : ∀ i, U.is_differentiable_function (f i)) (hh : U.is_differentiable_function h)
    (hi : U.Indep f h) {g g' : X → ℂ} (hg : U.is_differentiable_function g) (hg' : U.is_differentiable_function g') (g₀ : ∃ x ∈ U.Ω, g' x ≠ 0) :
    ∃ (P : MvPolynomial (Fin n) ℂ) (C : ℝ) (M : ℕ), P ≠ 0 ∧ 0 < C ∧ ∀ x ∈ U.Ω, h x ≠ 0 → g' x ≠ 0 →
      ‖MvPolynomial.eval (fun i => f i x / h x) P‖ * ‖g x / g' x‖ ≤ C * (1 + exists_bounded_radical_certificate fun i => f i x / h x) ^ M := by
  obtain ⟨Q, hQ, x₀, -, -, -, hQ'⟩ := (al n X U h hU hh).2 f g g' hf hi hg hg' g₀
  obtain ⟨C, M, hC, b⟩ := leading_coeff_mul_root_norm_bound Q
  refine ⟨Q.leadingCoeff, C, M, Polynomial.leadingCoeff_ne_zero.2 ?_, hC,
    fun x hx h₀ h₁ => b _ _ (hQ x hx h₀ h₁)⟩
  rintro rfl
  simp at hQ'

theorem exists_nonzero_polynomial_growth_bound (al : Algebraic_1) (hU : U.radial_contraction_and_connected) (hf : ∀ i, U.is_differentiable_function (f i)) (hh : U.is_differentiable_function h)
    (hi : U.Indep f h) (hH : U.is_differentiable_function H) (H₀ : ∃ x ∈ U.Ω, H x ≠ 0) :
    ∃ (D : MvPolynomial (Fin n) ℂ) (C : ℝ) (M : ℕ), D ≠ 0 ∧ ∀ x ∈ U.Ω, h x ≠ 0 → H x ≠ 0 →
      valuation_subring_derivation_family_condition U H D C M (fun i => f i x / h x) x := by
  have one : ∃ x ∈ U.Ω, (1 : ℂ) ≠ 0 := hU.2.nonempty.imp fun x hx => ⟨hx, one_ne_zero⟩
  obtain ⟨D, C, M, hD, b⟩ := eval_mul_coordinate_norm_bound (S := {x ∈ U.Ω | h x ≠ 0 ∧ H x ≠ 0}) (t := fun x i => f i x / h x)
    (v := Sum.elim (fun j x => U.p x j)
      (fun c : Bool => cond c (fun x => (MvPolynomial.eval (U.p x) U.Δ)⁻¹) fun x => (H x)⁻¹)) (by
      rintro (j | _ | _)
      · obtain ⟨P, C, M, hP, hC, b⟩ := homogeneous_vanishing_comparison al hU hf hh hi (differentiable_polynomial_eval_2 (.X j)) (boundary_condition_const 1) one
        exact ⟨P, C, M, hP, hC, fun x hx => by simpa using b x hx.1 hx.2.1 one_ne_zero⟩
      · obtain ⟨P, C, M, hP, hC, b⟩ := homogeneous_vanishing_comparison al hU hf hh hi (boundary_condition_const 1) hH H₀
        exact ⟨P, C, M, hP, hC, fun x hx => by simpa using b x hx.1 hx.2.1 hx.2.2⟩
      · obtain ⟨P, C, M, hP, hC, b⟩ := homogeneous_vanishing_comparison al hU hf hh hi (boundary_condition_const 1) (differentiable_polynomial_eval_2 U.Δ)
          (hU.2.nonempty.imp fun x hx => ⟨hx, hU.1.2.1 x hx⟩)
        exact ⟨P, C, M, hP, hC, fun x hx => by simpa using b x hx.1 hx.2.1 (hU.1.2.1 x hx.1)⟩)
  exact ⟨D, C, M, hD, fun x hx h₀ h₁ => ⟨fun j => b x ⟨hx, h₀, h₁⟩ (.inl j), b x ⟨hx, h₀, h₁⟩ (.inr true),
    b x ⟨hx, h₀, h₁⟩ (.inr false)⟩⟩

end w_arith.PolynomialLinearAlgebra_1.GeneratedSubspace.AnalyticCalculus
