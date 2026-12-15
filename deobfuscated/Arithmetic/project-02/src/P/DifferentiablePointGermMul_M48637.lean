import P.ExistsValuationAdaptedCoordinates_M66415

namespace w_arith.PolynomialLinearAlgebra_1.Core

section
variable {n : ℕ} {X : Type} [TopologicalSpace X]

private lemma differentiable_germ_add_1 {U : BoundaryClosedFlags X n} {f g : X → ℂ} (hf : U.DifferentiablePointGerm f) (hg : U.DifferentiablePointGerm g) :
    U.DifferentiablePointGerm fun z => f z + g z :=
  fun O σ hσ => (hf O σ hσ).add (hg O σ hσ)

private lemma differentiable_point_germ_mul_1 {U : BoundaryClosedFlags X n} {f g : X → ℂ} (hf : U.DifferentiablePointGerm f) (hg : U.DifferentiablePointGerm g) :
    U.DifferentiablePointGerm fun z => f z * g z :=
  fun O σ hσ => (hf O σ hσ).mul (hg O σ hσ)

private lemma differentiable_point_germ_zero_1 (U : BoundaryClosedFlags X n) : U.DifferentiablePointGerm fun _ => (0 : ℂ) :=
  fun _ _ _ => differentiableOn_const 0

private def differentiable_germ_ideal (U : BoundaryClosedFlags X n) {r : ℕ} (g : Fin r → X → ℂ)
    (hP : ∀ c : MvPolynomial (Fin n) ℂ, U.DifferentiablePointGerm fun z => MvPolynomial.eval (U.p z) c) :
    Ideal (MvPolynomial (Fin n) ℂ) where
  carrier := {Q | ∃ a : Fin r → X → ℂ, (∀ i, U.DifferentiablePointGerm (a i)) ∧
    ∀ z ∈ U.Ω, MvPolynomial.eval (U.p z) Q = ∑ i, a i z * g i z}
  add_mem' := by
    rintro Q₁ Q₂ ⟨a, ha, hQa⟩ ⟨b, hb, hQb⟩
    refine ⟨fun i z => a i z + b i z, fun i => differentiable_germ_add_1 (ha i) (hb i), fun z hz => ?_⟩
    simp only [map_add, hQa z hz, hQb z hz, add_mul, Finset.sum_add_distrib]
  zero_mem' := ⟨fun _ _ => 0, fun _ => differentiable_point_germ_zero_1 U, fun z _ => by simp⟩
  smul_mem' := by
    rintro c Q ⟨a, ha, hQa⟩
    refine ⟨fun i z => MvPolynomial.eval (U.p z) c * a i z, fun i => differentiable_point_germ_mul_1 (hP c) (ha i), fun z hz => ?_⟩
    simp only [smul_eq_mul, map_mul, hQa z hz, Finset.mul_sum, mul_assoc]

private lemma boundary_condition_const (hM : meromorphic_differential_condition) {U : BoundaryClosedFlags X n} (hU : U.radial_contraction_condition) (c : ℂ) :
    U.is_differentiable_function fun _ => c :=
  (hM n X U hU).2.2.1 _ _ ((hM n X U hU).1 (MvPolynomial.C c)) fun x _ => by simp

private lemma is_differentiable_function_add (hM : meromorphic_differential_condition) {U : BoundaryClosedFlags X n} (hU : U.radial_contraction_condition) {f g : X → ℂ}
    (hf : U.is_differentiable_function f) (hg : U.is_differentiable_function g) : U.is_differentiable_function fun z => f z + g z :=
  ((hM n X U hU).2.1 f g hf hg).1

private lemma admissible_mul_discriminant (hM : meromorphic_differential_condition) {U : BoundaryClosedFlags X n} (hU : U.radial_contraction_condition) {f g : X → ℂ}
    (hf : U.is_differentiable_function f) (hg : U.is_differentiable_function g) : U.is_differentiable_function fun z => f z * g z :=
  ((hM n X U hU).2.1 f g hf hg).2

private lemma differentiable_function_pow (hM : meromorphic_differential_condition) {U : BoundaryClosedFlags X n} (hU : U.radial_contraction_condition) {f : X → ℂ}
    (hf : U.is_differentiable_function f) (k : ℕ) : U.is_differentiable_function fun z => f z ^ k := by
  induction k with
  | zero => simpa using boundary_condition_const hM hU 1
  | succ k ih => simpa only [pow_succ] using admissible_mul_discriminant hM hU ih hf

private lemma differentiable_polynomial_substitution (hM : meromorphic_differential_condition) {U : BoundaryClosedFlags X n} (hU : U.radial_contraction_condition) {s : X → ℂ}
    (hs : U.is_differentiable_function s) (R : Polynomial (MvPolynomial (Fin n) ℂ)) :
    U.is_differentiable_function fun z => R.eval₂ (MvPolynomial.eval (U.p z)) (s z) := by
  induction R using Polynomial.induction_on' with
  | add p q hp hq => simpa only [Polynomial.eval₂_add] using is_differentiable_function_add hM hU hp hq
  | monomial k a =>
    simpa only [Polynomial.eval₂_monomial] using
      admissible_mul_discriminant hM hU ((hM n X U hU).1 a) (differentiable_function_pow hM hU hs k)

private lemma differentiable_function_sum (hM : meromorphic_differential_condition) {U : BoundaryClosedFlags X n} (hU : U.radial_contraction_condition) {r : ℕ}
    (f : Fin r → X → ℂ) (hf : ∀ i, U.is_differentiable_function (f i)) : U.is_differentiable_function fun z => ∑ i, f i z := by
  have h := Finset.sum_induction (fun i => f i) U.is_differentiable_function (fun a b ha hb => is_differentiable_function_add hM hU ha hb)
    ((hM n X U hU).2.2.1 _ _ (boundary_condition_const hM hU 0) fun x _ => rfl) (s := Finset.univ) fun i _ => hf i
  exact (hM n X U hU).2.2.1 _ _ h fun x _ => by simp

end

private lemma exists_nonvanishing_linear_combination_1 {X : Type} {r : ℕ} (g : Fin r → X → ℂ) (F : Set X) (hF : F.Finite)
    (h : ∀ x ∈ F, ∃ i, g i x ≠ 0) : ∃ c : Fin r → ℂ, ∀ x ∈ F, ∑ i, c i * g i x ≠ 0 := by
  let q : X → Polynomial ℂ := fun x => ∑ i : Fin r, Polynomial.C (g i x) * Polynomial.X ^ (i : ℕ)
  have hq : ∀ x ∈ F, q x ≠ 0 := by
    intro x hx h0
    obtain ⟨i, hi⟩ := h x hx
    have := congrArg (fun p => Polynomial.coeff p i) h0
    simp [q, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Fin.val_inj] at this
    exact hi this
  obtain ⟨t, ht⟩ := (hF.biUnion fun x hx => Polynomial.finite_setOfPred_isRoot (hq x hx)).exists_notMem
  refine ⟨fun i => t ^ (i : ℕ), fun x hx h0 => ht (Set.mem_biUnion hx ?_)⟩
  simp only [Set.mem_ofPred_eq, Polynomial.IsRoot, q, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  rw [← h0]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem polynomial_continuity_criterion_3 : continuous_field_extension_condition_1 := by
  intro hL n r X _ U g hU hg
  have hM : meromorphic_differential_condition := hL.germ_control_of_bounded_norm
  have hP : ∀ c : MvPolynomial (Fin n) ℂ, U.DifferentiablePointGerm fun z => MvPolynomial.eval (U.p z) c :=
    fun c => ((hM n X U hU).1 c).1
  refine ⟨differentiable_germ_ideal U g hP, ?_, fun Q hQ => hQ⟩
  ext ξ
  constructor
  · rintro ⟨z, ⟨hz, h_ne_zero_105⟩, rfl⟩
    refine ⟨hU.2.1 z hz, ?_⟩
    rintro Q ⟨a, -, hQa⟩
    rw [hQa z hz]
    simp [h_ne_zero_105]
  · rintro ⟨hΔ, hI⟩
    by_contra eva_108
    have hlo_133 : ∀ x ∈ U.exists_nearby_value_with_bounded_finset ξ, ∃ i, g i x ≠ 0 := by
      intro x hx
      by_contra h
      push Not at h
      exact eva_108 ⟨x, ⟨hx.1, h⟩, hx.2⟩
    obtain ⟨c, hc⟩ := exists_nonvanishing_linear_combination_1 g (U.exists_nearby_value_with_bounded_finset ξ) (hU.2.2.2 ξ) hlo_133
    set h : X → ℂ := fun x => ∑ i, c i * g i x with h_def
    have hh : U.is_differentiable_function h :=
      differentiable_function_sum hM hU _ fun i => admissible_mul_discriminant hM hU (boundary_condition_const hM hU (c i)) (hg i)
    obtain ⟨a, P, hPa⟩ := (hM n X U hU).2.2.2.1 h hh
    set s : X → ℂ := fun z => MvPolynomial.eval (U.p z) U.Δ ^ a * h z with scale_eq_rpow
    have hs : U.is_differentiable_function s := admissible_mul_discriminant hM hU (differentiable_function_pow hM hU ((hM n X U hU).1 U.Δ) a) hh
    set D : X → ℂ := fun z => P.divX.eval₂ (MvPolynomial.eval (U.p z)) (s z) with h_arg_13791
    have hD : U.is_differentiable_function D := differentiable_polynomial_substitution hM hU hs P.divX
    have hmem : P.coeff 0 ∈ differentiable_germ_ideal U g hP := by
      refine ⟨fun i z => -(c i * (MvPolynomial.eval (U.p z) U.Δ ^ a * D z)), fun i => ?_, fun z hz => ?_⟩
      · have := admissible_mul_discriminant hM hU (boundary_condition_const hM hU (-c i))
          (admissible_mul_discriminant hM hU (differentiable_function_pow hM hU ((hM n X U hU).1 U.Δ) a) hD)
        exact fun O σ hσ => (this.1 O σ hσ).congr fun ξ _ => by simp
      · have house_zero_2 : P.eval₂ (MvPolynomial.eval (U.p z)) (s z) = 0 := by
          rw [hPa (U.p z) (hU.2.1 z hz), finprod_mem_eq_finite_toFinset_prod _ (hU.2.2.2 (U.p z))]
          exact Finset.prod_eq_zero (i := z) ((Set.Finite.mem_toFinset _).2 ⟨hz, rfl⟩) (by simp [s])
        have hsplit := congrArg (fun R => R.eval₂ (MvPolynomial.eval (U.p z)) (s z)) (Polynomial.X_mul_divX_add P)
        simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_X, Polynomial.eval₂_C] at hsplit
        rw [house_zero_2] at hsplit
        have hcoeff : MvPolynomial.eval (U.p z) (P.coeff 0) = -(s z * D z) := by
          rw [h_arg_13791]; linear_combination hsplit
        rw [hcoeff, scale_eq_rpow, h_def]
        simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
    refine absurd (hI _ hmem) ?_
    rw [← Polynomial.eval₂_at_zero, hPa ξ hΔ, finprod_mem_eq_finite_toFinset_prod _ (hU.2.2.2 ξ)]
    refine Finset.prod_ne_zero_iff.2 fun x hx => ?_
    rw [Set.Finite.mem_toFinset] at hx
    simpa [hΔ] using hc x hx

end w_arith.PolynomialLinearAlgebra_1.Core
