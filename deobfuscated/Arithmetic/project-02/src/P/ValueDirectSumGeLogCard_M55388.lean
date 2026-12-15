import P.UniformEndpointHypotheses_M64048

noncomputable section
namespace w_arith.UniformTestBounds.PolynomialIdeal_1
open Polynomial SmoothCurve_1
open scoped Polynomial.Bivariate

variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B]

def hypersurface_presentation_inr (G : A[X][Y]) : A[X][Y] := G.sum fun n a => monomial n (derivative a)

theorem coeff_hypersurface_presentation_inr (G : A[X][Y]) (n : ℕ) : (hypersurface_presentation_inr G).coeff n = derivative (G.coeff n) := by
  classical
  rw [hypersurface_presentation_inr, coeff_sum]
  simp only [sum_def, coeff_monomial, Finset.sum_ite_eq', mem_support_iff]
  split_ifs with h
  · rfl
  · simp [not_not.1 h]

theorem inner_derivative_add (G H : A[X][Y]) : hypersurface_presentation_inr (G + H) = hypersurface_presentation_inr G + hypersurface_presentation_inr H := by
  ext1 n; simp [coeff_hypersurface_presentation_inr]

theorem inner_derivative_monomial (n : ℕ) (a : A[X]) : hypersurface_presentation_inr (monomial n a) = monomial n (derivative a) := by
  classical
  ext1 i; simp only [coeff_hypersurface_presentation_inr, coeff_monomial]; split_ifs <;> simp

theorem inner_derivative_commutes (G : A[X][Y]) : hypersurface_presentation_inr (derivative G) = derivative (hypersurface_presentation_inr G) := by
  ext1 n; simp [coeff_hypersurface_presentation_inr, coeff_derivative]

theorem hypersurface_inr_map {A' : Type} [CommRing A'] (f : A →+* A') (G : A[X][Y]) :
    hypersurface_presentation_inr (G.map (mapRingHom f)) = (hypersurface_presentation_inr G).map (mapRingHom f) := by
  ext1 n; simp [coeff_hypersurface_presentation_inr]

theorem evaluation_monomial (x y : B) (n : ℕ) (a : A[X]) : aevalAeval x y (monomial n a) = aeval x a * y ^ n := by
  rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, aevalAeval_C, aevalAeval_Y]

theorem value_direct_sum_ge_log_card {M : Type} [AddCommGroup M] [Module A M] [Module B M] [IsScalarTower A B M] (D : Derivation A B M)
    (x y : B) (p : A[X][Y]) :
    D (aevalAeval x y p) = aevalAeval x y (hypersurface_presentation_inr p) • D x + aevalAeval x y (derivative p) • D y := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq, inner_derivative_add, add_smul]; abel
  | monomial n a =>
    rw [inner_derivative_monomial, derivative_monomial, evaluation_monomial, evaluation_monomial, evaluation_monomial, D.leibniz, D.leibniz_pow,
      D.map_aeval, map_mul, map_natCast, ← Nat.cast_smul_eq_nsmul B]
    module

theorem map_search_value {C : Type} [CommRing C] [Algebra A C] (f : B →ₐ[A] C) (x y : B) (p : A[X][Y]) :
    f (aevalAeval x y p) = aevalAeval (f x) (f y) p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | monomial n a => rw [evaluation_monomial, evaluation_monomial, map_mul, map_pow, aeval_algHom_apply]

def up : A[X][Y] →ₐ[A] MvPolynomial (Fin 3) A := aevalAeval (.X 0) (.X 1)

theorem clear (G h : A[X][Y]) (q : MvPolynomial (Fin 3) A) : ∃ (n : ℕ) (p : A[X][Y]),
    up h ^ n * q - up p ∈ Ideal.span (Set.range ![up G, .X 2 * up h - 1]) := by
  set I := Ideal.span (Set.range ![up G, .X 2 * up h - 1])
  induction q using MvPolynomial.induction_on with
  | C a => exact ⟨0, C (C a), by simp [up]⟩
  | add q q' hq hq' =>
    obtain ⟨n, p, e⟩ := hq
    obtain ⟨n', p', e'⟩ := hq'
    refine ⟨n + n', h ^ n' * p + h ^ n * p', ?_⟩
    convert I.add_mem (I.mul_mem_left (up h ^ n') e) (I.mul_mem_left (up h ^ n) e') using 1
    simp only [map_add, map_mul, map_pow]; ring
  | mul_X q i hq =>
    obtain ⟨n, p, e⟩ := hq
    have r : MvPolynomial.X 2 * up h - 1 ∈ I := Ideal.subset_span ⟨1, rfl⟩
    match i with
    | 0 =>
      refine ⟨n, p * C .X, ?_⟩
      convert I.mul_mem_left (.X 0) e using 1
      simp only [up, map_mul, aevalAeval_X]; ring
    | 1 =>
      refine ⟨n, p * .X, ?_⟩
      convert I.mul_mem_left (.X 1) e using 1
      simp only [up, map_mul, aevalAeval_Y]; ring
    | 2 =>
      refine ⟨n + 1, p, ?_⟩
      convert I.add_mem e (I.mul_mem_left (up h ^ n * q) r) using 1
      ring

theorem aeval_bivariate_substitution (x y w : B) (p : A[X][Y]) : MvPolynomial.aeval (R := A) ![x, y, w] (up p) = aevalAeval x y p := by
  rw [up, map_search_value]; simp

theorem inf_binary_row_kernel (x y w : B) (G h : A[X][Y]) (hG : ∀ p, aevalAeval x y p = 0 ↔ G ∣ p)
    (hw : w * aevalAeval x y h = 1) : Ideal.span (Set.range ![up G, .X 2 * up h - 1]) =
      RingHom.ker (MvPolynomial.aeval (R := A) ![x, y, w]) := by
  have le : Ideal.span (Set.range ![up G, .X 2 * up h - 1]) ≤
      RingHom.ker (MvPolynomial.aeval (R := A) ![x, y, w]) := by
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    match i with
    | 0 => exact (aeval_bivariate_substitution x y w G).trans ((hG G).2 dvd_rfl)
    | 1 =>
      change MvPolynomial.aeval _ (MvPolynomial.X 2 * up h - 1) = 0
      rw [map_sub, map_mul, aeval_bivariate_substitution, map_one, MvPolynomial.aeval_X, sub_eq_zero]; exact hw
  refine le_antisymm le fun q hq => ?_
  obtain ⟨n, p, e⟩ := clear G h q
  have e' := le e
  rw [RingHom.mem_ker] at hq e'
  rw [map_sub, map_mul, hq, aeval_bivariate_substitution, mul_zero, zero_sub, neg_eq_zero, hG] at e'
  obtain ⟨p, rfl⟩ := e'
  have m : up G ∈ Ideal.span (Set.range ![up G, .X 2 * up h - 1]) := Ideal.subset_span ⟨0, rfl⟩
  have u : .X 2 * up h - 1 ∈ Ideal.span (Set.range ![up G, .X 2 * up h - 1]) := Ideal.subset_span ⟨1, rfl⟩
  generalize Ideal.span (Set.range ![up G, .X 2 * up h - 1]) = I at e m u ⊢
  rw [← Ideal.Quotient.eq_zero_iff_mem] at m ⊢
  rw [← Ideal.Quotient.eq, map_mul, map_mul, map_mul, map_pow, m, zero_mul] at e
  rw [← Ideal.Quotient.eq, map_mul, map_one] at u
  exact ((IsUnit.of_mul_eq_one_right _ u).pow n).mul_right_eq_zero.1 e

theorem localized_derivation_coordinates (G h : A[X][Y]) : auxiliary_polynomial_transform ![up G, .X 2 * up h - 1] (.X 0) = up (derivative G) * up h ∧
    auxiliary_polynomial_transform ![up G, .X 2 * up h - 1] (.X 1) = -(up (hypersurface_presentation_inr G) * up h) := by
  have d0 : ∀ p : A[X][Y], MvPolynomial.pderiv 0 (up p) = up (hypersurface_presentation_inr p) := fun p => by rw [up, value_direct_sum_ge_log_card]; simp
  have d1 : ∀ p : A[X][Y], MvPolynomial.pderiv 1 (up p) = up (derivative p) := fun p => by rw [up, value_direct_sum_ge_log_card]; simp
  have d2 : ∀ p : A[X][Y], MvPolynomial.pderiv 2 (up p) = 0 := fun p => by rw [up, value_direct_sum_ge_log_card]; simp
  have j : ∀ q, auxiliary_polynomial_transform ![up G, .X 2 * up h - 1] q = Matrix.det !![q.pderiv 0, q.pderiv 1, q.pderiv 2;
      up (hypersurface_presentation_inr G), up (derivative G), 0; .X 2 * up (hypersurface_presentation_inr h), .X 2 * up (derivative h), up h] := fun q => by
    rw [auxiliary_polynomial_transform]
    congr 1
    ext1 a b
    fin_cases a <;> fin_cases b <;> simp [d0, d1, d2]
  constructor <;> rw [j, Matrix.det_fin_three] <;> simp

theorem exists_hypersurface_derivation (x y w : B) (G h : A[X][Y]) (hG : ∀ p, aevalAeval x y p = 0 ↔ G ∣ p)
    (hw : w * aevalAeval x y h = 1) (top : Algebra.adjoin A {x, y, w} = ⊤) : ∃ δ : Derivation A B B, relative_derivation_condition_1 δ ∧
      δ x = aevalAeval x y (derivative G) * aevalAeval x y h ∧ δ y = -(aevalAeval x y (hypersurface_presentation_inr G) * aevalAeval x y h) := by
  have lie_bracket_intertwining : Function.Surjective (MvPolynomial.aeval (R := A) ![x, y, w]) := by
    rw [← AlgHom.range_eq_top, MvPolynomial.aeval_range, ← top]
    congr 1
    ext; simp [or_comm, or_left_comm]
  let P : Algebra.Presentation A B (Fin 3) (Fin 2) :=
    { toGenerators := .ofSurjective _ lie_bracket_intertwining
      relation := ![up G, .X 2 * up h - 1]
      span_range_relation_eq_ker := by
        rw [Algebra.Generators.ker_eq_ker_aeval_val]
        exact inf_binary_row_kernel x y w G h hG hw }
  obtain ⟨δ, hδ⟩ := (witt_homogeneous_certificate.independence_bounds_of_model_lifting_jump.ring_algebra_condition_3 A B).1 2 P
  have e : ∀ p, δ (MvPolynomial.aeval ![x, y, w] p) =
    MvPolynomial.aeval ![x, y, w] (auxiliary_polynomial_transform ![up G, .X 2 * up h - 1] p) := hδ
  have e0 := e (.X 0)
  have e1 := e (.X 1)
  rw [(localized_derivation_coordinates G h).1, map_mul, aeval_bivariate_substitution, aeval_bivariate_substitution, MvPolynomial.aeval_X] at e0
  rw [(localized_derivation_coordinates G h).2, map_neg, map_mul, aeval_bivariate_substitution, aeval_bivariate_substitution, MvPolynomial.aeval_X] at e1
  exact ⟨δ, ⟨2, P, hδ⟩, e0, e1⟩

theorem aeval_unramified_of_derivations_eq_zero (x y w : B) (G h : A[X][Y]) (hw : w * aevalAeval x y h = 1)
    (top : Algebra.adjoin A {x, y, w} = ⊤) (h0 : aevalAeval x y (hypersurface_presentation_inr G) = 0) (h1 : aevalAeval x y (derivative G) = 0)
    (hu : IsUnit (aevalAeval x y (hypersurface_presentation_inr (hypersurface_presentation_inr G) * derivative (derivative G) - hypersurface_presentation_inr (derivative G) ^ 2))) :
    Algebra.FormallyUnramified A B := by
  let D := KaehlerDifferential.D A B
  have e0 := value_direct_sum_ge_log_card D x y (hypersurface_presentation_inr G)
  have e1 := value_direct_sum_ge_log_card D x y (derivative G)
  rw [h0, map_zero, ← inner_derivative_commutes] at e0
  rw [h1, map_zero] at e1
  rw [map_sub, map_mul, map_pow] at hu
  have hx : D x = 0 := hu.smul_eq_zero.1 (by
    linear_combination (norm := module) -aevalAeval x y (derivative (derivative G)) • e0 +
      aevalAeval x y (hypersurface_presentation_inr (derivative G)) • e1)
  have hy : D y = 0 := hu.smul_eq_zero.1 (by
    linear_combination (norm := module) -aevalAeval x y (hypersurface_presentation_inr (hypersurface_presentation_inr G)) • e1 + aevalAeval x y (hypersurface_presentation_inr (derivative G)) • e0)
  have hw' : D w = 0 := (IsUnit.of_mul_eq_one_right _ hw).smul_eq_zero.1 (by
    have := congrArg D hw
    rwa [D.leibniz, value_direct_sum_ge_log_card, hx, hy, D.map_one_eq_zero, smul_zero, smul_zero, add_zero, smul_zero, zero_add] at this)
  have : D = 0 := Derivation.ext_of_adjoin_eq_top _ top (by rintro _ (rfl | rfl | rfl) <;> assumption)
  refine ⟨subsingleton_of_forall_eq 0 fun ω => ?_⟩
  have m : ω ∈ Submodule.span B (Set.range D) := by rw [KaehlerDifferential.span_range_derivation]; trivial
  simpa [this] using m

theorem hypersurface_second_derivative_identity (x y w : B) (G h : A[X][Y]) (hG : ∀ p, aevalAeval x y p = 0 ↔ G ∣ p)
    (hw : w * aevalAeval x y h = 1) (top : Algebra.adjoin A {x, y, w} = ⊤)
    (hu : ∃ p ∈ ({hypersurface_presentation_inr G, derivative G, hypersurface_presentation_inr (hypersurface_presentation_inr G) * derivative (derivative G) - hypersurface_presentation_inr (derivative G) ^ 2} : Set A[X][Y]),
      IsUnit (aevalAeval x y p)) : ∃ δ : Derivation A B B, relative_derivation_condition_1 δ ∧ mordell_derivation_hypothesis δ ∧
      δ x = aevalAeval x y (derivative G) * aevalAeval x y h := by
  obtain ⟨δ, hδ, hx, hy⟩ := exists_hypersurface_derivation x y w G h hG hw top
  refine ⟨δ, hδ, ?_, hx⟩
  let π := Ideal.Quotient.mkₐ A (Ideal.span (Set.range δ))
  have z : ∀ b, π (δ b) = 0 := fun b => Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨b, rfl⟩)
  have hw' := congrArg π hw
  rw [map_mul, map_one] at hw'
  have u := IsUnit.of_mul_eq_one_right _ hw'
  have h1 := z x
  have h0 := z y
  rw [hx, map_mul, u.mul_left_eq_zero, map_search_value] at h1
  rw [hy, map_neg, neg_eq_zero, map_mul, u.mul_left_eq_zero, map_search_value] at h0
  rw [map_search_value] at hw'
  refine aeval_unramified_of_derivations_eq_zero (π x) (π y) (π w) G h hw' ?_ h0 h1 ?_
  · have := congrArg (Subalgebra.map π) top
    rwa [AlgHom.map_adjoin, Algebra.map_top, (AlgHom.range_eq_top _).2 (Ideal.Quotient.mkₐ_surjective _ _),
      Set.image_insert_eq, Set.image_pair] at this
  · obtain ⟨p, hp, hu⟩ := hu
    have hu' := hu.map π
    rw [map_search_value] at hu'
    rcases hp with rfl | rfl | rfl
    · have := subsingleton_of_zero_eq_one (isUnit_zero_iff.1 (h0 ▸ hu')); exact isUnit_of_subsingleton _
    · have := subsingleton_of_zero_eq_one (isUnit_zero_iff.1 (h1 ▸ hu')); exact isUnit_of_subsingleton _
    · exact hu'

end w_arith.UniformTestBounds.PolynomialIdeal_1
