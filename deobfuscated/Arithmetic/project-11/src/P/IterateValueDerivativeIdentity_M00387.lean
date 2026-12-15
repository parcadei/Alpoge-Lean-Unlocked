import P.DegreeBoundTransform_M49405

noncomputable section
namespace ExplicitBounds_1.NumberFieldPlaces_1
open w_arith w_arith.PlaneModel_1
open NumberField Polynomial IntermediateField Module WithZero w_arith.D

variable {K : Type} [Field K] [NumberField K] {δ : ℕ} {Λ : ℝ} {Ω : Type} [Field Ω] [Algebra Alg_100 Ω]

omit [NumberField K] in
private lemma deriv_algebraic_integer_eq_zero (ι : K →+* Alg_100) (IterateGrowthBounds : FixedPairDecomposition Ω) (a : 𝓞 K) :
    IterateGrowthBounds.d ((((algebraMap Alg_100 Ω).comp ι).comp (algebraMap (𝓞 K) K)) a) = 0 := by
  simp only [RingHom.comp_apply]
  exact IterateGrowthBounds.d.map_algebraMap _

omit [NumberField K] in
private lemma deriv_eval_int_poly (ι : K →+* Alg_100) (IterateGrowthBounds : FixedPairDecomposition Ω) (p : (𝓞 K)[X]) :
    IterateGrowthBounds.d (eval₂RingHom (((algebraMap Alg_100 Ω).comp ι).comp (algebraMap (𝓞 K) K)) IterateGrowthBounds.t p) =
      eval₂RingHom (((algebraMap Alg_100 Ω).comp ι).comp (algebraMap (𝓞 K) K)) IterateGrowthBounds.t (derivative p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, derivative_add, map_add, hp, hq]
  | monomial n a =>
    rw [derivative_monomial]
    simp only [coe_eval₂RingHom, eval₂_monomial, Derivation.leibniz, Derivation.leibniz_pow, IterateGrowthBounds.degree_eq_one,
      deriv_algebraic_integer_eq_zero, smul_eq_mul, nsmul_eq_mul, mul_zero, add_zero, map_mul, map_natCast]
    ring

omit [NumberField K] in
private lemma degree_bound_transform_add (P Q : (𝓞 K)[X][X]) : degree_bound_transform (P + Q) = degree_bound_transform P + degree_bound_transform Q := by
  unfold degree_bound_transform
  exact sum_add_index _ _ _ (fun _ => by simp) (fun _ _ _ => by simp [derivative_add])

omit [NumberField K] in
private lemma degree_bound_transform_monomial (n : ℕ) (p : (𝓞 K)[X]) : degree_bound_transform (monomial n p) =
    monomial n (derivative p) := by
  unfold degree_bound_transform
  exact sum_monomial_index _ _ (by simp)

omit [NumberField K] in
private lemma degree_transform_value_relation (ι : K →+* Alg_100) (IterateGrowthBounds : FixedPairDecomposition Ω) (y : Ω) (P : (𝓞 K)[X][X]) :
    IterateGrowthBounds.d (value_1 ((algebraMap Alg_100 Ω).comp ι) IterateGrowthBounds.t y P) =
        value_1 ((algebraMap Alg_100 Ω).comp ι) IterateGrowthBounds.t y (degree_bound_transform P) +
      value_1 ((algebraMap Alg_100 Ω).comp ι) IterateGrowthBounds.t y (derivative P) * IterateGrowthBounds.d y := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    simp only [value_1, eval₂_add, map_add, degree_bound_transform_add] at hP hQ ⊢
    rw [hP, hQ]; ring
  | monomial n p =>
    rw [degree_bound_transform_monomial, derivative_monomial]
    simp only [value_1, eval₂_monomial, Derivation.leibniz, Derivation.leibniz_pow, deriv_eval_int_poly,
      smul_eq_mul, nsmul_eq_mul, map_mul, map_natCast]
    ring

private lemma eval_delta_ne_zero (M : ProjectiveImageCriterion K δ Λ) (ι : K →+* Alg_100) (IterateGrowthBounds : FixedPairDecomposition Ω) (y : Ω) :
    value_1 ((algebraMap Alg_100 Ω).comp ι) IterateGrowthBounds.t y (.C M.Δ) ≠ 0 := by
  intro h
  have hinj : Function.Injective (ι.comp (algebraMap (𝓞 K) K)) :=
    ι.injective.comp (FaithfulSMul.algebraMap_injective (𝓞 K) K)
  have hp : M.Δ.map (ι.comp (algebraMap (𝓞 K) K)) ≠ 0 :=
    (Polynomial.map_ne_zero_iff hinj).2 M.ne_zero
  apply hp
  apply transcendental_iff.1 IterateGrowthBounds.transcendental
  simpa [value_1, aeval_def, eval₂_map, RingHom.comp_assoc] using h

theorem iterate_value_derivative_identity (M : ProjectiveImageCriterion K δ Λ) (ι : K →+* Alg_100) (IterateGrowthBounds : FixedPairDecomposition Ω) (y : Ω)
    (hM : M.DifferentialCoordinateSystem ι IterateGrowthBounds y)
    (e c k : ℕ) (A : (𝓞 K)[X][X]) :
    (e : Ω) * value_1 ((algebraMap Alg_100 Ω).comp ι) IterateGrowthBounds.t y (.C M.R) *
        IterateGrowthBounds.d (value_1 ((algebraMap Alg_100 Ω).comp ι) IterateGrowthBounds.t y A / value_1 ((algebraMap Alg_100 Ω).comp ι) IterateGrowthBounds.t y
            (.C M.Δ) ^ (k + 1)) +
      (c : Ω) * IterateGrowthBounds.d (value_1 ((algebraMap Alg_100 Ω).comp ι) IterateGrowthBounds.t y (.C M.R)) *
        (value_1 ((algebraMap Alg_100 Ω).comp ι) IterateGrowthBounds.t y A / value_1 ((algebraMap Alg_100 Ω).comp ι) IterateGrowthBounds.t y
            (.C M.Δ) ^ (k + 1)) =
      value_1 ((algebraMap Alg_100 Ω).comp ι) IterateGrowthBounds.t y (projective_auxiliary_polynomial M e c k A) /
        value_1 ((algebraMap Alg_100 Ω).comp ι) IterateGrowthBounds.t y (.C M.Δ) ^ (k + 2) := by
  classical
  set ev := value_1 ((algebraMap Alg_100 Ω).comp ι) IterateGrowthBounds.t y with exi_115
  have hD := eval_delta_ne_zero M ι IterateGrowthBounds y
  rw [← exi_115] at hD
  have hg : ev M.g = 0 := hM.1
  have h0 : ev (degree_bound_transform M.g) + ev (derivative M.g) * IterateGrowthBounds.d y = 0 := by
    rw [exi_115, ← degree_transform_value_relation, hM.1, map_zero]
  obtain ⟨Q, hQ⟩ := M.exists_integer_of_power_basis_exists_root
  have hB : ev M.B * ev (derivative M.g) = ev (.C M.Δ) := by
    have := congrArg ev hQ
    simp only [exi_115, value_1, eval₂_sub, eval₂_mul] at this hg ⊢
    rw [hg, zero_mul, sub_eq_zero] at this
    exact this
  have hdy : ev (.C M.Δ) * IterateGrowthBounds.d y = - (ev M.B * ev (degree_bound_transform M.g)) := by
    linear_combination ev M.B * h0 - IterateGrowthBounds.d y * hB
  have hC : ∀ p : (𝓞 K)[X], IterateGrowthBounds.d (ev (.C p)) = ev (.C (derivative p)) := by
    intro p
    rw [exi_115, degree_transform_value_relation, derivative_C, degree_bound_transform]
    simp [value_1, sum_C_index]
  have hE : ∀ P, ev P = eval₂RingHom (eval₂RingHom
      (((algebraMap Alg_100 Ω).comp ι).comp (algebraMap (𝓞 K) K)) IterateGrowthBounds.t) y P :=
    fun _ => rfl
  have h_mem_548 : IterateGrowthBounds.d y = -(ev M.B * ev (degree_bound_transform M.g)) / ev (.C M.Δ) := by
    field_simp
    linear_combination hdy
  have h_le_1245 : IterateGrowthBounds.d (ev A) = ev (degree_bound_transform A) + ev (derivative A) * IterateGrowthBounds.d y := degree_transform_value_relation ι IterateGrowthBounds y A
  rw [hE (projective_auxiliary_polynomial M e c k A)]
  simp only [projective_auxiliary_polynomial, map_mul, map_sub, map_add, map_natCast]
  simp only [← hE]
  rw [Derivation.leibniz_div, Derivation.leibniz_pow, hC, hC, h_le_1245, h_mem_548]
  simp only [smul_eq_mul, nsmul_eq_mul]
  field_simp
  push_cast
  ring

end ExplicitBounds_1.NumberFieldPlaces_1
