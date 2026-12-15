import P.ArithmeticPolynomialFamilyCondition_M68366
import P.EffectiveFormBoundMono_M66836

section

noncomputable section
namespace ExplicitBounds_1.NumberFieldPolynomials_7.DifferentialMatrixModel
open w_arith MvPolynomial w_arith.V w_arith.V.EffectiveForm_1 NumberFieldPolynomials_7.FiltrationBreakpoints
open Fintype (card)

namespace PolynomialSubstitution_7

theorem eval_nested_eq_aeval_sum_elim {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S)
    (p : MvPolynomial (γ ⊕ ι) ℤ) :
    eval_sum_vars c x p = aeval (Sum.elim c x) p := by
  rw [aeval_def, algebraMap_int_eq]
  rfl

theorem eval_nested_option_equiv_left_eq_aeval {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S) (Θ : S)
    (R : MvPolynomial (Option (γ ⊕ ι)) ℤ) :
    eval_parameter_polynomial c x Θ (optionEquivLeft ℤ _ R) = aeval
        (fun o => o.elim Θ (Sum.elim c x)) R := by
  induction R using MvPolynomial.induction_on with
  | C a =>
    simp only [eval_parameter_polynomial, optionEquivLeft_C, Polynomial.eval₂_C, algHom_C,
        algebraMap_int_eq]
    simp [eval_sum_vars]
  | add p q hp hq => simp [eval_parameter_polynomial, map_add] at *; rw [hp, hq]
  | mul_X p i hp =>
    simp only [eval_parameter_polynomial, map_mul, Polynomial.eval₂_mul] at *
    rw [hp]
    cases i with
    | none => simp [optionEquivLeft_X_none]
    | some j => simp [optionEquivLeft_X_some, eval_nested_eq_aeval_sum_elim]

theorem aeval_scaled_algebra_map_of_homogeneous {σ S : Type} [CommRing S] {P : MvPolynomial σ ℤ} {k : ℕ}
    (hP : P.IsHomogeneous k) (d : S) (y : σ → S) : aeval (fun i => d * y i) P =
        d ^ k * aeval y P := by
  rw [aeval_def, aeval_def, eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hk : ∑ i ∈ m.support, m i = k := by
    have := hP (mem_support_iff.mp hm)
    simpa [Finsupp.weight_apply, Finsupp.sum, Finsupp.degree] using this
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hk]
  ring

def extend_polynomial {σ : Type} (Q : MvPolynomial σ ℤ) (n : ℕ) : MvPolynomial (Option σ) ℤ :=
  ∑ k ∈ Finset.range (n + 1), X none ^ (n - k) * rename some (homogeneousComponent k Q)

theorem aeval_homogenize_scaled {σ S : Type} [CommRing S] {Q : MvPolynomial σ ℤ} {n : ℕ}
    (hQ : Q.totalDegree ≤ n)
    (d : S) (y : σ → S) :
    aeval (fun o => o.elim d fun i => d * y i) (extend_polynomial Q n) = d ^ n * aeval y Q := by
  have hsum : ∑ k ∈ Finset.range (n + 1), homogeneousComponent k Q = Q := by
    conv_rhs => rw [← sum_homogeneousComponent Q]
    refine (Finset.sum_subset (Finset.range_subset_range.2 (by omega)) fun k _ hk => ?_).symm
    rw [Finset.mem_range, not_lt] at hk
    exact homogeneousComponent_eq_zero k Q (by omega)
  conv_rhs => rw [← hsum]
  rw [extend_polynomial, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [map_mul, map_pow, aeval_X, aeval_rename]
  have : ((fun o : Option σ => o.elim d fun i => d * y i) ∘ some) = fun i => d * y i := rfl
  rw [this, aeval_scaled_algebra_map_of_homogeneous (homogeneousComponent_isHomogeneous k Q), ← mul_assoc]
  change d ^ (n - k) * d ^ k * _ = _
  rw [pow_sub_mul_pow d (by rw [Finset.mem_range] at hk; omega)]

theorem bounded_homogeneous_component {σ : Type} {g : ℕ} {Q : MvPolynomial σ ℤ} (hQ : Bounded_1 g Q)
    (k : ℕ) :
    Bounded_1 g (homogeneousComponent k Q) := by
  have hsub : (homogeneousComponent k Q).support ⊆ Q.support := fun m hm => by
    rw [mem_support_iff, coeff_homogeneousComponent] at hm
    split_ifs at hm with h
    · exact mem_support_iff.2 hm
    · exact absurd rfl hm
  refine ⟨(totalDegree_le_of_support_subset hsub).trans hQ.1, le_trans ?_ hQ.2⟩
  calc ∑ a ∈ (homogeneousComponent k Q).support, ((homogeneousComponent k Q).coeff a).natAbs
      ≤ ∑ a ∈ (homogeneousComponent k Q).support, (Q.coeff a).natAbs := by
        refine Finset.sum_le_sum fun m _ => ?_
        rw [coeff_homogeneousComponent]
        split_ifs <;> simp
    _ ≤ ∑ a ∈ Q.support, (Q.coeff a).natAbs := Finset.sum_le_sum_of_subset hsub

theorem bounded_homogenization {σ : Type} {g : ℕ} {Q : MvPolynomial σ ℤ} (hQ : Bounded_1 g Q) :
    Bounded_1 (3 * g + 1) (extend_polynomial Q g) := by
  have h := MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.bounded_sum_of_card_le_pow_two (Finset.range (g + 1))
    (fun k => (X none ^ (g - k) * rename some (homogeneousComponent k Q) :
        MvPolynomial (Option σ) ℤ))
    (g := g + g) fun k _ => MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.effective_form_bound_mono (by omega)
      (MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.mv_polynomial_mul_bounded_add (MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.bounded_pow_1
          (MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.degree_coeff_bound_variable none) (g - k))
          (MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.bounded_rename_of_le (bounded_homogeneous_component hQ k) some))
  rw [Finset.card_range] at h
  exact MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.effective_form_bound_mono (by omega) h

theorem nested_eval_transfer {F K S γ ι : Type} [Field F] [Field K] [Algebra F K]
    [CommRing S]
    (c : γ → F) (t : ι → K) (ht : AlgebraicIndependent F t) (c' : γ → S) (T : ι → S)
    (hc : vanishes_on_ideal (ExplicitBounds_1.ParametricPolynomialPresentation.witt_constraint_polynomials c) c') {f : MvPolynomial (γ ⊕ ι) ℤ}
    (hf : eval_sum_vars (algebraMap F K ∘ c) t f = 0) : eval_sum_vars c' T f = 0 := by
  let ψ : MvPolynomial (γ ⊕ ι) ℤ →+* MvPolynomial ι (MvPolynomial γ ℤ) :=
    eval₂Hom (C.comp (Int.castRingHom _)) (Sum.elim (fun j => C (X j)) X)
  have key : ∀ (R : Type) [CommRing R] (a : γ → R) (z : ι → R) (p : MvPolynomial (γ ⊕ ι) ℤ),
      eval_sum_vars a z p = eval₂ (aeval a : MvPolynomial γ ℤ →ₐ[ℤ] R).toRingHom z (ψ p) := by
    intro R _ a z p
    have : (eval_sum_vars a z : MvPolynomial (γ ⊕ ι) ℤ →+* R) =
        (eval₂Hom (aeval a : MvPolynomial γ ℤ →ₐ[ℤ] R).toRingHom z).comp ψ := by
      refine MvPolynomial.ringHom_ext (fun r => ?_) fun i => ?_
      · simp [eval_sum_vars, ψ]
      · cases i <;> simp [eval_sum_vars, ψ]
    exact congrArg (fun φ : MvPolynomial (γ ⊕ ι) ℤ →+* R => φ p) this
  have is_unit_of_matrix_base_change : MvPolynomial.map (aeval c : MvPolynomial γ ℤ →ₐ[ℤ] F).toRingHom (ψ f) = 0 := by
    refine (injective_iff_map_eq_zero _).1 ht _ ?_
    rw [key] at hf
    rw [aeval_def, eval₂_map]
    convert hf using 2
    ext p <;> simp
  have h_loc_4719 : MvPolynomial.map (aeval c' : MvPolynomial γ ℤ →ₐ[ℤ] S).toRingHom (ψ f) = 0 := by
    ext m
    have h0 := congrArg (fun p => p.coeff m) is_unit_of_matrix_base_change
    simp only [coeff_map, AddMonoidAlgebra.coeff_zero] at h0 ⊢
    exact hc _ (RingHom.mem_ker.2 h0)
  rw [key]
  have := congrArg (eval₂ (RingHom.id S) T) h_loc_4719
  rw [eval₂_map, RingHom.id_comp, eval₂_zero] at this
  exact this

theorem aeval_option_equiv_left_symm {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S) (Θ : S)
    (p : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    aeval (fun o => o.elim Θ (Sum.elim c x)) ((optionEquivLeft ℤ _).symm p) =
        eval_parameter_polynomial c x Θ p := by
  rw [← eval_nested_option_equiv_left_eq_aeval, AlgEquiv.apply_symm_apply]

theorem aeval_rename_some {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S) (Θ : S)
    (p : MvPolynomial (γ ⊕ ι) ℤ) : aeval (fun o => o.elim Θ (Sum.elim c x)) (rename some p) =
        eval_sum_vars c x p := by
  rw [aeval_rename, eval_nested_eq_aeval_sum_elim]
  rfl

theorem bounded_option_equiv_symm_of_height {σ : Type} {N : ℕ} {p : Polynomial (MvPolynomial σ ℤ)}
    (hp : height_polynomial_bound N p) :
    Bounded_1 (2 * N + 1) ((optionEquivLeft ℤ σ).symm p) :=
  MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.bounded_of_option_height_bound_1 (by rwa [AlgEquiv.apply_symm_apply])

theorem height_polynomial_bound_derivative {σ : Type} {g : ℕ} {W : Polynomial (MvPolynomial σ ℤ)}
    (hW : height_polynomial_bound g W) :
    height_polynomial_bound (2 * g) (Polynomial.derivative W) := by
  refine ⟨(Polynomial.natDegree_derivative_le W).trans (by have := hW.1; omega), fun k => ?_⟩
  rw [Polynomial.coeff_derivative]
  by_cases h : W.coeff (k + 1) = 0
  · rw [h, zero_mul]
    exact MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.bounded_zero_1 _
  have hk : k + 1 ≤ g := (Polynomial.le_natDegree_of_ne_zero h).trans hW.1
  have hC : ((k : MvPolynomial σ ℤ) + 1) = C ((k + 1 : ℕ) : ℤ) := by simp
  rw [hC, two_mul]
  exact MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.mv_polynomial_mul_bounded_add (hW.2 (k + 1))
      (MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.bounded_int_const
      (by rw [Int.natAbs_natCast]; exact hk.trans Nat.lt_two_pow_self.le))

theorem nested_derivative_evaluation {K γ ι : Type} [Field K] [CharZero K] (c : γ → K)
    (x : ι → K) (ϑ : K)
    {W : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)} (h_loc_23711 : W.Monic) (hW : eval_parameter_polynomial c x ϑ W = 0)
    (stable_subspace_of_commuting_span : ExplicitBounds_1.ParametricPolynomialPresentation.nested_polynomial_relation c x ϑ W) : eval_parameter_polynomial c x ϑ (Polynomial.derivative W) ≠
        0 := by
  intro h
  have hn : W.natDegree ≠ 0 := fun h0 => by
    rw [h_loc_23711.natDegree_eq_zero] at h0
    rw [h0] at hW
    simp [eval_parameter_polynomial] at hW
  have := stable_subspace_of_commuting_span _ (Polynomial.degree_derivative_lt h_loc_23711.ne_zero) h (W.natDegree - 1)
  rw [Polynomial.coeff_derivative, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hn),
      h_loc_23711.coeff_natDegree] at this
  simp [eval_sum_vars] at this
  exact_mod_cast this

theorem le_majorant_of_le_pow_1 {a : ℕ} {G : ℕ → ℕ} (hG : is_monotone_majorant a G) (b : ℕ) : 1000 * (b + 1) ^ 2 ≤ G b := by
  have h1 : (b + 2) ^ 12 ≤ power_growth_bound a b :=
    (Nat.pow_le_pow_right (by omega) (by nlinarith [Nat.zero_le a])).trans
        (Nat.pow_le_pow_left (by omega) _)
  have h2 : 2 ^ 10 ≤ (b + 2) ^ 10 := Nat.pow_le_pow_left (by omega) _
  have h3 : (b + 1) ^ 2 ≤ (b + 2) ^ 2 := Nat.pow_le_pow_left (by omega) _
  have h4 : (b + 2) ^ 12 = (b + 2) ^ 2 * (b + 2) ^ 10 := by ring
  have := hG.2 b
  nlinarith

theorem monic_specialization_bound {G : ℕ → ℕ} (inverse : integral_mv_polynomial_bound G) {K γ : Type} {s N : ℕ} [Field K]
    (c : γ → K)
    (t : Fin s → K) (ϑ : K) {W : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)} (h_loc_23711 : W.Monic)
    (hW : height_polynomial_bound N W)
    (h_ne_zero_73 : eval_parameter_polynomial c t ϑ W = 0) (stable_subspace_of_commuting_span : ExplicitBounds_1.ParametricPolynomialPresentation.nested_polynomial_relation c t ϑ W) {y : K}
    {b₁ b₂ : MvPolynomial (Option (γ ⊕ Fin s)) ℤ}
    (h₁ : Bounded_1 N b₁) (h₂ : Bounded_1 N b₂) (h0 : aeval (fun o => o.elim ϑ (Sum.elim c t)) b₂ ≠ 0)
    (hy : aeval (fun o => o.elim ϑ (Sum.elim c t)) b₂ * y =
        aeval (fun o => o.elim ϑ (Sum.elim c t)) b₁) :
    ∃ (D : MvPolynomial (γ ⊕ Fin s) ℤ) (P : MvPolynomial (Option (γ ⊕ Fin s)) ℤ), Bounded_1 (G N) D ∧
      Bounded_1 (2 * G N + 1 + N) P ∧ eval_sum_vars c t D ≠ 0 ∧
      eval_sum_vars c t D * y = aeval (fun o => o.elim ϑ (Sum.elim c t)) P := by
  obtain ⟨q, b', hq, hb', tan_101, h_loc_5649⟩ := inverse N K γ (Fin s) c t ϑ W (optionEquivLeft ℤ _ b₂) h_loc_23711 hW
    (MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.height_bound_option_equiv_left_1 h₂) h_ne_zero_73 stable_subspace_of_commuting_span
        (by rwa [eval_nested_option_equiv_left_eq_aeval])
  refine ⟨q, (optionEquivLeft ℤ _).symm b' * b₁, hq,
      MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.mv_polynomial_mul_bounded_add (bounded_option_equiv_symm_of_height hb') h₁, tan_101, ?_⟩
  rw [map_mul, aeval_option_equiv_left_symm, h_loc_5649, eval_nested_option_equiv_left_eq_aeval, mul_assoc, hy]

def auxiliary_substitution_3 {γ ι : Type} {s : ℕ} (B : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ))
    (A : ι → Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) : Option (γ ⊕ ι) →
        MvPolynomial (Option (γ ⊕ Fin s)) ℤ :=
  fun o => o.elim ((optionEquivLeft ℤ _).symm B)
    (Sum.elim (fun j => (optionEquivLeft ℤ _).symm B * X (some (Sum.inl j))) fun l =>
        (optionEquivLeft ℤ _).symm (A l))

theorem height_bound_substitution {K γ ι : Type} [CommRing K] {s g : ℕ} (c : γ → K) (x : ι → K)
    (t : Fin s → K) (ϑ : K)
    {B : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)} {A : ι → Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)}
    (hB : height_polynomial_bound g B) (hA : ∀ l, height_polynomial_bound g (A l))
    (hBA : ∀ l, eval_parameter_polynomial c t ϑ B * x l = eval_parameter_polynomial c t ϑ (A l)) {Q : MvPolynomial
        (γ ⊕ ι) ℤ}
    (hQ : Bounded_1 g Q) :
    Bounded_1 (10 * (g + 1) ^ 2) (aeval (auxiliary_substitution_3 B A) (extend_polynomial Q g)) ∧
      aeval (fun o => o.elim ϑ (Sum.elim c t)) (aeval (auxiliary_substitution_3 B A) (extend_polynomial Q g)) =
        eval_parameter_polynomial c t ϑ B ^ g * eval_sum_vars c x Q := by
  constructor
  · refine MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.effective_form_bound_mono ?_
      (MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.degree_height_aeval_le (bounded_homogenization hQ) _
        (g' := 2 * g + 2) fun o => ?_)
    · nlinarith
    rcases o with _ | j | l
    · exact MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.effective_form_bound_mono (by omega) (bounded_option_equiv_symm_of_height hB)
    · exact MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.effective_form_bound_mono
        (by omega) (MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.mv_polynomial_mul_bounded_add (bounded_option_equiv_symm_of_height hB)
            (MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.degree_coeff_bound_variable _))
    · exact MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.effective_form_bound_mono
        (by omega) (bounded_option_equiv_symm_of_height (hA l))
  · rw [← AlgHom.comp_apply, comp_aeval]
    have : (fun o => aeval (fun o => o.elim ϑ (Sum.elim c t)) (auxiliary_substitution_3 B A o)) =
        fun o : Option (γ ⊕ ι) => o.elim (eval_parameter_polynomial c t ϑ B) fun i =>
            eval_parameter_polynomial c t ϑ B * Sum.elim c x i := by
      funext o
      rcases o with _ | j | l
      · exact aeval_option_equiv_left_symm c t ϑ B
      · simp only [auxiliary_substitution_3, Option.elim_some, Sum.elim_inl, map_mul, aeval_option_equiv_left_symm,
            aeval_X]
      · simp only [auxiliary_substitution_3, Option.elim_some, Sum.elim_inr, aeval_option_equiv_left_symm, hBA]
    rw [this, aeval_homogenize_scaled hQ.1, eval_nested_eq_aeval_sum_elim]

theorem eval_sum_vars_rename_left {γ ι Φ S : Type} [CommRing S] (c : γ → S) (x : ι → S) (Θ : S)
    (v : Φ → S)
    (p : MvPolynomial (γ ⊕ ι) ℤ) :
    aeval (ExplicitBounds_1.ParametricPolynomialPresentation.combined_variable_assignment c x Θ v) (rename (Sum.inl : γ ⊕ ι → (γ ⊕ ι) ⊕ Option Φ) p) =
        eval_sum_vars c x p := by
  rw [aeval_rename, eval_nested_eq_aeval_sum_elim]
  rfl

theorem eval_renamed_substitution {γ ι Φ S : Type} [CommRing S] (c : γ → S) (x : ι → S) (Θ : S)
    (v : Φ → S)
    (p : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    aeval (ExplicitBounds_1.ParametricPolynomialPresentation.combined_variable_assignment c x Θ v) (p.eval₂ (rename (Sum.inl : γ ⊕ ι → (γ ⊕ ι) ⊕ Option
        Φ)).toRingHom
      (X (Sum.inr none))) = eval_parameter_polynomial c x Θ p := by
  rw [← AlgHom.coe_toRingHom, Polynomial.hom_eval₂, eval_parameter_polynomial]
  congr 1
  · ext q
    · simp [eval_sum_vars]
    · exact eval_sum_vars_rename_left c x Θ v (X _)
  · simp [ExplicitBounds_1.ParametricPolynomialPresentation.combined_variable_assignment]

theorem aeval_rename_sum_coords {γ ι ι' Φ S : Type} [CommRing S] (c : γ → S) (x : ι → S)
    (Θ : S) (v : Φ → S)
    (co : ι' → Φ) (p : MvPolynomial (γ ⊕ ι') ℤ) :
    aeval (ExplicitBounds_1.ParametricPolynomialPresentation.combined_variable_assignment c x Θ v) (rename (Sum.elim
        (fun j => Sum.inl (Sum.inl j)) fun l =>
      Sum.inr (some (co l))) p) = eval_sum_vars c (v ∘ co) p := by
  rw [aeval_rename, eval_nested_eq_aeval_sum_elim]
  congr 2
  funext i
  rcases i with j | l <;> rfl

theorem linear_le_quadratic_bound (g : ℕ) : 6 * g + 11 ≤ 1000 * (g + 1) ^ 2 := by nlinarith

theorem product_le_quadratic_bound_1 (y : ℕ) : (8 * y + 17) * (3 * y + 1) ≤ 1000 * (y + 1) ^ 2 := by nlinarith

end PolynomialSubstitution_7
end ExplicitBounds_1.NumberFieldPolynomials_7.DifferentialMatrixModel
