import P.AevalSubstitution_M98525
import P.EffectiveFormBoundMono_M51896

section

noncomputable section
namespace w_arith.Variants_1.PrimeFamilyCompatibility.DifferentialMatrixModel
open MvPolynomial w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.EffectiveForm_1.bombieri_lang_height_conjecture_1 w_arith.V.CoprimeSumHypotheses w_arith.V.local_taylor_congruence
  w_arith.V.ParametricPolynomialPresentation
open w_arith.exists_symplectic_action_with_shift.Core (ProjectiveImageCriterion)
open Fintype (card)

namespace PolynomialSubstitution_7

theorem eval_nested_eq_aeval_sum_elim {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S)
    (p : MvPolynomial (γ ⊕ ι) ℤ) :
    eval_nested_mv_polynomial c x p = aeval (Sum.elim c x) p := by
  rw [aeval_def, algebraMap_int_eq]
  rfl

theorem eval_nested_option_equiv_left_eq_aeval {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S) (Θ : S)
    (R : MvPolynomial (Option (γ ⊕ ι)) ℤ) :
    eval_polynomial_mv_polynomial c x Θ (optionEquivLeft ℤ _ R) = aeval (fun o => o.elim Θ (Sum.elim c x)) R := by
  induction R using MvPolynomial.induction_on with
  | C a =>
    simp only [eval_polynomial_mv_polynomial, optionEquivLeft_C, Polynomial.eval₂_C, algHom_C, algebraMap_int_eq]
    simp [eval_nested_mv_polynomial]
  | add p q hp hq => simp [eval_polynomial_mv_polynomial, map_add] at *; rw [hp, hq]
  | mul_X p i hp =>
    simp only [eval_polynomial_mv_polynomial, map_mul, Polynomial.eval₂_mul] at *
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
  have h := bounded_sum_of_card_le_pow_two (Finset.range (g + 1))
    (fun k => (X none ^ (g - k) * rename some (homogeneousComponent k Q) :
        MvPolynomial (Option σ) ℤ))
    (g := g + g) fun k _ => effective_form_bound_mono (by omega)
      (mv_polynomial_mul_bounded_add (bounded_pow_1 (degree_coeff_bound_variable none) (g - k))
          (bounded_rename_of_le (bounded_homogeneous_component hQ k) some))
  rw [Finset.card_range] at h
  exact effective_form_bound_mono (by omega) h

theorem nested_eval_transfer {F K S γ ι : Type} [Field F] [Field K] [Algebra F K]
    [CommRing S]
    (c : γ → F) (t : ι → K) (ht : AlgebraicIndependent F t) (c' : γ → S) (T : ι → S)
    (hc : graded_configuration_bound (witt_constraint_polynomials c) c') {f : MvPolynomial (γ ⊕ ι) ℤ}
    (hf : eval_nested_mv_polynomial (algebraMap F K ∘ c) t f = 0) : eval_nested_mv_polynomial c' T f = 0 := by
  let ψ : MvPolynomial (γ ⊕ ι) ℤ →+* MvPolynomial ι (MvPolynomial γ ℤ) :=
    eval₂Hom (C.comp (Int.castRingHom _)) (Sum.elim (fun j => C (X j)) X)
  have key : ∀ (R : Type) [CommRing R] (a : γ → R) (z : ι → R) (p : MvPolynomial (γ ⊕ ι) ℤ),
      eval_nested_mv_polynomial a z p = eval₂ (aeval a : MvPolynomial γ ℤ →ₐ[ℤ] R).toRingHom z (ψ p) := by
    intro R _ a z p
    have : (eval_nested_mv_polynomial a z : MvPolynomial (γ ⊕ ι) ℤ →+* R) =
        (eval₂Hom (aeval a : MvPolynomial γ ℤ →ₐ[ℤ] R).toRingHom z).comp ψ := by
      refine MvPolynomial.ringHom_ext (fun r => ?_) fun i => ?_
      · simp [eval_nested_mv_polynomial, ψ]
      · cases i <;> simp [eval_nested_mv_polynomial, ψ]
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
    aeval (fun o => o.elim Θ (Sum.elim c x)) ((optionEquivLeft ℤ _).symm p) = eval_polynomial_mv_polynomial c x Θ p := by
  rw [← eval_nested_option_equiv_left_eq_aeval, AlgEquiv.apply_symm_apply]

theorem aeval_rename_some {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S) (Θ : S)
    (p : MvPolynomial (γ ⊕ ι) ℤ) : aeval (fun o => o.elim Θ (Sum.elim c x)) (rename some p) =
        eval_nested_mv_polynomial c x p := by
  rw [aeval_rename, eval_nested_eq_aeval_sum_elim]
  rfl

theorem bounded_option_equiv_symm_of_height {σ : Type} {N : ℕ} {p : Polynomial (MvPolynomial σ ℤ)}
    (hp : height_polynomial_bound N p) :
    Bounded_1 (2 * N + 1) ((optionEquivLeft ℤ σ).symm p) :=
  bounded_of_option_height_bound_1 (by rwa [AlgEquiv.apply_symm_apply])

theorem height_polynomial_bound_derivative {σ : Type} {g : ℕ} {W : Polynomial (MvPolynomial σ ℤ)}
    (hW : height_polynomial_bound g W) :
    height_polynomial_bound (2 * g) (Polynomial.derivative W) := by
  refine ⟨(Polynomial.natDegree_derivative_le W).trans (by have := hW.1; omega), fun k => ?_⟩
  rw [Polynomial.coeff_derivative]
  by_cases h : W.coeff (k + 1) = 0
  · rw [h, zero_mul]
    exact bounded_zero_1 _
  have hk : k + 1 ≤ g := (Polynomial.le_natDegree_of_ne_zero h).trans hW.1
  have hC : ((k : MvPolynomial σ ℤ) + 1) = C ((k + 1 : ℕ) : ℤ) := by simp
  rw [hC, two_mul]
  exact mv_polynomial_mul_bounded_add (hW.2 (k + 1)) (bounded_int_const
      (by rw [Int.natAbs_natCast]; exact hk.trans Nat.lt_two_pow_self.le))

theorem nested_derivative_evaluation {K γ ι : Type} [Field K] [CharZero K] (c : γ → K)
    (x : ι → K) (ϑ : K)
    {W : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)} (h_loc_23711 : W.Monic) (hW : eval_polynomial_mv_polynomial c x ϑ W = 0)
    (stable_subspace_of_commuting_span : nested_polynomial_relation c x ϑ W) : eval_polynomial_mv_polynomial c x ϑ (Polynomial.derivative W) ≠ 0 := by
  intro h
  have hn : W.natDegree ≠ 0 := fun h0 => by
    rw [h_loc_23711.natDegree_eq_zero] at h0
    rw [h0] at hW
    simp [eval_polynomial_mv_polynomial] at hW
  have := stable_subspace_of_commuting_span _ (Polynomial.degree_derivative_lt h_loc_23711.ne_zero) h (W.natDegree - 1)
  rw [Polynomial.coeff_derivative, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hn),
      h_loc_23711.coeff_natDegree] at this
  simp [eval_nested_mv_polynomial] at this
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
    (h_ne_zero_73 : eval_polynomial_mv_polynomial c t ϑ W = 0) (stable_subspace_of_commuting_span : nested_polynomial_relation c t ϑ W) {y : K}
    {b₁ b₂ : MvPolynomial (Option (γ ⊕ Fin s)) ℤ}
    (h₁ : Bounded_1 N b₁) (h₂ : Bounded_1 N b₂) (h0 : aeval (fun o => o.elim ϑ (Sum.elim c t)) b₂ ≠ 0)
    (hy : aeval (fun o => o.elim ϑ (Sum.elim c t)) b₂ * y =
        aeval (fun o => o.elim ϑ (Sum.elim c t)) b₁) :
    ∃ (D : MvPolynomial (γ ⊕ Fin s) ℤ) (P : MvPolynomial (Option (γ ⊕ Fin s)) ℤ), Bounded_1 (G N) D ∧
      Bounded_1 (2 * G N + 1 + N) P ∧ eval_nested_mv_polynomial c t D ≠ 0 ∧
      eval_nested_mv_polynomial c t D * y = aeval (fun o => o.elim ϑ (Sum.elim c t)) P := by
  obtain ⟨q, b', hq, hb', tan_101, h_loc_5649⟩ := inverse N K γ (Fin s) c t ϑ W (optionEquivLeft ℤ _ b₂) h_loc_23711 hW
    (height_bound_option_equiv_left_1 h₂) h_ne_zero_73 stable_subspace_of_commuting_span (by rwa [eval_nested_option_equiv_left_eq_aeval])
  refine ⟨q, (optionEquivLeft ℤ _).symm b' * b₁, hq,
      mv_polynomial_mul_bounded_add (bounded_option_equiv_symm_of_height hb') h₁, tan_101, ?_⟩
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
    (hBA : ∀ l, eval_polynomial_mv_polynomial c t ϑ B * x l = eval_polynomial_mv_polynomial c t ϑ (A l)) {Q : MvPolynomial (γ ⊕ ι) ℤ}
    (hQ : Bounded_1 g Q) :
    Bounded_1 (10 * (g + 1) ^ 2) (aeval (auxiliary_substitution_3 B A) (extend_polynomial Q g)) ∧
      aeval (fun o => o.elim ϑ (Sum.elim c t)) (aeval (auxiliary_substitution_3 B A) (extend_polynomial Q g)) =
        eval_polynomial_mv_polynomial c t ϑ B ^ g * eval_nested_mv_polynomial c x Q := by
  constructor
  · refine effective_form_bound_mono ?_ (degree_height_aeval_le (bounded_homogenization hQ) _
        (g' := 2 * g + 2) fun o => ?_)
    · nlinarith
    rcases o with _ | j | l
    · exact effective_form_bound_mono (by omega) (bounded_option_equiv_symm_of_height hB)
    · exact effective_form_bound_mono (by omega) (mv_polynomial_mul_bounded_add (bounded_option_equiv_symm_of_height hB) (degree_coeff_bound_variable _))
    · exact effective_form_bound_mono (by omega) (bounded_option_equiv_symm_of_height (hA l))
  · rw [← AlgHom.comp_apply, comp_aeval]
    have : (fun o => aeval (fun o => o.elim ϑ (Sum.elim c t)) (auxiliary_substitution_3 B A o)) =
        fun o : Option (γ ⊕ ι) => o.elim (eval_polynomial_mv_polynomial c t ϑ B) fun i =>
            eval_polynomial_mv_polynomial c t ϑ B * Sum.elim c x i := by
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
    aeval (combined_variable_assignment c x Θ v) (rename (Sum.inl : γ ⊕ ι → (γ ⊕ ι) ⊕ Option Φ) p) = eval_nested_mv_polynomial c x p := by
  rw [aeval_rename, eval_nested_eq_aeval_sum_elim]
  rfl

theorem eval_renamed_substitution {γ ι Φ S : Type} [CommRing S] (c : γ → S) (x : ι → S) (Θ : S)
    (v : Φ → S)
    (p : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    aeval (combined_variable_assignment c x Θ v) (p.eval₂ (rename (Sum.inl : γ ⊕ ι → (γ ⊕ ι) ⊕ Option Φ)).toRingHom
        (X (Sum.inr none))) =
      eval_polynomial_mv_polynomial c x Θ p := by
  rw [← AlgHom.coe_toRingHom, Polynomial.hom_eval₂, eval_polynomial_mv_polynomial]
  congr 1
  · ext q
    · simp [eval_nested_mv_polynomial]
    · exact eval_sum_vars_rename_left c x Θ v (X _)
  · simp [combined_variable_assignment]

theorem aeval_rename_sum_coords {γ ι ι' Φ S : Type} [CommRing S] (c : γ → S) (x : ι → S)
    (Θ : S) (v : Φ → S)
    (co : ι' → Φ) (p : MvPolynomial (γ ⊕ ι') ℤ) :
    aeval (combined_variable_assignment c x Θ v) (rename (Sum.elim (fun j => Sum.inl (Sum.inl j)) fun l =>
        Sum.inr (some (co l))) p) =
      eval_nested_mv_polynomial c (v ∘ co) p := by
  rw [aeval_rename, eval_nested_eq_aeval_sum_elim]
  congr 2
  funext i
  rcases i with j | l <;> rfl

theorem linear_le_quadratic_bound (g : ℕ) : 6 * g + 11 ≤ 1000 * (g + 1) ^ 2 := by nlinarith

theorem product_le_quadratic_bound_1 (y : ℕ) : (8 * y + 17) * (3 * y + 1) ≤ 1000 * (y + 1) ^ 2 := by nlinarith

end PolynomialSubstitution_7
open PolynomialSubstitution_7 in
theorem tangent_finrank_eq_trdeg : growth_of_integral_polynomial_bound := by
  intro _ cover a G hG inverse g s F K γ ι Ψ _ _ _ _ _ _ _ c e x θ W B A num den hs hcard _ hW hB hA
      h_loc_23711 hind hx0
    hnd h_ne_zero_73 stable_subspace_of_commuting_span h_arg_3744 hBA
  classical
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  set c' : γ → K := algebraMap F K ∘ c with hc'
  set t : Fin s → K := x ∘ e with ht
  set ϑ : K := eval_nested_mv_polynomial c' x θ with theta_pos_1
  let ev : MvPolynomial (Option (γ ⊕ Fin s)) ℤ →ₐ[ℤ] K := aeval fun o => o.elim ϑ (Sum.elim c' t)
  have hsg : s ≤ card ι := by simpa using Fintype.card_le_of_embedding e
  obtain ⟨k, matrix_comparison_of_local_data, h_arg_4083, valuation_condition_of_analytic_hypotheses⟩ : ∃ k : ℤ, (k : K) ≠ 0 ∧ ϑ + k ≠ 0 ∧ k.natAbs ≤ 2 := by
    by_cases h : ϑ + 1 = 0
    · refine ⟨2, by norm_num, fun h2 => one_ne_zero (α := K) ?_, by norm_num⟩
      push_cast at h2
      linear_combination h2 - h
    · exact ⟨1, by norm_num, by simpa using h, by norm_num⟩
  have hW' := nested_derivative_evaluation c' t ϑ h_loc_23711 h_ne_zero_73 stable_subspace_of_commuting_span
  let N₁ := 10 * (g + 1) ^ 2
  let IsFractionFieldImage : K → Prop := fun y => ∃ b₁ b₂ : MvPolynomial (Option (γ ⊕ Fin s)) ℤ, Bounded_1 N₁ b₁ ∧
      Bounded_1 N₁ b₂ ∧
    ev b₂ ≠ 0 ∧ ev b₂ * y = ev b₁
  have bounded_field_representation_one : ∀ N, Bounded_1 N (1 : MvPolynomial (Option (γ ⊕ Fin s)) ℤ) := fun N => by
    simpa using bounded_int_const (σ := Option (γ ⊕ Fin s)) (g := N) (m := 1)
        (by simpa using Nat.one_le_two_pow)
  have hconst : ∀ p, Bounded_1 N₁ p → IsFractionFieldImage (ev p) := fun p hp => ⟨p, 1, hp, bounded_field_representation_one N₁, by simp, by simp⟩
  have hβ : ev ((optionEquivLeft ℤ _).symm B ^ g) = eval_polynomial_mv_polynomial c' t ϑ B ^ g := by
    rw [map_pow]
    exact congrArg (· ^ g) (aeval_option_equiv_left_symm c' t ϑ B)
  have h_loc_12144 : Bounded_1 N₁ ((optionEquivLeft ℤ _).symm B ^ g) :=
    effective_form_bound_mono (by show _ ≤ 10 * (g + 1) ^ 2; nlinarith)
        (bounded_pow_1 (bounded_option_equiv_symm_of_height hB) g)
  have exists_mvpolynomial_of_bivariate : ∀ Q : MvPolynomial (γ ⊕ ι) ℤ, Bounded_1 g Q → ∃ b, Bounded_1 N₁ b ∧
      ev b = ev ((optionEquivLeft ℤ _).symm B ^ g) * eval_nested_mv_polynomial c' x Q := fun Q hQ => by
    obtain ⟨h1, h2⟩ := height_bound_substitution c' x t ϑ hB hA hBA hQ
    exact ⟨_, h1, h2.trans (by rw [hβ])⟩
  have h_ne_zero_1056 : ev ((optionEquivLeft ℤ _).symm B ^ g) ≠ 0 := by rw [hβ]; exact pow_ne_zero _ h_arg_3744
  have h_loc_4511 : ∀ Q : MvPolynomial (γ ⊕ ι) ℤ, Bounded_1 g Q → IsFractionFieldImage (eval_nested_mv_polynomial c' x Q) := fun Q hQ => by
    obtain ⟨b, hb, hbe⟩ := exists_mvpolynomial_of_bivariate Q hQ
    exact ⟨b, _, hb, h_loc_12144, h_ne_zero_1056, hbe.symm⟩
  have hinv : ∀ y, IsFractionFieldImage y → y ≠ 0 → IsFractionFieldImage y⁻¹ := fun y ⟨b₁, b₂, h₁, h₂, h0, hy⟩ hy0 =>
    ⟨b₂, b₁, h₂, h₁, by rw [← hy]; exact mul_ne_zero h0 hy0, by
        rw [← hy, mul_assoc, mul_inv_cancel₀ hy0, mul_one]⟩
  let NoetherianSetSystem : MvPolynomial (γ ⊕ ι) ℤ := ∏ i, X (Sum.inr (e i))
  have h_loc_18107 : eval_nested_mv_polynomial c' x NoetherianSetSystem = ∏ i, t i := by simp [NoetherianSetSystem, eval_nested_mv_polynomial]; rfl
  let F₁ : Finset K := (Finset.univ.image x ∪ Finset.univ.image
      (fun f => eval_nested_mv_polynomial c' x (num f) / eval_nested_mv_polynomial c' x (den f)) ∪
    Finset.univ.image fun f => eval_nested_mv_polynomial c' x (den f)) ∪
        {∏ i, t i, ϑ + k, (k : K), eval_polynomial_mv_polynomial c' t ϑ (Polynomial.derivative W)}
  have hF₁ : ∀ y ∈ F₁, y ≠ 0 ∧ IsFractionFieldImage y := by
    intro y hy
    simp only [F₁, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton] at hy
    rcases hy with ((⟨l, rfl⟩ | ⟨f, rfl⟩) | ⟨f, rfl⟩) | rfl | rfl | rfl | rfl
    · refine ⟨hx0 l, (optionEquivLeft ℤ _).symm (A l), (optionEquivLeft ℤ _).symm B,
        effective_form_bound_mono (by show _ ≤ 10 * (g + 1) ^ 2; nlinarith)
            (bounded_option_equiv_symm_of_height (hA l)),
        effective_form_bound_mono (by show _ ≤ 10 * (g + 1) ^ 2; nlinarith)
            (bounded_option_equiv_symm_of_height hB), ?_, ?_⟩
      · exact (aeval_option_equiv_left_symm c' t ϑ B).trans_ne h_arg_3744
      · exact (congrArg (· * x l) (aeval_option_equiv_left_symm c' t ϑ B)).trans
          ((hBA l).trans (aeval_option_equiv_left_symm c' t ϑ (A l)).symm)
    · obtain ⟨hn, hd, form_nonneg_of_mem, has_matrix_derivative_at_ratio⟩ := hnd f
      obtain ⟨b₁, hb₁, he₁⟩ := exists_mvpolynomial_of_bivariate _ hn
      obtain ⟨b₂, hb₂, he₂⟩ := exists_mvpolynomial_of_bivariate _ hd
      refine ⟨div_ne_zero form_nonneg_of_mem has_matrix_derivative_at_ratio, b₁, b₂, hb₁, hb₂, by rw [he₂]; exact mul_ne_zero h_ne_zero_1056 has_matrix_derivative_at_ratio, ?_⟩
      rw [he₁, he₂]
      field_simp
    · exact ⟨(hnd f).2.2.2, h_loc_4511 _ (hnd f).2.1⟩
    · refine ⟨Finset.prod_ne_zero_iff.2 fun i _ => hx0 _, ?_⟩
      rw [← h_loc_18107]
      exact h_loc_4511 NoetherianSetSystem (effective_form_bound_mono (by simp; omega)
          (bounded_finset_prod Finset.univ _ fun i _ => degree_coeff_bound_variable _))
    · refine ⟨h_arg_4083, ?_⟩
      have := hconst (X none + C k) (effective_form_bound_mono (by show _ ≤ 10 * (g + 1) ^ 2; nlinarith)
        (bounded_add_2 (degree_coeff_bound_variable none) (bounded_int_const (by simpa using valuation_condition_of_analytic_hypotheses))))
      simpa [ev] using this
    · refine ⟨matrix_comparison_of_local_data, ?_⟩
      have := hconst (C k) (effective_form_bound_mono (by show _ ≤ 10 * (g + 1) ^ 2; nlinarith)
          (bounded_int_const (g := 1) (by simpa using valuation_condition_of_analytic_hypotheses)))
      simpa [ev] using this
    · refine ⟨hW', ?_⟩
      have := hconst _ (effective_form_bound_mono (by show _ ≤ 10 * (g + 1) ^ 2; nlinarith)
          (bounded_option_equiv_symm_of_height (height_polynomial_bound_derivative hW)))
      rwa [aeval_option_equiv_left_symm] at this
  let F₀ : Finset K := F₁ ∪ F₁.image (·⁻¹)
  have hF₀ : ∀ y ∈ F₀, y ≠ 0 ∧ y⁻¹ ∈ F₀ ∧ IsFractionFieldImage y := by
    intro y hy
    rcases Finset.mem_union.1 hy with h | h
    · exact ⟨(hF₁ y h).1, Finset.mem_union_right _ (Finset.mem_image_of_mem _ h), (hF₁ y h).2⟩
    · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 h
      exact ⟨inv_ne_zero (hF₁ z hz).1, by rw [inv_inv]; exact Finset.mem_union_left _ hz,
        hinv z (hF₁ z hz).2 (hF₁ z hz).1⟩
  have h_mem_194 : ∀ y ∈ F₁, y ∈ F₀ := fun y hy => Finset.mem_union_left _ hy
  have h_le_7842 : F₀.card ≤ 4 * g + 8 := by
    have h₁ : F₁.card ≤ card ι + card Ψ + card Ψ + 4 := by
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ (Finset.card_le_four))
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add ((Finset.card_union_le _ _).trans
        (Nat.add_le_add ?_ ?_)) ?_) <;> exact Finset.card_image_le.trans (by simp)
    have h₀ : F₀.card ≤ F₁.card + F₁.card :=
        (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _)
    omega
  let N₂ := 2 * G N₁ + 1 + N₁
  have h_loc_14161 : height_polynomial_bound N₁ W := ⟨hW.1.trans (by show _ ≤ 10 * (g + 1) ^ 2; nlinarith),
    fun j => effective_form_bound_mono (by show _ ≤ 10 * (g + 1) ^ 2; nlinarith) (hW.2 j)⟩
  have hrep : ∀ y : {y // y ∈ F₀}, ∃ (D : MvPolynomial (γ ⊕ Fin s) ℤ)
      (P : MvPolynomial (Option (γ ⊕ Fin s)) ℤ),
      Bounded_1 N₂ D ∧ Bounded_1 N₂ P ∧ eval_nested_mv_polynomial c' t D ≠ 0 ∧ eval_nested_mv_polynomial c' t D * y.1 = ev P := by
    intro y
    obtain ⟨b₁, b₂, h₁, h₂, h0, hy⟩ := (hF₀ y.1 y.2).2.2
    obtain ⟨D, P, hD, hP, hD0, h_loc_19178⟩ := monic_specialization_bound inverse c' t ϑ h_loc_23711 h_loc_14161 h_ne_zero_73 stable_subspace_of_commuting_span h₁
        h₂ h0 hy
    exact ⟨D, P, effective_form_bound_mono (by omega) hD, hP, hD0, h_loc_19178⟩
  choose D P hD hP hD0 h_loc_19178 using hrep
  let dl : MvPolynomial (γ ⊕ Fin s) ℤ := ∏ f, D f
  have h_loc_12342 : eval_nested_mv_polynomial c' t dl ≠ 0 := by
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.2 fun f _ => hD0 f
  let F : Finset K := F₀ ∪ {eval_nested_mv_polynomial c' t dl, (eval_nested_mv_polynomial c' t dl)⁻¹}
  have h_mem_278 : ∀ y ∈ F, y ∈ F₀ ∨ y = eval_nested_mv_polynomial c' t dl ∨ y = (eval_nested_mv_polynomial c' t dl)⁻¹ := fun y hy =>
    (Finset.mem_union.1 hy).imp_right fun h => by simpa using h
  have h_mem_1492 : ∀ y ∈ F₀, y ∈ F := fun y hy => Finset.mem_union_left _ hy
  have hF0 : ∀ y ∈ F, y ≠ 0 := fun y hy => by
    rcases h_mem_278 y hy with h | rfl | rfl
    · exact (hF₀ y h).1
    · exact h_loc_12342
    · exact inv_ne_zero h_loc_12342
  have h_cont_68 : ∀ y ∈ F, y⁻¹ ∈ F := fun y hy => by
    rcases h_mem_278 y hy with h | rfl | rfl
    · exact h_mem_1492 _ (hF₀ y h).2.1
    · simp [F]
    · simp [F]
  have hcard : F.card ≤ 4 * g + 10 :=
    (Finset.card_union_le _ _).trans (by
        have := Finset.card_le_two (a := eval_nested_mv_polynomial c' t dl) (b := (eval_nested_mv_polynomial c' t dl)⁻¹); omega)
  let N₃ := (2 * F₀.card + 1) * N₂
  have h_le_2620 : ∀ f : {y // y ∈ F}, ∃ p, Bounded_1 N₃ p ∧ eval_nested_mv_polynomial c' t dl * f.1 = ev p := by
    intro f
    rcases h_mem_278 f.1 f.2 with h | h | h
    · refine ⟨P ⟨f.1, h⟩ * rename some (∏ f' ∈ Finset.univ.erase ⟨f.1, h⟩, D f'), effective_form_bound_mono ?_
        (mv_polynomial_mul_bounded_add (hP _) (bounded_rename_of_le (bounded_finset_prod _ _ fun f' _ => hD f') some)), ?_⟩
      · have : (Finset.univ.erase (⟨f.1, h⟩ : {y // y ∈ F₀})).card ≤ F₀.card :=
          (Finset.card_erase_le).trans (by simp)
        show _ ≤ (2 * F₀.card + 1) * N₂
        nlinarith
      · rw [map_mul, ← h_loc_19178, aeval_rename_some, map_prod, map_prod,
            ← Finset.mul_prod_erase Finset.univ _
          (Finset.mem_univ (⟨f.1, h⟩ : {y // y ∈ F₀}))]
        ring
    · refine ⟨rename some (dl * dl), effective_form_bound_mono ?_ (bounded_rename_of_le (mv_polynomial_mul_bounded_add
        (bounded_finset_prod Finset.univ _ fun f' _ => hD f')
            (bounded_finset_prod Finset.univ _ fun f' _ => hD f')) some), ?_⟩
      · simp only [Finset.card_univ, Fintype.card_coe]
        show _ ≤ (2 * F₀.card + 1) * N₂
        nlinarith
      · rw [aeval_rename_some, h, map_mul]
    · refine ⟨1, bounded_field_representation_one N₃, ?_⟩
      rw [h, mul_inv_cancel₀ h_loc_12342, map_one]
  choose h_arg_3255 h_arg_9092 h_le_2620 using h_le_2620
  have definable_valuation_condition : ∀ y ∈ F₁, y ∈ F := fun y hy => h_mem_1492 _ (h_mem_194 _ hy)
  have h_mem_87 : ∀ {y}, y ∈ F₁ → y⁻¹ ∈ F := fun hy => h_cont_68 _ (definable_valuation_condition _ hy)
  let Φ := {y // y ∈ F}
  let co : ι → Φ := fun l => ⟨x l, definable_valuation_condition _ (by simp [F₁])⟩
  let sym : Ψ → Φ := fun f => ⟨eval_nested_mv_polynomial c' x (num f) / eval_nested_mv_polynomial c' x (den f), definable_valuation_condition _ (by simp [F₁])⟩
  let fderiv_inv_apply_1 : Ψ → Φ := fun f => ⟨(eval_nested_mv_polynomial c' x (den f))⁻¹, h_mem_87 (by simp [F₁])⟩
  let pt : Φ := ⟨∏ i, t i, definable_valuation_condition _ (by simp [F₁])⟩
  let uniform_bound_self_adjoint_integral_matrix : Φ := ⟨ϑ + k, definable_valuation_condition _ (by simp [F₁])⟩
  let sa' : Φ := ⟨k, definable_valuation_condition _ (by simp [F₁])⟩
  let exists_subst_hom_preserving_constant : Φ := ⟨(eval_nested_mv_polynomial c' t dl)⁻¹, by simp [F]⟩
  let matrix_transform_bound_mono_1 : Φ := ⟨(eval_polynomial_mv_polynomial c' t ϑ (Polynomial.derivative W))⁻¹, h_mem_87 (by simp [F₁])⟩
  let 𝓜 : ProjectiveImageCriterion γ s Φ Unit :=
    { dl := dl
      W := W
      el := fun f => optionEquivLeft ℤ _ (h_arg_3255 f)
      mp := fun _ => 1
      inv := fun f => ⟨f.1⁻¹, h_cont_68 f.1 f.2⟩
      fr := fun _ i => co (e i)
      root := ()
      par := id
      rk := fun _ => 0
      pos := fun _ => ⟨0, hs⟩
      P := fun _ => 0
      u := fun _ => pt
      u' := fun _ => pt
      normalized_coordinate_ratio := fun _ => pt
      monic := ⟨h_loc_23711, fun _ => Polynomial.monic_one⟩
      algebraic_of_affine_coordinates := fun _ => Nat.zero_le _
      adjoin_bound_of_root := rfl
      step := fun β h => absurd (Subsingleton.elim β ()) h }
  have hgen : ∀ f, eval_nested_mv_polynomial c' t 𝓜.dl * f.1 = eval_polynomial_mv_polynomial c' t ϑ (𝓜.el f) := fun f =>
    (h_le_2620 f).trans (eval_nested_option_equiv_left_eq_aeval c' t ϑ (h_arg_3255 f)).symm
  have spec : ∀ (S : Type) [CommRing S] (c'' : γ → S) (T : Fin s → S) (Θ : S) (v' : Φ → S),
      graded_configuration_bound (witt_constraint_polynomials c) c'' → IsUnit (eval_nested_mv_polynomial c'' T 𝓜.dl) → eval_polynomial_mv_polynomial c'' T Θ 𝓜.W = 0 →
      (∀ f, eval_nested_mv_polynomial c'' T 𝓜.dl * v' f = eval_polynomial_mv_polynomial c'' T Θ (𝓜.el f)) →
      ∀ H : MvPolynomial ((γ ⊕ Fin s) ⊕ Option Φ) ℤ, aeval (combined_variable_assignment c' t ϑ Subtype.val) H = 0 →
        aeval (combined_variable_assignment c'' T Θ v') H = 0 := by
    intro S _ c'' T Θ v' hc hu hΘ wed_100 H hH
    exact cover K S γ (Fin s) Φ 𝓜.dl W 𝓜.el c' t ϑ Subtype.val c'' T Θ v' h_loc_23711 stable_subspace_of_commuting_span h_ne_zero_73 hgen
      (fun f hf => nested_eval_transfer c t hind c'' T hc hf) hu hΘ wed_100 H
          (RingHom.mem_ker.2 hH)
  let ρ : γ ⊕ ι → (γ ⊕ Fin s) ⊕ Option Φ :=
      Sum.elim (fun j => Sum.inl (Sum.inl j)) fun l => Sum.inr (some (co l))
  let BoundedLatticePairs : MvPolynomial ((γ ⊕ Fin s) ⊕ Option Φ) ℤ :=
    (Polynomial.derivative W).eval₂ (rename
        (Sum.inl : γ ⊕ Fin s → (γ ⊕ Fin s) ⊕ Option Φ)).toRingHom
      (X (Sum.inr none))
  have h_loc_18213 : ∀ (S : Type) [CommRing S] (c'' : γ → S) (T : Fin s → S) (Θ : S) (v' : Φ → S),
      graded_configuration_bound (witt_constraint_polynomials c) c'' → IsUnit (eval_nested_mv_polynomial c'' T 𝓜.dl) → eval_polynomial_mv_polynomial c'' T Θ 𝓜.W = 0 →
      (∀ f, eval_nested_mv_polynomial c'' T 𝓜.dl * v' f = eval_polynomial_mv_polynomial c'' T Θ (𝓜.el f)) → ∀ i, v' (co (e i)) = T i := by
    intro S _ c'' T Θ v' hc hu hΘ wed_100 i
    have h := spec S c'' T Θ v' hc hu hΘ wed_100
        (X (Sum.inr (some (co (e i)))) - X (Sum.inl (Sum.inr i)))
      (by simp [combined_variable_assignment, co, t])
    simpa [combined_variable_assignment, sub_eq_zero] using h
  have hdiff : ∀ (S : Type) [CommRing S] (c'' : γ → S) (T : Fin s → S) (Θ : S) (v' : Φ → S),
      graded_configuration_bound (witt_constraint_polynomials c) c'' → IsUnit (eval_nested_mv_polynomial c'' T 𝓜.dl) → eval_polynomial_mv_polynomial c'' T Θ 𝓜.W = 0 →
      (∀ f, eval_nested_mv_polynomial c'' T 𝓜.dl * v' f = eval_polynomial_mv_polynomial c'' T Θ (𝓜.el f)) →
      v' matrix_transform_bound_mono_1 * eval_polynomial_mv_polynomial c'' T Θ (Polynomial.derivative W) = 1 := by
    intro S _ c'' T Θ v' hc hu hΘ wed_100
    have h := spec S c'' T Θ v' hc hu hΘ wed_100 (X (Sum.inr (some matrix_transform_bound_mono_1)) * BoundedLatticePairs - 1) (by
      rw [map_sub, map_mul, map_one, eval_renamed_substitution, aeval_X]
      exact sub_eq_zero.2 (inv_mul_cancel₀ hW'))
    rwa [map_sub, map_mul, map_one, eval_renamed_substitution, aeval_X, sub_eq_zero] at h
  have statement_proved_2 : projective_ideal_condition 𝓜 (witt_constraint_polynomials c) := by
    intro S _ c'' T Θ v' hc hu hΘ wed_100
    refine ⟨IsUnit.of_mul_eq_one_right _ (hdiff S c'' T Θ v' hc hu hΘ wed_100), fun f => ?_,
      h_loc_18213 S c'' T Θ v' hc hu hΘ wed_100, ?_, fun β hβ => absurd (Subsingleton.elim β ()) hβ⟩
    · have h := spec S c'' T Θ v' hc hu hΘ wed_100
          (X (Sum.inr (some f)) * X (Sum.inr (some (𝓜.inv f))) - 1)
        (by simp [combined_variable_assignment, 𝓜, mul_inv_cancel₀ (hF0 f.1 f.2)])
      simpa [combined_variable_assignment, sub_eq_zero] using h
    · have h := spec S c'' T Θ v' hc hu hΘ wed_100 (X (Sum.inr (some pt)) - ∏ i, X (Sum.inl (Sum.inr i)))
        (by simp [combined_variable_assignment, pt])
      simpa [combined_variable_assignment, sub_eq_zero] using h
  have complete : projective_ideal_condition_1 𝓜 (witt_constraint_polynomials c) := by
    refine ⟨uniform_bound_self_adjoint_integral_matrix, sa', exists_subst_hom_preserving_constant, matrix_transform_bound_mono_1, fun S _ c'' T Θ v' hc hu hΘ wed_100 =>
        ⟨?_, ?_, hdiff S c'' T Θ v' hc hu hΘ wed_100⟩⟩
    · have h := spec S c'' T Θ v' hc hu hΘ wed_100
          (X (Sum.inr (some uniform_bound_self_adjoint_integral_matrix)) - X (Sum.inr (some sa')) - X (Sum.inr none))
        (by simp [combined_variable_assignment, uniform_bound_self_adjoint_integral_matrix, sa'])
      simpa [combined_variable_assignment, sub_eq_zero] using h
    · have h := spec S c'' T Θ v' hc hu hΘ wed_100 (X (Sum.inr (some exists_subst_hom_preserving_constant)) * rename Sum.inl dl - 1) (by
        rw [map_sub, map_mul, map_one, eval_sum_vars_rename_left, aeval_X]
        exact sub_eq_zero.2 (inv_mul_cancel₀ h_loc_12342))
      rwa [map_sub, map_mul, map_one, eval_sum_vars_rename_left, aeval_X, sub_eq_zero] at h
  have h_loc_11455 := le_majorant_of_le_pow_1 hG
  have hmono : ∀ b, b ≤ G b := fun b => by have := h_loc_11455 b; nlinarith
  have hN₁ : N₁ ≤ G g := le_trans (Nat.mul_le_mul_right _ (by norm_num)) (h_loc_11455 g)
  have h2 : G N₁ ≤ G (G g) := hG.1 hN₁
  have h12 : G g ≤ G (G g) := hmono _
  have h23 : G (G g) ≤ G (G (G g)) := hmono _
  have neg_three_quarters_lt_im : G (G (G g)) ≤ G^[4] g := hmono _
  have hgy : g ≤ G (G g) := (hmono g).trans h12
  have coefficient_linear_map_3 : 6 * g + 11 ≤ G^[4] g :=
    le_trans (linear_le_quadratic_bound g) ((h_loc_11455 g).trans (h12.trans (h23.trans neg_three_quarters_lt_im)))
  have hN₂ : N₂ ≤ 3 * G (G g) + 1 := by show 2 * G N₁ + 1 + N₁ ≤ _; omega
  have hN₃ : N₃ ≤ G^[4] g := by
    have e1 : N₃ ≤ (8 * G (G g) + 17) * (3 * G (G g) + 1) := Nat.mul_le_mul (by omega) hN₂
    have e2 : (8 * G (G g) + 17) * (3 * G (G g) + 1) ≤ 1000 * (G (G g) + 1) ^ 2 := product_le_quadratic_bound_1 _
    exact e1.trans (e2.trans ((h_loc_11455 _).trans neg_three_quarters_lt_im))
  have bounded : projective_coset_condition (G^[4] g) 𝓜 := by
    refine ⟨?_, effective_form_bound_mono ((?_ : _ ≤ N₃).trans hN₃) (bounded_finset_prod Finset.univ _ fun f _ => hD f),
      ⟨hW.1.trans (by omega), fun j => effective_form_bound_mono (by omega) (hW.2 j)⟩,
      fun f => height_bound_option_equiv_left_1 (effective_form_bound_mono hN₃ (h_arg_9092 f)), fun _ => bounded_zero_1 _⟩
    · have hΦ : Fintype.card Φ = F.card := Fintype.card_coe F
      show s + card γ + Fintype.card Φ + card Unit ≤ _
      rw [hΦ, Fintype.card_unit]
      omega
    · simp only [Finset.card_univ, Fintype.card_coe]
      exact Nat.mul_le_mul_right _ (by omega)
  refine ⟨Φ, inferInstance, 𝓜, Subtype.val, co, sym, ⟨statement_proved_2, complete, bounded⟩, rfl,
    ⟨isUnit_iff_ne_zero.2 h_loc_12342, h_ne_zero_73, hgen⟩, rfl, ?_⟩
  intro S _ c'' T Θ v' hc ⟨hu, hΘ, wed_100⟩
  refine ⟨funext (h_loc_18213 S c'' T Θ v' hc hu hΘ wed_100), fun f => ⟨?_, ?_⟩, fun h hh => ?_⟩
  · have h := spec S c'' T Θ v' hc hu hΘ wed_100 (X (Sum.inr (some (fderiv_inv_apply_1 f))) * rename ρ (den f) - 1) (by
      rw [map_sub, map_mul, map_one, aeval_rename_sum_coords, aeval_X]
      exact sub_eq_zero.2 (inv_mul_cancel₀ (hnd f).2.2.2))
    rw [map_sub, map_mul, map_one, aeval_rename_sum_coords, aeval_X, sub_eq_zero] at h
    exact IsUnit.of_mul_eq_one_right _ h
  · have h := spec S c'' T Θ v' hc hu hΘ wed_100
        (X (Sum.inr (some (sym f))) * rename ρ (den f) - rename ρ (num f)) (by
      rw [map_sub, map_mul, aeval_rename_sum_coords, aeval_rename_sum_coords, aeval_X]
      exact sub_eq_zero.2 (div_mul_cancel₀ _ (hnd f).2.2.2))
    rwa [map_sub, map_mul, aeval_rename_sum_coords, aeval_rename_sum_coords, aeval_X,
        sub_eq_zero] at h
  · have h' := spec S c'' T Θ v' hc hu hΘ wed_100 (rename ρ h)
        (by rw [aeval_rename_sum_coords]; exact hh)
    rwa [aeval_rename_sum_coords] at h'

end w_arith.Variants_1.PrimeFamilyCompatibility.DifferentialMatrixModel
