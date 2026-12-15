import P.BoundedMonicPresentation_M03113
import P.EffectiveFormBoundMono_M06258
import P.NatAbsCoeffLeOfUnitTorusBound_M54182

noncomputable section
namespace w_arith.Variants_1.FieldPointFunctor.exponential_arithmetic_degree_bound_1
open MvPolynomial NumberField AbcStatement_1 w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.CoprimeSumHypotheses
open w_arith.quadratic_field_conjugate_height_bound.ExplicitInequalities_1.bounded_independence_extension (split split_coefficient_bounded total_degree_split_le bivariate_total_degree_map_le)
open Fintype (card)

namespace bounded_monic_presentation

private theorem effective_form_bound_mono {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : Bounded_1 g P) :
    Bounded_1 g' P :=
  (bombieri_lang_height_conjecture_holds_1 σ σ g g' P P).1 h hP

private theorem bounded_zero_1 {σ : Type} (g : ℕ) : Bounded_1 g (0 : MvPolynomial σ ℤ) :=
  (bombieri_lang_height_conjecture_holds_1 σ σ g g 0 0).2.1

private theorem degree_coeff_bound_variable {σ : Type} (i : σ) : Bounded_1 1 (X i : MvPolynomial σ ℤ) :=
  (bombieri_lang_height_conjecture_holds_1 σ σ 1 1 0 0).2.2.1 i

private theorem bounded_of_variable_or_constant {σ : Type} (g : ℕ) : Bounded_1 g (1 : MvPolynomial σ ℤ) := by
  simpa using (bombieri_lang_height_conjecture_holds_1 σ σ g g 0 0).2.2.2.1 1 (by simpa using Nat.one_le_two_pow)

private theorem bounded_add_2 {σ : Type} {g : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded_1 g P) (hQ : Bounded_1 g Q) :
    Bounded_1 (g + 1) (P + Q) :=
  (bombieri_lang_height_conjecture_holds_1 σ σ g g P Q).2.2.2.2.2.1 hP hQ

private theorem mv_polynomial_mul_bounded_add {σ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded_1 g P) (hQ : Bounded_1 g' Q) :
    Bounded_1 (g + g') (P * Q) :=
  (bombieri_lang_height_conjecture_holds_1 σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ

private theorem bounded_rename_of_le {σ τ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded_1 g P) (f : σ → τ) :
    Bounded_1 g (rename f P) :=
  (bombieri_lang_height_conjecture_holds_1 σ τ g g P P).2.2.2.2.2.2.2.2.2.1 hP f

private theorem bounded_sum_of_card_le_pow_two {σ ι : Type} {g : ℕ} (t : Finset ι) (f : ι → MvPolynomial σ ℤ)
    (hf : ∀ i ∈ t, Bounded_1 g (f i)) : Bounded_1 (g + t.card) (∑ i ∈ t, f i) :=
  ((bombieri_lang_height_conjecture_holds_1 σ ι g 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 t f hf).1

private theorem bounded_prod_var_pow {σ : Type} {D : ℕ} (α : σ →₀ ℕ) (h : (α.sum fun _ e => e) ≤ D) :
    Bounded_1 D (monomial α (1 : ℤ)) := by
  classical
  refine ⟨(totalDegree_monomial α one_ne_zero).le.trans h, ?_⟩
  simp [support_monomial, Nat.one_le_two_pow]

private theorem exponent_le_total_degree {σ : Type} (α : σ →₀ ℕ) (i : σ) : α i ≤ α.sum fun _ e => e := by
  classical
  by_cases hi : α i = 0
  · rw [hi]; exact Nat.zero_le _
  · exact Finset.single_le_sum (f := fun j => α j) (fun _ _ => Nat.zero_le _) (Finsupp.mem_support_iff.2 hi)

private theorem sum_option_exponents_1 {σ : Type} (n : ℕ) (μ : σ →₀ ℕ) :
    ((Finsupp.optionElim n μ).sum fun _ e => e) = n + μ.sum fun _ e => e := by
  rw [Finsupp.sum_option_index _ _ (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.optionElim_apply_none,
    Finsupp.some_optionElim]

private theorem card_support_le_of_homogeneous {R : Type} [CommSemiring R] {s D : ℕ} (p : MvPolynomial (Fin s) R)
    (h : ∀ α ∈ p.support, (α.sum fun _ e => e) ≤ D) : p.support.card ≤ (D + 1) ^ s := by
  classical
  have hlt : ∀ α ∈ p.support, ∀ i, α i < D + 1 := fun α hα i =>
    Nat.lt_succ_of_le ((exponent_le_total_degree α i).trans (h α hα))
  calc p.support.card ≤ (Finset.univ : Finset (Fin s → Fin (D + 1))).card := by
        refine Finset.card_le_card_of_injOn (fun α i => (⟨α i % (D + 1), Nat.mod_lt _ (Nat.succ_pos D)⟩ : Fin (D + 1)))
          (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) fun α hα β hβ hαβ => Finsupp.ext fun i => ?_
        have := congrArg (fun f : Fin s → Fin (D + 1) => (f i : ℕ)) hαβ
        simp only at this
        rwa [Nat.mod_eq_of_lt (hlt α hα i), Nat.mod_eq_of_lt (hlt β hβ i)] at this
    _ = (D + 1) ^ s := by simp

variable {F K : Type} [Field F] [Field K] [Algebra F K] {s : ℕ}

def spec {ε : Type} (e : ε → F) : MvPolynomial (ε ⊕ Fin s) ℤ →+* MvPolynomial (Fin s) F :=
  (map (aeval e).toRingHom).comp ((sumAlgEquiv ℤ (Fin s) ε).toRingHom.comp (rename Sum.swap).toRingHom)

theorem spec_eq_map_split {ε : Type} (e : ε → F) (q : MvPolynomial (ε ⊕ Fin s) ℤ) :
    spec e q = map (aeval e).toRingHom (split q) := rfl

theorem spec_inl_1 {ε : Type} (e : ε → F) (v : ε) : spec (s := s) e (X (.inl v)) = C (e v) := by
  simp [spec]

theorem spec_inr {ε : Type} (e : ε → F) (i : Fin s) : spec e (X (.inr i)) = X i := by
  simp [spec]

theorem specialize_comp_eq {ε : Type} (e : ε → F) (T : Fin s → K) (q : MvPolynomial (ε ⊕ Fin s) ℤ) :
    eval_nested_mv_polynomial (algebraMap F K ∘ e) T q = aeval T (spec e q) := by
  have h : eval_nested_mv_polynomial (algebraMap F K ∘ e) T = (aeval T).toRingHom.comp (spec e) := by
    refine MvPolynomial.ringHom_ext (fun r => by simp) fun v => ?_
    cases v with
    | inl v => simp [eval_nested_mv_polynomial, spec_inl_1]
    | inr i => simp [eval_nested_mv_polynomial, spec_inr]
  rw [h]
  rfl

theorem eval_spec_eq_eval_map {ε : Type} (e : ε → F) (T : Fin s → K) (Θ : K)
    (w : Polynomial (MvPolynomial (ε ⊕ Fin s) ℤ)) :
    eval_polynomial_mv_polynomial (algebraMap F K ∘ e) T Θ w = (w.map (spec e)).eval₂ (aeval T).toRingHom Θ := by
  rw [eval_polynomial_mv_polynomial, Polynomial.eval₂_map]
  congr 1
  exact RingHom.ext fun q => specialize_comp_eq e T q

theorem exists_monic_polynomial_factor {T : Fin s → K} (hT : AlgebraicIndependent F T) {Θ : K}
    {P : Polynomial (MvPolynomial (Fin s) F)} (hP : P.Monic) (h_loc_20513 : P.eval₂ (aeval T).toRingHom Θ = 0) :
    ∃ W₀ : Polynomial (MvPolynomial (Fin s) F), W₀.Monic ∧ W₀ ∣ P ∧ W₀.eval₂ (aeval T).toRingHom Θ = 0 ∧
      ∀ q : Polynomial (MvPolynomial (Fin s) F), q.eval₂ (aeval T).toRingHom Θ = 0 → q.degree < W₀.degree →
        q = 0 := by
  let _ : Algebra (MvPolynomial (Fin s) F) K := (aeval T).toRingHom.toAlgebra
  have hinj : Function.Injective (algebraMap (MvPolynomial (Fin s) F) K) := hT
  have : FaithfulSMul (MvPolynomial (Fin s) F) K := (faithfulSMul_iff_algebraMap_injective _ _).2 hinj
  have hint : IsIntegral (MvPolynomial (Fin s) F) Θ := ⟨P, hP, h_loc_20513⟩
  refine ⟨minpoly _ Θ, minpoly.monic hint, minpoly.isIntegrallyClosed_dvd hint h_loc_20513, minpoly.aeval _ Θ,
    fun q hq hlt => ?_⟩
  by_contra h0
  exact absurd (minpoly.IsIntegrallyClosed.degree_le_of_ne_zero h0 hq) (not_le.2 hlt)

theorem specialization_of_minimal_degree {T : Fin s → K} {Θ : K} {W₀ : Polynomial (MvPolynomial (Fin s) F)}
    (stable_subspace_of_commuting_span : ∀ q : Polynomial (MvPolynomial (Fin s) F), q.eval₂ (aeval T).toRingHom Θ = 0 → q.degree < W₀.degree →
      q = 0)
    {ε : Type} (e : ε → F) (w : Polynomial (MvPolynomial (ε ⊕ Fin s) ℤ)) (hw : w.degree < W₀.degree)
    (h_le_6005 : eval_polynomial_mv_polynomial (algebraMap F K ∘ e) T Θ w = 0) (k : ℕ) : eval_nested_mv_polynomial (algebraMap F K ∘ e) T (w.coeff k) = 0 := by
  have h0 := stable_subspace_of_commuting_span _ (by rwa [← eval_spec_eq_eval_map]) (Polynomial.degree_map_le.trans_lt hw)
  rw [specialize_comp_eq, ← Polynomial.coeff_map, h0, Polynomial.coeff_zero, map_zero]

abbrev sta_100 (W₀ : Polynomial (MvPolynomial (Fin s) F)) : Type := Σ k : Fin W₀.natDegree, (W₀.coeff k).support

def specialization_at_marked_point (W₀ : Polynomial (MvPolynomial (Fin s) F)) : sta_100 W₀ → F := fun p => (W₀.coeff p.1).coeff p.2

def universal_coeff_polynomial {γ : Type} (W₀ : Polynomial (MvPolynomial (Fin s) F)) (k : Fin W₀.natDegree) :
    MvPolynomial ((γ ⊕ sta_100 W₀) ⊕ Fin s) ℤ :=
  ∑ α ∈ (W₀.coeff k).support.attach, X (.inl (.inr ⟨k, α⟩)) * rename Sum.inr (monomial α.1 1)

def lift {γ : Type} (W₀ : Polynomial (MvPolynomial (Fin s) F)) :
    Polynomial (MvPolynomial ((γ ⊕ sta_100 W₀) ⊕ Fin s) ℤ) :=
  Polynomial.X ^ W₀.natDegree + ∑ k : Fin W₀.natDegree, Polynomial.C (universal_coeff_polynomial W₀ k) * Polynomial.X ^ (k : ℕ)

theorem aeval_universal_coeff {γ : Type} (c : γ → F) (W₀ : Polynomial (MvPolynomial (Fin s) F)) (k : Fin W₀.natDegree) :
    spec (Sum.elim c (specialization_at_marked_point W₀)) (universal_coeff_polynomial (γ := γ) W₀ k) = W₀.coeff k := by
  have hr : (spec (Sum.elim c (specialization_at_marked_point W₀))).comp
      (rename (R := ℤ) (Sum.inr : Fin s → (γ ⊕ sta_100 W₀) ⊕ Fin s)).toRingHom = map (Int.castRingHom F) :=
    MvPolynomial.ringHom_ext (fun r => by simp) fun i => by simp [spec_inr]
  have hr' : ∀ p, spec (Sum.elim c (specialization_at_marked_point W₀)) (rename (Sum.inr : Fin s → (γ ⊕ sta_100 W₀) ⊕ Fin s) p) =
      map (Int.castRingHom F) p := fun p => by rw [← hr]; rfl
  simp only [universal_coeff_polynomial, map_sum, map_mul, spec_inl_1, hr', map_monomial, Sum.elim_inr, specialization_at_marked_point, C_mul_monomial,
    map_one, mul_one]
  conv_rhs => rw [← support_sum_monomial_coeff (W₀.coeff k)]
  exact Finset.sum_attach _ (fun α => monomial α ((W₀.coeff k).coeff α))

theorem lift_polynomial_eq {γ : Type} (W₀ : Polynomial (MvPolynomial (Fin s) F)) : (lift (γ := γ) W₀).Monic :=
  Polynomial.monic_X_pow_add (Polynomial.degree_sum_fin_lt _)

theorem lift_monic {γ : Type} (c : γ → F) {W₀ : Polynomial (MvPolynomial (Fin s) F)} (h_loc_19809 : W₀.Monic) :
    (lift (γ := γ) W₀).map (spec (Sum.elim c (specialization_at_marked_point W₀))) = W₀ := by
  simp only [lift, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sum,
    Polynomial.map_mul, Polynomial.map_C, aeval_universal_coeff]
  rw [Fin.sum_univ_eq_sum_range (fun i => Polynomial.C (W₀.coeff i) * Polynomial.X ^ i)]
  exact h_loc_19809.as_sum.symm

theorem lift_monic_1 {γ : Type} (c : γ → F) {W₀ : Polynomial (MvPolynomial (Fin s) F)} (h_loc_19809 : W₀.Monic) :
    (lift (γ := γ) W₀).degree = W₀.degree := by
  conv_rhs => rw [← lift_monic c h_loc_19809]
  exact ((lift_polynomial_eq W₀).degree_map _).symm

theorem universal_coeff_bounded {γ : Type} (W₀ : Polynomial (MvPolynomial (Fin s) F)) {D N : ℕ}
    (hD : ∀ k, ∀ α ∈ (W₀.coeff k).support, (α.sum fun _ e => e) ≤ D) (hN : ∀ k, (W₀.coeff k).support.card ≤ N)
    (j : ℕ) : Bounded_1 (1 + D + N + W₀.natDegree + 1) ((lift (γ := γ) W₀).coeff j) := by
  have hei_109 : ∀ k, Bounded_1 (1 + D + N) (universal_coeff_polynomial (γ := γ) W₀ k) := by
    intro k
    refine effective_form_bound_mono (by have := hN k; simp only [Finset.card_attach]; omega)
      (bounded_sum_of_card_le_pow_two _ _ fun α _ => mv_polynomial_mul_bounded_add (degree_coeff_bound_variable _) (bounded_rename_of_le (bounded_prod_var_pow α.1 (hD k α.1 α.2)) _))
  simp only [lift, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.finsetSum_coeff,
    Polynomial.coeff_C_mul_X_pow]
  refine bounded_add_2 (effective_form_bound_mono le_rfl ?_) ?_
  · split_ifs
    · exact bounded_of_variable_or_constant _
    · exact bounded_zero_1 _
  · simpa using bounded_sum_of_card_le_pow_two (g := 1 + D + N) Finset.univ
      (fun k : Fin W₀.natDegree => if j = (k : ℕ) then universal_coeff_polynomial (γ := γ) W₀ k else 0) fun k _ => by
        split_ifs
        · exact hei_109 k
        · exact bounded_zero_1 _

theorem total_degree_option_equiv_symm_le_1 {R : Type} [CommSemiring R] (V : Polynomial (MvPolynomial (Fin s) R)) {D₁ D₂ : ℕ}
    (h1 : V.natDegree ≤ D₁) (h2 : ∀ j, (V.coeff j).totalDegree ≤ D₂) :
    ((optionEquivLeft R (Fin s)).symm V).totalDegree ≤ D₁ + D₂ := by
  refine Finset.sup_le fun β hβ => ?_
  rw [← Finsupp.optionElim_some β] at hβ ⊢
  rw [← mem_support_coeff_optionEquivLeft, AlgEquiv.apply_symm_apply] at hβ
  rw [sum_option_exponents_1]
  have hn : V.coeff (β none) ≠ 0 := fun h0 => by simp [h0] at hβ
  exact Nat.add_le_add ((Polynomial.le_natDegree_of_ne_zero hn).trans h1) ((le_totalDegree hβ).trans (h2 _))

theorem total_degree_le_of_dvd_1 {σ : Type} {p q : MvPolynomial σ F} (h : p ∣ q) (hq : q ≠ 0) :
    p.totalDegree ≤ q.totalDegree := by
  obtain ⟨r, rfl⟩ := h
  rw [totalDegree_mul_of_isDomain (left_ne_zero_of_mul hq) (right_ne_zero_of_mul hq)]
  exact Nat.le_add_right _ _

private theorem mul_sq_mul_le_fourth_pow {a : ℕ} {G : ℕ → ℕ} (hG : is_monotone_majorant a G) (b : ℕ) : (b + 2) ^ 3 ≤ G b :=
  calc (b + 2) ^ 3 ≤ (a + b + 2) ^ 3 := Nat.pow_le_pow_left (by omega) _
    _ ≤ (a + b + 2) ^ (a + 10) ^ 2 :=
      Nat.pow_le_pow_right (by omega) ((by norm_num : 3 ≤ 10 ^ 2).trans (Nat.pow_le_pow_left (by omega) 2))
    _ ≤ G b := hG.2 b

private theorem period_series_relation {a g s m : ℕ} {G : ℕ → ℕ} (hG : is_monotone_majorant a G) (hs : s ≤ a) (hm : m ≤ g) :
    m * (2 * g + 1) ^ s ≤ G g ∧ 1 + 2 * g + (2 * g + 1) ^ s + m + 1 ≤ G g := by
  obtain ⟨X, h_loc_21112⟩ : ∃ X, X = a + g + 2 := ⟨_, rfl⟩
  have hX : 2 ≤ X := by omega
  have h_le_6348 : g + 2 ≤ X := by omega
  have h1 : 2 * g + 1 ≤ X ^ 2 := by
    have := Nat.mul_le_mul h_le_6348 h_le_6348
    rw [sq]; nlinarith
  have hY : (2 * g + 1) ^ s ≤ X ^ (2 * a) :=
    calc (2 * g + 1) ^ s ≤ (X ^ 2) ^ s := Nat.pow_le_pow_left h1 _
      _ = X ^ (2 * s) := by rw [← pow_mul]
      _ ≤ X ^ (2 * a) := Nat.pow_le_pow_right (by omega) (by omega)
  have h_le_6454 : 0 < X ^ (2 * a) := Nat.pow_pos (by omega)
  have ha : 2 * a + 3 ≤ (a + 10) ^ 2 := by
    have := Nat.mul_le_mul_left (a + 10) (show 2 ≤ a + 10 by omega)
    rw [sq]; linarith
  have h_le_3110 : X ^ (2 * a + 3) ≤ G g := by
    refine le_trans (Nat.pow_le_pow_right (by omega) ha) ?_
    rw [h_loc_21112]; exact hG.2 g
  have ten_101 : X ^ (2 * a + 3) = X ^ 3 * X ^ (2 * a) := by rw [pow_add, mul_comm]
  have h4 : 4 * X ≤ X ^ 3 := by
    rw [pow_succ]; exact Nat.mul_le_mul_right X (Nat.pow_le_pow_left hX 2)
  constructor
  · calc m * (2 * g + 1) ^ s ≤ X * X ^ (2 * a) := Nat.mul_le_mul (by omega) hY
      _ ≤ X ^ 3 * X ^ (2 * a) := Nat.mul_le_mul_right _ (by omega)
      _ = X ^ (2 * a + 3) := ten_101.symm
      _ ≤ G g := h_le_3110
  · have e1 : 3 * X ≤ 3 * X * X ^ (2 * a) := Nat.le_mul_of_pos_right _ h_le_6454
    have e2 : X ^ (2 * a) ≤ X * X ^ (2 * a) := Nat.le_mul_of_pos_left _ (by omega)
    have spe_100 : 4 * X * X ^ (2 * a) ≤ X ^ 3 * X ^ (2 * a) := Nat.mul_le_mul_right _ h4
    calc 1 + 2 * g + (2 * g + 1) ^ s + m + 1 ≤ 3 * X + X ^ (2 * a) := by omega
      _ ≤ 4 * X * X ^ (2 * a) := by rw [show 4 * X * X ^ (2 * a) = 3 * X * X ^ (2 * a) + X * X ^ (2 * a) by ring]; omega
      _ ≤ X ^ 3 * X ^ (2 * a) := spe_100
      _ = X ^ (2 * a + 3) := ten_101.symm
      _ ≤ G g := h_le_3110

private theorem prime_parameter_growth_bound {a g : ℕ} {G : ℕ → ℕ} (hG : is_monotone_majorant a G) {H : ℝ} (hH : 1 ≤ H) :
    (G (2 * g) : ℝ) * (1 + G g * (1 + g * H)) ≤ (G^[3] g : ℕ) * H := by
  have coefficient_linear_map_3 : ∀ b, 4 * (b + 2) ≤ G b := fun b => by
    refine le_trans ?_ (mul_sq_mul_le_fourth_pow hG b)
    rw [pow_succ]; exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (show 2 ≤ b + 2 by omega) 2)
  have h2g : 2 * g ≤ G g := le_trans (show 2 * g ≤ 4 * (g + 2) by omega) (coefficient_linear_map_3 g)
  have hB : G (2 * g) ≤ G (G g) := hG.1 h2g
  have hgA : g + 2 ≤ G g := le_trans (show g + 2 ≤ 4 * (g + 2) by omega) (coefficient_linear_map_3 g)
  have hAC : G g ≤ G (G g) := le_trans (show G g ≤ 4 * (G g + 2) by omega) (coefficient_linear_map_3 (G g))
  have hCE : G (G g) ^ 3 ≤ G (G (G g)) :=
    le_trans (Nat.pow_le_pow_left (by omega) _) (mul_sq_mul_le_fourth_pow hG (G (G g)))
  have log_height_nat_cast_le_finrank_mul : G (2 * g) * (G g * G g) ≤ G^[3] g := by
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    calc G (2 * g) * (G g * G g) ≤ G (G g) * (G (G g) * G (G g)) := Nat.mul_le_mul hB (Nat.mul_le_mul hAC hAC)
      _ = G (G g) ^ 3 := by ring
      _ ≤ _ := hCE
  have h_loc_14127 : (G (2 * g) : ℝ) * ((G g : ℝ) * G g) ≤ (G^[3] g : ℕ) := by exact_mod_cast log_height_nat_cast_le_finrank_mul
  have h_loc_20210 : (g : ℝ) + 2 ≤ G g := by exact_mod_cast hgA
  have hB0 : (0 : ℝ) ≤ G (2 * g) := Nat.cast_nonneg _
  have h_ne_zero_861 : (0 : ℝ) ≤ G g := Nat.cast_nonneg _
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg _
  have e1 : (G g : ℝ) * (g + 2) ≤ G g * G g := mul_le_mul_of_nonneg_left h_loc_20210 h_ne_zero_861
  have e2 : (G g : ℝ) * (g + 2) * H ≤ G g * G g * H := mul_le_mul_of_nonneg_right e1 (by linarith)
  have spe_100 : (G g : ℝ) * 1 ≤ G g * H := mul_le_mul_of_nonneg_left hH h_ne_zero_861
  have hinner : 1 + (G g : ℝ) * (1 + g * H) ≤ (G g * G g) * H := by nlinarith
  calc (G (2 * g) : ℝ) * (1 + G g * (1 + g * H)) ≤ G (2 * g) * ((G g * G g) * H) :=
        mul_le_mul_of_nonneg_left hinner hB0
    _ = (G (2 * g) * (G g * G g)) * H := by ring
    _ ≤ (G^[3] g : ℕ) * H := mul_le_mul_of_nonneg_right h_loc_14127 (by linarith)

end bounded_monic_presentation

open bounded_monic_presentation in
theorem number_field_polynomial_property_18 : bounded_monic_presentation_of_majorant := by
  intro a G hG hQ hF F K γ _ _ _ _ _ s g c T Θ W H hs hγ h_loc_23711 hB hH hc hT scaled_root_bound _
  classical
  set P₀ := W.map (spec c) with hP₀
  have h_monic_34 : P₀.Monic := h_loc_23711.map _
  have h_loc_19890 : P₀.eval₂ (aeval T).toRingHom Θ = 0 := by rw [← eval_spec_eq_eval_map]; exact scaled_root_bound
  obtain ⟨W₀, h_arg_3228, hdvd, h_arg_3239, stable_subspace_of_commuting_span⟩ := exists_monic_polynomial_factor hT h_monic_34 h_loc_19890
  have h_le_1843 : P₀.natDegree ≤ g := Polynomial.natDegree_map_le.trans hB.1
  have hm : W₀.natDegree ≤ g := (Polynomial.natDegree_le_of_dvd hdvd h_monic_34.ne_zero).trans h_le_1843
  set P := (optionEquivLeft F (Fin s)).symm P₀ with hP
  set V := (optionEquivLeft F (Fin s)).symm W₀ with hV
  have hP0 : P ≠ 0 := by
    intro h0
    exact h_monic_34.ne_zero ((optionEquivLeft F (Fin s)).symm.injective (h0.trans (map_zero _).symm))
  have h_loc_17346 : V ∣ P := map_dvd _ hdvd
  have hPdeg : P.totalDegree ≤ 2 * g := by
    refine (total_degree_option_equiv_symm_le_1 P₀ h_le_1843 (D₂ := g) fun j => ?_).trans (by omega)
    rw [hP₀, Polynomial.coeff_map, spec_eq_map_split]
    exact (bivariate_total_degree_map_le _ _).trans ((total_degree_split_le _).trans (hB.2 j).1)
  have h_loc_12696 : ∀ k α, V.coeff (Finsupp.optionElim k α) = (W₀.coeff k).coeff α := by
    intro k α
    rw [← optionEquivLeft_coeff_coeff, hV, AlgEquiv.apply_symm_apply]
  have hD : ∀ k, ∀ α ∈ (W₀.coeff k).support, (α.sum fun _ e => e) ≤ 2 * g := by
    intro k α hα
    have hα' : Finsupp.optionElim k α ∈ V.support := by
      rw [mem_support_iff, h_loc_12696]; exact mem_support_iff.1 hα
    have := (le_totalDegree hα').trans ((total_degree_le_of_dvd_1 h_loc_17346 hP0).trans hPdeg)
    rw [sum_option_exponents_1] at this
    omega
  have hN : ∀ k, (W₀.coeff k).support.card ≤ (2 * g + 1) ^ s := fun k => card_support_le_of_homogeneous _ (hD k)
  obtain ⟨h_loc_18314, hsize⟩ := period_series_relation hG hs hm
  have h_le_6154 : ∑ l, ht (c l) ≤ g * H := by
    calc ∑ l, ht (c l) ≤ (Finset.univ : Finset γ).card • H := Finset.sum_le_card_nsmul _ _ _ fun l _ => hc l
      _ = card γ * H := by rw [nsmul_eq_mul, Finset.card_univ]
      _ ≤ g * H := mul_le_mul_of_nonneg_right (by exact_mod_cast hγ) (by linarith)
  have h_le_7492 : ∀ β, ht (P.coeff β) ≤ G g * (1 + g * H) := by
    intro β
    rw [← Finsupp.optionElim_some β, ← optionEquivLeft_coeff_coeff, hP, AlgEquiv.apply_symm_apply, hP₀,
      Polynomial.coeff_map, spec_eq_map_split, coeff_map]
    refine (hQ g F γ c _ ⟨(split (W.coeff (β none))).coeff β.some, 1, split_coefficient_bounded (hB.2 _) _,
      bounded_of_variable_or_constant g, by simp, by simp⟩).trans ?_
    have hne_106 : (0 : ℝ) ≤ G g := Nat.cast_nonneg _
    gcongr
  have h_loc_6752 := hF (2 * g) F (Option (Fin s)) P V (G g * (1 + g * H)) (by simp; omega) hP0 hPdeg h_le_7492 h_loc_17346
    ⟨Finsupp.optionElim W₀.natDegree 0, by rw [h_loc_12696, h_arg_3228.coeff_natDegree]; simp⟩
  refine ⟨sta_100 W₀, inferInstance, specialization_at_marked_point W₀, lift W₀, lift_polynomial_eq W₀, ?_, ⟨?_, fun j => ?_⟩, fun p => ?_, ?_,
    fun w hw h_le_6005 k => ?_, fun δ' d' w hw h_le_6005 k => ?_⟩
  · calc card (sta_100 W₀) = ∑ k : Fin W₀.natDegree, (W₀.coeff k).support.card := by
          simp [Fintype.card_sigma]
      _ ≤ ∑ _k : Fin W₀.natDegree, (2 * g + 1) ^ s := Finset.sum_le_sum fun k _ => hN k
      _ = W₀.natDegree * (2 * g + 1) ^ s := by simp
      _ ≤ G g := h_loc_18314
  · rw [Polynomial.natDegree_eq_of_degree_eq (lift_monic_1 c h_arg_3228)]
    omega
  · exact effective_form_bound_mono (by omega) (universal_coeff_bounded W₀ hD hN j)
  · rw [specialization_at_marked_point, ← h_loc_12696]
    exact (h_loc_6752 _).trans (prime_parameter_growth_bound hG hH)
  · rw [eval_spec_eq_eval_map, lift_monic c h_arg_3228]; exact h_arg_3239
  · exact specialization_of_minimal_degree stable_subspace_of_commuting_span _ w (hw.trans_eq (lift_monic_1 c h_arg_3228)) h_le_6005 k
  · refine specialization_of_minimal_degree stable_subspace_of_commuting_span _ w (hw.trans_eq ?_) h_le_6005 k
    rw [(lift_polynomial_eq W₀).degree_map, lift_monic_1 c h_arg_3228]

end w_arith.Variants_1.FieldPointFunctor.exponential_arithmetic_degree_bound_1
