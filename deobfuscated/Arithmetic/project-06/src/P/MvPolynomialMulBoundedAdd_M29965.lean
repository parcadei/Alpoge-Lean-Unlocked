module
public import P.NumberFieldPolynomialCondition_M04412
public import P.ExistsValuationAdaptedCoordinates_M65150
public import P.Jump_M35996
public import P.CoefficientHeightMonomialLe_M81379

@[expose] public section

noncomputable section
namespace w_arith.V.EffectiveForm_1.FiniteIndexData
open Ari_102 w_arith.V w_arith.V.SeparatingFormFamily w_arith.V.SeparatingFormFamily.InvariantPolynomialFamilies MvPolynomial
open w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1 (coefficient_height coefficient_height_mul_le coefficient_height_pow_le coefficient_height_prod_le coefficient_height_sum_le_2 coefficient_height_monomial_le
  coefficient_height_zero coefficient_height_neg)
open Fintype (card)

namespace field_polynomial_bound_of_lift

variable {κ : Type}

theorem bounded_of_lift {g g' : ℕ} {P : MvPolynomial κ ℤ} (h : g ≤ g') (hP : Bounded_1 g P) : Bounded_1 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

theorem mv_polynomial_mul_bounded_add {a b : ℕ} {P Q : MvPolynomial κ ℤ} (hP : Bounded_1 a P) (hQ : Bounded_1 b Q) :
    Bounded_1 (a + b) (P * Q) :=
  ⟨(totalDegree_mul P Q).trans (add_le_add hP.1 hQ.1),
    (coefficient_height_mul_le P Q).trans (by rw [pow_add]; exact Nat.mul_le_mul hP.2 hQ.2)⟩

theorem bounded_pow_1 {a : ℕ} {P : MvPolynomial κ ℤ} (hP : Bounded_1 a P) (k : ℕ) : Bounded_1 (k * a) (P ^ k) :=
  ⟨(totalDegree_pow P k).trans (Nat.mul_le_mul_left k hP.1),
    (coefficient_height_pow_le P k).trans (by rw [mul_comm, pow_mul]; exact Nat.pow_le_pow_left hP.2 k)⟩

theorem bounded_finset_prod {ι : Type} (s : Finset ι) (f : ι → MvPolynomial κ ℤ) (h : ι → ℕ)
    (hf : ∀ i ∈ s, Bounded_1 (h i) (f i)) : Bounded_1 (∑ i ∈ s, h i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simp, by simp⟩
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact mv_polynomial_mul_bounded_add (hf a (Finset.mem_insert_self a s)) (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem bounded_sum_of_card_le_pow_two {ι : Type} (s : Finset ι) (f : ι → MvPolynomial κ ℤ) {k : ℕ} (hf : ∀ i ∈ s, Bounded_1 k (f i)) :
    Bounded_1 (k + s.card) (∑ i ∈ s, f i) := by
  refine ⟨(totalDegree_finsetSum s f).trans (Finset.sup_le fun i hi => (hf i hi).1.trans (Nat.le_add_right _ _)),
    (coefficient_height_sum_le_2 s f).trans ?_⟩
  calc ∑ i ∈ s, coefficient_height (f i) ≤ ∑ _i ∈ s, 2 ^ k := Finset.sum_le_sum fun i hi => (hf i hi).2
    _ = s.card * 2 ^ k := by simp
    _ ≤ 2 ^ k * 2 ^ s.card := by rw [mul_comm]; exact Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le
    _ = 2 ^ (k + s.card) := (pow_add _ _ _).symm

theorem bounded_int_const {a : ℕ} {m : ℤ} (h : m.natAbs ≤ 2 ^ a) : Bounded_1 a (C m : MvPolynomial κ ℤ) :=
  ⟨(totalDegree_C m).le.trans (Nat.zero_le _), by show coefficient_height (C m : MvPolynomial κ ℤ) ≤ _; rw [C_apply, coefficient_height_monomial_le]; exact h⟩

theorem bounded_zero_1 {a : ℕ} : Bounded_1 a (0 : MvPolynomial κ ℤ) := by
  simpa using bounded_int_const (κ := κ) (a := a) (m := 0) (by simp)

theorem bounded_of_variable_or_constant {a : ℕ} : Bounded_1 a (1 : MvPolynomial κ ℤ) := by
  simpa using bounded_int_const (κ := κ) (a := a) (m := 1) (by simpa using Nat.one_le_two_pow)

theorem degree_coeff_bound_variable (i : κ) : Bounded_1 1 (X i : MvPolynomial κ ℤ) :=
  ⟨(totalDegree_X i).le, by show coefficient_height (X i : MvPolynomial κ ℤ) ≤ _; rw [X, coefficient_height_monomial_le]; norm_num⟩

theorem bounded_neg {a : ℕ} {P : MvPolynomial κ ℤ} (hP : Bounded_1 a P) : Bounded_1 a (-P) :=
  ⟨(totalDegree_neg P).le.trans hP.1, by show coefficient_height (-P) ≤ _; rw [coefficient_height_neg]; exact hP.2⟩

theorem bounded_rename_of_le {τ : Type} (f : κ → τ) {a : ℕ} {P : MvPolynomial κ ℤ} (hP : Bounded_1 a P) :
    Bounded_1 a (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans hP.1, ?_⟩
  show coefficient_height (rename f P) ≤ _
  refine le_trans ?_ hP.2
  conv_lhs => rw [P.as_sum, map_sum]
  refine (coefficient_height_sum_le_2 _ _).trans (le_of_eq (Finset.sum_congr rfl fun m _ => ?_))
  rw [rename_monomial, coefficient_height_monomial_le]


theorem hasse_derivative_height_bound {b : ℕ} {a : Polynomial (MvPolynomial κ ℤ)} (ha : height_polynomial_bound b a) (j : ℕ) :
    height_polynomial_bound (b + b) (Polynomial.hasseDeriv j a) := by
  refine ⟨(Polynomial.natDegree_hasseDeriv_le a j).trans (by have := ha.1; omega), fun k => ?_⟩
  rw [Polynomial.hasseDeriv_coeff]
  by_cases hk : k + j ≤ b
  · have hc : (((k + j).choose j : ℕ) : MvPolynomial κ ℤ) = C (((k + j).choose j : ℕ) : ℤ) := by simp
    rw [hc]
    refine mv_polynomial_mul_bounded_add (bounded_int_const ?_) (ha.2 _)
    rw [Int.natAbs_natCast]
    exact (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by norm_num) hk)
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by have := ha.1; omega), mul_zero]
    exact bounded_zero_1

theorem height_bound_const_of_bounded {a : ℕ} {P : MvPolynomial κ ℤ} (hP : Bounded_1 a P) : height_polynomial_bound a (Polynomial.C P) :=
  ⟨by simp, fun k => by rw [Polynomial.coeff_C]; split_ifs; exacts [hP, bounded_zero_1]⟩

theorem height_bound_variable {a : ℕ} (ha : 1 ≤ a) : height_polynomial_bound a (Polynomial.X : Polynomial (MvPolynomial κ ℤ)) :=
  ⟨Polynomial.natDegree_X_le.trans ha, fun k => by
    rw [Polynomial.coeff_X]; split_ifs; exacts [bounded_of_variable_or_constant, bounded_zero_1]⟩

theorem height_polynomial_bound_mono_1 {a a' : ℕ} (h : a ≤ a') {p : Polynomial (MvPolynomial κ ℤ)} (hp : height_polynomial_bound a p) :
    height_polynomial_bound a' p :=
  ⟨hp.1.trans h, fun k => bounded_of_lift h (hp.2 k)⟩

theorem invariant_family_condition_mono {a a' : ℕ} {α ι ω ψ : Type} {𝒞 : SeparatingFormFamily α ι ω ψ} (h : a ≤ a') (hC : invariant_family_polynomial_bounds a 𝒞) :
    invariant_family_polynomial_bounds a' 𝒞 :=
  ⟨bounded_of_lift h hC.1, height_polynomial_bound_mono_1 h hC.2.1, fun f i => height_polynomial_bound_mono_1 h (hC.2.2.1 f i),
    fun f => height_polynomial_bound_mono_1 h (hC.2.2.2 f)⟩

variable {γ σ ν : Type}

theorem bounded_adjoin_variable_1 {a : Polynomial (MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ)} {b d : ℕ} (hd : a.natDegree ≤ d)
    (ha : ∀ k, Bounded_1 b (a.coeff k)) : Bounded_1 (b + d + (d + 1)) (adjoin_polynomial_variable a : MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ) := by
  rw [adjoin_polynomial_variable, Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_of_le hd)]
  have h := bounded_sum_of_card_le_pow_two (Finset.range (d + 1))
    (fun k => exists_adjoin_lift γ σ ν (a.coeff k) * (X (.inr (.inr none)) : MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ) ^ k)
    (k := b + d) fun k hk => by
      have hk' := Finset.mem_range.1 hk
      refine bounded_of_lift ?_ (mv_polynomial_mul_bounded_add (bounded_rename_of_le _ (ha k)) (bounded_pow_1 (degree_coeff_bound_variable _) k))
      omega
  simpa using h

theorem bounded_adjoin_variable {a : Polynomial (MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ)} {b : ℕ} (ha : height_polynomial_bound b a) :
    Bounded_1 (4 * b + 1) (adjoin_polynomial_variable a : MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ) :=
  bounded_of_lift (by omega) (bounded_adjoin_variable_1 ha.1 fun k => bounded_of_lift (Nat.le_add_right b b) (ha.2 k))

theorem bounded_adjoin_hasse_deriv {a : Polynomial (MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ)} {b : ℕ} (ha : height_polynomial_bound b a)
    (j : ℕ) : Bounded_1 (4 * b + 1) (adjoin_polynomial_variable (Polynomial.hasseDeriv j a) : MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ) :=
  bounded_of_lift (by omega) (bounded_adjoin_variable_1 (d := b) ((Polynomial.natDegree_hasseDeriv_le a j).trans
    (by have := ha.1; omega)) (hasse_derivative_height_bound ha j).2)

theorem bounded_subset_coefficient {ζ φ : Type} (𝒜 : SeparatingFormFamily γ (σ ⊕ ν) ζ φ) {b : ℕ} (hW : height_polynomial_bound b 𝒜.W) :
    Bounded_1 (4 * b + 1) (subset_coefficient_value 𝒜) := by
  have h := bounded_adjoin_hasse_deriv (γ := γ) (σ := σ) (ν := ν) hW 1
  rwa [Polynomial.hasseDeriv_one'] at h

theorem bounded_reindex {a : ℕ} {P : MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ} (hP : Bounded_1 a P) : Bounded_1 a (exists_adjoin_lift γ σ ν P) :=
  bounded_rename_of_le _ hP


theorem eval_linear_polynomial_eq_sum {ι : Type} [Fintype ι] (τ : MvPolynomial ι ℤ) (y : ι → MvPolynomial κ ℤ) :
    (MvPolynomial.aeval (fun j => Polynomial.C (y j) * Polynomial.X) τ : Polynomial (MvPolynomial κ ℤ)) =
      ∑ α ∈ τ.support, Polynomial.C (C (τ.coeff α) * ∏ j, y j ^ α j) * Polynomial.X ^ (∑ j, α j) := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Polynomial.C_mul, map_prod]
  simp only [Polynomial.C_pow, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  have h : (algebraMap ℤ (Polynomial (MvPolynomial κ ℤ))) (τ.coeff α) = Polynomial.C (C (τ.coeff α)) := by simp
  rw [h]
  ring

theorem sum_exponents_le_degree {ι : Type} [Fintype ι] {τ : MvPolynomial ι ℤ} {b : ℕ} (hτ : Bounded_1 b τ)
    {α : ι →₀ ℕ} (hα : α ∈ τ.support) : ∑ j, α j ≤ b := by
  have h := le_totalDegree hα
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h
  exact h.trans hτ.1

theorem nat_degree_aeval_mul_x_le {ι : Type} [Fintype ι] {τ : MvPolynomial ι ℤ} (y : ι → MvPolynomial κ ℤ) {b : ℕ}
    (hτ : Bounded_1 b τ) :
    (MvPolynomial.aeval (fun j => Polynomial.C (y j) * Polynomial.X) τ : Polynomial (MvPolynomial κ ℤ)).natDegree ≤ b := by
  rw [eval_linear_polynomial_eq_sum]
  exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun α hα =>
    (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (sum_exponents_le_degree hτ hα)

theorem bounded_coeff_scaled_substitution {ι : Type} [Fintype ι] {τ : MvPolynomial ι ℤ} {y : ι → MvPolynomial κ ℤ} {b Y : ℕ}
    (hτ : Bounded_1 b τ) (hy : ∀ j, Bounded_1 Y (y j)) (k : ℕ) :
    Bounded_1 (b + b * Y) ((MvPolynomial.aeval (fun j => Polynomial.C (y j) * Polynomial.X) τ :
      Polynomial (MvPolynomial κ ℤ)).coeff k) := by
  have hq : ∀ α ∈ τ.support, Bounded_1 (b * Y) (∏ j, y j ^ α j) := fun α hα => by
    refine bounded_of_lift ?_ (bounded_finset_prod Finset.univ _ (fun j => α j * Y) fun j _ => bounded_pow_1 (hy j) _)
    rw [← Finset.sum_mul]
    exact Nat.mul_le_mul_right _ (sum_exponents_le_degree hτ hα)
  rw [eval_linear_polynomial_eq_sum, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  refine ⟨(totalDegree_finsetSum _ _).trans (Finset.sup_le fun α hα => ?_), (coefficient_height_sum_le_2 _ _).trans ?_⟩
  · split_ifs
    · refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_C, zero_add]
      exact (hq α hα).1.trans (Nat.le_add_left _ _)
    · simp
  · calc ∑ α ∈ τ.support, coefficient_height (if k = ∑ j, α j then C (τ.coeff α) * ∏ j, y j ^ α j else 0)
        ≤ ∑ α ∈ τ.support, (τ.coeff α).natAbs * 2 ^ (b * Y) := Finset.sum_le_sum fun α hα => by
          split_ifs
          · refine (coefficient_height_mul_le _ _).trans (Nat.mul_le_mul (le_of_eq ?_) (hq α hα).2)
            rw [C_apply, coefficient_height_monomial_le]
          · simp [coefficient_height_zero]
      _ = coefficient_height τ * 2 ^ (b * Y) := by rw [← Finset.sum_mul]; rfl
      _ ≤ 2 ^ b * 2 ^ (b * Y) := Nat.mul_le_mul_right _ hτ.2
      _ = 2 ^ (b + b * Y) := (pow_add _ _ _).symm

variable {ζ φ : Type} (𝒜 : SeparatingFormFamily γ (σ ⊕ ν) ζ φ) (M : ℕ) (τ : MvPolynomial (Fin 𝒜.W.natDegree) ℤ)

theorem bounded_auxiliary_coeff_polynomial {b : ℕ} (hW : height_polynomial_bound b 𝒜.W) (j : Fin 𝒜.W.natDegree) :
    Bounded_1 ((𝒜.W.natDegree - j) * (4 * b + 1)) (auxiliary_coeff_polynomial 𝒜 j) := by
  have h := mv_polynomial_mul_bounded_add (mv_polynomial_mul_bounded_add (bounded_pow_1 (bounded_neg (bounded_of_variable_or_constant (κ := γ ⊕ (σ ⊕ Option ν)) (a := 0)))
    (𝒜.W.natDegree - j)) (bounded_adjoin_hasse_deriv hW (𝒜.W.natDegree - j)))
    (bounded_pow_1 (bounded_adjoin_variable (ν := ν) hW) (𝒜.W.natDegree - j - 1))
  refine bounded_of_lift (le_of_eq ?_) h
  have hj := j.isLt
  calc _ = (1 + (𝒜.W.natDegree - j - 1)) * (4 * b + 1) := by ring
    _ = _ := by rw [show 1 + (𝒜.W.natDegree - j - 1) = 𝒜.W.natDegree - j by omega]

theorem bounded_auxiliary_coeff_mul_pow {b : ℕ} (hW : height_polynomial_bound b 𝒜.W) (j : Fin 𝒜.W.natDegree) :
    Bounded_1 (𝒜.W.natDegree * (4 * b + 1)) (auxiliary_coeff_polynomial 𝒜 j * subset_coefficient_value 𝒜 ^ (j : ℕ)) := by
  refine bounded_of_lift (le_of_eq ?_) (mv_polynomial_mul_bounded_add (bounded_auxiliary_coeff_polynomial 𝒜 hW j) (bounded_pow_1 (bounded_subset_coefficient 𝒜 hW) j))
  have hj := j.isLt
  rw [← add_mul, Nat.sub_add_cancel hj.le]

theorem bounded_auxiliary_integer_polynomial {b Y A : ℕ} (hτ : Bounded_1 b τ) (hy : ∀ j, Bounded_1 Y (auxiliary_coeff_polynomial 𝒜 j * subset_coefficient_value 𝒜 ^ (j : ℕ)))
    (hw : Bounded_1 A (subset_coefficient_value 𝒜)) :
    Bounded_1 (b + b * Y + b * (𝒜.W.natDegree * A) + (b + 1)) (grouped_variable_integer_polynomial 𝒜 τ) := by
  have hm : (auxiliary_univariate_polynomial_1 𝒜 τ).natDegree ≤ b := nat_degree_aeval_mul_x_le _ hτ
  have h := bounded_sum_of_card_le_pow_two (Finset.range ((auxiliary_univariate_polynomial_1 𝒜 τ).natDegree + 1))
    (fun k => (auxiliary_univariate_polynomial_1 𝒜 τ).coeff k * (subset_coefficient_value 𝒜 ^ 𝒜.W.natDegree) ^ ((auxiliary_univariate_polynomial_1 𝒜 τ).natDegree - k))
    (k := b + b * Y + b * (𝒜.W.natDegree * A)) fun k _ => by
      refine bounded_of_lift ?_ (mv_polynomial_mul_bounded_add (bounded_coeff_scaled_substitution hτ hy k) (bounded_pow_1 (bounded_pow_1 hw _) _))
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ ((Nat.sub_le _ k).trans hm)) _
  rw [Finset.card_range] at h
  exact bounded_of_lift (by omega) h

theorem bounded_prod_adjoin_variable {b : ℕ} (hβ : ∀ f, height_polynomial_bound b (𝒜.β f)) (s : Finset φ) :
    Bounded_1 (s.card * (4 * b + 1)) (∏ f ∈ s, adjoin_polynomial_variable (𝒜.β f)) := by
  have h := bounded_finset_prod s (fun f => adjoin_polynomial_variable (𝒜.β f)) (fun _ => 4 * b + 1) fun f _ => bounded_adjoin_variable (hβ f)
  simpa using h

theorem combine_iterate_bounds (g : ℕ) :
    g + (2 * g + 1) * (4 * g + 1) + g * (4 * g + 1) + (g + g * (g * (4 * g + 1)) + g * (g * (4 * g + 1)) + (g + 1)) +
      (4 * g + 1) + g * (4 * g + 1) ≤ 32 * (g + 1) ^ 3 := by
  nlinarith [Nat.zero_le g, Nat.zero_le (g * g), Nat.zero_le (g * g * g)]

variable [Fintype φ]

theorem polynomial_algebra_complexity_bound {g : ℕ} (hg : M + card φ ≤ g) (hS : invariant_family_polynomial_bounds g 𝒜) (hτ : Bounded_1 g τ) :
    invariant_family_polynomial_bounds (32 * (g + 1) ^ 3) (exists_valuation_adapted_coordinates 𝒜 M τ) := by
  have hN : 𝒜.W.natDegree ≤ g := hS.2.1.1
  have hex : exists_polynomial_gl_curve_of_nilpotent 𝒜 M ≤ 2 * g + 1 := by unfold exists_polynomial_gl_curve_of_nilpotent; omega
  have hw := bounded_subset_coefficient 𝒜 hS.2.1
  have hD : Bounded_1 g (exists_adjoin_lift γ σ ν 𝒜.D) := bounded_reindex hS.1
  have hW : ∀ e ≤ exists_polynomial_gl_curve_of_nilpotent 𝒜 M, Bounded_1 ((2 * g + 1) * (4 * g + 1)) (subset_coefficient_value 𝒜 ^ e) := fun e he =>
    bounded_of_lift (Nat.mul_le_mul_right _ (he.trans hex)) (bounded_pow_1 hw e)
  have hB : ∀ s : Finset φ, Bounded_1 (g * (4 * g + 1)) (∏ f ∈ s, adjoin_polynomial_variable (𝒜.β f)) := fun s => by
    refine bounded_of_lift (Nat.mul_le_mul_right _ ?_) (bounded_prod_adjoin_variable 𝒜 hS.2.2.2 s)
    have := Finset.card_le_univ s
    omega
  have hT : Bounded_1 (g + g * (g * (4 * g + 1)) + g * (g * (4 * g + 1)) + (g + 1)) (grouped_variable_integer_polynomial 𝒜 τ) := by
    refine bounded_of_lift ?_ (bounded_auxiliary_integer_polynomial 𝒜 τ hτ (bounded_auxiliary_coeff_mul_pow 𝒜 hS.2.1) hw)
    have h1 : 𝒜.W.natDegree * (4 * g + 1) ≤ g * (4 * g + 1) := Nat.mul_le_mul_right _ hN
    have h2 := Nat.mul_le_mul_left g h1
    omega
  have hU : Bounded_1 (g * (g * (4 * g + 1))) ((subset_coefficient_value 𝒜 ^ 𝒜.W.natDegree) ^ (auxiliary_univariate_polynomial_1 𝒜 τ).natDegree) := by
    refine bounded_of_lift ?_ (bounded_pow_1 (bounded_pow_1 hw _) _)
    have hm : (auxiliary_univariate_polynomial_1 𝒜 τ).natDegree ≤ g := nat_degree_aeval_mul_x_le _ hτ
    exact Nat.mul_le_mul hm (Nat.mul_le_mul_right _ hN)
  have hV : ∀ j ≤ M, Bounded_1 (g * (4 * g + 1)) ((-adjoin_polynomial_variable 𝒜.W) ^ j) := fun j hj => by
    refine bounded_of_lift (Nat.mul_le_mul_right _ ?_) (bounded_pow_1 (bounded_neg (bounded_adjoin_variable hS.2.1)) j)
    omega
  have hC : ∀ j, Bounded_1 (g * (4 * g + 1)) (auxiliary_coeff_polynomial 𝒜 j) := fun j => by
    refine bounded_of_lift (Nat.mul_le_mul_right _ ?_) (bounded_auxiliary_coeff_polynomial 𝒜 hS.2.1 j)
    omega
  refine invariant_family_condition_mono (combine_iterate_bounds g) ⟨?_, height_bound_variable (by omega), fun f w => height_bound_const_of_bounded ?_,
    fun f => height_bound_const_of_bounded ?_⟩
  · refine bounded_of_lift ?_ (mv_polynomial_mul_bounded_add (mv_polynomial_mul_bounded_add (mv_polynomial_mul_bounded_add hD (hW _ le_rfl)) (hB _)) hT)
    omega
  · rcases w with j | ⟨_ | i, j⟩ | u
    · refine bounded_of_lift ?_
        (mv_polynomial_mul_bounded_add (mv_polynomial_mul_bounded_add (mv_polynomial_mul_bounded_add (mv_polynomial_mul_bounded_add hD (hW _ (Nat.sub_le _ _))) (hB _)) hT) (hC j))
      omega
    · refine bounded_of_lift ?_ (mv_polynomial_mul_bounded_add (mv_polynomial_mul_bounded_add (mv_polynomial_mul_bounded_add (mv_polynomial_mul_bounded_add (mv_polynomial_mul_bounded_add hD
        (hW _ (Nat.sub_le _ _))) (hB _)) hT) (bounded_adjoin_hasse_deriv (hS.2.2.2 f) j))
        (hV j (Nat.lt_succ_iff.mp j.isLt)))
      omega
    · refine bounded_of_lift ?_ (mv_polynomial_mul_bounded_add (mv_polynomial_mul_bounded_add (mv_polynomial_mul_bounded_add (mv_polynomial_mul_bounded_add (hW _ (Nat.sub_le _ _))
        (hB _)) hT) (bounded_adjoin_hasse_deriv (hS.2.2.1 f i) j)) (hV j (Nat.lt_succ_iff.mp j.isLt)))
      omega
    · refine bounded_of_lift ?_ (mv_polynomial_mul_bounded_add (mv_polynomial_mul_bounded_add (mv_polynomial_mul_bounded_add hD (hW _ le_rfl)) (hB _)) hU)
      omega
  · refine bounded_of_lift ?_
      (mv_polynomial_mul_bounded_add (mv_polynomial_mul_bounded_add (mv_polynomial_mul_bounded_add (hW _ le_rfl) (hB _)) hT) (bounded_adjoin_variable (hS.2.2.2 f)))
    omega


theorem double_iterate_le_lift {G G' : ℕ → ℕ} (hL : Lift G G') (g : ℕ) : 32 * (g + 1) ^ 3 ≤ G' g := by
  have hG := hL.1
  have h1 : g + 1 ≤ G^[2] g := hG.up (i := 1) (by simpa using hG.weight_lt_of_boundary_bound g) (by norm_num)
  have h3 : 3 ≤ G^[2] g := le_trans (by norm_num) (hG.thousand_le_majorant g)
  have h32 : 32 ≤ G^[3] g := hG.up (le_trans (by norm_num) (hG.thousand_le_majorant g)) (by norm_num)
  have hp : (g + 1) ^ 3 ≤ G^[3] g := hG.pow_le_span_bounded_monomials h1 h3
  exact hL.le (hG.mat_101 h32 hp) (by norm_num)

end field_polynomial_bound_of_lift

theorem polynomial_system_2 : field_polynomial_bound_of_lift := by
  intro G G' hL γ σ ν ζ φ _ _ 𝒜 M g τ hg hS hτ
  exact ⟨InvariantPolynomialFamilies.exists_valuation_adapted_coordinates 𝒜 M τ, field_polynomial_bound_of_lift.invariant_family_condition_mono (field_polynomial_bound_of_lift.double_iterate_le_lift hL g)
    (field_polynomial_bound_of_lift.polynomial_algebra_complexity_bound 𝒜 M τ (by omega) hS hτ), InvariantPolynomialFamilies.trivial_reduction_of_adapted_coordinates 𝒜 M τ⟩

end w_arith.V.EffectiveForm_1.FiniteIndexData
