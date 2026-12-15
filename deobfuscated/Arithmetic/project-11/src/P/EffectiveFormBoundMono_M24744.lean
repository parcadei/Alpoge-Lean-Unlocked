import P.IntegralMatrixWitness_M04338
import P.EvalOptionPolynomial_M52578

section

noncomputable section
namespace ExplicitBounds_1.NumberFieldPolynomials_7.FiltrationBreakpoints
open w_arith w_arith.V MvPolynomial w_arith.V.EffectiveForm_1
open Fintype (card)

section Size
variable {ι : Type}

private def iterated_polynomial_size (P : MvPolynomial ι ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

private theorem polynomial_size_eq_sum_of_support_subset_3 {P : MvPolynomial ι ℤ} {s : Finset (ι →₀ ℕ)}
    (h : P.support ⊆ s) : iterated_polynomial_size P = ∑ a ∈ s, (P.coeff a).natAbs :=
  Finset.sum_subset h fun a _ ha => by rw [notMem_support_iff.mp ha, Int.natAbs_zero]

private theorem nested_polynomial_size_add_le (P Q : MvPolynomial ι ℤ) :
    iterated_polynomial_size (P + Q) ≤ iterated_polynomial_size P + iterated_polynomial_size Q := by
  classical
  rw [polynomial_size_eq_sum_of_support_subset_3 support_add,
    polynomial_size_eq_sum_of_support_subset_3 (show P.support ⊆ P.support ∪ Q.support from Finset.subset_union_left),
    polynomial_size_eq_sum_of_support_subset_3 (show Q.support ⊆ P.support ∪ Q.support from Finset.subset_union_right),
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => by simpa using Int.natAbs_add_le (P.coeff a) (Q.coeff a)

private theorem polynomial_size_sum_le_1 {κ : Type*} (s : Finset κ) (f : κ → MvPolynomial ι ℤ) :
    iterated_polynomial_size (∑ i ∈ s, f i) ≤ ∑ i ∈ s, iterated_polynomial_size (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [iterated_polynomial_size]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (nested_polynomial_size_add_le _ _).trans (by omega)

private theorem polynomial_size_monomial_le (a : ι →₀ ℕ) (c : ℤ) : iterated_polynomial_size (monomial a c) ≤ c.natAbs := by
  classical
  rw [polynomial_size_eq_sum_of_support_subset_3 support_monomial_subset, Finset.sum_singleton, coeff_monomial]
  simp

private theorem nested_polynomial_size_mul_le (P Q : MvPolynomial ι ℤ) :
    iterated_polynomial_size (P * Q) ≤ iterated_polynomial_size P * iterated_polynomial_size Q := by
  have h : P * Q = ∑ a ∈ P.support, ∑ b ∈ Q.support, monomial (a + b) (P.coeff a * Q.coeff b) := by
    conv_lhs => rw [P.as_sum, Q.as_sum]
    simp only [Finset.sum_mul_sum, monomial_mul_monomial]
  rw [h]
  refine (polynomial_size_sum_le_1 _ _).trans ?_
  refine (Finset.sum_le_sum fun a _ => (polynomial_size_sum_le_1 _ _).trans
    (Finset.sum_le_sum fun b _ => (polynomial_size_monomial_le _ _).trans (Int.natAbs_mul _ _).le)).trans ?_
  rw [iterated_polynomial_size, iterated_polynomial_size, Finset.sum_mul_sum]

private theorem effective_form_bound_mono {a b : ℕ} {P : MvPolynomial ι ℤ} (hP : Bounded_1 a P) (h : a ≤ b) :
    Bounded_1 b P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private theorem bounded_zero_1 (a : ℕ) : Bounded_1 a (0 : MvPolynomial ι ℤ) := by
  simp [Bounded_1]

private theorem bounded_int_const {a : ℕ} {n : ℤ} (h : n.natAbs ≤ 2 ^ a) :
    Bounded_1 a (C n : MvPolynomial ι ℤ) := by
  refine ⟨by rw [totalDegree_C]; exact Nat.zero_le _, ?_⟩
  have := (polynomial_size_monomial_le (0 : ι →₀ ℕ) n).trans h
  rwa [← C_apply] at this

private theorem bounded_of_variable_or_constant : Bounded_1 0 (1 : MvPolynomial ι ℤ) := by
  simpa using bounded_int_const (ι := ι) (a := 0) (n := 1) (by norm_num)

private theorem degree_coeff_bound_variable (i : ι) : Bounded_1 1 (X i : MvPolynomial ι ℤ) := by
  refine ⟨(totalDegree_X i).le, ?_⟩
  have := polynomial_size_monomial_le (Finsupp.single i 1) (1 : ℤ)
  rw [← X_pow_eq_monomial, pow_one] at this
  exact this.trans (by norm_num)

private theorem bounded_neg {a : ℕ} {P : MvPolynomial ι ℤ} (hP : Bounded_1 a P) : Bounded_1 a (-P) := by
  simpa [Bounded_1, support_neg, totalDegree_neg] using hP

private theorem mv_polynomial_mul_bounded_add {a b : ℕ} {P Q : MvPolynomial ι ℤ} (hP : Bounded_1 a P)
    (hQ : Bounded_1 b Q) : Bounded_1 (a + b) (P * Q) :=
  ⟨(totalDegree_mul P Q).trans (Nat.add_le_add hP.1 hQ.1),
    (nested_polynomial_size_mul_le P Q).trans (by rw [pow_add]; exact Nat.mul_le_mul hP.2 hQ.2)⟩

private theorem bounded_pow_1 {a : ℕ} {P : MvPolynomial ι ℤ} (hP : Bounded_1 a P) (k : ℕ) :
    Bounded_1 (k * a) (P ^ k) := by
  induction k with
  | zero => simpa using bounded_of_variable_or_constant
  | succ k ih => rw [pow_succ, Nat.succ_mul]; exact mv_polynomial_mul_bounded_add ih hP

private theorem bounded_finset_prod {κ : Type*} (s : Finset κ) {b : κ → ℕ} {f : κ → MvPolynomial ι ℤ}
    (h : ∀ i ∈ s, Bounded_1 (b i) (f i)) : Bounded_1 (∑ i ∈ s, b i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using bounded_of_variable_or_constant
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    exact mv_polynomial_mul_bounded_add (h i (Finset.mem_insert_self i s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

private theorem bounded_sum_of_card_le_pow_two {κ : Type*} (s : Finset κ) {a c : ℕ} {f : κ → MvPolynomial ι ℤ}
    (h : ∀ i ∈ s, Bounded_1 a (f i)) (hs : s.card ≤ 2 ^ c) : Bounded_1 (a + c) (∑ i ∈ s, f i) := by
  refine ⟨(totalDegree_finsetSum _ _).trans
    (Finset.sup_le fun i hi => (h i hi).1.trans le_self_add), ?_⟩
  calc iterated_polynomial_size (∑ i ∈ s, f i) ≤ ∑ i ∈ s, iterated_polynomial_size (f i) := polynomial_size_sum_le_1 _ _
    _ ≤ s.card • 2 ^ a := Finset.sum_le_card_nsmul _ _ _ fun i hi => (h i hi).2
    _ ≤ 2 ^ (a + c) := by
      rw [smul_eq_mul, pow_add, mul_comm]
      exact Nat.mul_le_mul_left _ hs

private theorem bounded_rename_of_le {κ : Type} {a : ℕ} {P : MvPolynomial ι ℤ} {f : ι → κ}
    (hf : Function.Injective f) (hP : Bounded_1 a P) : Bounded_1 a (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans hP.1, Eq.trans_le ?_ hP.2⟩
  rw [support_rename_of_injective hf,
    Finset.sum_image fun x _ y _ h => Finsupp.mapDomain_injective hf h]
  exact Finset.sum_congr rfl fun a _ => by rw [coeff_rename_mapDomain f hf]

private theorem card_support_le_of_homogeneous {a : ℕ} {P : MvPolynomial ι ℤ} (hP : Bounded_1 a P) :
    P.support.card ≤ 2 ^ a := by
  refine le_trans ?_ hP.2
  simpa using Finset.card_nsmul_le_sum P.support (fun s => (P.coeff s).natAbs) 1
    fun s hs => Int.natAbs_pos.mpr (mem_support_iff.mp hs)

private theorem nat_abs_coeff_le_of_unit_torus_bound {a : ℕ} {P : MvPolynomial ι ℤ} (hP : Bounded_1 a P)
    {s : ι →₀ ℕ} (hs : s ∈ P.support) : (P.coeff s).natAbs ≤ 2 ^ a :=
  (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hs).trans hP.2

end Size

section h_arg_6098
variable {ι : Type}

private theorem height_polynomial_bound_mono {a b : ℕ} {q : Polynomial (MvPolynomial ι ℤ)}
    (hq : height_polynomial_bound a q) (h : a ≤ b) : height_polynomial_bound b q :=
  ⟨hq.1.trans h, fun k => effective_form_bound_mono (hq.2 k) h⟩

private theorem height_bound_const_of_bounded {a : ℕ} {P : MvPolynomial ι ℤ} (hP : Bounded_1 a P) :
    height_polynomial_bound a (Polynomial.C P) := by
  refine ⟨by rw [Polynomial.natDegree_C]; exact Nat.zero_le _, fun k => ?_⟩
  rw [Polynomial.coeff_C]
  split_ifs
  exacts [hP, bounded_zero_1 _]

private theorem height_bound_variable {a : ℕ} (h : 1 ≤ a) :
    height_polynomial_bound a (Polynomial.X : Polynomial (MvPolynomial ι ℤ)) := by
  refine ⟨by rw [Polynomial.natDegree_X]; exact h, fun k => ?_⟩
  rw [Polynomial.coeff_X]
  split_ifs
  exacts [effective_form_bound_mono bounded_of_variable_or_constant (Nat.zero_le _), bounded_zero_1 _]

private theorem hasse_derivative_height_bound {a : ℕ} {q : Polynomial (MvPolynomial ι ℤ)}
    (hq : height_polynomial_bound a q) (j : ℕ) : height_polynomial_bound (2 * a) (Polynomial.hasseDeriv j q) := by
  refine ⟨(Polynomial.natDegree_hasseDeriv_le q j).trans (by have := hq.1; omega), fun k => ?_⟩
  rw [Polynomial.hasseDeriv_coeff]
  by_cases hk : k + j ≤ q.natDegree
  · rw [← map_natCast (C : ℤ →+* MvPolynomial ι ℤ), two_mul]
    refine mv_polynomial_mul_bounded_add (bounded_int_const ?_) (hq.2 _)
    simpa using (Nat.choose_le_two_pow _ _).trans
      (Nat.pow_le_pow_right (by norm_num) (hk.trans hq.1))
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
    exact bounded_zero_1 _

private theorem coeff_eval_scaled_variables_1 {R : Type} [CommRing R] {N : ℕ} (τ : MvPolynomial (Fin N) ℤ)
    (c : Fin N → R) (k : ℕ) :
    (aeval (fun j => Polynomial.C (c j) * Polynomial.X) τ).coeff k =
      ∑ s ∈ τ.support with k = ∑ j, s j, (τ.coeff s : R) * ∏ j, c j ^ s j := by
  rw [aeval_def, eval₂_eq', Polynomial.finsetSum_coeff, Finset.sum_filter]
  refine Finset.sum_congr rfl fun s _ => ?_
  have h : algebraMap ℤ (Polynomial R) (τ.coeff s) *
      ∏ j, (Polynomial.C (c j) * Polynomial.X) ^ s j =
      Polynomial.C ((τ.coeff s : R) * ∏ j, c j ^ s j) * Polynomial.X ^ ∑ j, s j := by
    simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, map_mul, map_prod,
      map_pow, map_intCast, eq_intCast, mul_assoc]
  rw [h, Polynomial.coeff_C_mul_X_pow]

private theorem sum_exponents_le_total_degree_1 {N : ℕ} {τ : MvPolynomial (Fin N) ℤ} {s : Fin N →₀ ℕ}
    (hs : s ∈ τ.support) : ∑ j, s j ≤ τ.totalDegree := by
  rw [← Finsupp.sum_fintype s (fun _ e => e) fun _ => rfl]
  exact le_totalDegree hs

private theorem nat_degree_linear_substitution_le {R : Type} [CommRing R] {N : ℕ}
    (τ : MvPolynomial (Fin N) ℤ) (c : Fin N → R) :
    (aeval (fun j => Polynomial.C (c j) * Polynomial.X) τ).natDegree ≤ τ.totalDegree := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
  rw [coeff_eval_scaled_variables_1]
  refine Finset.sum_eq_zero fun s hs => ?_
  rw [Finset.mem_filter] at hs
  have := sum_exponents_le_total_degree_1 hs.1
  omega

private theorem bound_of_linear_polynomial_substitution {N g b e : ℕ} {τ : MvPolynomial (Fin N) ℤ}
    {c : Fin N → MvPolynomial ι ℤ} {w : MvPolynomial ι ℤ} {q : Polynomial (MvPolynomial ι ℤ)}
    (hq : q = aeval (fun j => Polynomial.C (c j) * Polynomial.X) τ) (hτ : Bounded_1 g τ)
    (hc : ∀ j, Bounded_1 b (c j)) (hw : Bounded_1 e w) :
    Bounded_1 (g + g * b + g + g * e + g)
      (∑ k ∈ Finset.range (q.natDegree + 1), q.coeff k * w ^ (q.natDegree - k)) := by
  have hm : q.natDegree ≤ g := hq ▸ (nat_degree_linear_substitution_le τ c).trans hτ.1
  have hcoeff : ∀ k,
      q.coeff k = ∑ s ∈ τ.support with k = ∑ j, s j, (τ.coeff s : _) * ∏ j, c j ^ s j :=
    fun k => by subst hq; exact coeff_eval_scaled_variables_1 τ c k
  refine bounded_sum_of_card_le_pow_two _ (fun k _ => mv_polynomial_mul_bounded_add ?_ (effective_form_bound_mono (bounded_pow_1 hw _)
    (Nat.mul_le_mul_right _ (by omega)))) ((Finset.card_range _).trans_le
      ((Nat.add_le_add_right hm 1).trans (Nat.succ_le_of_lt Nat.lt_two_pow_self)))
  rw [hcoeff]
  refine bounded_sum_of_card_le_pow_two _ (fun s hs => ?_)
    ((Finset.card_filter_le _ _).trans (card_support_le_of_homogeneous hτ))
  have hs' := (Finset.mem_filter.mp hs).1
  rw [← map_intCast (C : ℤ →+* MvPolynomial ι ℤ)]
  refine mv_polynomial_mul_bounded_add (bounded_int_const (nat_abs_coeff_le_of_unit_torus_bound hτ hs')) (effective_form_bound_mono
    (bounded_finset_prod _ fun j _ => bounded_pow_1 (hc j) (s j)) ?_)
  rw [← Finset.sum_mul]
  exact Nat.mul_le_mul_right _ ((sum_exponents_le_total_degree_1 hs').trans hτ.1)

end h_arg_6098

section Cover
variable {γ σ ν ζ φ : Type}

private theorem nested_sum_map_some_injective :
    Function.Injective (Sum.map id (Sum.map id some) : γ ⊕ (σ ⊕ ν) → γ ⊕ (σ ⊕ Option ν)) :=
  Function.injective_id.sumMap (Function.injective_id.sumMap (Option.some_injective _))

private theorem bounded_reindex {a : ℕ} {P : MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ} (hP : Bounded_1 a P) :
    Bounded_1 a (PolynomialAlgebra_2.extend_variables γ σ ν P) :=
  bounded_rename_of_le nested_sum_map_some_injective hP

private theorem bounded_adjoin_variable_1 {a : ℕ} {q : Polynomial (MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ)}
    (hq : height_polynomial_bound a q) : Bounded_1 (3 * a) (PolynomialAlgebra_2.flatten_polynomial q) := by
  rw [PolynomialAlgebra_2.flatten_polynomial, q.as_sum_range' (a + 1)
      (by have := hq.1; omega), Polynomial.eval₂_finsetSum]
  refine effective_form_bound_mono (bounded_sum_of_card_le_pow_two _ (a := 2 * a) (c := a) (fun k hk => ?_)
    ((Finset.card_range _).trans_le (Nat.succ_le_of_lt Nat.lt_two_pow_self))) (by omega)
  rw [Polynomial.eval₂_monomial]
  have := Finset.mem_range.mp hk
  exact effective_form_bound_mono (mv_polynomial_mul_bounded_add (bounded_reindex (hq.2 k)) (bounded_pow_1 (degree_coeff_bound_variable _) k)) (by omega)

variable [Fintype φ] [DecidableEq φ]

private theorem polynomial_algebra_complexity_bound (𝒜 : ParametricPolynomialData γ (σ ⊕ ν) ζ φ) (M : ℕ)
    (τ : MvPolynomial (Fin 𝒜.W.natDegree) ℤ) {g : ℕ} (hg : M + card φ ≤ g)
    (h𝒜 : ArithmeticPolynomials.parametric_polynomial_condition g 𝒜) (hτ : Bounded_1 g τ) :
        ArithmeticPolynomials.parametric_polynomial_condition (40 * (g + 1) ^ 3)
            (PolynomialAlgebra_2.grid_parametric_polynomial_data 𝒜 M τ) := by
  obtain ⟨hD, hW, hz, hβ⟩ := h𝒜
  have hN : 𝒜.W.natDegree ≤ g := hW.1
  have hg2 := Nat.zero_le (g ^ 2)
  have hg3 := Nat.zero_le (g ^ 3)
  have hH : ∀ q : Polynomial (MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ), height_polynomial_bound g q →
      ∀ j, Bounded_1 (6 * g) (PolynomialAlgebra_2.flatten_polynomial (Polynomial.hasseDeriv j q)) :=
    fun q hq j => effective_form_bound_mono (bounded_adjoin_variable_1 (hasse_derivative_height_bound hq j)) (by omega)
  have hd : Bounded_1 (6 * g) (PolynomialAlgebra_2.auxiliary_relation 𝒜) := by
    rw [PolynomialAlgebra_2.auxiliary_relation, ← Polynomial.hasseDeriv_one]
    exact hH _ hW 1
  have h_loc_3366 : Bounded_1 (6 * g) (PolynomialAlgebra_2.flatten_polynomial 𝒜.W) := effective_form_bound_mono (bounded_adjoin_variable_1 hW)
      (by omega)
  have ten_101 : ∀ {P : MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ} {k : ℕ}, Bounded_1 (6 * g) P → k ≤ g →
      Bounded_1 (6 * g * g) (P ^ k) := fun hP hk =>
    effective_form_bound_mono (bounded_pow_1 hP _) (by nlinarith [Nat.mul_le_mul_right (6 * g) hk])
  have hnum : ∀ j, Bounded_1 (6 * g + 6 * g * g) (PolynomialAlgebra_2.extended_coefficient_1 𝒜 j) := fun j => by
    have h1 : Bounded_1 0 ((-1 : MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ) ^ (𝒜.W.natDegree - j)) :=
      effective_form_bound_mono (bounded_pow_1 (bounded_neg bounded_of_variable_or_constant) _) (by simp)
    unfold PolynomialAlgebra_2.extended_coefficient_1
    exact effective_form_bound_mono (mv_polynomial_mul_bounded_add (mv_polynomial_mul_bounded_add h1 (hH _ hW _)) (ten_101 h_loc_3366 (by omega)))
      (by nlinarith)
  have hc : ∀ j : Fin 𝒜.W.natDegree,
      Bounded_1 (12 * g * (g + 1)) (PolynomialAlgebra_2.extended_coefficient_1 𝒜 j * PolynomialAlgebra_2.auxiliary_relation 𝒜 ^ (j
          : ℕ)) := fun j =>
    effective_form_bound_mono (mv_polynomial_mul_bounded_add (hnum j) (ten_101 hd (by have := j.isLt; omega))) (by nlinarith)
  have hw : Bounded_1 (6 * g * g) (PolynomialAlgebra_2.auxiliary_relation 𝒜 ^ 𝒜.W.natDegree) := ten_101 hd hN
  have h_loc_6126 : Bounded_1 (18 * (g + 1) ^ 3) (PolynomialAlgebra_2.extended_polynomial 𝒜 τ) := by
    rw [PolynomialAlgebra_2.extended_polynomial]
    exact effective_form_bound_mono (bound_of_linear_polynomial_substitution rfl hτ hc hw) (by nlinarith)
  have hm : (PolynomialAlgebra_2.universal_parameter_polynomial_1 𝒜 τ).natDegree ≤ g :=
    (nat_degree_linear_substitution_le τ
        fun j => PolynomialAlgebra_2.extended_coefficient_1 𝒜 j * PolynomialAlgebra_2.auxiliary_relation 𝒜 ^ (j : ℕ)).trans hτ.1
  have height_bound_prod : ∀ s : Finset φ, Bounded_1 (6 * g * g) (∏ f ∈ s, PolynomialAlgebra_2.flatten_polynomial (𝒜.β f)) :=
      fun s => by
    refine effective_form_bound_mono (bounded_finset_prod s fun f _ => bounded_adjoin_variable_1 (hβ f)) ?_
    have : s.card ≤ g := (Finset.card_le_univ s).trans (by omega)
    rw [Finset.sum_const, smul_eq_mul]
    nlinarith [Nat.mul_le_mul_right (3 * g) this]
  have h_le_4699 : Bounded_1 (6 * g * g) (PolynomialAlgebra_2.extended_variable_polynomial_2 𝒜) := height_bound_prod _
  have hK : PolynomialAlgebra_2.polynomial_degree_cutoff_3 𝒜 M ≤ 2 * g + 1 :=
      by unfold PolynomialAlgebra_2.polynomial_degree_cutoff_3; omega
  have h_loc_1026 : ∀ k ≤ PolynomialAlgebra_2.polynomial_degree_cutoff_3 𝒜 M, Bounded_1 (6 * g * (2 * g + 1))
      (PolynomialAlgebra_2.auxiliary_relation 𝒜 ^ k) := fun k hk =>
    effective_form_bound_mono (bounded_pow_1 hd k) (by nlinarith [Nat.mul_le_mul_right (6 * g) (hk.trans hK)])
  have h_loc_20039 : Bounded_1 g (PolynomialAlgebra_2.extend_variables γ σ ν 𝒜.D) := bounded_reindex hD
  refine ⟨?_, height_bound_variable (by nlinarith), fun f w => height_bound_const_of_bounded ?_, fun f => height_bound_const_of_bounded ?_⟩
  · exact effective_form_bound_mono (mv_polynomial_mul_bounded_add (mv_polynomial_mul_bounded_add (mv_polynomial_mul_bounded_add h_loc_20039 (h_loc_1026 _ le_rfl)) h_le_4699) h_loc_6126)
      (by nlinarith)
  · rcases w with j | ⟨_ | i, j⟩ | ⟨⟩ <;> simp only [PolynomialAlgebra_2.grid_substitution]
    · exact effective_form_bound_mono (mv_polynomial_mul_bounded_add (mv_polynomial_mul_bounded_add (mv_polynomial_mul_bounded_add (mv_polynomial_mul_bounded_add h_loc_20039
        (h_loc_1026 _ (Nat.sub_le _ _))) h_le_4699) h_loc_6126) (hnum j)) (by nlinarith)
    · exact effective_form_bound_mono (mv_polynomial_mul_bounded_add (mv_polynomial_mul_bounded_add (mv_polynomial_mul_bounded_add (mv_polynomial_mul_bounded_add (mv_polynomial_mul_bounded_add h_loc_20039
        (h_loc_1026 _ (Nat.sub_le _ _))) (height_bound_prod _)) h_loc_6126) (hH _ (hβ f) j))
        (ten_101 (bounded_neg h_loc_3366) (by have := j.isLt; omega))) (by nlinarith)
    · exact effective_form_bound_mono (mv_polynomial_mul_bounded_add (mv_polynomial_mul_bounded_add (mv_polynomial_mul_bounded_add (mv_polynomial_mul_bounded_add
        (h_loc_1026 _ (Nat.sub_le _ _)) h_le_4699) h_loc_6126) (hH _ (hz f i) j))
        (ten_101 (bounded_neg h_loc_3366) (by have := j.isLt; omega))) (by nlinarith)
    · exact effective_form_bound_mono (mv_polynomial_mul_bounded_add (mv_polynomial_mul_bounded_add (mv_polynomial_mul_bounded_add h_loc_20039 (h_loc_1026 _ le_rfl)) h_le_4699)
        (bounded_pow_1 hw _)) (by nlinarith [Nat.mul_le_mul_right (6 * g * g) hm])
  · exact effective_form_bound_mono (mv_polynomial_mul_bounded_add (mv_polynomial_mul_bounded_add (mv_polynomial_mul_bounded_add (h_loc_1026 _ le_rfl) h_le_4699) h_loc_6126)
      (bounded_adjoin_variable_1 (hβ f))) (by nlinarith)

end Cover

private theorem cubic_le_siegel_step {a : ℕ} {G G' : ℕ → ℕ} (h : SiegelGeneratorStep a G G') (g : ℕ) :
    40 * (g + 1) ^ 3 ≤ G' g := by
  have local_valuation_transfer_of_variable_family : id ≤ G := fun b =>
    calc b ≤ a + b + 2 := by omega
      _ ≤ (a + b + 2) ^ (a + 10) ^ 2 := Nat.le_self_pow (by positivity) _
      _ ≤ G b := h.1.2 b
  have h_loc_102 : G g ≤ G^[9] g := by
    rw [Function.iterate_succ_apply]
    exact Function.id_le_iterate_of_id_le local_valuation_transfer_of_variable_family 8 (G g)
  have hk : 9 ≤ (a + 10) ^ 2 := (Nat.pow_le_pow_left (show 3 ≤ a + 10 by omega) 2).trans' le_rfl
  calc 40 * (g + 1) ^ 3 ≤ 2 ^ 6 * (g + 2) ^ 3 := by gcongr <;> omega
    _ ≤ (g + 2) ^ 6 * (g + 2) ^ 3 := by gcongr; omega
    _ = (g + 2) ^ 9 := by ring
    _ ≤ (a + g + 2) ^ 9 := by gcongr; omega
    _ ≤ (a + g + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) hk
    _ ≤ G g := h.1.2 g
    _ ≤ G^[9] g := h_loc_102
    _ ≤ G' g := h.2 g

theorem IntegralMatrixEstimates.base_of_valuation_conditions : IntegralMatrixWitness ArithmeticPolynomials.bounded_invariant_family_reduction := by
  intro a G G' hG γ σ ν ζ φ _ _ 𝒜 M g τ hg h𝒜 hτ
  classical
  obtain ⟨hD, hW, hz, hβ⟩ := polynomial_algebra_complexity_bound 𝒜 M τ (by omega) h𝒜 hτ
  have hE := cubic_le_siegel_step hG g
  exact ⟨PolynomialAlgebra_2.grid_parametric_polynomial_data 𝒜 M τ, ⟨effective_form_bound_mono hD hE, height_polynomial_bound_mono hW hE,
    fun f i => height_polynomial_bound_mono (hz f i) hE, fun f => height_polynomial_bound_mono (hβ f) hE⟩,
    PolynomialAlgebra_2.trivial_specialization 𝒜 M τ⟩

end ExplicitBounds_1.NumberFieldPolynomials_7.FiltrationBreakpoints
