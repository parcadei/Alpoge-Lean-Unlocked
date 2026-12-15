import P.Kappa26_M78830
section

noncomputable section
namespace ExplicitBounds_1.EffectiveSubspace_1.NumberFieldCoordinates
open w_arith
open _root_.NumberField w_arith MvPolynomial

variable {F : Type} [Field F] [NumberField F]

theorem house_nonneg_2 (x : 𝓞 F) : 0 ≤ house (x : F) := by
  unfold house
  exact norm_nonneg _

theorem house_coe_zero : house ((0 : 𝓞 F) : F) = 0 := by
  rw [show ((0 : 𝓞 F) : F) = 0 from map_zero (algebraMap (𝓞 F) F)]
  unfold house
  simp

theorem house_integer_one_le : house ((1 : 𝓞 F) : F) ≤ 1 := by
  rw [show ((1 : 𝓞 F) : F) = 1 from map_one (algebraMap (𝓞 F) F)]
  unfold house
  rw [map_one]
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 (fun i => ?_)
  simp

theorem house_add_le_1 (x y : 𝓞 F) : house ((x + y : 𝓞 F) : F) ≤ house (x : F) + house (y :
    F) := by
  rw [show ((x + y : 𝓞 F) : F) = (x : F) + (y : F) from map_add (algebraMap (𝓞 F) F) x y]
  unfold house
  rw [map_add]
  exact norm_add_le _ _

theorem house_integer_mul_le (x y : 𝓞 F) : house ((x * y : 𝓞 F) : F) ≤ house (x : F) * house (y :
    F) := by
  rw [show ((x * y : 𝓞 F) : F) = (x : F) * (y : F) from map_mul (algebraMap (𝓞 F) F) x y]
  unfold house
  rw [map_mul]
  exact norm_mul_le _ _

theorem house_neg_1 (x : 𝓞 F) : house ((-x : 𝓞 F) : F) = house (x : F) := by
  rw [show ((-x : 𝓞 F) : F) = -(x : F) from map_neg (algebraMap (𝓞 F) F) x]
  unfold house
  rw [map_neg, norm_neg]

theorem house_int_cast_le_1 (M : ℤ) : house (((M : 𝓞 F) : F)) ≤ |(M : ℝ)| := by
  rw [show (((M : 𝓞 F)) : F) = (M : F) from map_intCast (algebraMap (𝓞 F) F) M]
  unfold house
  refine (pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 fun φ => ?_
  simp [NumberField.canonicalEmbedding.apply_at]

theorem house_nat_cast_le_1 (n : ℕ) : house (((n : 𝓞 F) : F)) ≤ n := by
  have h := house_int_cast_le_1 (F := F) (n : ℤ)
  rw [Int.cast_natCast] at h
  simpa using h

section Poly
variable {σ : Type}

def integral_polynomial_height (p : MvPolynomial σ (𝓞 F)) : ℝ :=
  ∑ m ∈ p.support, house ((p.coeff m : 𝓞 F) : F)

theorem integral_polynomial_height_nonneg (p : MvPolynomial σ (𝓞 F)) : 0 ≤ integral_polynomial_height p :=
  Finset.sum_nonneg fun _ _ => house_nonneg_2 _

theorem integral_height_eq_sum_of_support_subset (p : MvPolynomial σ (𝓞 F)) {s : Finset (σ →₀ ℕ)} (hs : p.support ⊆
    s) :
    integral_polynomial_height p = ∑ m ∈ s, house ((p.coeff m : 𝓞 F) : F) := by
  unfold integral_polynomial_height
  refine Finset.sum_subset hs (fun m _ hm => ?_)
  rw [MvPolynomial.mem_support_iff, not_not] at hm
  rw [hm, house_coe_zero]

theorem house_coeff_le_height_2 (p : MvPolynomial σ (𝓞 F)) (m : σ →₀ ℕ) :
    house ((p.coeff m : 𝓞 F) : F) ≤ integral_polynomial_height p := by
  by_cases hm : m ∈ p.support
  · exact Finset.single_le_sum (f := fun m => house ((p.coeff m : 𝓞 F) : F))
      (fun _ _ => house_nonneg_2 _) hm
  · rw [MvPolynomial.mem_support_iff, not_not] at hm
    rw [hm, house_coe_zero]
    exact integral_polynomial_height_nonneg p

theorem integral_polynomial_height_zero_1 : integral_polynomial_height (0 : MvPolynomial σ (𝓞 F)) = 0 := by
  simp [integral_polynomial_height]

theorem integral_polynomial_height_monomial (m : σ →₀ ℕ) (c : 𝓞 F) : integral_polynomial_height (MvPolynomial.monomial m
    c) = house (c : F) := by
  classical
  rw [integral_height_eq_sum_of_support_subset _ MvPolynomial.support_monomial_subset, Finset.sum_singleton,
    MvPolynomial.coeff_monomial, if_pos rfl]

theorem height_const_eq_house (c : 𝓞 F) : integral_polynomial_height (C c : MvPolynomial σ (𝓞 F)) = house (c : F) := by
  rw [MvPolynomial.C_apply, integral_polynomial_height_monomial]

theorem integral_height_one_le : integral_polynomial_height (1 : MvPolynomial σ (𝓞 F)) ≤ 1 := by
  rw [← MvPolynomial.C_1, height_const_eq_house]
  exact house_integer_one_le

theorem variable_size_le_one_1 (v : σ) : integral_polynomial_height (X v : MvPolynomial σ (𝓞 F)) ≤ 1 := by
  rw [MvPolynomial.X, integral_polynomial_height_monomial]
  exact house_integer_one_le

theorem integral_height_add_le (p q : MvPolynomial σ (𝓞 F)) : integral_polynomial_height (p +
    q) ≤ integral_polynomial_height p + integral_polynomial_height q := by
  classical
  rw [integral_height_eq_sum_of_support_subset (p + q) MvPolynomial.support_add,
    integral_height_eq_sum_of_support_subset p Finset.subset_union_left, integral_height_eq_sum_of_support_subset q
        Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ => by rw [MvPolynomial.coeff_add]; exact house_add_le_1 _ _

theorem integral_height_neg (p : MvPolynomial σ (𝓞 F)) : integral_polynomial_height (-p) = integral_polynomial_height p := by
  unfold integral_polynomial_height
  rw [MvPolynomial.support_neg]
  exact Finset.sum_congr rfl fun m _ => by rw [MvPolynomial.coeff_neg, house_neg_1]

theorem integral_height_sub_le (p q : MvPolynomial σ (𝓞 F)) : integral_polynomial_height (p -
    q) ≤ integral_polynomial_height p + integral_polynomial_height q := by
  rw [sub_eq_add_neg, ← integral_height_neg q]
  exact integral_height_add_le _ _

theorem integral_polynomial_height_sum_le {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ (𝓞 F)) :
    integral_polynomial_height (∑ i ∈ s, f i) ≤ ∑ i ∈ s, integral_polynomial_height (f i) :=
  Finset.le_sum_of_subadditive integral_polynomial_height integral_polynomial_height_zero_1.le integral_height_add_le s f

theorem integral_height_mul_le (p q : MvPolynomial σ (𝓞 F)) : integral_polynomial_height (p *
    q) ≤ integral_polynomial_height p * integral_polynomial_height q := by
  have e : p * q = ∑ a ∈ p.support, ∑ b ∈ q.support,
      MvPolynomial.monomial (a + b) (p.coeff a * q.coeff b) := by
    conv_lhs => rw [p.as_sum, q.as_sum]
    rw [Finset.sum_mul_sum]
    simp only [MvPolynomial.monomial_mul]
  rw [e]
  calc integral_polynomial_height (∑ a ∈ p.support, ∑ b ∈ q.support, MvPolynomial.monomial (a + b) (p.coeff a *
         q.coeff b))
      ≤ ∑ a ∈ p.support, integral_polynomial_height (∑ b ∈ q.support, MvPolynomial.monomial (a + b) (p.coeff a *
          q.coeff b)) :=
        integral_polynomial_height_sum_le _ _
    _ ≤ ∑ a ∈ p.support, ∑ b ∈ q.support, house ((p.coeff a : 𝓞 F) : F) * house ((q.coeff b : 𝓞 F)
        : F) := by
        refine Finset.sum_le_sum fun a _ => (integral_polynomial_height_sum_le _ _).trans (Finset.sum_le_sum fun
            b _ => ?_)
        rw [integral_polynomial_height_monomial]
        exact house_integer_mul_le _ _
    _ = integral_polynomial_height p * integral_polynomial_height q := by
        unfold integral_polynomial_height
        rw [Finset.sum_mul_sum]

theorem integral_height_prod_le {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ (𝓞 F)) :
    integral_polynomial_height (∏ i ∈ s, f i) ≤ ∏ i ∈ s, integral_polynomial_height (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using integral_height_one_le
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (integral_height_mul_le _ _).trans (mul_le_mul_of_nonneg_left ih (integral_polynomial_height_nonneg _))

theorem integral_height_pow_le (p : MvPolynomial σ (𝓞 F)) (n : ℕ) : integral_polynomial_height (p ^
    n) ≤ integral_polynomial_height p ^ n := by
  induction n with
  | zero => simpa using integral_height_one_le
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (integral_height_mul_le _ _).trans (mul_le_mul_of_nonneg_right ih (integral_polynomial_height_nonneg _))

theorem integral_height_unit_smul_le (u : ℤˣ) (p : MvPolynomial σ (𝓞 F)) : integral_polynomial_height (u •
    p) ≤ integral_polynomial_height p := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · exact le_of_eq (by rw [one_smul])
  · exact le_of_eq (by rw [Units.neg_smul, one_smul, integral_height_neg])

theorem det_height_le_factorial_mul_pow_1 {n : Type} [Fintype n] [DecidableEq n]
    (M : Matrix n n (MvPolynomial σ (𝓞 F))) {B : ℝ} (hB : ∀ i j, integral_polynomial_height (M i j) ≤ B) :
    integral_polynomial_height M.det ≤ (Fintype.card n).factorial * B ^ Fintype.card n := by
  rw [Matrix.det_apply]
  calc integral_polynomial_height (∑ σ : Equiv.Perm n, Equiv.Perm.sign σ • ∏ i, M (σ i) i)
      ≤ ∑ σ : Equiv.Perm n, integral_polynomial_height (Equiv.Perm.sign σ • ∏ i, M (σ i) i) := integral_polynomial_height_sum_le _ _
    _ ≤ ∑ _σ : Equiv.Perm n, B ^ Fintype.card n := by
        refine Finset.sum_le_sum fun σ _ => (integral_height_unit_smul_le _ _).trans ?_
        refine (integral_height_prod_le _ _).trans ?_
        rw [← Finset.card_univ, ← Finset.prod_const]
        exact Finset.prod_le_prod₀ (fun i _ => integral_polynomial_height_nonneg _) (fun i _ => hB _ _)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, nsmul_eq_mul]

end Poly

theorem house_det_le {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n (𝓞 F)) {B : ℝ}
    (hB : ∀ i j, house ((A i j : 𝓞 F) : F) ≤ B) :
    house ((A.det : 𝓞 F) : F) ≤ (Fintype.card n).factorial * B ^ Fintype.card n := by
  have h := det_height_le_factorial_mul_pow_1 (σ := Empty) ((MvPolynomial.C : 𝓞 F →+* MvPolynomial Empty (𝓞
      F)).mapMatrix A)
    (B := B) (fun i j => by
        rw [RingHom.mapMatrix_apply, Matrix.map_apply, height_const_eq_house]; exact hB i j)
  rwa [← RingHom.map_det, height_const_eq_house] at h

theorem integer_invariant_nonneg (x : 𝓞 F) : 0 ≤ translated_modular_norm.lie_hom_of_commutator x := Real.log_nonneg (le_max_left _ _)

theorem max_one_house_eq_exp_1 (x : 𝓞 F) : max 1 (house (x : F)) = Real.exp (translated_modular_norm.lie_hom_of_commutator x) :=
  (Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))).symm

theorem house_le_exp_height (x : 𝓞 F) : house (x : F) ≤ Real.exp (translated_modular_norm.lie_hom_of_commutator x) :=
  (max_one_house_eq_exp_1 x) ▸ le_max_right _ _

theorem generator_bound_of_house_le (x : 𝓞 F) {L : ℝ} (hL : 0 ≤ L) (h : house (x : F) ≤ Real.exp
    L) : translated_modular_norm.lie_hom_of_commutator x ≤ L := by
  unfold translated_modular_norm.lie_hom_of_commutator
  rw [← Real.log_exp L]
  exact Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _))
    (max_le (Real.one_le_exp hL) h)

theorem lie_hom_map_zero : translated_modular_norm.lie_hom_of_commutator (0 : 𝓞 F) = 0 := by
  unfold translated_modular_norm.lie_hom_of_commutator
  rw [house_coe_zero, max_eq_left zero_le_one, Real.log_one]

theorem modular_size_mul_le (x y : 𝓞 F) : translated_modular_norm.lie_hom_of_commutator (x * y) ≤ translated_modular_norm.lie_hom_of_commutator x + translated_modular_norm.lie_hom_of_commutator y := by
  refine generator_bound_of_house_le _ (add_nonneg (integer_invariant_nonneg x) (integer_invariant_nonneg y)) ?_
  rw [Real.exp_add]
  exact (house_integer_mul_le x y).trans (mul_le_mul (house_le_exp_height x) (house_le_exp_height y)
    (house_nonneg_2 y) (Real.exp_pos _).le)

theorem height_pow_le_mul (x : 𝓞 F) (n : ℕ) : translated_modular_norm.lie_hom_of_commutator (x ^ n) ≤ n * translated_modular_norm.lie_hom_of_commutator x := by
  induction n with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul]
    exact generator_bound_of_house_le _ le_rfl (by rw [Real.exp_zero]; exact house_integer_one_le)
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact (modular_size_mul_le _ _).trans (by linarith)

theorem lie_hom_sum {ι : Type} (s : Finset ι) (f : ι → 𝓞 F) : translated_modular_norm.lie_hom_of_commutator (∏ i ∈ s, f
    i) ≤ ∑ i ∈ s, translated_modular_norm.lie_hom_of_commutator (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty]
    exact generator_bound_of_house_le _ le_rfl (by rw [Real.exp_zero]; exact house_integer_one_le)
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (modular_size_mul_le _ _).trans (by linarith)

theorem arithmetic_product_nonneg (M : ℤ) : 0 ≤ w_arith.derivation_finset_prod M := Real.log_nonneg (le_max_left _ _)

theorem max_one_abs_int_eq_exp (M : ℤ) : max 1 |(M : ℝ)| = Real.exp (w_arith.derivation_finset_prod M) :=
  (Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))).symm

theorem log_abs_int_le (M : ℤ) : Real.log |(M : ℝ)| ≤ w_arith.derivation_finset_prod M := by
  rcases eq_or_ne M 0 with rfl | hM
  · simpa using arithmetic_product_nonneg 0
  · exact Real.log_le_log (abs_pos.2 (by exact_mod_cast hM)) (le_max_right _ _)

theorem integer_height_mul_le (M M' : ℤ) : w_arith.derivation_finset_prod (M * M') ≤ w_arith.derivation_finset_prod M + w_arith.derivation_finset_prod M' := by
  unfold w_arith.derivation_finset_prod
  rw [← Real.log_mul (lt_of_lt_of_le one_pos (le_max_left _ _)).ne'
    (lt_of_lt_of_le one_pos (le_max_left _ _)).ne']
  refine Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) (max_le ?_ ?_)
  · exact one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _)
  · rw [Int.cast_mul, abs_mul]
    exact mul_le_mul (le_max_right _ _) (le_max_right _ _) (abs_nonneg _)
      (le_trans zero_le_one (le_max_left _ _))

theorem product_complexity_le_sum {ι : Type} (s : Finset ι) (f : ι → ℤ) : w_arith.derivation_finset_prod (∏ i ∈ s, f
    i) ≤ ∑ i ∈ s, w_arith.derivation_finset_prod (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [w_arith.derivation_finset_prod]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (integer_height_mul_le _ _).trans (by linarith)

theorem house_int_le_exp (M : ℤ) : house (((M : 𝓞 F) : F)) ≤ Real.exp (w_arith.derivation_finset_prod M) :=
  (house_int_cast_le_1 M).trans ((le_max_right _ _).trans (max_one_abs_int_eq_exp M).le)

end ExplicitBounds_1.EffectiveSubspace_1.NumberFieldCoordinates
