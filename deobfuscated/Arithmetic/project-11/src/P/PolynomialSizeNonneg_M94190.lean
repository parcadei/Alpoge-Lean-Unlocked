import Mathlib

noncomputable section

namespace ExplicitBounds_1

open NumberField

section
variable {F : Type} [Field F] [NumberField F]

private theorem arithmetic_point_neg (x : F) : house (-x) = house x := by
  simp only [house, map_neg, norm_neg]

theorem house_nonneg_2 (x : 𝓞 F) : 0 ≤ house (x : F) :=
  house_nonneg _

theorem house_add_le_1 (x y : 𝓞 F) :
    house ((x + y : 𝓞 F) : F) ≤ house (x : F) + house (y : F) := by
  push_cast
  exact house_add_le _ _

theorem house_integer_mul_le (x y : 𝓞 F) :
    house ((x * y : 𝓞 F) : F) ≤ house (x : F) * house (y : F) := by
  push_cast
  exact house_mul_le _ _

theorem house_neg_1 (x : 𝓞 F) : house ((-x : 𝓞 F) : F) = house (x : F) := by
  push_cast
  exact arithmetic_point_neg _

theorem house_zero : house (0 : F) = 0 := by
  simp [house]

theorem house_one : house (1 : F) = 1 := by
  simpa using house_intCast (K := F) 1

end

section

theorem house_sub_le_2 {F : Type} [Field F] [NumberField F] (u v : F) :
    house (u - v) ≤ house u + house v := by
  simpa only [sub_eq_add_neg, arithmetic_point_neg] using house_add_le u (-v)

theorem house_sum_le_card_mul {F : Type} [Field F] [NumberField F] {ι : Type} (s : Finset ι)
    (f : ι → 𝓞 F) {B : ℝ} (h : ∀ i ∈ s, house ((f i : 𝓞 F) : F) ≤ B) :
    house (((∑ i ∈ s, f i : 𝓞 F)) : F) ≤ s.card * B := by
  push_cast
  refine (house_sum_le_sum_house _ _).trans ?_
  simpa using Finset.sum_le_card_nsmul s _ B h

end

section
variable {F : Type} [Field F] [NumberField F]

theorem house_nat_cast_1 (n : ℕ) : house (n : F) = n := by
  simpa using house_intCast (K := F) n

theorem log_max_house_eq_zero {x : F} (h : house x ≤ 1) : Real.log (max 1 (house x)) = 0 := by
  rw [max_eq_left h, Real.log_one]

theorem le_exp_of_log_max_le {x L : ℝ} (h : Real.log (max 1 x) ≤ L) : x ≤ Real.exp L :=
  (le_max_right 1 x).trans ((Real.log_le_iff_le_exp (by positivity)).1 h)

theorem log_max_house_le {x : F} {B : ℝ} (hB : 0 ≤ B) (h : house x ≤ Real.exp B) :
    Real.log (max 1 (house x)) ≤ B :=
  (Real.log_le_iff_le_exp (by positivity)).2 (max_le (Real.one_le_exp hB) h)

theorem log_house_mul_le (x y : F) :
    Real.log (max 1 (house (x * y))) ≤ Real.log (max 1 (house x)) + Real.log (max 1 (house y)) := by
  rw [← Real.log_mul (by positivity) (by positivity)]
  refine Real.log_le_log (by positivity) (max_le ?_ ?_)
  · exact one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _)
  · exact (house_mul_le x y).trans
      (mul_le_mul (le_max_right _ _) (le_max_right _ _) (house_nonneg _) (by positivity))

theorem log_house_sum_le {ι : Type} (s : Finset ι) (f : ι → F) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ i ∈ s, Real.log (max 1 (house (f i))) ≤ b) :
    Real.log (max 1 (house (∑ i ∈ s, f i))) ≤ b + s.card := by
  refine (Real.log_le_iff_le_exp (by positivity)).2 (max_le (Real.one_le_exp (by positivity)) ?_)
  calc house (∑ i ∈ s, f i) ≤ s.card * Real.exp b := by
        refine (house_sum_le_sum_house s f).trans ?_
        simpa using Finset.sum_le_card_nsmul s _ _ fun i hi ↦ le_exp_of_log_max_le (h i hi)
    _ ≤ Real.exp s.card * Real.exp b := by
        gcongr
        linarith [Real.add_one_le_exp (s.card : ℝ)]
    _ = Real.exp (b + s.card) := by rw [← Real.exp_add, add_comm]

theorem log_house_add_le {x y : F} {b : ℝ} (hb : 0 ≤ b) (hx : Real.log (max 1 (house x)) ≤ b)
    (hy : Real.log (max 1 (house y)) ≤ b) : Real.log (max 1 (house (x + y))) ≤ b + 2 := by
  simpa [Fin.sum_univ_two] using
    log_house_sum_le Finset.univ ![x, y] hb (by simp [Fin.forall_fin_two, hx, hy])

theorem log_house_nat_cast_le (n : ℕ) : Real.log (max 1 (house (n : F))) ≤ n := by
  rw [house_nat_cast_1, Real.log_le_iff_le_exp (by positivity)]
  exact max_le (Real.one_le_exp n.cast_nonneg) (by linarith [Real.add_one_le_exp (n : ℝ)])

theorem log_max_one_house_zero : Real.log (max 1 (house ((0 : 𝓞 F) : F))) = 0 := by
  simp [house_zero]

theorem log_house_nat_succ_le (n : ℕ) :
    Real.log (max 1 (house (((n : 𝓞 F) + 1 : 𝓞 F) : F))) ≤ n + 1 := by
  simpa using log_house_nat_cast_le (F := F) (n + 1)

def bivariate_polynomial_height (p : MvPolynomial (Fin 2) (𝓞 F)) : ℝ :=
  ∑ m ∈ p.support, house ((p.coeff m : 𝓞 F) : F)

theorem bivariate_polynomial_height_nonneg (p : MvPolynomial (Fin 2) (𝓞 F)) : 0 ≤ bivariate_polynomial_height p :=
  Finset.sum_nonneg fun _ _ ↦ house_nonneg _

theorem bivariate_height_eq_sum (p : MvPolynomial (Fin 2) (𝓞 F)) {s : Finset (Fin 2 →₀ ℕ)}
    (hs : p.support ⊆ s) :
    bivariate_polynomial_height p = ∑ m ∈ s, house ((p.coeff m : 𝓞 F) : F) := by
  refine Finset.sum_subset hs fun m _ hm ↦ ?_
  rw [MvPolynomial.notMem_support_iff.1 hm]
  simp [house_zero]

theorem house_coeff_le_height (p : MvPolynomial (Fin 2) (𝓞 F)) (m : Fin 2 →₀ ℕ) :
    house ((p.coeff m : 𝓞 F) : F) ≤ bivariate_polynomial_height p := by
  rw [bivariate_height_eq_sum p (Finset.subset_insert m p.support)]
  exact Finset.single_le_sum (f := fun m ↦ house ((p.coeff m : 𝓞 F) : F))
    (fun _ _ ↦ house_nonneg _) (Finset.mem_insert_self m _)

theorem bivariate_height_zero_1 : bivariate_polynomial_height (0 : MvPolynomial (Fin 2) (𝓞 F)) = 0 := by
  simp [bivariate_polynomial_height]

theorem bivariate_height_monomial_1 (m : Fin 2 →₀ ℕ) (c : 𝓞 F) :
    bivariate_polynomial_height (MvPolynomial.monomial m c) = house (c : F) := by
  rw [bivariate_height_eq_sum _ MvPolynomial.support_monomial_subset, Finset.sum_singleton]
  simp

theorem bivariate_height_one_le : bivariate_polynomial_height (1 : MvPolynomial (Fin 2) (𝓞 F)) ≤ 1 := by
  rw [← MvPolynomial.C_1, MvPolynomial.C_apply, bivariate_height_monomial_1]
  simp [house_one]

theorem bivariate_height_add_le (p q : MvPolynomial (Fin 2) (𝓞 F)) :
    bivariate_polynomial_height (p + q) ≤ bivariate_polynomial_height p + bivariate_polynomial_height q := by
  classical
  rw [bivariate_height_eq_sum (p + q) MvPolynomial.support_add,
    bivariate_height_eq_sum p Finset.subset_union_left,
    bivariate_height_eq_sum q Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ ↦ by simpa using house_add_le_1 (p.coeff m) (q.coeff m)

theorem bivariate_height_neg (p : MvPolynomial (Fin 2) (𝓞 F)) :
    bivariate_polynomial_height (-p) = bivariate_polynomial_height p := by
  simp only [bivariate_polynomial_height, MvPolynomial.support_neg, MvPolynomial.coeff_neg, house_neg_1]

theorem bivariate_height_sum_le {ι : Type} (s : Finset ι) (f : ι → MvPolynomial (Fin 2) (𝓞 F)) :
    bivariate_polynomial_height (∑ i ∈ s, f i) ≤ ∑ i ∈ s, bivariate_polynomial_height (f i) :=
  Finset.le_sum_of_subadditive _ bivariate_height_zero_1.le bivariate_height_add_le s f

theorem bivariate_height_mul_le (p q : MvPolynomial (Fin 2) (𝓞 F)) :
    bivariate_polynomial_height (p * q) ≤ bivariate_polynomial_height p * bivariate_polynomial_height q := by
  conv_lhs => rw [p.as_sum, q.as_sum, Finset.sum_mul_sum]
  simp only [MvPolynomial.monomial_mul_monomial]
  refine (bivariate_height_sum_le _ _).trans ?_
  rw [bivariate_polynomial_height, bivariate_polynomial_height, Finset.sum_mul_sum]
  refine Finset.sum_le_sum fun a _ ↦ (bivariate_height_sum_le _ _).trans ?_
  refine Finset.sum_le_sum fun b _ ↦ ?_
  rw [bivariate_height_monomial_1]
  exact house_integer_mul_le _ _

theorem height_prod_le {ι : Type} (s : Finset ι) (f : ι → MvPolynomial (Fin 2) (𝓞 F)) :
    bivariate_polynomial_height (∏ i ∈ s, f i) ≤ ∏ i ∈ s, bivariate_polynomial_height (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using bivariate_height_one_le
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (bivariate_height_mul_le _ _).trans
      (mul_le_mul_of_nonneg_left ih (bivariate_polynomial_height_nonneg _))

theorem height_smul_le (u : ℤˣ) (p : MvPolynomial (Fin 2) (𝓞 F)) :
    bivariate_polynomial_height (u • p) ≤ bivariate_polynomial_height p := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · rw [one_smul]
  · rw [Units.neg_smul, one_smul, bivariate_height_neg]

omit [NumberField F] in
theorem bivariate_support_card_le (p : MvPolynomial (Fin 2) (𝓞 F)) {D : ℕ}
    (hp : p.totalDegree ≤ D) :
    p.support.card ≤ (D + 1) ^ 2 := by
  calc p.support.card ≤ (Finset.range (D + 1) ×ˢ Finset.range (D + 1)).card := by
        refine Finset.card_le_card_of_injOn (fun m ↦ (m 0, m 1)) (fun m hm ↦ ?_) fun m _ m' _ h ↦ ?_
        · have h1 := (MvPolynomial.le_totalDegree hm).trans hp
          rw [Finsupp.sum_fintype _ _ fun _ ↦ rfl, Fin.sum_univ_two] at h1
          simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_range]
          omega
        · ext i
          fin_cases i
          exacts [congrArg Prod.fst h, congrArg Prod.snd h]
    _ = (D + 1) ^ 2 := by rw [Finset.card_product, Finset.card_range, sq]

theorem bivariate_height_le_of_log_bound (p : MvPolynomial (Fin 2) (𝓞 F)) {D : ℕ} {L : ℝ}
    (hp : p.totalDegree ≤ D)
    (hL : ∀ m, Real.log (max 1 (house ((p.coeff m : 𝓞 F) : F))) ≤ L) :
    bivariate_polynomial_height p ≤ ((D + 1) ^ 2 : ℕ) * Real.exp L := by
  calc bivariate_polynomial_height p ≤ p.support.card • Real.exp L :=
        Finset.sum_le_card_nsmul _ _ _ fun m _ ↦ le_exp_of_log_max_le (hL m)
    _ ≤ _ := by
        rw [nsmul_eq_mul]
        gcongr
        exact_mod_cast bivariate_support_card_le p hp

def bivariate_polynomial_height_1 (p : MvPolynomial (Fin 2) F) : ℝ := ∑ e ∈ p.support, house (p.coeff e)

theorem polynomial_size_nonneg (p : MvPolynomial (Fin 2) F) : 0 ≤ bivariate_polynomial_height_1 p :=
  Finset.sum_nonneg fun _ _ ↦ house_nonneg _

theorem height_eq_sum_house (p : MvPolynomial (Fin 2) F) {s : Finset (Fin 2 →₀ ℕ)}
    (hs : p.support ⊆ s) :
    bivariate_polynomial_height_1 p = ∑ e ∈ s, house (p.coeff e) := by
  refine Finset.sum_subset hs fun e _ he ↦ ?_
  rw [MvPolynomial.notMem_support_iff.1 he, house_zero]

theorem house_coeff_le_height_1 (p : MvPolynomial (Fin 2) F) (e : Fin 2 →₀ ℕ) :
    house (p.coeff e) ≤ bivariate_polynomial_height_1 p := by
  rw [height_eq_sum_house p (Finset.subset_insert e p.support)]
  exact Finset.single_le_sum (f := fun e ↦ house (p.coeff e)) (fun _ _ ↦ house_nonneg _)
    (Finset.mem_insert_self e _)

theorem bivariate_height_monomial (e : Fin 2 →₀ ℕ) (c : F) :
    bivariate_polynomial_height_1 (MvPolynomial.monomial e c) = house c := by
  rw [height_eq_sum_house _ MvPolynomial.support_monomial_subset, Finset.sum_singleton]
  simp

theorem bivariate_polynomial_height_add_le (p q : MvPolynomial (Fin 2) F) :
    bivariate_polynomial_height_1 (p + q) ≤ bivariate_polynomial_height_1 p + bivariate_polynomial_height_1 q := by
  classical
  rw [height_eq_sum_house (p + q) MvPolynomial.support_add,
    height_eq_sum_house p Finset.subset_union_left,
    height_eq_sum_house q Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun e _ ↦ by simpa using house_add_le (p.coeff e) (q.coeff e)

theorem bivariate_height_zero : bivariate_polynomial_height_1 (0 : MvPolynomial (Fin 2) F) = 0 := by
  simp [bivariate_polynomial_height_1]

theorem bivariate_height_sum_le_1 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial (Fin 2) F) :
    bivariate_polynomial_height_1 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, bivariate_polynomial_height_1 (f i) :=
  Finset.le_sum_of_subadditive _ bivariate_height_zero.le bivariate_polynomial_height_add_le s f

theorem polynomial_height_mul_le (p q : MvPolynomial (Fin 2) F) :
    bivariate_polynomial_height_1 (p * q) ≤ bivariate_polynomial_height_1 p * bivariate_polynomial_height_1 q := by
  conv_lhs => rw [p.as_sum, q.as_sum, Finset.sum_mul_sum]
  simp only [MvPolynomial.monomial_mul_monomial]
  refine (bivariate_height_sum_le_1 _ _).trans ?_
  rw [bivariate_polynomial_height_1, bivariate_polynomial_height_1, Finset.sum_mul_sum]
  refine Finset.sum_le_sum fun a _ ↦ (bivariate_height_sum_le_1 _ _).trans ?_
  refine Finset.sum_le_sum fun b _ ↦ ?_
  rw [bivariate_height_monomial]
  exact house_mul_le _ _

theorem polynomial_bound_one_le_one : bivariate_polynomial_height_1 (1 : MvPolynomial (Fin 2) F) ≤ 1 := by
  rw [← MvPolynomial.C_1, MvPolynomial.C_apply, bivariate_height_monomial, house_one]

theorem polynomial_norm_pow_le (p : MvPolynomial (Fin 2) F) (k : ℕ) :
    bivariate_polynomial_height_1 (p ^ k) ≤ bivariate_polynomial_height_1 p ^ k := by
  induction k with
  | zero => simpa using polynomial_bound_one_le_one
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (polynomial_height_mul_le _ _).trans (mul_le_mul_of_nonneg_right ih (polynomial_size_nonneg _))

theorem height_const_mul_variable (c : F) (i : Fin 2) :
    bivariate_polynomial_height_1 (MvPolynomial.C c * MvPolynomial.X i) = house c := by
  rw [MvPolynomial.C_mul_X_eq_monomial, bivariate_height_monomial]

theorem bivariate_height_variable (i : Fin 2) : bivariate_polynomial_height_1 (MvPolynomial.X i : MvPolynomial (Fin 2) F) = 1 := by
  rw [MvPolynomial.X, bivariate_height_monomial, house_one]

theorem linear_form_height_le_one_add (j : ℕ) :
    bivariate_polynomial_height_1 (MvPolynomial.X 0 - MvPolynomial.C (j : F) * MvPolynomial.X 1) ≤ 1 + j := by
  rw [sub_eq_add_neg, ← neg_mul, ← map_neg]
  refine (bivariate_polynomial_height_add_le _ _).trans ?_
  rw [bivariate_height_variable, height_const_mul_variable, arithmetic_point_neg, house_nat_cast_1]

theorem house_det_le {κ : Type} [Fintype κ] [DecidableEq κ] (M : Matrix κ κ (𝓞 F)) (c : ℝ)
    (hc : 0 ≤ c) (h : ∀ i j, house ((M i j : 𝓞 F) : F) ≤ c) :
    house ((M.det : 𝓞 F) : F) ≤ (Fintype.card κ).factorial * c ^ Fintype.card κ := by
  have dif_105 : ((M.det : 𝓞 F) : F) = (M.map (algebraMap (𝓞 F) F)).det := RingHom.map_det _ M
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun φ ↦ ?_
  rw [canonicalEmbedding.apply_at, dif_105, ← place_apply]
  have := Matrix.det_le (abv := place φ) fun i j ↦ (norm_embedding_le_house _ φ).trans (h i j)
  rwa [nsmul_eq_mul] at this

theorem dvd_cast_norm (x : 𝓞 F) : x ∣ ((Algebra.norm ℤ x : ℤ) : 𝓞 F) := by
  have h := Ideal.absNorm_mem (Ideal.span {x})
  rw [Ideal.absNorm_span_singleton, Ideal.mem_span_singleton, ← Int.cast_natCast,
    Int.natCast_natAbs] at h
  rcases abs_choice (Algebra.norm ℤ x) with e | e <;> rw [e] at h
  · exact h
  · simpa using h.neg_right

end

end ExplicitBounds_1
