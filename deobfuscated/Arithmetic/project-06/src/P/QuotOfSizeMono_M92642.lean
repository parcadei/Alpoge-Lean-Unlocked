module
public import P.ExistsGeometricBoundOfGenerators_M09459
public import P.EffectiveFormBoundMono_M06258

@[expose] public section

noncomputable section
namespace w_arith.Variants_1.PrimeFamilyCompatibility.RelatedMatrixImages.is_arithmetic_degree_bound.homogeneous_separator_condition
open MvPolynomial NumberField AbcStatement_1 w_arith.V.EffectiveForm_1 w_arith.V.CoprimeSumHypotheses
open w_arith.V.weighted_order_bound (rational_place_norm)
open Fintype (card)

variable {γ σ : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] {s r : ℕ}


variable {τ K : Type} [Field K] {w : τ → K}

theorem quot_of_size_mono {g g' : ℕ} {x : K} (h : g ≤ g') (hx : Quo_100 g w x) : Quo_100 g' w x := by
  obtain ⟨a, b, ha, hb, analytic_polynomial_condition_of_special_linear, hab⟩ := hx
  exact ⟨a, b, bombieri_lang_height_conjecture_1.effective_form_bound_mono h ha, bombieri_lang_height_conjecture_1.effective_form_bound_mono h hb, analytic_polynomial_condition_of_special_linear, hab⟩

theorem bounded_constant_one (g : ℕ) : Bounded_1 g (1 : MvPolynomial τ ℤ) := by
  have := bombieri_lang_height_conjecture_1.bounded_int_const (σ := τ) (g := g) (m := 1) (by simp [Nat.one_le_two_pow])
  simpa using this

theorem valuation_bound_of_nonzero_eval {g : ℕ} {P : MvPolynomial τ ℤ} (hP : Bounded_1 g P) : Quo_100 g w (aeval w P) :=
  ⟨P, 1, hP, bounded_constant_one g, by simp, by simp⟩

theorem generator_has_unit_quotient_size (i : τ) : Quo_100 1 w (w i) := by
  simpa using valuation_bound_of_nonzero_eval (w := w) (bombieri_lang_height_conjecture_1.degree_coeff_bound_variable i)

theorem quot_of_size_zero (g : ℕ) : Quo_100 g w (0 : K) := by
  simpa using valuation_bound_of_nonzero_eval (w := w) (bombieri_lang_height_conjecture_1.bounded_zero_1 (σ := τ) g)

theorem quot_size_mul {g g' : ℕ} {x y : K} (hx : Quo_100 g w x) (hy : Quo_100 g' w y) :
    Quo_100 (g + g') w (x * y) := by
  obtain ⟨a, b, ha, hb, analytic_polynomial_condition_of_special_linear, hab⟩ := hx
  obtain ⟨a', b', ha', hb', h_loc_513, hab'⟩ := hy
  refine ⟨a * a', b * b', bombieri_lang_height_conjecture_1.mv_polynomial_mul_bounded_add ha ha', bombieri_lang_height_conjecture_1.mv_polynomial_mul_bounded_add hb hb', ?_, ?_⟩
  · rw [map_mul]; exact mul_ne_zero analytic_polynomial_condition_of_special_linear h_loc_513
  · rw [map_mul, map_mul, ← hab, ← hab']; ring

theorem quotient_size_add {g g' : ℕ} {x y : K} (hx : Quo_100 g w x) (hy : Quo_100 g' w y) :
    Quo_100 (g + g' + 1) w (x + y) := by
  obtain ⟨a, b, ha, hb, analytic_polynomial_condition_of_special_linear, hab⟩ := hx
  obtain ⟨a', b', ha', hb', h_loc_513, hab'⟩ := hy
  have h1 := bombieri_lang_height_conjecture_1.mv_polynomial_mul_bounded_add ha hb'
  have h2 := bombieri_lang_height_conjecture_1.mv_polynomial_mul_bounded_add ha' hb
  rw [add_comm g' g] at h2
  refine ⟨a * b' + a' * b, b * b', bombieri_lang_height_conjecture_1.bounded_add_2 h1 h2,
    bombieri_lang_height_conjecture_1.effective_form_bound_mono (Nat.le_succ _) (bombieri_lang_height_conjecture_1.mv_polynomial_mul_bounded_add hb hb'), ?_, ?_⟩
  · rw [map_mul]; exact mul_ne_zero analytic_polynomial_condition_of_special_linear h_loc_513
  · rw [map_mul, map_add, map_mul, map_mul, ← hab, ← hab']; ring

theorem quot_of_size_neg {g : ℕ} {x : K} (hx : Quo_100 g w x) : Quo_100 g w (-x) := by
  obtain ⟨a, b, ha, hb, analytic_polynomial_condition_of_special_linear, hab⟩ := hx
  exact ⟨-a, b, bombieri_lang_height_conjecture_1.bounded_neg ha, hb, analytic_polynomial_condition_of_special_linear, by rw [map_neg, ← hab]; ring⟩

theorem quot_size_sub {g g' : ℕ} {x y : K} (hx : Quo_100 g w x) (hy : Quo_100 g' w y) :
    Quo_100 (g + g' + 1) w (x - y) := by
  simpa [sub_eq_add_neg] using quotient_size_add hx (quot_of_size_neg hy)

theorem quot_of_size_div_of_common_denom {g g' : ℕ} {x y : K} (hx : Quo_100 g w x) (hy : Quo_100 g' w y) (hy0 : y ≠ 0) :
    Quo_100 (g + g') w (x / y) := by
  obtain ⟨a, b, ha, hb, analytic_polynomial_condition_of_special_linear, hab⟩ := hx
  obtain ⟨a', b', ha', hb', h_loc_513, hab'⟩ := hy
  have ha0 : aeval w a' ≠ 0 := by rw [← hab']; exact mul_ne_zero h_loc_513 hy0
  refine ⟨a * b', b * a', bombieri_lang_height_conjecture_1.mv_polynomial_mul_bounded_add ha hb', bombieri_lang_height_conjecture_1.mv_polynomial_mul_bounded_add hb ha', ?_, ?_⟩
  · rw [map_mul]; exact mul_ne_zero analytic_polynomial_condition_of_special_linear ha0
  · rw [map_mul, map_mul, ← hab, ← hab']; field_simp

theorem quot_of_size_pow {g : ℕ} {x : K} (hx : Quo_100 g w x) (k : ℕ) : Quo_100 (k * g) w (x ^ k) := by
  obtain ⟨a, b, ha, hb, analytic_polynomial_condition_of_special_linear, hab⟩ := hx
  refine ⟨a ^ k, b ^ k, bombieri_lang_height_conjecture_1.bounded_pow_1 ha k, bombieri_lang_height_conjecture_1.bounded_pow_1 hb k, ?_, ?_⟩
  · rw [map_pow]; exact pow_ne_zero _ analytic_polynomial_condition_of_special_linear
  · rw [map_pow, map_pow, ← hab]; ring

theorem quotient_size_weighted_sum {ι : Type} {g : ℕ} (S : Finset ι) (f : ι → K) (hf : ∀ i ∈ S, Quo_100 g w (f i)) :
    Quo_100 (S.card * (g + 1)) w (∑ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using quot_of_size_zero (w := w) 0
  | insert i S hi ih =>
    rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi]
    refine quot_of_size_mono (le_of_eq (by ring)) (quotient_size_add (hf i (Finset.mem_insert_self i S))
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj)))

theorem eval_nested_eq_aeval_rename {γ' ι : Type} (c : γ' → K) (t : ι → K) (φ : γ' ⊕ ι → τ)
    (hφ : w ∘ φ = Sum.elim c t) (Q : MvPolynomial (γ' ⊕ ι) ℤ) : w_arith.V.eval_nested_mv_polynomial c t Q = aeval w (rename φ Q) := by
  rw [aeval_rename, hφ]
  simp [w_arith.V.eval_nested_mv_polynomial, aeval_def, algebraMap_int_eq]

theorem quotient_size_nested_eval {γ' ι : Type} (c : γ' → K) (t : ι → K) (φ : γ' ⊕ ι → τ) (hφ : w ∘ φ = Sum.elim c t)
    {m : ℕ} {Q : MvPolynomial (γ' ⊕ ι) ℤ} (hQ : Bounded_1 m Q) : Quo_100 m w (w_arith.V.eval_nested_mv_polynomial c t Q) := by
  rw [eval_nested_eq_aeval_rename c t φ hφ]
  exact valuation_bound_of_nonzero_eval (bombieri_lang_height_conjecture_1.bounded_rename_of_le hQ φ)

theorem quot_size_of_height_bound {γ' ι : Type} (c : γ' → K) (t : ι → K) (φ : γ' ⊕ ι → τ) (hφ : w ∘ φ = Sum.elim c t)
    {m : ℕ} {ϑ : K} (theta_pos_1 : Quo_100 m w ϑ) {P : Polynomial (MvPolynomial (γ' ⊕ ι) ℤ)} (hP : height_polynomial_bound m P) :
    Quo_100 ((m + 1) ^ 3) w (w_arith.V.eval_polynomial_mv_polynomial c t ϑ P) := by
  unfold w_arith.V.eval_polynomial_mv_polynomial
  rw [Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_of_le hP.1)]
  refine quot_of_size_mono ?_ (quotient_size_weighted_sum (g := m + m * m) _ _ fun i hi => ?_)
  · rw [Finset.card_range]
    have : m + m * m + 1 ≤ (m + 1) ^ 2 := by nlinarith
    calc (m + 1) * (m + m * m + 1) ≤ (m + 1) * (m + 1) ^ 2 := Nat.mul_le_mul_left _ this
      _ = (m + 1) ^ 3 := by ring
  · have hi' : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    exact quot_of_size_mono (Nat.add_le_add_left (Nat.mul_le_mul_right _ hi') _)
      (quot_size_mul (quotient_size_nested_eval c t φ hφ (hP.2 i)) (quot_of_size_pow theta_pos_1 i))

theorem height_polynomial_bound_derivative {ι : Type} {m : ℕ} {P : Polynomial (MvPolynomial ι ℤ)} (hP : height_polynomial_bound m P) :
    height_polynomial_bound (2 * m) (Polynomial.derivative P) := by
  refine ⟨(Polynomial.natDegree_derivative_le P).trans (by have := hP.1; omega), fun n => ?_⟩
  rw [Polynomial.coeff_derivative]
  by_cases hn : n + 1 ≤ m
  · have hC : ((n : MvPolynomial ι ℤ) + 1) = C ((n : ℤ) + 1) := by simp
    rw [hC, two_mul]
    refine bombieri_lang_height_conjecture_1.mv_polynomial_mul_bounded_add (hP.2 _) (bombieri_lang_height_conjecture_1.bounded_int_const ?_)
    have : n + 1 < 2 ^ m := lt_of_le_of_lt hn Nat.lt_two_pow_self
    omega
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by have := hP.1; omega), zero_mul]
    exact bombieri_lang_height_conjecture_1.bounded_zero_1 _

theorem coeff_sum_monomial_partial_derivative {ι : Type} (k : ι) (P : Polynomial (MvPolynomial ι ℤ)) (j : ℕ) :
    (P.sum fun n b => Polynomial.monomial n (pderiv k b)).coeff j = pderiv k (P.coeff j) := by
  rw [Polynomial.sum_def, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [Polynomial.notMem_support_iff.mp h, map_zero]

theorem height_bound_coeff_pderiv {ι : Type} (k : ι) {m : ℕ} {P : Polynomial (MvPolynomial ι ℤ)}
    (hP : height_polynomial_bound m P) : height_polynomial_bound (2 * m) (P.sum fun n b => Polynomial.monomial n (pderiv k b)) := by
  refine ⟨?_, fun j => ?_⟩
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro j hj
    rw [coeff_sum_monomial_partial_derivative, Polynomial.coeff_eq_zero_of_natDegree_lt (by have := hP.1; omega), map_zero]
  · rw [coeff_sum_monomial_partial_derivative]
    exact bombieri_lang_height_conjecture_1.bounded_pderiv_3 (hP.2 j) k

omit [Fintype σ] [DecidableEq σ] in
theorem monic_system_quotient_size_bound (𝒮 : MonicPolynomialSystem γ s (σ ⊕ Fin r)) (c : γ → K) (t : Fin s → K) (ϑ : K) (z : γ ⊕ Fin s → K)
    (φ : γ ⊕ Fin s → τ) (hφ : w ∘ φ = Sum.elim c t) {g₀ : ℕ} (hz : ∀ k, Quo_100 1 w (z k))
    (theta_pos_1 : Quo_100 g₀ w ϑ) {f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)} (hf : height_polynomial_bound g₀ f)
    (hW : height_polynomial_bound g₀ 𝒮.W) (h_ne_zero_699 : w_arith.V.eval_polynomial_mv_polynomial c t ϑ (Polynomial.derivative 𝒮.W) ≠ 0) :
    Quo_100 (2 * ((card γ + s) * ((2 * g₀ + 1) ^ 3 + 2)) + 2 * (2 * g₀ + 1) ^ 3 + 1) w
      (𝒮.finsum_over_fiber_eq_base_add_ite c t ϑ z f) := by
  set H := (2 * g₀ + 1) ^ 3 with hH
  have h_loc_5316 : Quo_100 (2 * g₀) w ϑ := quot_of_size_mono (by omega) theta_pos_1
  have hd : ∀ h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ), height_polynomial_bound g₀ h →
      Quo_100 ((card γ + s) * (H + 2)) w
        (∑ k, z k * w_arith.V.eval_polynomial_mv_polynomial c t ϑ (h.sum fun n b => Polynomial.monomial n (pderiv k b))) := by
    intro h hh
    have := quotient_size_weighted_sum (g := 1 + H) Finset.univ _ fun k _ =>
      quot_size_mul (hz k) (quot_size_of_height_bound c t φ hφ h_loc_5316 (height_bound_coeff_pderiv k hh))
    rw [Finset.card_univ, Fintype.card_sum, Fintype.card_fin] at this
    exact quot_of_size_mono (le_of_eq (by ring)) this
  have hE : ∀ h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ), height_polynomial_bound g₀ h →
      Quo_100 H w (w_arith.V.eval_polynomial_mv_polynomial c t ϑ (Polynomial.derivative h)) := fun h hh =>
    quot_size_of_height_bound c t φ hφ h_loc_5316 (height_polynomial_bound_derivative hh)
  have key := quot_size_sub (hd f hf) (quot_of_size_div_of_common_denom (quot_size_mul (hE f hf) (hd _ hW)) (hE _ hW) h_ne_zero_699)
  exact quot_of_size_mono (le_of_eq (by ring)) key

omit [Fintype σ] [DecidableEq σ] in
theorem monic_system_coordinate_condition {τ : Type} (𝒮 : MonicPolynomialSystem γ s (σ ⊕ Fin r)) (c : γ → ℚ) (t : Fin s → ℚ) (ϑ : ℚ)
    (z : γ → ℚ) (l : σ ⊕ Fin r) (w : τ → ℚ) (g₀ : ℕ) (φ : γ ⊕ Fin s → τ) (hφ : w ∘ φ = Sum.elim c t)
    (ζ : γ → τ) (hζ : w ∘ ζ = z) (i : τ) (hW : height_polynomial_bound g₀ 𝒮.W) (hB : height_polynomial_bound g₀ 𝒮.B)
    (hA : height_polynomial_bound g₀ (𝒮.A l)) (theta_pos_1 : Quo_100 g₀ w ϑ) (hreg : 𝒮.Regular_1 c t ϑ) :
    Quo_100 (100 * (card γ + s + 1) * (2 * g₀ + 2) ^ 3) w (w i * 𝒮.extended_substitution c t ϑ (Sum.elim z 0) l) := by
  have hz : ∀ k, Quo_100 1 w (Sum.elim z (0 : Fin s → ℚ) k) := by
    rintro (k | k)
    · simpa [← congrFun hζ k] using generator_has_unit_quotient_size (w := w) (ζ k)
    · exact quot_of_size_zero 1
  have h_loc_18213 := hreg.2.2 l
  unfold MonicPolynomialSystem.exists_geometric_bound_of_generators at h_loc_18213
  have h_ne_zero_861 : w_arith.V.eval_polynomial_mv_polynomial c t ϑ (𝒮.A l) ≠ 0 := by
    intro h; rw [h, zero_div] at h_loc_18213; exact h_loc_18213 rfl
  have hB0 : w_arith.V.eval_polynomial_mv_polynomial c t ϑ 𝒮.B ≠ 0 := by
    intro h; rw [h, div_zero] at h_loc_18213; exact h_loc_18213 rfl
  have h_loc_3274 := quot_of_size_mono (Nat.pow_le_pow_left (by omega : g₀ + 1 ≤ 2 * g₀ + 1) 3)
    (quot_size_of_height_bound c t φ hφ theta_pos_1 hA)
  have h_loc_9518 := quot_of_size_mono (Nat.pow_le_pow_left (by omega : g₀ + 1 ≤ 2 * g₀ + 1) 3)
    (quot_size_of_height_bound c t φ hφ theta_pos_1 hB)
  have hsA := monic_system_quotient_size_bound 𝒮 c t ϑ _ φ hφ hz theta_pos_1 hA hW hreg.2.1
  have hsB := monic_system_quotient_size_bound 𝒮 c t ϑ _ φ hφ hz theta_pos_1 hB hW hreg.2.1
  have key := quot_size_mul (generator_has_unit_quotient_size (w := w) i)
    (quot_size_sub (quot_of_size_div_of_common_denom hsA h_loc_3274 h_ne_zero_861) (quot_of_size_div_of_common_denom hsB h_loc_9518 hB0))
  refine quot_of_size_mono ?_ key
  have h1 : (2 * g₀ + 1) ^ 3 ≤ (2 * g₀ + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have h2 : 8 ≤ (2 * g₀ + 2) ^ 3 := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ (2 * g₀ + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  nlinarith

end w_arith.Variants_1.PrimeFamilyCompatibility.RelatedMatrixImages.is_arithmetic_degree_bound.homogeneous_separator_condition
