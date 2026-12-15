module
public import P.SquareCornerBounds_M12944

@[expose] public section

noncomputable section
namespace w_arith.V.number_field_polynomial_2
open MvPolynomial

namespace resultant_valuation_bound_1

variable {Ω : Type} [Field Ω] {c : ℕ}

def monomial_weight_of_variable_weights (ρ : Fin c → Ω) (α : Fin c →₀ ℕ) : Ω := ∑ j, (α j : Ω) * ρ j

lemma ad_bracket_eigenvalue_add (ρ : Fin c → Ω) (a b : Fin c →₀ ℕ) :
    monomial_weight_of_variable_weights ρ (a + b) = monomial_weight_of_variable_weights ρ a + monomial_weight_of_variable_weights ρ b := by
  simp [monomial_weight_of_variable_weights, add_mul, Finset.sum_add_distrib]

lemma weight_single_3 (ρ : Fin c → Ω) (j : Fin c) : monomial_weight_of_variable_weights ρ (Finsupp.single j 1) = ρ j := by
  simp [monomial_weight_of_variable_weights, Finsupp.single_apply]

lemma weight_zero_1 (ρ : Fin c → Ω) : monomial_weight_of_variable_weights ρ 0 = 0 := by simp [monomial_weight_of_variable_weights]

def semilinear_degree_transfer [CharZero Ω] (D : Derivation ℚ Ω Ω) (ρ : Fin c → Ω) :
    MvPolynomial (Fin c) Ω →+ MvPolynomial (Fin c) Ω :=
  (Finsupp.liftAddHom fun α =>
    (monomial α).toAddMonoidHom.comp
      (D.toLinearMap.toAddMonoidHom + AddMonoidHom.mulLeft (monomial_weight_of_variable_weights ρ α))).comp
    AddMonoidAlgebra.coeffAddEquiv.toAddMonoidHom

lemma log_derivation_monomial [CharZero Ω] (D : Derivation ℚ Ω Ω) (ρ : Fin c → Ω) (α : Fin c →₀ ℕ)
    (x : Ω) :
    semilinear_degree_transfer D ρ (monomial α x) = monomial α (D x + monomial_weight_of_variable_weights ρ α * x) := by
  simp [semilinear_degree_transfer, MvPolynomial.monomial]

lemma weighted_derivation_const [CharZero Ω] (D : Derivation ℚ Ω Ω) (ρ : Fin c → Ω) (x : Ω) :
    semilinear_degree_transfer D ρ (C x) = C (D x) := by
  rw [C_apply, log_derivation_monomial, weight_zero_1, zero_mul, add_zero, ← C_apply]

lemma weighted_derivation_one [CharZero Ω] (D : Derivation ℚ Ω Ω) (ρ : Fin c → Ω) :
    semilinear_degree_transfer D ρ (1 : MvPolynomial (Fin c) Ω) = 0 := by
  rw [← C_1, C_apply, log_derivation_monomial, Derivation.map_one_eq_zero, weight_zero_1]
  simp

lemma weighted_derivation_mul [CharZero Ω] (D : Derivation ℚ Ω Ω) (ρ : Fin c → Ω)
    (f g : MvPolynomial (Fin c) Ω) :
    semilinear_degree_transfer D ρ (f * g) = f * semilinear_degree_transfer D ρ g + g * semilinear_degree_transfer D ρ f := by
  refine MvPolynomial.induction_on' f (fun a x => ?_) (fun p q hp hq => ?_)
  · refine MvPolynomial.induction_on' g (fun b y => ?_) (fun p q hp hq => ?_)
    · rw [monomial_mul_monomial, log_derivation_monomial, log_derivation_monomial, log_derivation_monomial,
        monomial_mul_monomial, monomial_mul_monomial,
        add_comm b a, ← map_add, ad_bracket_eigenvalue_add, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      congr 1
      ring
    · rw [mul_add, map_add, hp, hq, map_add]
      ring
  · rw [add_mul, map_add, hp, hq, map_add]
    ring

lemma weighted_derivation_prod [CharZero Ω] (D : Derivation ℚ Ω Ω) (ρ : Fin c → Ω) {ι : Type}
    [DecidableEq ι]
    (s : Finset ι) (f : ι → MvPolynomial (Fin c) Ω) :
    semilinear_degree_transfer D ρ (∏ l ∈ s, f l) = ∑ l ∈ s, semilinear_degree_transfer D ρ (f l) * ∏ k ∈ s.erase l, f k := by
  induction s using Finset.induction_on with
  | empty => simp [weighted_derivation_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, weighted_derivation_mul, ih, Finset.sum_insert ha, Finset.erase_insert ha,
      Finset.mul_sum, add_comm]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun l hl => ?_
      have hla : l ≠ a := fun h => ha (h ▸ hl)
      rw [Finset.erase_insert_of_ne hla.symm,
        Finset.prod_insert (fun h => ha (Finset.mem_of_mem_erase h))]
      ring

lemma coeff_semilinear_degree_transfer [CharZero Ω] (D : Derivation ℚ Ω Ω) (ρ : Fin c → Ω)
    (f : MvPolynomial (Fin c) Ω)
    (α : Fin c →₀ ℕ) : (semilinear_degree_transfer D ρ f).coeff α = D (f.coeff α) + monomial_weight_of_variable_weights ρ α * f.coeff α := by
  classical
  refine MvPolynomial.induction_on' f (fun b x => ?_) (fun p q hp hq => ?_)
  · rw [log_derivation_monomial, coeff_monomial, coeff_monomial]
    split_ifs with h
    · subst h; rfl
    · simp
  · simp [hp, hq]
    ring

def affine_linear_polynomial {R : Type} [CommRing R] (b₀ : R) (b : Fin c → R) : MvPolynomial (Fin c) R :=
  C b₀ + ∑ j, C (b j) * X j

lemma map_fraction_generators {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (b₀ : R)
    (b : Fin c → R) :
    map f (affine_linear_polynomial b₀ b) = affine_linear_polynomial (f b₀) (fun j => f (b j)) := by
  simp [affine_linear_polynomial]

lemma weighted_derivation_affine [CharZero Ω] (D : Derivation ℚ Ω Ω) (ρ : Fin c → Ω) (b₀ : Ω)
    (b : Fin c → Ω) :
    semilinear_degree_transfer D ρ (affine_linear_polynomial b₀ b) = affine_linear_polynomial (D b₀) (fun j => D (b j) + ρ j * b j) := by
  simp only [affine_linear_polynomial, map_add, map_sum, C_mul_X_eq_monomial, log_derivation_monomial, weight_single_3, weighted_derivation_const]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [add_mul, C_mul_X_eq_monomial, C_mul_X_eq_monomial]

lemma affine_add_smul_sub (b₀ e₀ h_arg_8248 t : Ω) (b e b' : Fin c → Ω) :
    affine_linear_polynomial b₀ b + C t * affine_linear_polynomial e₀ e - affine_linear_polynomial h_arg_8248 b' =
      affine_linear_polynomial (b₀ + t * e₀ - h_arg_8248) (fun j => b j + t * e j - b' j) := by
  simp only [affine_linear_polynomial, map_add, map_sub, map_mul, add_mul, sub_mul, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, Finset.mul_sum, mul_add, mul_assoc]
  ring


section Valued

variable {Ω : Type} [Field Ω] (O : ValuationSubring Ω)

lemma valuation_mul_lt_one_of_mem_2 {a b : Ω} (ha : O.valuation a ≤ 1) (hb : O.valuation b < 1) :
    O.valuation (a * b) < 1 := by
  rw [map_mul]
  calc O.valuation a * O.valuation b ≤ 1 * O.valuation b := by gcongr
    _ = O.valuation b := one_mul _
    _ < 1 := hb

lemma valuation_lt_one_iff_residue_zero (x : O) :
    O.valuation (x : Ω) < 1 ↔ IsLocalRing.residue O x = 0 := by
  rw [IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]

variable {O} {N : ℕ} (𝒲 : ValuationUnitChart O N)

open Classical in
def valuation_chart_coordinate {O : ValuationSubring Ω} {N : ℕ} (𝒲 : ValuationUnitChart O N) (y : Ω) : O :=
  if h : 𝒲.ch y ∈ O then ⟨𝒲.ch y, h⟩ else 0

lemma valuation_coordinate_eq {y : Ω} (hy : y ∈ 𝒲.H) : (valuation_chart_coordinate 𝒲 y : Ω) = 𝒲.ch y := by
  unfold valuation_chart_coordinate
  split_ifs with h
  · rfl
  · exact absurd (𝒲.integral y hy) h

def residue_coordinate {O : ValuationSubring Ω} {N : ℕ} (𝒲 : ValuationUnitChart O N) (y : Ω) :
    IsLocalRing.ResidueField O :=
  IsLocalRing.residue O (valuation_chart_coordinate 𝒲 y)

lemma ne_zero_of_mem_uicc {y : Ω} (hy : y ∈ 𝒲.H) : y ≠ 0 := fun h => 𝒲.ne_zero (h ▸ hy)

lemma valuation_algebraic_unit_bound {y : Ω} (hy : O.valuation y = 1) : y ∈ 𝒲.H ∧ residue_coordinate 𝒲 y = 0 := by
  obtain ⟨hH, hs⟩ := 𝒲.unit y hy
  refine ⟨hH, (valuation_lt_one_iff_residue_zero O _).1 ?_⟩
  rwa [valuation_coordinate_eq 𝒲 hH]

lemma residue_coordinate_mul {y y' : Ω} (hy : y ∈ 𝒲.H) (hy' : y' ∈ 𝒲.H) :
    y * y' ∈ 𝒲.H ∧ residue_coordinate 𝒲 (y * y') = residue_coordinate 𝒲 y + residue_coordinate 𝒲 y' := by
  obtain ⟨hm, hs⟩ := 𝒲.mul y hy y' hy'
  refine ⟨hm, ?_⟩
  have h0 : IsLocalRing.residue O (valuation_chart_coordinate 𝒲 (y * y') - valuation_chart_coordinate 𝒲 y - valuation_chart_coordinate 𝒲 y') = 0 := by
    refine (valuation_lt_one_iff_residue_zero O _).1 ?_
    simpa [valuation_coordinate_eq 𝒲 hm, valuation_coordinate_eq 𝒲 hy, valuation_coordinate_eq 𝒲 hy'] using hs
  simp only [map_sub] at h0
  unfold residue_coordinate
  linear_combination h0

lemma one_mem' : (1 : Ω) ∈ 𝒲.H ∧ residue_coordinate 𝒲 1 = 0 := valuation_algebraic_unit_bound 𝒲 (map_one _)

lemma residue_coordinate_neg_one : (-1 : Ω) ∈ 𝒲.H ∧ residue_coordinate 𝒲 (-1) = 0 :=
  valuation_algebraic_unit_bound 𝒲 (by rw [Valuation.map_neg, map_one])

lemma residue_coordinate_inv {y : Ω} (hy : y ∈ 𝒲.H) : y⁻¹ ∈ 𝒲.H ∧ residue_coordinate 𝒲 y⁻¹ = -residue_coordinate 𝒲 y := by
  have hi := 𝒲.inv y hy
  refine ⟨hi, ?_⟩
  have h := (residue_coordinate_mul 𝒲 hy hi).2
  rw [mul_inv_cancel₀ (ne_zero_of_mem_uicc 𝒲 hy), (one_mem' 𝒲).2] at h
  linear_combination -h

lemma residue_coordinate_pow {y : Ω} (hy : y ∈ 𝒲.H) (k : ℕ) :
    y ^ k ∈ 𝒲.H ∧ residue_coordinate 𝒲 (y ^ k) = k * residue_coordinate 𝒲 y := by
  induction k with
  | zero => simpa using one_mem' 𝒲
  | succ k ih =>
    obtain ⟨hm, he⟩ := residue_coordinate_mul 𝒲 ih.1 hy
    rw [pow_succ]
    refine ⟨hm, ?_⟩
    rw [he, ih.2]
    push_cast
    ring

lemma residue_coordinate_prod {ι : Type} (s : Finset ι) (f : ι → Ω) (hf : ∀ i ∈ s, f i ∈ 𝒲.H) :
    (∏ i ∈ s, f i) ∈ 𝒲.H ∧ residue_coordinate 𝒲 (∏ i ∈ s, f i) = ∑ i ∈ s, residue_coordinate 𝒲 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one_mem' 𝒲
  | insert a s ha ih =>
    have ih' := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    obtain ⟨hm, he⟩ := residue_coordinate_mul 𝒲 (hf a (Finset.mem_insert_self a s)) ih'.1
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact ⟨hm, by rw [he, ih'.2]⟩

lemma valuation_mul_character_lt_one {b : Ω} (hb : b ∈ O) (hH : b ∈ 𝒲.H) : O.valuation (b * 𝒲.ch b) < 1 := by
  have hle := (O.valuation_le_one_iff b).2 hb
  rcases hle.lt_or_eq with hlt | heq
  · rw [mul_comm]
    exact valuation_mul_lt_one_of_mem_2 O ((O.valuation_le_one_iff _).2 (𝒲.integral b hH)) hlt
  · exact valuation_mul_lt_one_of_mem_2 O hle (𝒲.unit b heq).2

lemma valuation_mul_lt_one_of_residue {b : Ω} (hb : b ∈ O) (hH : b ∈ 𝒲.H) (T : O)
    (hT : IsLocalRing.residue O T = residue_coordinate 𝒲 b) : O.valuation (b * T) < 1 := by
  have h1 : O.valuation ((T : Ω) - 𝒲.ch b) < 1 := by
    rw [← valuation_coordinate_eq 𝒲 hH]
    refine (valuation_lt_one_iff_residue_zero O (T - valuation_chart_coordinate 𝒲 b)).2 ?_
    rw [map_sub, hT, residue_coordinate, sub_self]
  have h2 : b * T = b * ((T : Ω) - 𝒲.ch b) + b * 𝒲.ch b := by ring
  rw [h2]
  exact Valuation.map_add_lt _ (valuation_mul_lt_one_of_mem_2 O ((O.valuation_le_one_iff b).2 hb) h1)
    (valuation_mul_character_lt_one 𝒲 hb hH)

end Valued

section h_arg_13958

variable {Ω : Type} [Field Ω] [CharZero Ω] (D : Derivation ℚ Ω Ω)

lemma derivation_mul_div_mul {x y : Ω} (hx : x ≠ 0) (hy : y ≠ 0) :
    D (x * y) / (x * y) = D x / x + D y / y := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

lemma log_deriv_inv_8 {x : Ω} (hx : x ≠ 0) : D x⁻¹ / x⁻¹ = -(D x / x) := by
  rw [Derivation.leibniz_inv, smul_eq_mul]
  field_simp

lemma log_derivative_pow_1 {x : Ω} (hx : x ≠ 0) (k : ℕ) : D (x ^ k) / x ^ k = k * (D x / x) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, derivation_mul_div_mul D (pow_ne_zero k hx) hx, ih]
    push_cast
    ring

lemma log_deriv_prod {ι : Type} (s : Finset ι) (f : ι → Ω) (hf : ∀ i ∈ s, f i ≠ 0) :
    D (∏ i ∈ s, f i) / ∏ i ∈ s, f i = ∑ i ∈ s, D (f i) / f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ih' := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      derivation_mul_div_mul D (hf a (Finset.mem_insert_self a s))
        (Finset.prod_ne_zero_iff.2 fun i hi => hf i (Finset.mem_insert_of_mem hi)), ih']

end h_arg_13958

section GradedCoefficientSystem

variable {K : Type} [Field K] {c : ℕ}

lemma aeval_fraction_generators (y : Fin c → K) (b₀ : K) (b : Fin c → K) :
    aeval y (affine_linear_polynomial b₀ b) = b₀ + ∑ j, b j * y j := by
  simp [affine_linear_polynomial]

lemma weighted_matrix_sum_linear {ι : Type} (s : Finset ι) (a : ι → Fin c → K) :
    ∑ l ∈ s, affine_linear_polynomial 0 (a l) = affine_linear_polynomial 0 (fun j => ∑ l ∈ s, a l j) := by
  simp only [affine_linear_polynomial, map_zero, zero_add, map_sum, Finset.sum_mul]
  exact Finset.sum_comm

def coordinate_relation_poly (κ : Fin c → K) (j₀ : Fin c) (j : Fin c) : MvPolynomial (Fin c) K :=
  if j = j₀ then C (-(κ j₀)⁻¹) * (1 + ∑ j' ∈ Finset.univ.erase j₀, C (κ j') * X j') else X j

lemma aeval_affine_pivot_eq_zero (κ : Fin c → K) (j₀ : Fin c) (hκ : κ j₀ ≠ 0) :
    aeval (coordinate_relation_poly κ j₀) (affine_linear_polynomial 1 κ) = 0 := by
  rw [affine_linear_polynomial, map_add, map_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
  have hs : ∑ j ∈ Finset.univ.erase j₀, aeval (coordinate_relation_poly κ j₀) (C (κ j) * X j) =
      ∑ j' ∈ Finset.univ.erase j₀, C (κ j') * X j' := by
    refine Finset.sum_congr rfl fun j hj => ?_
    simp [coordinate_relation_poly, Finset.ne_of_mem_erase hj]
  rw [hs]
  have hC : C (κ j₀) * C (-(κ j₀)⁻¹) = (-1 : MvPolynomial (Fin c) K) := by
    rw [← map_mul, mul_neg, mul_inv_cancel₀ hκ, map_neg, map_one]
  simp only [coordinate_relation_poly, ↓reduceIte, map_mul, aeval_C, aeval_X, algebraMap_eq, map_one]
  linear_combination (1 + ∑ j' ∈ Finset.univ.erase j₀, C (κ j') * X j') * hC

lemma coeff_eq_mul_of_affine_vanishing (κ : Fin c → K) (j₀ : Fin c) (hκ : κ j₀ ≠ 0) (b₀ : K)
    (b : Fin c → K) (h : aeval (coordinate_relation_poly κ j₀) (affine_linear_polynomial b₀ b) = 0) : ∀ j, b j = b₀ * κ j := by
  classical
  have hx : ∀ x : Fin c → K,
      b₀ + b j₀ * (-(κ j₀)⁻¹ * (1 + ∑ j' ∈ Finset.univ.erase j₀, κ j' * x j'))
      + ∑ j ∈ Finset.univ.erase j₀, b j * x j = 0 := by
    intro x
    have h1 := congrArg (aeval x) h
    rw [← AlgHom.comp_apply, comp_aeval, aeval_fraction_generators, map_zero] at h1
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)] at h1
    have hs : ∑ j ∈ Finset.univ.erase j₀, b j * aeval x (coordinate_relation_poly κ j₀ j) =
        ∑ j ∈ Finset.univ.erase j₀, b j * x j := by
      refine Finset.sum_congr rfl fun j hj => ?_
      simp [coordinate_relation_poly, Finset.ne_of_mem_erase hj]
    rw [hs] at h1
    simpa [coordinate_relation_poly, ← add_assoc] using h1
  have h0 := hx 0
  simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero] at h0
  have hb₀ : b j₀ = b₀ * κ j₀ := by
    field_simp at h0
    linear_combination -h0
  intro j
  by_cases hj : j = j₀
  · subst hj; exact hb₀
  have h1 := hx (Pi.single j 1)
  have hs1 : ∑ j' ∈ Finset.univ.erase j₀, κ j' * (Pi.single j (1 : K) : Fin c → K) j' = κ j := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro j' _ hj'; simp [hj']
    · intro hj'; exact absurd (Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩) hj'
  have det_eq_weight_two_minor : ∑ j' ∈ Finset.univ.erase j₀, b j' * (Pi.single j (1 : K) : Fin c → K) j' = b j := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro j' _ hj'; simp [hj']
    · intro hj'; exact absurd (Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩) hj'
  rw [hs1, det_eq_weight_two_minor, hb₀] at h1
  field_simp at h1
  linear_combination h1

lemma affine_factor_pivot_specialization {n : ℕ} (L : Fin n → MvPolynomial (Fin c) K) (a : Fin n → Fin c → K)
    (S : Finset (Fin n)) (κ : Fin c → K) (j₀ : Fin c) (hκ : κ j₀ ≠ 0)
    (hS : ∀ l ∈ S, L l = affine_linear_polynomial 1 κ)
    (hT : ∀ l ∉ S, ∃ b₀ b, L l = affine_linear_polynomial b₀ b ∧ ¬ ∀ j, b j = b₀ * κ j)
    (hsum : ∑ l, affine_linear_polynomial 0 (a l) * ∏ k ∈ Finset.univ.erase l, L k = 0) :
    ∑ l ∈ S, a l j₀ = 0 := by
  classical
  have h_ne_zero_1086 : affine_linear_polynomial 1 κ ≠ 0 := fun h => by
    have := congrArg (aeval (0 : Fin c → K)) h
    rw [aeval_fraction_generators, map_zero] at this
    simp at this
  have h_ne_zero_883 : ∀ l ∉ S, aeval (coordinate_relation_poly κ j₀) (L l) ≠ 0 := by
    intro l hl h
    obtain ⟨b₀, b, hL, hb⟩ := hT l hl
    rw [hL] at h
    exact hb (coeff_eq_mul_of_affine_vanishing κ j₀ hκ b₀ b h)
  have h_ne_zero_522 : ∀ l ∉ S, L l ≠ 0 := fun l hl h => h_ne_zero_883 l hl (by rw [h, map_zero])
  set m := S.card
  have height_bound_prod : ∏ k, L k = affine_linear_polynomial 1 κ ^ m * ∏ k ∈ Sᶜ, L k := by
    rw [← Finset.prod_mul_prod_compl S, Finset.prod_congr rfl hS, Finset.prod_const]
  rcases S.eq_empty_or_nonempty with hS0 | eva_108
  · simp [hS0]
  have ten_101 : affine_linear_polynomial 1 κ ^ m = affine_linear_polynomial 1 κ ^ (m - 1) * affine_linear_polynomial 1 κ := by
    rw [← pow_succ, Nat.sub_add_cancel (Finset.card_pos.2 eva_108)]
  have h_mem_61 : ∀ l ∈ S,
      ∏ k ∈ Finset.univ.erase l, L k = affine_linear_polynomial 1 κ ^ (m - 1) * ∏ k ∈ Sᶜ, L k := by
    intro l hl
    apply mul_right_cancel₀ h_ne_zero_1086
    have h1 : (∏ k ∈ Finset.univ.erase l, L k) * L l = ∏ k, L k :=
      Finset.prod_erase_mul _ _ (Finset.mem_univ l)
    rw [hS l hl, height_bound_prod, ten_101] at h1
    rw [h1]
    ring
  have h_mem_1129 : ∀ l ∈ Sᶜ,
      ∏ k ∈ Finset.univ.erase l, L k = affine_linear_polynomial 1 κ ^ m * ∏ k ∈ Sᶜ.erase l, L k := by
    intro l hl
    apply mul_right_cancel₀ (h_ne_zero_522 l (Finset.mem_compl.1 hl))
    rw [Finset.prod_erase_mul _ _ (Finset.mem_univ l), height_bound_prod, mul_assoc,
      Finset.prod_erase_mul _ _ hl]
  have hsplit : ∑ l, affine_linear_polynomial 0 (a l) * ∏ k ∈ Finset.univ.erase l, L k = affine_linear_polynomial 1 κ ^ (m - 1) *
      (affine_linear_polynomial 0 (fun j => ∑ l ∈ S, a l j) * ∏ k ∈ Sᶜ, L k +
        affine_linear_polynomial 1 κ * ∑ l ∈ Sᶜ, affine_linear_polynomial 0 (a l) * ∏ k ∈ Sᶜ.erase l, L k) := by
    have e1 : ∑ l ∈ S, affine_linear_polynomial 0 (a l) * ∏ k ∈ Finset.univ.erase l, L k =
        ∑ l ∈ S, affine_linear_polynomial 0 (a l) * (affine_linear_polynomial 1 κ ^ (m - 1) * ∏ k ∈ Sᶜ, L k) :=
      Finset.sum_congr rfl fun l hl => by rw [h_mem_61 l hl]
    have e2 : ∑ l ∈ Sᶜ, affine_linear_polynomial 0 (a l) * ∏ k ∈ Finset.univ.erase l, L k =
        ∑ l ∈ Sᶜ, affine_linear_polynomial 0 (a l) * (affine_linear_polynomial 1 κ ^ m * ∏ k ∈ Sᶜ.erase l, L k) :=
      Finset.sum_congr rfl fun l hl => by rw [h_mem_1129 l hl]
    rw [← Finset.sum_add_sum_compl S, e1, e2, ← weighted_matrix_sum_linear, mul_add, Finset.sum_mul,
      Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun l _ => by ring
    · exact Finset.sum_congr rfl fun l _ => by rw [ten_101]; ring
  rw [hsplit] at hsum
  have h2 := (mul_eq_zero.1 hsum).resolve_left (pow_ne_zero _ h_ne_zero_1086)
  have h3 := congrArg (aeval (coordinate_relation_poly κ j₀)) h2
  rw [map_add, map_mul, map_mul, aeval_affine_pivot_eq_zero κ j₀ hκ, zero_mul, add_zero, map_zero] at h3
  have hR : aeval (coordinate_relation_poly κ j₀) (∏ k ∈ Sᶜ, L k) ≠ 0 := by
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.2 fun l hl => h_ne_zero_883 l (Finset.mem_compl.1 hl)
  have h4 := (mul_eq_zero.1 h3).resolve_right hR
  simpa using coeff_eq_mul_of_affine_vanishing κ j₀ hκ 0 _ h4 j₀

end GradedCoefficientSystem

end resultant_valuation_bound_1

end w_arith.V.number_field_polynomial_2
