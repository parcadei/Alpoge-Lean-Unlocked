import P.ValuationOperatorBounds_M03121

noncomputable section

namespace w_arith.LevelSeven_1.Field

open Classical MvPolynomial w_arith.PolyValuations w_arith.BaseValGeom w_arith.LevelSeven_1.ExplicitInequalities_1 IntermediateField NumberField Height Module
open IsDedekindDomain ValueGroupArithmetic

namespace LevelSevenFields

def complex_extension_relation {L : Type} [Field L] [Algebra ℂ L] (x e : L) : Prop :=
  @IsIntegral (Polynomial ℂ) L _ _ (Polynomial.aeval x).toRingHom.toAlgebra e

def bounded_polynomial_relation (n : ℕ) (f : Polynomial ℤ) {L : Type} [Field L] [Algebra ℂ L] (x y : L) (B : ℕ) (e : L) : Prop :=
  ∃ P : MvPolynomial (Fin 2) ℂ, P.totalDegree ≤ B ∧ aeval ![x, y] P = Polynomial.aeval x f ^ (2 * n ^ 2) * e

def complex_algebraic_relation (n : ℕ) (f : Polynomial ℤ) {L : Type} [Field L] [Algebra ℂ L] (x y e : L) : Prop :=
  bounded_polynomial_relation n f x y (degree_expression_le_exp n) e ∧ ∃ r : Fin n → Polynomial ℂ, (∀ j, (r j).natDegree ≤ degree_expression_le_exp n) ∧
    e ^ n + ∑ j, Polynomial.aeval x (r j) * e ^ (j : ℕ) = 0

def auxiliary_coefficient_relations (n : ℕ) (c : Fin 4 → Fin 3 → ℤ) (f : Polynomial ℤ) {L : Type} [Field L] [Algebra ℂ L] (x y ϖ : L)
    (ε : Fin 4 → Fin 7 → L) : Prop :=
  ∃ (γ η : L) (E : Fin 4 → Fin 7 → Fin 4 → L), complex_algebraic_relation n f x y γ ∧ complex_algebraic_relation n f x y η ∧
    (∀ i a j, complex_algebraic_relation n f x y (E i a j)) ∧ ϖ ^ n = Polynomial.aeval x f * γ ∧
    ∑ i, ∑ a, ε i a = 1 + Polynomial.aeval x f * η ∧
    ∀ i a, a ≠ 0 → ε i a * polynomial_expression_bound_map_of_monomials c 1 x y i = ϖ * E i a 0 + Polynomial.aeval x f * E i a 1 ∧
      ε i a * ϖ ^ (a : ℕ) = polynomial_expression_bound_map_of_monomials c 1 x y i * E i a 2 + Polynomial.aeval x f ^ 7 * E i a 3

def auxiliary_polynomial_relations (n : ℕ) (f : Polynomial ℤ) {L : Type} [Field L] [Algebra ℂ L] (x y ϖ : L) (ε : Fin 4 → Fin 7 → L) :
    Prop :=
  ∃ (A U : MvPolynomial (Fin 2) ℂ) (r : Polynomial ℂ) (E : Fin 4 → Fin 7 → Fin 2 → L),
    (∀ i a j, complex_algebraic_relation n f x y (E i a j)) ∧ A.totalDegree ≤ degree_expression_le_exp n ∧ U.totalDegree ≤ degree_expression_le_exp n ∧
    A.totalDegree + 2 * scale_dominates_zero n < scale_dominates_zero n * f.natDegree ∧ r.Monic ∧ r.natDegree ≤ degree_expression_le_exp n ∧
    aeval ![x, y] U * aeval ![x, y] A = Polynomial.aeval x r ∧
    ∀ i a, ε i a * aeval ![x, y] A = ϖ ^ (scale_dominates_zero n / encard_ge_of_short_vector a) * E i a 0 + Polynomial.aeval x f ^ scale_dominates_zero n * E i a 1

def plane_curve_relation_1 (n : ℕ) (c : Fin 4 → Fin 3 → ℤ) (f : Polynomial ℤ) {L : Type} [Field L] [Algebra ℂ L] (x y : L) :
    Prop :=
  ∃ (ϖ : L) (ε : Fin 4 → Fin 7 → L), complex_algebraic_relation n f x y ϖ ∧ (∀ i a, complex_algebraic_relation n f x y (ε i a)) ∧
    auxiliary_coefficient_relations n c f x y ϖ ε ∧ auxiliary_polynomial_relations n f x y ϖ ε

def bivariate_point_condition (Φ : MvPolynomial (Fin 2) ℂ) {L : Type} [Field L] [Algebra ℂ L] (x y : L) : Prop :=
  ∀ P : MvPolynomial (Fin 2) ℂ, aeval ![x, y] P = 0 → Φ ∣ P

def plane_curve_relation (n : ℕ) (Φ : MvPolynomial (Fin 2) ℂ) (f : Polynomial ℤ) {L : Type} [Field L] [Algebra ℂ L]
    (x y : L) : Prop :=
  ∀ e, complex_extension_relation x e → ∃ P : MvPolynomial (Fin 2) ℂ, (∀ m ∈ P.support, m 1 < Φ.totalDegree) ∧
    aeval ![x, y] P = Polynomial.aeval x f ^ (2 * n ^ 2) * e

def integer_polynomial_pair_condition (n : ℕ) (f : Polynomial ℤ) {L : Type} [Field L] [Algebra ℂ L] (x y : L) : Prop :=
  ∀ e, complex_extension_relation x e → ∀ m : ℕ, ∃ e' w, complex_extension_relation x e' ∧ complex_extension_relation x w ∧ e = e' + Polynomial.aeval x f ^ m * w ∧
    bounded_polynomial_relation n f x y ((m + 2 * n ^ 2) * f.natDegree + n) e'

def bounded_relation_of_bivariate_evaluation (n : ℕ) (f : Polynomial ℤ) {L : Type} [Field L] [Algebra ℂ L] (x y : L) : Prop :=
  ∀ e, complex_extension_relation x e → ∀ (G : Polynomial ℂ) (Q : MvPolynomial (Fin 2) ℂ) (B : ℕ), G ≠ 0 → Q.totalDegree ≤ B →
    aeval ![x, y] Q = Polynomial.aeval x G * (Polynomial.aeval x f ^ (2 * n ^ 2) * e) → bounded_polynomial_relation n f x y B e

def polynomial_pair_relation_1 (n : ℕ) (f : Polynomial ℤ) {L : Type} [Field L] [Algebra ℂ L] (x y : L) : Prop :=
  ∀ e (D : ℕ), complex_extension_relation x e → bounded_polynomial_relation n f x y D e → n * (D + n) ≤ degree_expression_le_exp n → complex_algebraic_relation n f x y e

def bounded_monic_multiple (n : ℕ) {L : Type} [Field L] [Algebra ℂ L] (x y : L) : Prop :=
  ∀ A : MvPolynomial (Fin 2) ℂ, aeval ![x, y] A ≠ 0 → ∃ (U : MvPolynomial (Fin 2) ℂ) (r : Polynomial ℂ),
    r.Monic ∧ aeval ![x, y] U * aeval ![x, y] A = Polynomial.aeval x r ∧
    U.totalDegree ≤ 2 * n * (A.totalDegree + n) ∧ r.natDegree ≤ n * (A.totalDegree + n)

def valuation_test_family (f : Polynomial ℤ) {L : Type} [Field L] [Algebra ℂ L] (x : L) (T : Finset (Valuation L Γ)) : Prop :=
  ∀ v, v ∈ T ↔ Place_1 ℂ v ∧ (∃ t, sum_109 (v t) = 1) ∧ v (Polynomial.aeval x f) < 1

def valuation_classification_condition (c : Fin 4 → Fin 3 → ℤ) {L : Type} [Field L] [Algebra ℂ L] (x y : L) (T : Finset (Valuation L Γ))
    (cl : Valuation L Γ → Fin 4 × Fin 7) : Prop :=
  ∀ v ∈ T, ((cl v).2 = 0 ∨ sum_109 (v (polynomial_expression_bound_map_of_monomials c 1 x y (cl v).1)) = (cl v).2) ∧ ∀ g : Fin 2 → L,
    (∀ j, v (g j) ≤ 1) → ∃ q : Fin 2 → ℂ, q ≠ 0 ∧ v (∑ j, q j • g j) < 1

def polynomial_place_condition_1 (f : Polynomial ℤ) {L : Type} [Field L] [Algebra ℂ L] (x : L) (T : Finset (Valuation L Γ)) :
    Prop :=
  ∀ u w : L, complex_extension_relation x u → complex_extension_relation x w → ∀ m : ℕ, (∀ v ∈ T, u = 0 ∨ (w ≠ 0 ∧ sum_109 (v w) ≤ sum_109 (v u)) ∨
    (m : ℤ) * sum_109 (v (Polynomial.aeval x f)) ≤ sum_109 (v u)) →
    ∃ b c, complex_extension_relation x b ∧ complex_extension_relation x c ∧ u = w * b + Polynomial.aeval x f ^ m * c

def polynomial_place_condition (Φ : MvPolynomial (Fin 2) ℂ) (f : Polynomial ℤ) {L : Type} [Field L] [Algebra ℂ L] (x : L)
    (T : Finset (Valuation L Γ)) : Prop :=
  (∀ v ∈ T, ∀ e, complex_extension_relation x e → v e ≤ 1) ∧ (∀ v ∈ T, sum_109 (v (Polynomial.aeval x f)) ≤ Φ.totalDegree) ∧
  ∀ (τ : Valuation L Γ → L) (m : ℕ), (∀ v ∈ T, v (τ v) ≤ 1) →
    ∃ e, complex_extension_relation x e ∧ ∀ v ∈ T, e = τ v ∨ (m : ℤ) ≤ sum_109 (v (e - τ v))

def valuation_coloring_condition (n : ℕ) (f : Polynomial ℤ) {L : Type} [Field L] [Algebra ℂ L] (x y : L) (T : Finset (Valuation L Γ))
    (cl : Valuation L Γ → Fin 4 × Fin 7) : Prop :=
  ∃ A : MvPolynomial (Fin 2) ℂ, A.totalDegree + 2 * scale_dominates_zero n < scale_dominates_zero n * f.natDegree ∧ aeval ![x, y] A ≠ 0 ∧
    ∀ v ∈ T, ((scale_dominates_zero n / encard_ge_of_short_vector (cl v).2 : ℕ) : ℤ) ≤ sum_109 (v (aeval ![x, y] A))

def valuation_set_relation (n : ℕ) (f : Polynomial ℤ) {L : Type} [Field L] [Algebra ℂ L] (x y : L) (T : Finset (Valuation L Γ)) :
    Prop :=
  ∀ u w : L, complex_extension_relation x u → complex_extension_relation x w → ∀ m rational_matrix_prime_condition map_mem_valuation_subring_of_integrality : ℕ, bounded_polynomial_relation n f x y rational_matrix_prime_condition u → bounded_polynomial_relation n f x y map_mem_valuation_subring_of_integrality w → m ≤ scale_dominates_zero n →
    rational_matrix_prime_condition + map_mem_valuation_subring_of_integrality ≤ 10 ^ 5 * n ^ 6 → (∀ v ∈ T, u = 0 ∨ (w ≠ 0 ∧ sum_109 (v w) ≤ sum_109 (v u)) ∨
      (m : ℤ) * sum_109 (v (Polynomial.aeval x f)) ≤ sum_109 (v u)) →
    ∃ b c, complex_algebraic_relation n f x y b ∧ complex_algebraic_relation n f x y c ∧ u = w * b + Polynomial.aeval x f ^ m * c

def classified_places_condition (n : ℕ) (f : Polynomial ℤ) {L : Type} [Field L] [Algebra ℂ L] (x y : L)
    (T : Finset (Valuation L Γ)) (cl : Valuation L Γ → Fin 4 × Fin 7) (ϖ : L) (ε : Fin 4 → Fin 7 → L) : Prop :=
  complex_extension_relation x ϖ ∧ bounded_polynomial_relation n f x y (30 * n ^ 4) ϖ ∧ complex_algebraic_relation n f x y ϖ ∧
  (∀ i a, complex_extension_relation x (ε i a) ∧ bounded_polynomial_relation n f x y (1600 * n ^ 4) (ε i a) ∧ complex_algebraic_relation n f x y (ε i a)) ∧
  ∀ v ∈ T, sum_109 (v ϖ) = 1 ∧ ∀ i a, (cl v = (i, a) → ε i a = 1 ∨ (scale_dominates_zero n : ℤ) ≤ sum_109 (v (ε i a - 1))) ∧
    (cl v ≠ (i, a) → ε i a = 0 ∨ (scale_dominates_zero n : ℤ) ≤ sum_109 (v (ε i a)))

theorem binary_exponent_sum (m : Fin 2 →₀ ℕ) : (m.sum fun _ e => e) = m 0 + m 1 := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]

theorem aeval_binary_eq_sum_support {R L : Type} [CommRing R] [Field L] [Algebra R L] (x y : L)
    (Q : MvPolynomial (Fin 2) R) :
    aeval ![x, y] Q = ∑ s ∈ Q.support, algebraMap R L (Q.coeff s) * (x ^ (s 0) * y ^ (s 1)) := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  simp [Fin.prod_univ_two]

theorem support_exponent_sum_le_total_degree {R : Type} [CommSemiring R] (Q : MvPolynomial (Fin 2) R)
    (s : Fin 2 →₀ ℕ) (hs : s ∈ Q.support) : s 0 + s 1 ≤ Q.totalDegree := by
  have := MvPolynomial.le_totalDegree hs
  rwa [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at this

theorem prime_ideal_multiplicity_bound {R : Type} [CommRing R] [IsDedekindDomain R] {u w g : R} (hu : u ≠ 0)
    (hg : g ≠ 0) (h : ∀ P : IsDedekindDomain.HeightOneSpectrum R, g ∈ P.asIdeal →
      (w ≠ 0 ∧ multiplicity P.asIdeal (Ideal.span {w}) ≤ multiplicity P.asIdeal (Ideal.span {u})) ∨
      multiplicity P.asIdeal (Ideal.span {g}) ≤ multiplicity P.asIdeal (Ideal.span {u})) :
    ∃ b c, u = w * b + g * c := by
  have hgs : Ideal.span {g} ≠ ⊥ := by simpa using hg
  have hus : Ideal.span {u} ≠ ⊥ := by simpa using hu
  have hI : Ideal.span {w} ⊔ Ideal.span {g} ≠ ⊥ := ne_bot_of_le_ne_bot hgs le_sup_right
  have hdvd : Ideal.span {w} ⊔ Ideal.span {g} ∣ Ideal.span {u} := by
    rw [UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors hI hus,
      Multiset.le_iff_count]
    intro K
    by_cases hK : K ∈ UniqueFactorizationMonoid.normalizedFactors (Ideal.span {w} ⊔ Ideal.span {g})
    · have hpr : Prime K := UniqueFactorizationMonoid.prime_of_normalized_factor K hK
      have h_loc_1715 : K ≠ ⊥ := hpr.ne_zero
      let P : IsDedekindDomain.HeightOneSpectrum R := ⟨K, Ideal.isPrime_of_prime hpr, h_loc_1715⟩
      change Multiset.count P.asIdeal _ ≤ Multiset.count P.asIdeal _
      rw [P.count_normalizedFactors_eq_multiplicity hI,
        P.count_normalizedFactors_eq_multiplicity hus]
      have h_loc_22278 := P.multiplicity_le_of_ideal_ge
        (le_sup_right : Ideal.span {g} ≤ Ideal.span {w} ⊔ Ideal.span {g}) hgs
      by_cases h_loc_5630 : g ∈ P.asIdeal
      · rcases h P h_loc_5630 with ⟨hw, hwu⟩ | hgu
        · have hws : Ideal.span {w} ≠ ⊥ := by simpa using hw
          exact (P.multiplicity_le_of_ideal_ge
            (le_sup_left : Ideal.span {w} ≤ Ideal.span {w} ⊔ Ideal.span {g}) hws).trans hwu
        · exact h_loc_22278.trans hgu
      · have h0 : multiplicity P.asIdeal (Ideal.span {g}) = 0 := by
          refine multiplicity_eq_zero_of_not_dvd ?_
          rw [Ideal.dvd_span_singleton]
          exact h_loc_5630
        omega
    · rw [Multiset.count_eq_zero.mpr hK]
      exact Nat.zero_le _
  have hmem : u ∈ Ideal.span {w} ⊔ Ideal.span {g} :=
    Ideal.le_of_dvd hdvd (Ideal.mem_span_singleton_self u)
  obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp hmem
  obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.mp hy
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hz
  exact ⟨b, c, by rw [← hyz]; ring⟩

def discrete_order_hom : ℤ →+ ℝ ×ₗ ℤ where
  toFun k := toLex (0, k)
  map_zero' := rfl
  map_add' a b := by
    rw [← toLex_add, Prod.mk_add_mk, add_zero]

def discrete_value_monoid_with_zero_hom_2 : WithZero (Multiplicative ℤ) →*₀ Γ :=
  WithZero.map' (AddMonoidHom.toMultiplicative discrete_order_hom)

theorem discrete_embedding_exp (k : ℤ) :
    discrete_value_monoid_with_zero_hom_2 (WithZero.exp k) =
      ((Multiplicative.ofAdd (toLex ((0 : ℝ), k)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) :=
  rfl

theorem embedded_exponent_first_coordinate_zero (k : ℤ) : sum_109 (discrete_value_monoid_with_zero_hom_2 (WithZero.exp k)) = -k ∧
    eta_100 (discrete_value_monoid_with_zero_hom_2 (WithZero.exp k)) = 0 := by
  rw [discrete_embedding_exp]
  constructor
  · simp only [sum_109, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe]
    rfl
  · simp only [eta_100, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe]
    rfl

theorem valuation_embedding_monotone : Monotone discrete_value_monoid_with_zero_hom_2 := by
  intro a b hab
  rcases eq_or_ne a 0 with rfl | ha
  · rw [map_zero]
    exact zero_le
  have hb : b ≠ 0 := by
    rintro rfl
    exact ha (le_antisymm hab zero_le)
  rw [← WithZero.exp_log ha, ← WithZero.exp_log hb] at hab ⊢
  rw [WithZero.exp_le_exp] at hab
  rw [discrete_embedding_exp, discrete_embedding_exp, WithZero.coe_le_coe, Multiplicative.ofAdd_le,
    Prod.Lex.toLex_le_toLex]
  exact Or.inr ⟨rfl, hab⟩

theorem discrete_embedding_lt_one {a : WithZero (Multiplicative ℤ)} (ha : a < 1) : discrete_value_monoid_with_zero_hom_2 a < 1 := by
  rcases eq_or_ne a 0 with rfl | ha0
  · rw [map_zero]
    exact zero_lt_one
  rw [← WithZero.exp_log ha0] at ha ⊢
  rw [← WithZero.exp_zero, WithZero.exp_lt_exp] at ha
  rw [← map_one discrete_value_monoid_with_zero_hom_2, ← WithZero.exp_zero, discrete_embedding_exp, discrete_embedding_exp,
    WithZero.coe_lt_coe, Multiplicative.ofAdd_lt, Prod.Lex.toLex_lt_toLex]
  exact Or.inr ⟨rfl, ha⟩

def prime_extension_valuation {R : Type} (L : Type) [CommRing R] [IsDedekindDomain R] [Field L] [Algebra R L]
    [IsFractionRing R L] (P : IsDedekindDomain.HeightOneSpectrum R) : Valuation L Γ :=
  (P.valuation L).map discrete_value_monoid_with_zero_hom_2 valuation_embedding_monotone

theorem prime_valuation_uniformizer_exists {R L : Type} [CommRing R] [IsDedekindDomain R] [Field L] [Algebra R L]
    [IsFractionRing R L] (P : IsDedekindDomain.HeightOneSpectrum R) :
    (∀ g, eta_100 (prime_extension_valuation L P g) = 0) ∧ (∃ t, sum_109 (prime_extension_valuation L P t) = 1) ∧
    (∀ r : R, r ≠ 0 →
      sum_109 (prime_extension_valuation L P (algebraMap R L r)) = multiplicity P.asIdeal (Ideal.span {r})) ∧
    (∀ r : R, r ∈ P.asIdeal → prime_extension_valuation L P (algebraMap R L r) < 1) ∧
    (∀ r : R, prime_extension_valuation L P (algebraMap R L r) ≤ 1) := by
  refine ⟨fun g => ?_, ?_, fun r hr => ?_, fun r hr => ?_, fun r => ?_⟩
  · rw [prime_extension_valuation, Valuation.map_apply]
    rcases eq_or_ne (P.valuation L g) 0 with h | h
    · rw [h, map_zero]
      simp [eta_100]
    · rw [← WithZero.exp_log h]
      exact (embedded_exponent_first_coordinate_zero _).2
  · obtain ⟨π, hπ⟩ := P.valuation_exists_uniformizer L
    refine ⟨π, ?_⟩
    rw [prime_extension_valuation, Valuation.map_apply, hπ, (embedded_exponent_first_coordinate_zero _).1]
    rfl
  · rw [prime_extension_valuation, Valuation.map_apply, P.valuation_of_algebraMap,
      P.intValuation_eq_exp_neg_multiplicity hr, (embedded_exponent_first_coordinate_zero _).1, neg_neg]
  · rw [prime_extension_valuation, Valuation.map_apply]
    exact discrete_embedding_lt_one ((P.valuation_lt_one_iff_mem (K := L) r).mpr hr)
  · rw [prime_extension_valuation, Valuation.map_apply, ← map_one discrete_value_monoid_with_zero_hom_2]
    exact valuation_embedding_monotone (P.valuation_le_one (K := L) r)

theorem order_coe_lex_3 (r : ℝ) (k : ℤ) :
    sum_109 ((Multiplicative.ofAdd (toLex (r, k)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) = -k := by
  unfold sum_109
  rw [dite_cond_eq_false (eq_false WithZero.coe_ne_zero), WithZero.unzero_coe]
  simp

theorem vertical_le_vertical_iff (a b : ℤ) :
    ((Multiplicative.ofAdd (toLex ((0 : ℝ), a)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) ≤
      ((Multiplicative.ofAdd (toLex ((0 : ℝ), b)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) ↔ a ≤ b := by
  rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.toLex_le_toLex]
  simp

theorem lex_integer_lt_iff (a b : ℤ) :
    ((Multiplicative.ofAdd (toLex ((0 : ℝ), a)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) <
      ((Multiplicative.ofAdd (toLex ((0 : ℝ), b)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) ↔ a < b := by
  rw [WithZero.coe_lt_coe, Multiplicative.ofAdd_lt, Prod.Lex.toLex_lt_toLex]
  simp

theorem vertical_value_mul (a b : ℤ) :
    ((Multiplicative.ofAdd (toLex ((0 : ℝ), a)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) *
      ((Multiplicative.ofAdd (toLex ((0 : ℝ), b)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) =
      ((Multiplicative.ofAdd (toLex ((0 : ℝ), a + b)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  rw [← WithZero.coe_mul, ← ofAdd_add, ← toLex_add]
  simp

theorem one_eq_lex_zero :
    (1 : Γ) = ((Multiplicative.ofAdd (toLex ((0 : ℝ), (0 : ℤ))) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  rw [← WithZero.coe_one]
  rfl

theorem eq_vertical_value_of_log_eq_zero (γ : Γ) (h0 : γ ≠ 0) (hl : eta_100 γ = 0) :
    γ = ((Multiplicative.ofAdd (toLex ((0 : ℝ), -sum_109 γ)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  obtain ⟨⟨r, k⟩, rfl⟩ : ∃ q : ℝ × ℤ, u = Multiplicative.ofAdd (toLex q) :=
    ⟨ofLex (Multiplicative.toAdd u), by simp⟩
  have hr : r = 0 := by
    unfold eta_100 at hl
    rw [dite_cond_eq_false (eq_false WithZero.coe_ne_zero), WithZero.unzero_coe] at hl
    simpa using hl
  subst hr
  rw [order_coe_lex_3]
  simp

theorem exists_valuation_order {L : Type} [Field L] {v : Valuation L Γ} (wed_100 : ∀ g, eta_100 (v g) = 0) (g : L)
    (hg : g ≠ 0) : ∃ k : ℤ, v g =
      ((Multiplicative.ofAdd (toLex ((0 : ℝ), -k)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) ∧ sum_109 (v g) = k :=
  ⟨sum_109 (v g), eq_vertical_value_of_log_eq_zero (v g) ((Valuation.ne_zero_iff v).mpr hg) (wed_100 g), rfl⟩

theorem order_bound_iff_valuation_le {L : Type} [Field L] {v : Valuation L Γ} (wed_100 : ∀ g, eta_100 (v g) = 0) (g : L)
    (M : ℤ) : (g = 0 ∨ M ≤ sum_109 (v g)) ↔
      v g ≤ ((Multiplicative.ofAdd (toLex ((0 : ℝ), -M)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  by_cases hg : g = 0
  · subst hg
    simp
  · obtain ⟨k, hk, hk'⟩ := exists_valuation_order wed_100 g hg
    rw [hk', hk, vertical_le_vertical_iff]
    simp only [hg, false_or]
    omega

theorem valuation_eq_lex_of_first_zero {L : Type} [Field L] {v : Valuation L Γ} (wed_100 : ∀ g, eta_100 (v g) = 0) :
    (∀ g : L, g ≠ 0 →
      v g = ((Multiplicative.ofAdd (toLex ((0 : ℝ), -sum_109 (v g))) : Multiplicative (ℝ ×ₗ ℤ)) : Γ)) ∧
    (∀ g h : L, g ≠ 0 → h ≠ 0 → sum_109 (v (g * h)) = sum_109 (v g) + sum_109 (v h)) ∧
    (∀ g : L, g ≠ 0 → sum_109 (v g⁻¹) = -sum_109 (v g)) ∧
    (∀ g : L, g ≠ 0 → (v g ≤ 1 ↔ 0 ≤ sum_109 (v g))) ∧
    (∀ g : L, g ≠ 0 → (v g < 1 ↔ 0 < sum_109 (v g))) ∧
    (∀ g : L, g ≠ 0 → (v g = 1 ↔ sum_109 (v g) = 0)) ∧
    (∀ g h : L, g ≠ 0 → h ≠ 0 → (v g ≤ v h ↔ sum_109 (v h) ≤ sum_109 (v g))) ∧
    (∀ (M : ℤ) (g h : L), (g = 0 ∨ M ≤ sum_109 (v g)) → (h = 0 ∨ M ≤ sum_109 (v h)) →
      g + h = 0 ∨ M ≤ sum_109 (v (g + h))) ∧
    ∀ {ι : Type} (S : Finset ι) (g : ι → L) (M : ℤ), (∀ i ∈ S, g i = 0 ∨ M ≤ sum_109 (v (g i))) →
      ∑ i ∈ S, g i = 0 ∨ M ≤ sum_109 (v (∑ i ∈ S, g i)) := by
  refine ⟨fun g hg => eq_vertical_value_of_log_eq_zero (v g) ((Valuation.ne_zero_iff v).mpr hg) (wed_100 g), ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  · intro g h hg hh
    obtain ⟨k, hk, hk'⟩ := exists_valuation_order wed_100 g hg
    obtain ⟨l, hl, hl'⟩ := exists_valuation_order wed_100 h hh
    rw [hk', hl', map_mul, hk, hl, vertical_value_mul, order_coe_lex_3]
    ring
  · intro g hg
    obtain ⟨k, hk, hk'⟩ := exists_valuation_order wed_100 g hg
    obtain ⟨l, hl, hl'⟩ := exists_valuation_order wed_100 g⁻¹ (inv_ne_zero hg)
    have h1 : v (g⁻¹ * g) = 1 := by rw [inv_mul_cancel₀ hg, map_one]
    rw [map_mul, hl, hk, vertical_value_mul, one_eq_lex_zero, WithZero.coe_inj,
      Multiplicative.ofAdd.injective.eq_iff, toLex_inj] at h1
    simp only [Prod.mk.injEq, true_and] at h1
    rw [hk', hl']
    omega
  · intro g hg
    obtain ⟨k, hk, hk'⟩ := exists_valuation_order wed_100 g hg
    rw [hk', hk, one_eq_lex_zero, vertical_le_vertical_iff]
    omega
  · intro g hg
    obtain ⟨k, hk, hk'⟩ := exists_valuation_order wed_100 g hg
    rw [hk', hk, one_eq_lex_zero, lex_integer_lt_iff]
    omega
  · intro g hg
    obtain ⟨k, hk, hk'⟩ := exists_valuation_order wed_100 g hg
    rw [hk', hk, one_eq_lex_zero, WithZero.coe_inj, Multiplicative.ofAdd.injective.eq_iff, toLex_inj]
    simp only [Prod.mk.injEq, true_and]
    omega
  · intro g h hg hh
    obtain ⟨k, hk, hk'⟩ := exists_valuation_order wed_100 g hg
    obtain ⟨l, hl, hl'⟩ := exists_valuation_order wed_100 h hh
    rw [hk', hl', hk, hl, vertical_le_vertical_iff]
    omega
  · intro M g h hg hh
    exact (order_bound_iff_valuation_le wed_100 _ M).2
      (v.map_add_le ((order_bound_iff_valuation_le wed_100 g M).1 hg) ((order_bound_iff_valuation_le wed_100 h M).1 hh))
  · intro ι S g M hS
    exact (order_bound_iff_valuation_le wed_100 _ M).2
      (v.map_sum_le fun i hi => (order_bound_iff_valuation_le wed_100 (g i) M).1 (hS i hi))

theorem valuation_eval_monic_of_one_lt {L : Type} [Field L] (v : Valuation L Γ) (g : Polynomial L) (z : L)
    (hc : ∀ i, v (g.coeff i) ≤ 1) (hl : v g.leadingCoeff = 1) (hz : 1 < v z) :
    v (g.eval z) = v z ^ g.natDegree := by
  rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ]
  have hlead : v (g.coeff g.natDegree * z ^ g.natDegree) = v z ^ g.natDegree := by
    rw [map_mul, map_pow, Polynomial.coeff_natDegree, hl, one_mul]
  rw [← hlead]
  apply Valuation.map_add_eq_of_lt_right
  rw [hlead]
  apply v.map_sum_lt (pow_ne_zero _ (ne_of_gt (lt_trans zero_lt_one hz)))
  intro i hi
  rw [Finset.mem_range] at hi
  rw [map_mul, map_pow]
  calc v (g.coeff i) * v z ^ i ≤ v z ^ i := mul_le_of_le_one_left' (hc i)
    _ < v z ^ g.natDegree := pow_lt_pow_right₀ hz hi

theorem sum_compl_coordinates_zero_eq_zero : sum_109 (0 : Γ) = 0 := by
  simp [sum_109]

theorem valuation_order_pow {L : Type} [Field L] {v : Valuation L Γ} (wed_100 : ∀ g, eta_100 (v g) = 0)
    {t : L} (exc_101 : t ≠ 0) (j : ℕ) : sum_109 (v (t ^ j)) = (j : ℤ) * sum_109 (v t) := by
  obtain ⟨-, hA2, -⟩ := valuation_eq_lex_of_first_zero wed_100
  induction j with
  | zero =>
    have h1 := hA2 1 1 one_ne_zero one_ne_zero
    rw [mul_one] at h1
    simp only [pow_zero, Nat.cast_zero, zero_mul]
    linarith
  | succ j ih =>
    rw [pow_succ, hA2 _ _ (pow_ne_zero _ exc_101) exc_101, ih]
    push_cast
    ring

theorem specialize_degree_and_coeff_1 {R : Type} [CommRing R] (P : MvPolynomial (Fin 2) ℤ) (D : ℕ) (u : R)
    (hP : ∀ m ∈ P.support, m 0 + m 1 ≤ D) :
    (aeval ![Polynomial.C u, Polynomial.X] P).natDegree ≤ D ∧
      (aeval ![Polynomial.C u, Polynomial.X] P).coeff D = (P.coeff (Finsupp.single 1 D) : R) := by
  have hsum : aeval ![Polynomial.C u, Polynomial.X] P = ∑ m ∈ P.support,
      Polynomial.C ((P.coeff m : R) * u ^ (m 0)) * Polynomial.X ^ (m 1) := by
    conv_lhs => rw [P.as_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _), Fin.prod_univ_two]
    simp [Polynomial.C_mul, Polynomial.C_pow, mul_assoc]
  refine ⟨?_, ?_⟩
  · rw [hsum]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
    exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by have := hP m hm; omega)
  · rw [hsum, Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single (Finsupp.single 1 D)]
    · simp
    · intro m hm eva_108
      rw [if_neg]
      intro hD
      have h0 : m 0 = 0 := by have := hP m hm; omega
      apply eva_108
      ext i
      fin_cases i <;> simp [h0, hD]
    · intro hm
      rw [MvPolynomial.notMem_support_iff] at hm
      simp [hm]

theorem aeval_specialize_eq {K E : Type} [Field K] [Field E] [Algebra K E] (x' : K) (y : E)
    (P : MvPolynomial (Fin 2) ℤ) :
    Polynomial.aeval y (aeval ![Polynomial.C x', Polynomial.X] P) =
      aeval ![algebraMap K E x', y] P := by
  rw [show Polynomial.aeval y (aeval ![Polynomial.C x', Polynomial.X] P) =
    ((Polynomial.aeval y).restrictScalars ℤ) (aeval ![Polynomial.C x', Polynomial.X] P) from rfl,
    MvPolynomial.comp_aeval_apply]
  refine congrArg (fun g : Fin 2 → E => aeval g P) (funext fun i => ?_)
  fin_cases i <;> simp

theorem valuation_order_pow_2 {L : Type} [Field L] {v : Valuation L Γ} (wed_100 : ∀ g, eta_100 (v g) = 0)
    (g : L) (hg : g ≠ 0) (n : ℕ) : sum_109 (v (g ^ n)) = n * sum_109 (v g) := by
  induction n with
  | zero =>
    simp only [pow_zero, Nat.cast_zero, zero_mul]
    exact ((valuation_eq_lex_of_first_zero wed_100).2.2.2.2.2.1 1 one_ne_zero).1 (map_one v)
  | succ n ih =>
    rw [pow_succ, (valuation_eq_lex_of_first_zero wed_100).2.1 _ _ (pow_ne_zero n hg) hg, ih]
    push_cast
    ring

theorem compare_valuations_of_order_le {L : Type} [Field L] {v v' : Valuation L Γ} (wed_100 : ∀ g, eta_100 (v g) = 0)
    (hv' : ∀ g, eta_100 (v' g) = 0) (h : ∀ g, v g ≤ 1 → v' g ≤ 1) (g k : L) (hg : g ≠ 0) (hk : k ≠ 0)
    (hle : sum_109 (v k) ≤ sum_109 (v g)) : sum_109 (v' k) ≤ sum_109 (v' g) := by
  obtain ⟨-, m1, ist_101, l1, -⟩ := valuation_eq_lex_of_first_zero wed_100
  obtain ⟨-, dot_product_singleton_words, ite_101, exists_square_decomposition_of_quartic, -⟩ := valuation_eq_lex_of_first_zero hv'
  have hk' : k⁻¹ ≠ 0 := inv_ne_zero hk
  have hgk : g * k⁻¹ ≠ 0 := mul_ne_zero hg hk'
  have h1 : v (g * k⁻¹) ≤ 1 := by
    rw [l1 _ hgk, m1 _ _ hg hk', ist_101 _ hk]
    omega
  have h2 := (exists_square_decomposition_of_quartic _ hgk).1 (h _ h1)
  rw [dot_product_singleton_words _ _ hg hk', ite_101 _ hk] at h2
  omega

theorem exists_separating_element {L : Type} [Field L] {v v' : Valuation L Γ} (wed_100 : ∀ g, eta_100 (v g) = 0)
    (hv' : ∀ g, eta_100 (v' g) = 0) (ht : ∃ t, sum_109 (v t) = 1) (ht' : ∃ t, sum_109 (v' t) = 1) (eva_108 : v ≠ v') :
    ∃ g, v g ≤ 1 ∧ 1 < v' g := by
  by_contra hcon
  push Not at hcon
  obtain ⟨t, ht⟩ := ht
  obtain ⟨t', ht'⟩ := ht'
  have exc_101 : t ≠ 0 := by
    rintro rfl
    simp [sum_109] at ht
  have h_ne_zero_1091 : t' ≠ 0 := by
    rintro rfl
    simp [sum_109] at ht'
  obtain ⟨e1, -, ist_101, l1, -⟩ := valuation_eq_lex_of_first_zero wed_100
  obtain ⟨e2, -, ite_101, exists_square_decomposition_of_quartic, -⟩ := valuation_eq_lex_of_first_zero hv'
  have hk : 0 ≤ sum_109 (v' t) := (exists_square_decomposition_of_quartic t exc_101).1 (hcon t ((l1 t exc_101).2 (by omega)))
  have pos : ∀ g : L, g ≠ 0 → ∀ n : ℕ, sum_109 (v g) = n → sum_109 (v' g) = n * sum_109 (v' t) := by
    intro g hg n hn
    have hp := pow_ne_zero n exc_101
    have q : sum_109 (v (t ^ n)) = n := by rw [valuation_order_pow_2 wed_100 t exc_101, ht, mul_one]
    have a1 := compare_valuations_of_order_le wed_100 hv' hcon g (t ^ n) hg hp (le_of_eq (q.trans hn.symm))
    have a2 := compare_valuations_of_order_le wed_100 hv' hcon (t ^ n) g hp hg (le_of_eq (hn.trans q.symm))
    rw [valuation_order_pow_2 hv' t exc_101] at a1 a2
    exact le_antisymm a2 a1
  have key : ∀ g : L, g ≠ 0 → sum_109 (v' g) = sum_109 (v' t) * sum_109 (v g) := by
    intro g hg
    obtain ⟨n, hn | hn⟩ := Int.eq_nat_or_neg (sum_109 (v g))
    · rw [pos g hg n hn, hn]
      ring
    · have hi := pos g⁻¹ (inv_ne_zero hg) n (by rw [ist_101 g hg, hn, neg_neg])
      rw [ite_101 g hg] at hi
      rw [hn]
      linear_combination (-1 : ℤ) * hi
  have val_151 : sum_109 (v' t) = 1 := by
    have := key t' h_ne_zero_1091
    rw [ht'] at this
    exact Int.eq_one_of_mul_eq_one_right hk this.symm
  apply eva_108
  apply Valuation.ext
  intro g
  by_cases hg : g = 0
  · simp [hg]
  · have e : sum_109 (v' g) = sum_109 (v g) := by rw [key g hg, val_151, one_mul]
    rw [e1 g hg, e2 g hg, e]

theorem place_order_pow {L : Type} [Field L] {u : Valuation L Γ} (hu : ∀ g, eta_100 (u g) = 0)
    {z : L} (hz : z ≠ 0) (m : ℕ) : sum_109 (u (z ^ m)) = m * sum_109 (u z) := by
  induction m with
  | zero =>
    simpa using ((valuation_eq_lex_of_first_zero hu).2.2.2.2.2.1 1 one_ne_zero).1 (map_one u)
  | succ k ih =>
    rw [pow_succ, (valuation_eq_lex_of_first_zero hu).2.1 _ _ (pow_ne_zero _ hz) hz, ih]
    push_cast; ring

theorem order_valuation_pow_1 {L : Type} [Field L] {v : Valuation L Γ} (wed_100 : ∀ g, eta_100 (v g) = 0)
    {g : L} (hg : g ≠ 0) (k : ℕ) : sum_109 (v (g ^ k)) = k * sum_109 (v g) := by
  have fib_100 := valuation_eq_lex_of_first_zero wed_100
  induction k with
  | zero =>
    simp only [pow_zero, Nat.cast_zero, zero_mul]
    exact (fib_100.2.2.2.2.2.1 1 one_ne_zero).1 (map_one v)
  | succ k ih =>
    rw [pow_succ, fib_100.2.1 _ _ (pow_ne_zero _ hg) hg, ih]
    push_cast
    ring

theorem order_valuation_pow {L : Type} [Field L] {v : Valuation L Γ} (wed_100 : ∀ g, eta_100 (v g) = 0)
    {g : L} (hg : g ≠ 0) (k : ℕ) : sum_109 (v (g ^ k)) = k * sum_109 (v g) := by
  obtain ⟨-, hmul, -⟩ := valuation_eq_lex_of_first_zero wed_100
  induction k with
  | zero =>
    have h := hmul 1 1 one_ne_zero one_ne_zero
    rw [mul_one] at h
    simp only [pow_zero, Nat.cast_zero, zero_mul]
    omega
  | succ k ih =>
    rw [pow_succ, hmul _ _ (pow_ne_zero _ hg) hg, ih]
    push_cast
    ring

theorem valuation_order_div {L : Type} [Field L] {v : Valuation L Γ} (wed_100 : ∀ g, eta_100 (v g) = 0)
    {g h : L} (hg : g ≠ 0) (hh : h ≠ 0) : sum_109 (v (g / h)) = sum_109 (v g) - sum_109 (v h) := by
  obtain ⟨-, hmul, hinv, -⟩ := valuation_eq_lex_of_first_zero wed_100
  rw [div_eq_mul_inv, hmul _ _ hg (inv_ne_zero hh), hinv _ hh]
  ring

def integer_valuation_weight (a : ℤ) : Γ :=
  ((Multiplicative.ofAdd (toLex ((0 : ℝ), a)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ)

theorem vertical_value_le_iff {a b : ℤ} : integer_valuation_weight a ≤ integer_valuation_weight b ↔ a ≤ b := by
  simp [integer_valuation_weight, Prod.Lex.toLex_le_toLex]

theorem vertical_value_lt_iff {a b : ℤ} : integer_valuation_weight a < integer_valuation_weight b ↔ a < b := by
  simp [integer_valuation_weight, Prod.Lex.toLex_lt_toLex]

theorem discrete_value_mul (a b : ℤ) : integer_valuation_weight a * integer_valuation_weight b = integer_valuation_weight (a + b) := by
  simp only [integer_valuation_weight, ← WithZero.coe_mul, ← ofAdd_add]
  rw [show toLex ((0 : ℝ), a) + toLex ((0 : ℝ), b) = toLex ((0 : ℝ) + 0, a + b) from rfl, add_zero]

theorem place_value_zero : integer_valuation_weight 0 = 1 := rfl

theorem vertical_representation_of_zero_weight {γ : Γ} (h0 : γ ≠ 0) (hl : eta_100 γ = 0) : γ = integer_valuation_weight (-sum_109 γ) := by
  obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  simp only [eta_100, sum_109, WithZero.coe_ne_zero, not_false_eq_true, dite_eq_right,
    WithZero.unzero_coe] at hl ⊢
  simp only [neg_neg, integer_valuation_weight]
  congr 1
  have hu : u = Multiplicative.ofAdd
      (toLex ((ofLex (Multiplicative.toAdd u)).1, (ofLex (Multiplicative.toAdd u)).2)) := rfl
  conv_lhs => rw [hu]
  rw [hl]

theorem ne_zero_of_order_eq_one_1 {L : Type} [Field L] {v : Valuation L Γ}
    {t : L} (ht : sum_109 (v t) = 1) : t ≠ 0 := by
  rintro rfl
  simp [sum_109] at ht

theorem valuation_sum_eq_dominant_term {L : Type} [Field L] {v : Valuation L Γ} {z : L} (hz : 1 < v z) {ι : Type}
    (s : Finset ι) (b : ι → L) (k : ι → ℕ) (i0 : ι) (mul_vec_mem_kernel : i0 ∈ s) (analytic_polynomial_condition_of_special_linear : v (b i0) = 1)
    (hb : ∀ i ∈ s, i ≠ i0 → k i < k i0 ∧ v (b i) ≤ 1) :
    v (∑ i ∈ s, b i * z ^ k i) = v z ^ k i0 := by
  rw [← Finset.add_sum_erase s _ mul_vec_mem_kernel]
  have hlead : v (b i0 * z ^ k i0) = v z ^ k i0 := by rw [map_mul, analytic_polynomial_condition_of_special_linear, one_mul, map_pow]
  rw [v.map_add_eq_of_lt_left, hlead]
  rw [hlead]
  apply v.map_sum_lt' (pow_pos (zero_lt_one.trans hz) _)
  intro i hi
  obtain ⟨hk, pri_105⟩ := hb i (Finset.mem_of_mem_erase hi) (Finset.ne_of_mem_erase hi)
  rw [map_mul, map_pow]
  calc v (b i) * v z ^ k i ≤ 1 * v z ^ k i := by gcongr
    _ = v z ^ k i := one_mul _
    _ < v z ^ k i0 := pow_lt_pow_right₀ hz hk

theorem short_vector_scale_identity (n : ℕ) (a : Fin 7) : scale_dominates_zero n / encard_ge_of_short_vector a = 84 / encard_ge_of_short_vector a * (n ^ 2 + n + 1) := by
  unfold scale_dominates_zero
  generalize n ^ 2 + n + 1 = R
  fin_cases a <;> simp [encard_ge_of_short_vector] <;> omega

theorem dimension_inequalities {R S de F n : ℕ} (hR : R = n ^ 2 + n + 1) (hde : de ≤ n) (h1 : 0 < de)
    (hs : S + 168 * de < 84 * de * F) :
    R * S < (84 * R * F - 2 * (84 * R) - 1 + 2 - de) * de ∧
      84 * R * F - 2 * (84 * R) - 1 + 2 * (84 * R) < 84 * R * F ∧ 3 ≤ F := by
  have hF : 3 ≤ F := by
    by_contra h
    push Not at h
    have : 84 * de * F ≤ 84 * de * 2 := Nat.mul_le_mul_left _ (by omega)
    omega
  obtain ⟨G, rfl⟩ : ∃ G, F = G + 3 := ⟨F - 3, by omega⟩
  have e0 : 84 * R * (G + 3) = 84 * (R * G) + 252 * R := by ring
  have e1 : 84 * de * (G + 3) = 84 * (de * G) + 252 * de := by ring
  rw [e1] at hs
  rw [e0]
  have hR1 : n ≤ R := by rw [hR]; omega
  have h_lt_229 : de * de < R + de := by
    have : de * de ≤ n * n := Nat.mul_le_mul hde hde
    rw [hR]
    nlinarith
  refine ⟨?_, by omega, by omega⟩
  have e2 : 84 * (R * G) + 252 * R - 2 * (84 * R) - 1 + 2 - de =
      84 * (R * G) + 84 * R + 1 - de := by
    omega
  rw [e2]
  have h_le_4336 : de ≤ 84 * (R * G) + 84 * R + 1 := by omega
  zify [h_le_4336]
  have hS : (S : ℤ) + 1 ≤ 84 * (de * G) + 84 * de := by
    exact_mod_cast (by omega : S + 1 ≤ 84 * (de * G) + 84 * de)
  have h_loc_12616 : (de : ℤ) * de < R + de := by exact_mod_cast h_lt_229
  nlinarith [mul_le_mul_of_nonneg_left hS (by positivity : (0 : ℤ) ≤ R)]

theorem auxiliary_degree_le_exponential {n d m rational_matrix_prime_condition map_mem_valuation_subring_of_integrality : ℕ} (hd : d ≤ 6 * n ^ 2) (hm : m ≤ scale_dominates_zero n)
    (hB : rational_matrix_prime_condition + map_mem_valuation_subring_of_integrality ≤ 10 ^ 5 * n ^ 6) :
    n * (2 * n ^ 2 * d + rational_matrix_prime_condition + map_mem_valuation_subring_of_integrality + ((m + 2 * n ^ 2) * d + n) + n) ≤ degree_expression_le_exp n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  unfold degree_expression_le_exp
  unfold scale_dominates_zero at hm
  have h_le_3771 : m * d ≤ (84 * (n ^ 2 + n + 1)) * (6 * n ^ 2) := Nat.mul_le_mul hm hd
  have entry_bound_and_exists_pullback : n ^ 2 * d ≤ n ^ 2 * (6 * n ^ 2) := Nat.mul_le_mul_left _ hd
  have p1 : n ≤ n ^ 6 := by
    calc n = n ^ 1 := (pow_one n).symm
      _ ≤ n ^ 6 := Nat.pow_le_pow_right hn (by norm_num)
  have p2 : n ^ 2 ≤ n ^ 6 := Nat.pow_le_pow_right hn (by norm_num)
  have projection_eq_of_bracket_eq_zero : n ^ 3 ≤ n ^ 6 := Nat.pow_le_pow_right hn (by norm_num)
  have transpose_mul_form_eq_form_mul : n ^ 4 ≤ n ^ 6 := Nat.pow_le_pow_right hn (by norm_num)
  have combine_arithmetic_bounds : 2 * n ^ 2 * d + rational_matrix_prime_condition + map_mem_valuation_subring_of_integrality + ((m + 2 * n ^ 2) * d + n) + n ≤ 101600 * n ^ 6 := by
    nlinarith
  calc n * (2 * n ^ 2 * d + rational_matrix_prime_condition + map_mem_valuation_subring_of_integrality + ((m + 2 * n ^ 2) * d + n) + n)
      ≤ n * (101600 * n ^ 6) := Nat.mul_le_mul_left _ combine_arithmetic_bounds
    _ ≤ (9 * n) ^ 7 := by ring_nf; nlinarith [Nat.zero_le (n ^ 7)]

theorem order_mul_of_ne_zero_3 (a b : Γ) (ha : a ≠ 0) (hb : b ≠ 0) : sum_109 (a * b) = sum_109 a + sum_109 b := by
  obtain ⟨a', rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨b', rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  simp only [sum_109, ← WithZero.coe_mul, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe,
    toAdd_mul, ofLex_add, Prod.snd_add, neg_add]

theorem le_iff_order_ge_of_log_eq (a b : Γ) (ha : a ≠ 0) (hb : b ≠ 0) (hl : eta_100 a = eta_100 b) :
    a ≤ b ↔ sum_109 b ≤ sum_109 a := by
  obtain ⟨a', rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨b', rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  simp only [eta_100, sum_109, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hl ⊢
  rw [WithZero.coe_le_coe, ← Multiplicative.toAdd_le, Prod.Lex.le_iff, hl]
  constructor
  · rintro (h | ⟨-, h⟩)
    · exact absurd h (lt_irrefl _)
    · omega
  · intro h
    exact Or.inr ⟨rfl, by omega⟩

theorem valuation_le_iff_order_ge {L : Type} [Field L] {v : Valuation L Γ} (wed_100 : ∀ g, eta_100 (v g) = 0) {g h : L}
    (hg : g ≠ 0) (hh : h ≠ 0) : v g ≤ v h ↔ sum_109 (v h) ≤ sum_109 (v g) :=
  le_iff_order_ge_of_log_eq _ _ ((Valuation.ne_zero_iff v).2 hg) ((Valuation.ne_zero_iff v).2 hh)
    ((wed_100 g).trans (wed_100 h).symm)

theorem order_add_lower_bound {L : Type} [Field L] {v : Valuation L Γ} (wed_100 : ∀ g, eta_100 (v g) = 0) {g h : L}
    {k : ℤ} (hg : g = 0 ∨ k ≤ sum_109 (v g)) (hh : h = 0 ∨ k ≤ sum_109 (v h)) :
    g + h = 0 ∨ k ≤ sum_109 (v (g + h)) := by
  by_cases hg0 : g = 0
  · subst hg0
    simpa using hh
  by_cases log_height_linear_family : h = 0
  · subst log_height_linear_family
    simpa using hg
  by_cases hs : g + h = 0
  · exact Or.inl hs
  right
  have hg' := hg.resolve_left hg0
  have hh' := hh.resolve_left log_height_linear_family
  rcases le_max_iff.1 (v.map_add g h) with hm | hm
  · exact hg'.trans ((valuation_le_iff_order_ge wed_100 hs hg0).1 hm)
  · exact hh'.trans ((valuation_le_iff_order_ge wed_100 hs log_height_linear_family).1 hm)

theorem order_bound_of_congruent {L : Type} [Field L] {v : Valuation L Γ} (wed_100 : ∀ g, eta_100 (v g) = 0)
    (h1 : sum_109 (v 1) = 0) {F e e' w τ : L} {k : ℕ} (hF : v F < 1) (hw : v w ≤ 1)
    (he : e = e' + F ^ k * w) (ha : e = τ ∨ (k : ℤ) ≤ sum_109 (v (e - τ))) :
    e' = τ ∨ (k : ℤ) ≤ sum_109 (v (e' - τ)) := by
  have hk : F ^ k * w = 0 ∨ (k : ℤ) ≤ sum_109 (v (F ^ k * w)) := by
    by_cases h0 : F ^ k * w = 0
    · exact Or.inl h0
    right
    have h_irred_35 : F ^ k ≠ 0 := left_ne_zero_of_mul h0
    have hw0 : w ≠ 0 := right_ne_zero_of_mul h0
    rw [map_mul,
      order_mul_of_ne_zero_3 _ _ ((Valuation.ne_zero_iff v).2 h_irred_35) ((Valuation.ne_zero_iff v).2 hw0)]
    have hw' : 0 ≤ sum_109 (v w) := by
      have := (valuation_le_iff_order_ge wed_100 hw0 one_ne_zero).1 (hw.trans_eq (map_one v).symm)
      rwa [h1] at this
    have ten_101 : ∀ j : ℕ, F ^ j ≠ 0 → (j : ℤ) ≤ sum_109 (v (F ^ j)) := by
      intro j
      induction j with
      | zero => intro _; rw [pow_zero, h1]; simp
      | succ j ih =>
        intro hj
        have hF0 : F ≠ 0 := fun h => hj (by simp [h])
        have hj' : F ^ j ≠ 0 := pow_ne_zero _ hF0
        rw [pow_succ, map_mul,
          order_mul_of_ne_zero_3 _ _ ((Valuation.ne_zero_iff v).2 hj') ((Valuation.ne_zero_iff v).2 hF0)]
        have dimension_eq : 1 ≤ sum_109 (v F) := by
          by_contra hc
          have : v 1 ≤ v F := (valuation_le_iff_order_ge wed_100 one_ne_zero hF0).2 (by rw [h1]; omega)
          rw [map_one] at this
          exact absurd hF (not_lt.2 this)
        push_cast
        linarith [ih hj']
    linarith [ten_101 k h_irred_35]
  have hsub : e' - τ = (e - τ) + -(F ^ k * w) := by rw [he]; ring
  have hg : e - τ = 0 ∨ (k : ℤ) ≤ sum_109 (v (e - τ)) := by
    rcases ha with h | h
    · left; rw [h, sub_self]
    · right; exact h
  have hh : -(F ^ k * w) = 0 ∨ (k : ℤ) ≤ sum_109 (v (-(F ^ k * w))) := by
    rcases hk with h | h
    · left; rw [h, neg_zero]
    · right; rwa [Valuation.map_neg]
  rcases order_add_lower_bound wed_100 hg hh with h | h
  · left
    rw [← hsub] at h
    exact sub_eq_zero.1 h
  · right
    rwa [← hsub] at h

theorem quadratic_degree_le_quartic {n d : ℕ} (hd : d ≤ 6 * n ^ 2) : (2 + 2 * n ^ 2) * d + n ≤ 30 * n ^ 4 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp at hd
    simp [hd]
  have h1 : n ≤ n ^ 4 := by
    calc n = n ^ 1 := (pow_one n).symm
      _ ≤ n ^ 4 := Nat.pow_le_pow_right hn (by norm_num)
  have h2 : n ^ 2 ≤ n ^ 4 := Nat.pow_le_pow_right hn (by norm_num)
  calc (2 + 2 * n ^ 2) * d + n ≤ (2 + 2 * n ^ 2) * (6 * n ^ 2) + n := by gcongr
    _ ≤ 30 * n ^ 4 := by nlinarith

theorem scaled_degree_le_quartic {n d : ℕ} (hd : d ≤ 6 * n ^ 2) :
    (scale_dominates_zero n + 2 * n ^ 2) * d + n ≤ 1600 * n ^ 4 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp at hd
    simp [hd]
  have h1 : n ≤ n ^ 4 := by
    calc n = n ^ 1 := (pow_one n).symm
      _ ≤ n ^ 4 := Nat.pow_le_pow_right hn (by norm_num)
  have h2 : n ^ 2 ≤ n ^ 4 := Nat.pow_le_pow_right hn (by norm_num)
  have h3 : n ^ 3 ≤ n ^ 4 := Nat.pow_le_pow_right hn (by norm_num)
  calc (scale_dominates_zero n + 2 * n ^ 2) * d + n ≤ (scale_dominates_zero n + 2 * n ^ 2) * (6 * n ^ 2) + n := by gcongr
    _ ≤ 1600 * n ^ 4 := by unfold scale_dominates_zero; nlinarith

theorem degree_expression_bound {n C : ℕ} (hC : C ≤ 1600) : n * (C * n ^ 4 + n) ≤ degree_expression_le_exp n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have h5 : n ^ 5 ≤ n ^ 7 := Nat.pow_le_pow_right hn (by norm_num)
  have h2 : n ^ 2 ≤ n ^ 7 := Nat.pow_le_pow_right hn (by norm_num)
  have h4 : C * n ^ 5 ≤ 1600 * n ^ 5 := Nat.mul_le_mul_right _ hC
  unfold degree_expression_le_exp
  rw [mul_pow]
  nlinarith

theorem order_coe_lex_2 (a : Multiplicative (ℝ ×ₗ ℤ)) :
    sum_109 (a : Γ) = -(ofLex (Multiplicative.toAdd a)).2 := by
  simp [sum_109]

theorem log_coe_eq_first (a : Multiplicative (ℝ ×ₗ ℤ)) :
    eta_100 (a : Γ) = (ofLex (Multiplicative.toAdd a)).1 := by
  simp [eta_100]

theorem le_iff_order_ge_of_log_zero {γ δ : Γ} (hγ : γ ≠ 0) (hδ : δ ≠ 0) (h_ne_zero_669 : eta_100 γ = 0) (prime_bound_le : eta_100 δ = 0) :
    γ ≤ δ ↔ sum_109 δ ≤ sum_109 γ := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.1 hγ
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.1 hδ
  rw [log_coe_eq_first] at h_ne_zero_669 prime_bound_le
  rw [order_coe_lex_2, order_coe_lex_2, WithZero.coe_le_coe, ← Multiplicative.toAdd_le,
    Prod.Lex.le_iff, h_ne_zero_669, prime_bound_le]
  constructor
  · rintro (h | ⟨-, h⟩)
    · exact absurd h (lt_irrefl _)
    · omega
  · intro h
    exact Or.inr ⟨rfl, by omega⟩

theorem order_mul_4 {γ δ : Γ} (hγ : γ ≠ 0) (hδ : δ ≠ 0) : sum_109 (γ * δ) = sum_109 γ + sum_109 δ := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.1 hγ
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.1 hδ
  rw [← WithZero.coe_mul, order_coe_lex_2, order_coe_lex_2, order_coe_lex_2, toAdd_mul]
  simp only [ofLex_add, Prod.snd_add]
  ring

theorem order_one_12 : sum_109 (1 : Γ) = 0 := by
  rw [← WithZero.coe_one, order_coe_lex_2, toAdd_one, ofLex_zero]
  rfl

def valuation_cutoff {L : Type} [Field L] (v : Valuation L Γ) (N : ℤ) (g : L) : Prop :=
  g = 0 ∨ N ≤ sum_109 (v g)

theorem valuation_cutoff_antitone {L : Type} [Field L] {v : Valuation L Γ} {M N : ℤ} {g : L} (h : M ≤ N)
    (hg : valuation_cutoff v N g) : valuation_cutoff v M g :=
  hg.imp id fun h' => le_trans h h'

theorem valuation_order_antitone {L : Type} [Field L] {v : Valuation L Γ} (wed_100 : ∀ g, eta_100 (v g) = 0) {g h : L}
    (hg : g ≠ 0) (hh : h ≠ 0) (hle : v g ≤ v h) : sum_109 (v h) ≤ sum_109 (v g) :=
  (le_iff_order_ge_of_log_zero ((v.ne_zero_iff).2 hg) ((v.ne_zero_iff).2 hh) (wed_100 g) (wed_100 h)).1 hle

theorem valuation_cutoff_add {L : Type} [Field L] {v : Valuation L Γ} (wed_100 : ∀ g, eta_100 (v g) = 0) {N : ℤ}
    {g h : L} (hg : valuation_cutoff v N g) (hh : valuation_cutoff v N h) : valuation_cutoff v N (g + h) := by
  by_cases hs : g + h = 0
  · exact Or.inl hs
  by_cases hg0 : g = 0
  · rw [hg0, zero_add]; exact hh
  by_cases log_height_linear_family : h = 0
  · rw [log_height_linear_family, add_zero]; exact hg
  have hg' : N ≤ sum_109 (v g) := hg.resolve_left hg0
  have hh' : N ≤ sum_109 (v h) := hh.resolve_left log_height_linear_family
  have hm := v.map_add g h
  rcases le_total (v g) (v h) with hle | hle
  · rw [max_eq_right hle] at hm
    exact Or.inr (le_trans hh' (valuation_order_antitone wed_100 hs log_height_linear_family hm))
  · rw [max_eq_left hle] at hm
    exact Or.inr (le_trans hg' (valuation_order_antitone wed_100 hs hg0 hm))

theorem valuation_cutoff_neg {L : Type} [Field L] {v : Valuation L Γ} {N : ℤ} {g : L}
    (hg : valuation_cutoff v N g) : valuation_cutoff v N (-g) := by
  rcases hg with hg | hg
  · exact Or.inl (by rw [hg, neg_zero])
  · exact Or.inr (by rw [Valuation.map_neg]; exact hg)

theorem valuation_cutoff_sub {L : Type} [Field L] {v : Valuation L Γ} (wed_100 : ∀ g, eta_100 (v g) = 0) {N : ℤ}
    {g h : L} (hg : valuation_cutoff v N g) (hh : valuation_cutoff v N h) : valuation_cutoff v N (g - h) := by
  rw [sub_eq_add_neg]; exact valuation_cutoff_add wed_100 hg (valuation_cutoff_neg hh)

theorem valuation_cutoff_sum {L : Type} [Field L] {v : Valuation L Γ} (wed_100 : ∀ g, eta_100 (v g) = 0) {N : ℤ}
    {ι : Type} (s : Finset ι) (g : ι → L) (hg : ∀ i ∈ s, valuation_cutoff v N (g i)) :
    valuation_cutoff v N (∑ i ∈ s, g i) :=
  Finset.sum_induction g (valuation_cutoff v N) (fun _ _ => valuation_cutoff_add wed_100) (Or.inl rfl) hg

theorem valuation_cutoff_mul {L : Type} [Field L] {v : Valuation L Γ} {M N : ℤ} {g h : L}
    (hg : valuation_cutoff v M g) (hh : valuation_cutoff v N h) : valuation_cutoff v (M + N) (g * h) := by
  by_cases hg0 : g = 0
  · exact Or.inl (by rw [hg0, zero_mul])
  by_cases log_height_linear_family : h = 0
  · exact Or.inl (by rw [log_height_linear_family, mul_zero])
  refine Or.inr ?_
  rw [v.map_mul, order_mul_4 ((v.ne_zero_iff).2 hg0) ((v.ne_zero_iff).2 log_height_linear_family)]
  exact add_le_add (hg.resolve_left hg0) (hh.resolve_left log_height_linear_family)

theorem valuation_cutoff_pow {L : Type} [Field L] {v : Valuation L Γ} {N : ℤ} {g : L}
    (hg : valuation_cutoff v N g) (k : ℕ) : valuation_cutoff v (k * N) (g ^ k) := by
  induction k with
  | zero => exact Or.inr (by rw [pow_zero, v.map_one, order_one_12]; simp)
  | succ k ih =>
    rw [pow_succ]
    have := valuation_cutoff_mul ih hg
    rwa [show (k : ℤ) * N + N = ((k + 1 : ℕ) : ℤ) * N by push_cast; ring] at this

theorem valuation_cutoff_zero_of_le_one {L : Type} [Field L] {v : Valuation L Γ} (wed_100 : ∀ g, eta_100 (v g) = 0) {g : L}
    (hg : v g ≤ 1) : valuation_cutoff v 0 g := by
  by_cases hg0 : g = 0
  · exact Or.inl hg0
  refine Or.inr ?_
  have := valuation_order_antitone wed_100 hg0 one_ne_zero (by rwa [v.map_one])
  rwa [v.map_one, order_one_12] at this

theorem ne_zero_of_order_ne_zero_2 {L : Type} [Field L] {v : Valuation L Γ} {g : L} (h : sum_109 (v g) ≠ 0) :
    g ≠ 0 := by
  rintro rfl
  rw [map_zero] at h
  exact h (by simp [sum_109])

theorem valuation_order_dichotomy {L : Type} [Field L] {v : Valuation L Γ} {N : ℤ} {u w F : L} {m : ℕ}
    (hu : valuation_cutoff v N u) (hm : (m : ℤ) * sum_109 (v F) ≤ N) :
    u = 0 ∨ (w ≠ 0 ∧ sum_109 (v w) ≤ sum_109 (v u)) ∨ (m : ℤ) * sum_109 (v F) ≤ sum_109 (v u) :=
  hu.elim Or.inl fun h => Or.inr (Or.inr (hm.trans h))

theorem order_le_of_power_bound {L : Type} [Field L] {v : Valuation L Γ} {u w F : L} {m : ℕ}
    (hu : valuation_cutoff v (sum_109 (v w)) u) (hw : w ≠ 0) :
    u = 0 ∨ (w ≠ 0 ∧ sum_109 (v w) ≤ sum_109 (v u)) ∨ (m : ℤ) * sum_109 (v F) ≤ sum_109 (v u) :=
  hu.elim Or.inl fun h => Or.inr (Or.inl ⟨hw, h⟩)

theorem order_product_1 {γ δ : Γ} (hγ : γ ≠ 0) (hδ : δ ≠ 0) : sum_109 (γ * δ) = sum_109 γ + sum_109 δ := by
  obtain ⟨g, rfl⟩ := WithZero.ne_zero_iff_exists.1 hγ
  obtain ⟨h, rfl⟩ := WithZero.ne_zero_iff_exists.1 hδ
  rw [← WithZero.coe_mul]
  simp only [sum_109, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_mul, ofLex_add,
    Prod.snd_add]
  ring

theorem order_pow_3 {γ : Γ} (hγ : γ ≠ 0) (k : ℕ) : sum_109 (γ ^ k) = k * sum_109 γ := by
  induction k with
  | zero =>
    have h1 : (1 : Γ) = ((1 : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := rfl
    simp only [pow_zero, h1, sum_109, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_one,
      ofLex_zero, Prod.snd_zero]
    simp
  | succ k ih =>
    rw [pow_succ, order_product_1 (pow_ne_zero _ hγ) hγ, ih]
    push_cast
    ring

theorem eval_int_degree_and_coeff {R : Type} [CommRing R] (P : MvPolynomial (Fin 2) ℤ) (u : R) (D : ℕ)
    (hP : ∀ m ∈ P.support, m 0 + m 1 ≤ D) :
    (eval₂ (Int.castRingHom (Polynomial R)) ![Polynomial.C u, Polynomial.X] P).natDegree ≤ D ∧
    (eval₂ (Int.castRingHom (Polynomial R)) ![Polynomial.C u, Polynomial.X] P).coeff D =
      (P.coeff (Finsupp.single 1 D) : R) := by
  have hsum : eval₂ (Int.castRingHom (Polynomial R)) ![Polynomial.C u, Polynomial.X] P =
      ∑ m ∈ P.support, Polynomial.C ((P.coeff m : R) * u ^ m 0) * Polynomial.X ^ m 1 := by
    rw [eval₂_eq']
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      eq_intCast, Polynomial.C_mul, Polynomial.C_pow, map_intCast]
    ring
  rw [hsum]
  refine ⟨Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm =>
    (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by have := hP m hm; omega), ?_⟩
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  by_cases hm : Finsupp.single 1 D ∈ P.support
  · rw [Finset.sum_eq_single (Finsupp.single 1 D)]
    · simp
    · intro m hm' eva_108
      split_ifs with hD
      · exfalso
        apply eva_108
        have h0 : m 0 = 0 := by have := hP m hm'; omega
        ext i
        fin_cases i <;> simp [h0, hD]
      · rfl
    · intro h; exact absurd hm h
  · rw [MvPolynomial.notMem_support_iff.1 hm, Int.cast_zero]
    apply Finset.sum_eq_zero
    intro m hm'
    split_ifs with hD
    · exfalso
      apply hm
      have h0 : m 0 = 0 := by have := hP m hm'; omega
      have : m = Finsupp.single 1 D := by
        ext i
        fin_cases i <;> simp [h0, hD]
      rwa [← this]
    · rfl

theorem support_sum_le_total_degree {R : Type} [CommSemiring R] {P : MvPolynomial (Fin 2) R} {m : Fin 2 →₀ ℕ}
    (hm : m ∈ P.support) : m 0 + m 1 ≤ P.totalDegree := by
  have := le_totalDegree hm
  rwa [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at this

theorem degree_and_scale_bounds {n D HasBoundedRelationComplexity : ℕ} (hD : D + 2 * scale_dominates_zero n < scale_dominates_zero n * HasBoundedRelationComplexity) (hf : HasBoundedRelationComplexity ≤ 6 * n ^ 2) :
    1 ≤ n ∧ D ≤ 1512 * n ^ 4 ∧ D ≤ degree_expression_le_exp n ∧ 2 * n * (D + n) ≤ degree_expression_le_exp n ∧ n * (D + n) ≤ degree_expression_le_exp n ∧
      scale_dominates_zero n ≤ 252 * n ^ 2 := by
  have hn : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h
      simp at hf
      simp [hf] at hD
    · exact h
  have h3 : scale_dominates_zero n ≤ 252 * n ^ 2 := by
    unfold scale_dominates_zero
    nlinarith
  have hA : D ≤ 1512 * n ^ 4 := by
    have : scale_dominates_zero n * HasBoundedRelationComplexity ≤ 252 * n ^ 2 * (6 * n ^ 2) := Nat.mul_le_mul h3 hf
    nlinarith
  have h_le_2079 : n ^ 4 ≤ n ^ 7 := Nat.pow_le_pow_right hn (by norm_num)
  have h_le_4445 : n ^ 5 ≤ n ^ 7 := Nat.pow_le_pow_right hn (by norm_num)
  have h_lt_190 : n ≤ n ^ 4 := by
    calc n = n ^ 1 := (pow_one n).symm
      _ ≤ n ^ 4 := Nat.pow_le_pow_right hn (by norm_num)
  have h_le_3980 : degree_expression_le_exp n = 4782969 * n ^ 7 := by unfold degree_expression_le_exp; ring
  have hU : 2 * n * (D + n) ≤ 3026 * n ^ 5 := by
    have : D + n ≤ 1513 * n ^ 4 := by omega
    calc 2 * n * (D + n) ≤ 2 * n * (1513 * n ^ 4) := Nat.mul_le_mul_left _ this
      _ = 3026 * n ^ 5 := by ring
  refine ⟨hn, hA, ?_, ?_, ?_, h3⟩
  · rw [h_le_3980]; omega
  · rw [h_le_3980]; omega
  · rw [h_le_3980]
    have : n * (D + n) ≤ 2 * n * (D + n) := by nlinarith
    omega

theorem iterated_eval_kernel_divisibility {L : Type} [Field L] [Algebra ℂ L] {x y : L} (hx : Transcendental ℂ x)
    {q : Polynomial (Polynomial ℂ)} (hq : Irreducible q)
    (tan_101 : Polynomial.eval₂ (Polynomial.aeval x).toRingHom y q = 0)
    {p : Polynomial (Polynomial ℂ)} (hp : Polynomial.eval₂ (Polynomial.aeval x).toRingHom y p = 0) :
    q ∣ p := by
  have hinj : Function.Injective (Polynomial.aeval (R := ℂ) x).toRingHom :=
    transcendental_iff_injective.mp hx
  have exists_weighted_homogeneous_monic_relation : q.natDegree ≠ 0 := by
    intro h
    rw [Polynomial.natDegree_eq_zero] at h
    obtain ⟨r, rfl⟩ := h
    rw [Polynomial.eval₂_C] at tan_101
    have hr : r = 0 := hinj (by rw [tan_101, map_zero])
    exact hq.ne_zero (by rw [hr, Polynomial.C_0])
  have hprim : q.IsPrimitive := hq.isPrimitive exists_weighted_homogeneous_monic_relation
  rw [hprim.dvd_iff_fraction_map_dvd_fraction_map (FractionRing (Polynomial ℂ))]
  have h_loc_11889 : Irreducible (q.map (algebraMap (Polynomial ℂ) (FractionRing (Polynomial ℂ)))) :=
    hprim.irreducible_iff_irreducible_map_fraction_map.mp hq
  by_contra hnd
  obtain ⟨A, B, hAB⟩ := (Irreducible.coprime_iff_not_dvd h_loc_11889).mpr hnd
  have hg : ((IsFractionRing.lift hinj : FractionRing (Polynomial ℂ) →+* L).comp
      (algebraMap (Polynomial ℂ) (FractionRing (Polynomial ℂ)))) = (Polynomial.aeval x).toRingHom :=
    RingHom.ext fun r => IsFractionRing.lift_algebraMap hinj r
  have h1 := congrArg (Polynomial.eval₂ (IsFractionRing.lift hinj) y) hAB
  rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_mul, Polynomial.eval₂_map,
    Polynomial.eval₂_map, hg, tan_101, hp, Polynomial.eval₂_one] at h1
  simp at h1

theorem bivariate_eval_eq_mv_eval {L : Type} [Field L] [Algebra ℂ L] (x y : L) (Q : MvPolynomial (Fin 2) ℂ) :
    aeval ![x, y] Q = Polynomial.eval₂ (Polynomial.aeval x).toRingHom y
      ((Polynomial.Bivariate.equivMvPolynomial ℂ).symm Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp [Polynomial.Bivariate.equivMvPolynomial_symm_C]
  | add p q hp hq => rw [map_add, map_add, Polynomial.eval₂_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, Polynomial.eval₂_mul, hp]
    fin_cases i
    · simp [Polynomial.Bivariate.equivMvPolynomial_symm_X_0]
    · simp [Polynomial.Bivariate.equivMvPolynomial_symm_X_1]

theorem curve_relation_of_transcendental {Φ : MvPolynomial (Fin 2) ℂ} {L : Type} [Field L] [Algebra ℂ L] {x y : L}
    (hirr : Irreducible Φ) (hx : Transcendental ℂ x) (hΦ : aeval ![x, y] Φ = 0) : bivariate_point_condition Φ x y := by
  intro P hPz
  have h_irred_43 : Irreducible ((Polynomial.Bivariate.equivMvPolynomial ℂ).symm Φ) :=
    (MulEquiv.irreducible_iff (Polynomial.Bivariate.equivMvPolynomial ℂ).symm).mpr hirr
  rw [bivariate_eval_eq_mv_eval] at hΦ hPz
  have h := map_dvd (Polynomial.Bivariate.equivMvPolynomial ℂ) (iterated_eval_kernel_divisibility hx h_irred_43 hΦ hPz)
  simpa using h

theorem aeval_up_2 {L : Type} [Field L] [Algebra ℂ L] (f : Polynomial ℤ) (x y : L) :
    aeval ![x, y] (up f ℂ) = Polynomial.aeval x f := by
  have := Polynomial.aeval_algHom_apply ((MvPolynomial.aeval ![x, y]).restrictScalars ℤ)
    (X 0 : MvPolynomial (Fin 2) ℂ) f
  simpa [up] using this.symm

theorem aeval_aeval_first_variable {L : Type} [Field L] [Algebra ℂ L] (r : Polynomial ℂ) (x y : L) :
    aeval ![x, y] (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) r) = Polynomial.aeval x r := by
  have := Polynomial.aeval_algHom_apply (MvPolynomial.aeval ![x, y])
    (X 0 : MvPolynomial (Fin 2) ℂ) r
  simpa using this.symm

theorem aeval_fraction_generators_1 {L : Type} [Field L] [Algebra ℂ L] (c : Fin 4 → Fin 3 → ℤ) (x y : L)
    (i : Fin 4) :
    aeval ![x, y] (polynomial_expression_bound_map_of_monomials c 1 (X 0 : MvPolynomial (Fin 2) ℂ) (X 1) i) = polynomial_expression_bound_map_of_monomials c 1 x y i := by
  simp [polynomial_expression_bound_map_of_monomials]

theorem total_degree_aeval_first_variable_le (r : Polynomial ℂ) :
    (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) r).totalDegree ≤ r.natDegree := by
  rw [Polynomial.aeval_eq_sum_range]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => ?_)
  refine (totalDegree_smul_le _ _).trans ?_
  rw [totalDegree_X_pow]
  exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)

theorem one_le_degree_bound {n : ℕ} {Φ : MvPolynomial (Fin 2) ℂ} (hirr : Irreducible Φ)
    (hd : Φ.totalDegree ≤ n) : 1 ≤ n := by
  by_contra h0
  have h_loc_23187 : Φ.totalDegree = 0 := by omega
  rw [totalDegree_eq_zero_iff_eq_C.mp h_loc_23187] at hirr
  by_cases hq : Φ.coeff 0 = 0
  · rw [hq, C_0] at hirr
    exact hirr.ne_zero rfl
  · exact hirr.not_isUnit ((isUnit_iff_ne_zero.mpr hq).map C)

theorem exists_tensor_polynomial {n : ℕ} {Φ : MvPolynomial (Fin 2) ℂ} {f : Polynomial ℤ} {L : Type} [Field L]
    [Algebra ℂ L] {x y e : L} (int_109 : bivariate_point_condition Φ x y) (he : complex_algebraic_relation n f x y e) :
    ∃ P, tensor_valuation_set n f Φ (fun _ => True) P ∧
      aeval ![x, y] P = Polynomial.aeval x f ^ (2 * n ^ 2) * e := by
  obtain ⟨⟨P, h_loc_13041, hP⟩, r, hrd, twisted_real_part_cosine_bound⟩ := he
  refine ⟨P, ⟨⟨h_loc_13041, fun _ => trivial⟩, r,
    fun j => ⟨(total_degree_aeval_first_variable_le _).trans (hrd j), fun _ => trivial⟩, int_109 _ ?_⟩, hP⟩
  simp only [map_add, map_sum, map_mul, map_pow, hP, aeval_up_2, aeval_aeval_first_variable]
  generalize Polynomial.aeval x f ^ (2 * n ^ 2) = φ
  have key : ∀ j : Fin n, Polynomial.aeval x (r j) * (φ * e) ^ (j : ℕ) * φ ^ (n - j) =
      φ ^ n * (Polynomial.aeval x (r j) * e ^ (j : ℕ)) := by
    intro j
    rw [← pow_mul_pow_sub φ j.2.le]
    ring
  rw [Finset.sum_congr rfl fun j _ => key j, ← Finset.mul_sum, mul_pow, ← mul_add, twisted_real_part_cosine_bound, mul_zero]

theorem valuation_operator_bounds_of_relation {n : ℕ} {c : Fin 4 → Fin 3 → ℤ} {f : Polynomial ℤ} {Φ : MvPolynomial (Fin 2) ℂ} {L : Type} [Field L]
    [Algebra ℂ L] {x y : L} (hP : PlaneCurveAtInfinity n c f Φ L x y) :
    bivariate_point_condition Φ x y ∧ (plane_curve_relation_1 n c f x y → ValuationOperatorBounds n c f Φ fun _ => True) := by
  have int_109 : bivariate_point_condition Φ x y := curve_relation_of_transcendental hP.minimal_relation_of_independent_eval.1 hP.field.2.1 hP.field.2.2.2.1
  refine ⟨int_109, fun h => ?_⟩
  obtain ⟨ϖ, ε, hϖ, hε, ⟨γ, η, E, hγ, hη, hE, ten_101, hsum, hrel⟩,
    ⟨A, U, r, E', hle_121, hA, hU, hAN, hr, hrd, hme_110, h_loc_5078⟩⟩ := h
  have hn := one_le_degree_bound hP.minimal_relation_of_independent_eval.1 hP.minimal_relation_of_independent_eval.2
  obtain ⟨π, h_loc_8492, hπ⟩ := exists_tensor_polynomial int_109 hϖ
  obtain ⟨g, h_mem_530, hg⟩ := exists_tensor_polynomial int_109 hγ
  obtain ⟨hh, h_loc_4783, h_loc_13423⟩ := exists_tensor_polynomial int_109 hη
  choose h_arg_6878 h_arg_3972 h_loc_8214 using fun i a => exists_tensor_polynomial int_109 (hε i a)
  choose is_double_indexing h_arg_5808 h_mem_1609 using fun i a j => exists_tensor_polynomial int_109 (hE i a j)
  choose mul_pair_matrix_eq_mul_single h_arg_2899 hNB using fun i a j => exists_tensor_polynomial int_109 (hle_121 i a j)
  refine ⟨π, g, hh, A, U, r, fun i a => ![h_arg_6878 i a, is_double_indexing i a 0, is_double_indexing i a 1, is_double_indexing i a 2, is_double_indexing i a 3, mul_pair_matrix_eq_mul_single i a 0,
    mul_pair_matrix_eq_mul_single i a 1], ?_⟩
  dsimp only
  refine ⟨?_, ?_, ⟨hA, fun _ => trivial⟩, ⟨hU, fun _ => trivial⟩, hAN, hr,
    ⟨(total_degree_aeval_first_variable_le r).trans hrd, fun _ => trivial⟩, int_109 _ ?_, int_109 _ ?_, int_109 _ ?_,
    fun i a => ⟨fun ha => ⟨int_109 _ ?_, int_109 _ ?_⟩, int_109 _ ?_⟩⟩
  · intro P hP
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | rfl | rfl <;> assumption
  · intro i a j
    fin_cases j <;> simp [h_arg_3972, h_arg_5808, h_arg_2899]
  · simp only [map_sub, map_mul, aeval_aeval_first_variable, hme_110, sub_self]
  · simp only [map_sub, map_mul, map_pow, aeval_up_2, hπ, hg]
    generalize Polynomial.aeval x f ^ (2 * n ^ 2) = φ
    have hφ : φ ^ n = φ * φ ^ (n - 1) := by rw [← pow_succ', Nat.sub_add_cancel hn]
    linear_combination φ ^ n * ten_101 + Polynomial.aeval x f * γ * hφ
  · simp only [map_sub, map_mul, map_pow, map_sum, aeval_up_2, h_loc_13423, Matrix.cons_val_zero, h_loc_8214]
    simp only [← Finset.mul_sum]
    generalize Polynomial.aeval x f ^ (2 * n ^ 2) = φ
    linear_combination φ * hsum
  · simp [aeval_up_2, aeval_fraction_generators_1, hπ, h_loc_8214, h_mem_1609]
    generalize Polynomial.aeval x f ^ (2 * n ^ 2) = φ
    linear_combination φ ^ 2 * (hrel i a ha).1
  · simp [aeval_up_2, aeval_fraction_generators_1, hπ, h_loc_8214, h_mem_1609]
    generalize Polynomial.aeval x f ^ (2 * n ^ 2) = φ
    linear_combination φ ^ ((a : ℕ) + 1) * (hrel i a ha).2
  · simp [aeval_up_2, hπ, h_loc_8214, hNB]
    generalize Polynomial.aeval x f ^ (2 * n ^ 2) = φ
    linear_combination φ ^ (scale_dominates_zero n / encard_ge_of_short_vector a + 1) * h_loc_5078 i a

def bivariate_to_iterated_3 (Φ : MvPolynomial (Fin 2) ℂ) : Polynomial (Polynomial ℂ) :=
  MvPolynomial.aeval ![Polynomial.C Polynomial.X, Polynomial.X] Φ

theorem iterated_polynomial_evaluation {F : Type} [Field F] [Algebra ℂ F] (Φ : MvPolynomial (Fin 2) ℂ) (x y : F) :
    Polynomial.eval₂ (Polynomial.aeval x).toRingHom y (bivariate_to_iterated_3 Φ) =
      MvPolynomial.aeval ![x, y] Φ := by
  induction Φ using MvPolynomial.induction_on with
  | C a =>
    rw [bivariate_to_iterated_3, MvPolynomial.aeval_C, MvPolynomial.aeval_C, Polynomial.algebraMap_apply,
      Polynomial.eval₂_C]
    simp
  | add p q hp hq => simp_all [bivariate_to_iterated_3]
  | mul_X p i hp =>
    simp only [bivariate_to_iterated_3, map_mul] at hp ⊢
    rw [Polynomial.eval₂_mul, hp]
    fin_cases i <;> simp

theorem iterated_partial_eq_derivative (Φ : MvPolynomial (Fin 2) ℂ) :
    bivariate_to_iterated_3 (pderiv 1 Φ) = Polynomial.derivative (bivariate_to_iterated_3 Φ) := by
  induction Φ using MvPolynomial.induction_on with
  | C a => simp [bivariate_to_iterated_3, Polynomial.algebraMap_apply]
  | add p q hp hq => simp_all [bivariate_to_iterated_3]
  | mul_X p i hp =>
    simp only [bivariate_to_iterated_3, map_mul, Derivation.leibniz, map_add, smul_eq_mul] at hp ⊢
    rw [Polynomial.derivative_mul, hp]
    fin_cases i <;> simp [pderiv_X] <;> ring

theorem iterated_polynomial_coeff_1 (Φ : MvPolynomial (Fin 2) ℂ) (j : ℕ) :
    (bivariate_to_iterated_3 Φ).coeff j = ∑ m ∈ Φ.support,
      if m 1 = j then Polynomial.C (Φ.coeff m) * Polynomial.X ^ (m 0) else 0 := by
  conv_lhs => rw [bivariate_to_iterated_3, MvPolynomial.as_sum Φ]
  rw [map_sum, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [← Polynomial.C_pow, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
    Polynomial.coeff_smul, Polynomial.coeff_C_mul_X_pow]
  split_ifs with h1 h2 h2
  · simp [Polynomial.smul_eq_C_mul]
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · simp

theorem exponent_sum_le_total_degree {Φ : MvPolynomial (Fin 2) ℂ} {m : Fin 2 →₀ ℕ} (hm : m ∈ Φ.support) :
    m 0 + m 1 ≤ Φ.totalDegree := by
  have := MvPolynomial.le_totalDegree hm
  rwa [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at this

theorem iterated_coeff_degree_bound (Φ : MvPolynomial (Fin 2) ℂ) (j : ℕ) :
    ((bivariate_to_iterated_3 Φ).coeff j).natDegree ≤ Φ.totalDegree - j := by
  rw [iterated_polynomial_coeff_1]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
  split_ifs with h
  · have := exponent_sum_le_total_degree hm
    exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)
  · simp

theorem iterated_coeff_eq_zero (Φ : MvPolynomial (Fin 2) ℂ) (j : ℕ) (hj : Φ.totalDegree < j) :
    (bivariate_to_iterated_3 Φ).coeff j = 0 := by
  rw [iterated_polynomial_coeff_1]
  refine Finset.sum_eq_zero fun m hm => ?_
  have := exponent_sum_le_total_degree hm
  rw [ite_eq_right (by omega)]

theorem coeff_total_degree_eq_constant (Φ : MvPolynomial (Fin 2) ℂ) :
    (bivariate_to_iterated_3 Φ).coeff Φ.totalDegree =
      Polynomial.C (Φ.coeff (Finsupp.single 1 Φ.totalDegree)) := by
  rw [iterated_polynomial_coeff_1]
  have key : ∀ m ∈ Φ.support, m 1 = Φ.totalDegree → m = Finsupp.single 1 Φ.totalDegree := by
    intro m hm h1
    have := exponent_sum_le_total_degree hm
    ext i; fin_cases i <;> (simp [h1]; try omega)
  by_cases hs : Finsupp.single 1 Φ.totalDegree ∈ Φ.support
  · rw [Finset.sum_eq_single (Finsupp.single 1 Φ.totalDegree)]
    · simp
    · intro m hm eva_108
      rw [ite_eq_right fun h => eva_108 (key m hm h)]
    · intro h; exact absurd hs h
  · rw [Finset.sum_eq_zero]
    · rw [MvPolynomial.notMem_support_iff.mp hs]; simp
    · intro m hm
      rw [ite_eq_right fun h => hs (key m hm h ▸ hm)]

theorem top_coeff_eq_pure_coeff_1 (Φ : MvPolynomial (Fin 2) ℂ) :
    (aeval ![(1 : Polynomial ℂ), Polynomial.X]
      (homogeneousComponent Φ.totalDegree Φ)).coeff Φ.totalDegree =
      Φ.coeff (Finsupp.single 1 Φ.totalDegree) := by
  rw [MvPolynomial.homogeneousComponent_apply, map_sum, Polynomial.finsetSum_coeff]
  have key : ∀ m ∈ Φ.support, m 1 = Φ.totalDegree → m = Finsupp.single 1 Φ.totalDegree := by
    intro m hm h1
    have := exponent_sum_le_total_degree hm
    ext i; fin_cases i <;> (simp [h1]; try omega)
  have term : ∀ m : Fin 2 →₀ ℕ, (MvPolynomial.aeval ![(1 : Polynomial ℂ), Polynomial.X]
      (MvPolynomial.monomial m (Φ.coeff m))).coeff Φ.totalDegree =
      if m 1 = Φ.totalDegree then Φ.coeff m else 0 := by
    intro m
    rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_pow, one_mul]
    rw [Polynomial.algebraMap_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    split_ifs with h1 h2 h2
    · simp
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · simp
  simp only [term]
  by_cases hs : Finsupp.single 1 Φ.totalDegree ∈ Φ.support
  · rw [Finset.sum_eq_single (Finsupp.single 1 Φ.totalDegree)]
    · simp
    · intro m hm eva_108
      rw [ite_eq_right fun h => eva_108 (key m (Finset.mem_filter.mp hm).1 h)]
    · intro h; exfalso; apply h
      refine Finset.mem_filter.mpr ⟨hs, ?_⟩
      simp [Finsupp.degree_single]
  · rw [Finset.sum_eq_zero]
    · rw [MvPolynomial.notMem_support_iff.mp hs]
    · intro m hm
      have hm' := (Finset.mem_filter.mp hm).1
      rw [ite_eq_right fun h => hs (key m hm' h ▸ hm')]

theorem irreducible_total_degree_pos {Φ : MvPolynomial (Fin 2) ℂ} (h : Irreducible Φ) :
    0 < Φ.totalDegree := by
  by_contra h0
  have h_loc_23187 : Φ.totalDegree = 0 := by omega
  rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at h_loc_23187
  rw [h_loc_23187] at h
  by_cases ha : Φ.coeff 0 = 0
  · rw [ha, map_zero] at h; exact not_irreducible_zero h
  · exact h.not_isUnit ((isUnit_iff_ne_zero.mpr ha).map MvPolynomial.C)

theorem pure_top_coeff_ne_zero {Φ : MvPolynomial (Fin 2) ℂ}
    (hinf : (aeval ![(1 : Polynomial ℂ), Polynomial.X]
      (homogeneousComponent Φ.totalDegree Φ)).natDegree = Φ.totalDegree)
    (hd : 0 < Φ.totalDegree) : Φ.coeff (Finsupp.single 1 Φ.totalDegree) ≠ 0 := by
  have h0 : aeval ![(1 : Polynomial ℂ), Polynomial.X] (homogeneousComponent Φ.totalDegree Φ) ≠ 0 :=
    Polynomial.ne_zero_of_natDegree_gt (n := 0) (by omega)
  have := Polynomial.leadingCoeff_ne_zero.mpr h0
  rwa [Polynomial.leadingCoeff, hinf, top_coeff_eq_pure_coeff_1] at this

theorem iterated_degree_eq_total_degree {Φ : MvPolynomial (Fin 2) ℂ}
    (hc : Φ.coeff (Finsupp.single 1 Φ.totalDegree) ≠ 0) :
    (bivariate_to_iterated_3 Φ).natDegree = Φ.totalDegree := by
  refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero ?_ ?_
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro j hj
    exact iterated_coeff_eq_zero Φ j (by exact_mod_cast hj)
  · rw [coeff_total_degree_eq_constant]; exact Polynomial.C_ne_zero.mpr hc

theorem leading_coeff_eq_constant {Φ : MvPolynomial (Fin 2) ℂ}
    (hc : Φ.coeff (Finsupp.single 1 Φ.totalDegree) ≠ 0) :
    (bivariate_to_iterated_3 Φ).leadingCoeff = Polynomial.C (Φ.coeff (Finsupp.single 1 Φ.totalDegree)) := by
  rw [Polynomial.leadingCoeff, iterated_degree_eq_total_degree hc, coeff_total_degree_eq_constant]

theorem normalized_iterated_monic {Φ : MvPolynomial (Fin 2) ℂ}
    (hc : Φ.coeff (Finsupp.single 1 Φ.totalDegree) ≠ 0) :
    (Polynomial.C (Polynomial.C (Φ.coeff (Finsupp.single 1 Φ.totalDegree))⁻¹) *
      bivariate_to_iterated_3 Φ).Monic := by
  refine Polynomial.monic_C_mul_of_mul_leadingCoeff_eq_one ?_
  rw [leading_coeff_eq_constant hc, ← Polynomial.C_mul, inv_mul_cancel₀ hc, Polynomial.C_1]

theorem det_nat_degree_bound {k D : ℕ} (M : Matrix (Fin k) (Fin k) (Polynomial ℂ))
    (h : ∀ i j, (M i j).natDegree ≤ D) : M.det.natDegree ≤ k * D := by
  rw [Matrix.det_apply]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_
  rw [Units.smul_def]
  refine (Polynomial.natDegree_smul_le _ _).trans ((Polynomial.natDegree_prod_le _ _).trans ?_)
  calc ∑ i, (M (σ i) i).natDegree ≤ ∑ _i : Fin k, D := Finset.sum_le_sum fun i _ => h _ _
    _ = k * D := by simp

theorem derivative_resultant_degree_bound (Φ : MvPolynomial (Fin 2) ℂ) :
    ((bivariate_to_iterated_3 Φ).resultant (Polynomial.derivative (bivariate_to_iterated_3 Φ)) Φ.totalDegree
      (Φ.totalDegree - 1)).natDegree ≤ (Φ.totalDegree + (Φ.totalDegree - 1)) * Φ.totalDegree := by
  refine det_nat_degree_bound _ fun i j => ?_
  have hG : ∀ m, ((bivariate_to_iterated_3 Φ).coeff m).natDegree ≤ Φ.totalDegree :=
    fun m => (iterated_coeff_degree_bound Φ m).trans (Nat.sub_le _ _)
  have hG' : ∀ m, ((Polynomial.derivative (bivariate_to_iterated_3 Φ)).coeff m).natDegree ≤ Φ.totalDegree := by
    intro m
    rw [Polynomial.coeff_derivative]
    refine (Polynomial.natDegree_mul_le).trans ?_
    have : ((m : Polynomial ℂ) + 1).natDegree = 0 := by
      rw [show ((m : Polynomial ℂ) + 1) = ((m + 1 : ℕ) : Polynomial ℂ) by push_cast; ring]
      exact Polynomial.natDegree_natCast _
    rw [this, add_zero]; exact hG _
  induction j using Fin.addCases with
  | left j =>
    simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left]
    split_ifs
    · exact hG' _
    · simp
  | right j =>
    simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right]
    split_ifs
    · exact hG _
    · simp

theorem eval_derivative_resultant {c : Fin 4 → Fin 3 → ℤ} {f : Polynomial ℤ} {Φ : MvPolynomial (Fin 2) ℂ}
    (hC : field_coordinate_relations c f Φ) (hc : Φ.coeff (Finsupp.single 1 Φ.totalDegree) ≠ 0) (θ : ℂ)
    (h : Polynomial.aeval θ ((bivariate_to_iterated_3 Φ).resultant (Polynomial.derivative (bivariate_to_iterated_3 Φ))
      Φ.totalDegree (Φ.totalDegree - 1)) = 0) : Polynomial.aeval θ f = 0 := by
  set ev : Polynomial ℂ →+* ℂ := (Polynomial.aeval θ).toRingHom with exi_115
  set G := bivariate_to_iterated_3 Φ with hG
  have hlc : ev G.leadingCoeff ≠ 0 := by
    rw [leading_coeff_eq_constant hc, exi_115]
    simpa using hc
  have exists_weighted_homogeneous_monic_relation : (G.map ev).natDegree = Φ.totalDegree := by
    rw [Polynomial.natDegree_map_of_leadingCoeff_ne_zero _ hlc, iterated_degree_eq_total_degree hc]
  have h0 : (G.map ev).resultant (Polynomial.derivative (G.map ev)) Φ.totalDegree
      (Φ.totalDegree - 1) = 0 := by
    rw [Polynomial.derivative_map, Polynomial.resultant_map_map]; exact h
  rw [← exists_weighted_homogeneous_monic_relation, Polynomial.resultant_eq_prod_eval _ _ _ ?_ (IsAlgClosed.splits _)] at h0
  swap
  · exact (Polynomial.natDegree_derivative_le _).trans (by rw [exists_weighted_homogeneous_monic_relation])
  have h_ne_zero_1132 : (G.map ev).leadingCoeff ≠ 0 := by
    rw [Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero _ hlc]; exact hlc
  rcases mul_eq_zero.mp h0 with h1 | h1
  · exact absurd (pow_eq_zero_iff'.mp h1).1 h_ne_zero_1132
  obtain ⟨r, hr, hr0⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp h1)
  have eva_108 : G.map ev ≠ 0 := fun h => h_ne_zero_1132 (by rw [h, Polynomial.leadingCoeff_zero])
  have scaled_root_bound := (Polynomial.mem_roots eva_108).mp hr
  have e1 : MvPolynomial.aeval ![θ, r] Φ = 0 := by
    have := iterated_polynomial_evaluation Φ θ r
    rw [← Polynomial.eval_map] at this
    convert this.symm.trans scaled_root_bound using 2
  have e2 : MvPolynomial.aeval ![θ, r] (pderiv 1 Φ) = 0 := by
    have := iterated_polynomial_evaluation (pderiv 1 Φ) θ r
    rw [iterated_partial_eq_derivative, ← Polynomial.eval_map, ← Polynomial.derivative_map] at this
    convert this.symm.trans hr0 using 2
  have h_loc_19995 : MvPolynomial.eval ![θ, r] Φ = 0 := by
    rw [← MvPolynomial.coe_aeval_eq_eval]; exact e1
  have h_loc_9570 : MvPolynomial.eval ![θ, r] (pderiv 1 Φ) = 0 := by
    rw [← MvPolynomial.coe_aeval_eq_eval]; exact e2
  exact hC θ r h_loc_19995 (Or.inl h_loc_9570)

theorem exists_regular_specialization_1 {n : ℕ} {c : Fin 4 → Fin 3 → ℤ} {f : Polynomial ℤ}
    {Φ : MvPolynomial (Fin 2) ℂ} (hC : field_coordinate_relations c f Φ) (eq_zero_of_rat_mul_integral : f.map (Int.castRingHom ℂ) ≠ 0)
    (hc : Φ.coeff (Finsupp.single 1 Φ.totalDegree) ≠ 0)
    (hdn : (Φ.totalDegree + (Φ.totalDegree - 1)) * Φ.totalDegree ≤ 2 * n ^ 2) :
    (bivariate_to_iterated_3 Φ).resultant (Polynomial.derivative (bivariate_to_iterated_3 Φ)) Φ.totalDegree
      (Φ.totalDegree - 1) ≠ 0 ∧
    (bivariate_to_iterated_3 Φ).resultant (Polynomial.derivative (bivariate_to_iterated_3 Φ)) Φ.totalDegree
      (Φ.totalDegree - 1) ∣ (f.map (Int.castRingHom ℂ)) ^ (2 * n ^ 2) := by
  set R := (bivariate_to_iterated_3 Φ).resultant (Polynomial.derivative (bivariate_to_iterated_3 Φ)) Φ.totalDegree
      (Φ.totalDegree - 1) with hR
  set trace_mul_nilpotent_eq_zero := f.map (Int.castRingHom ℂ) with hfc
  have hmem : ∀ θ : ℂ, R.IsRoot θ → θ ∈ trace_mul_nilpotent_eq_zero.roots := by
    intro θ h
    have h' : Polynomial.aeval θ R = 0 := by
      rw [Polynomial.coe_aeval_eq_eval]; exact h
    have := eval_derivative_resultant hC hc θ h'
    rw [Polynomial.mem_roots eq_zero_of_rat_mul_integral, Polynomial.IsRoot, hfc, ← algebraMap_int_eq,
      Polynomial.eval_map_algebraMap]
    exact this
  have hlo_118 : R ≠ 0 := by
    intro h0
    obtain ⟨θ, hθ⟩ := Infinite.exists_notMem_finset trace_mul_nilpotent_eq_zero.roots.toFinset
    exact hθ (Multiset.mem_toFinset.mpr (hmem θ (by rw [h0]; simp)))
  refine ⟨hlo_118, ?_⟩
  refine Polynomial.Splits.dvd_of_roots_le_roots (IsAlgClosed.splits _) hlo_118 ?_
  rw [Multiset.le_iff_count]
  intro θ
  by_cases hθ : θ ∈ R.roots
  · have h2 := Multiset.one_le_count_iff_mem.mpr (hmem θ ((Polynomial.mem_roots hlo_118).mp hθ))
    rw [Polynomial.roots_pow, Multiset.count_nsmul]
    calc Multiset.count θ R.roots ≤ Multiset.card R.roots := Multiset.count_le_card _ _
      _ ≤ R.natDegree := Polynomial.card_roots' _
      _ ≤ 2 * n ^ 2 := (derivative_resultant_degree_bound Φ).trans hdn
      _ ≤ 2 * n ^ 2 * _ := Nat.le_mul_of_pos_right _ h2
  · rw [Multiset.count_eq_zero.mpr hθ]; exact Nat.zero_le _

theorem monic_eval_relation {L : Type} [Field L] [Algebra ℂ L] {x y : L} (hx : Transcendental ℂ x)
    (hgen : ℂ⟮x, y⟯ = ⊤) (ConvexEquivariantParametrization : Polynomial (Polynomial ℂ)) (h_measurable_43 : ConvexEquivariantParametrization.Monic)
    (h_loc_7876 : Polynomial.eval₂ (Polynomial.aeval x).toRingHom y ConvexEquivariantParametrization = 0) (H : Polynomial (Polynomial ℂ))
    (h_mem_1209 : Polynomial.eval₂ (Polynomial.aeval x).toRingHom y H = 0) (e : L) (he : complex_extension_relation x e) :
    ∃ P : Polynomial (Polynomial ℂ), Polynomial.eval₂ (Polynomial.aeval x).toRingHom y P =
      Polynomial.eval₂ (Polynomial.aeval x).toRingHom y (Polynomial.derivative H) * e := by
  let _ : Algebra (Polynomial ℂ) L := (Polynomial.aeval x).toRingHom.toAlgebra
  have exi_115 : ∀ P : Polynomial (Polynomial ℂ),
      Polynomial.eval₂ (Polynomial.aeval x).toRingHom y P = Polynomial.aeval y P := fun P => rfl
  have : FaithfulSMul (Polynomial ℂ) L :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (transcendental_iff_injective.mp hx)
  let _ : Algebra (RatFunc ℂ) L := RatFunc.liftAlgebra ℂ L
  have : IsScalarTower (Polynomial ℂ) (RatFunc ℂ) L := RatFunc.isScalarTower_liftAlgebra ℂ L
  have hyA : IsIntegral (Polynomial ℂ) y := ⟨ConvexEquivariantParametrization, h_measurable_43, h_loc_7876⟩
  have hlo_123 : IsIntegral (RatFunc ℂ) y := hyA.tower_top
  have exists_mvpolynomial_of_bivariate : ∀ p : Polynomial ℂ, Polynomial.aeval x p ∈ (RatFunc ℂ)⟮y⟯ := by
    intro p
    have : Polynomial.aeval x p =
        algebraMap (RatFunc ℂ) L (algebraMap (Polynomial ℂ) (RatFunc ℂ) p) := by
      rw [← IsScalarTower.algebraMap_apply]; rfl
    rw [this]; exact IntermediateField.algebraMap_mem _ _
  have htop : (RatFunc ℂ)⟮y⟯ = ⊤ := by
    rw [eq_top_iff]
    intro z _
    have hz : z ∈ ℂ⟮x, y⟯ := by rw [hgen]; trivial
    let E : IntermediateField ℂ L := ((RatFunc ℂ)⟮y⟯).toSubfield.toIntermediateField
      (fun q => by
        have h := exists_mvpolynomial_of_bivariate (Polynomial.C q)
        rw [Polynomial.aeval_C] at h
        exact h)
    have hle : ℂ⟮x, y⟯ ≤ E := by
      rw [IntermediateField.adjoin_le_iff]
      intro w hw
      rcases hw with rfl | hw
      · change w ∈ (RatFunc ℂ)⟮y⟯
        have h := exists_mvpolynomial_of_bivariate Polynomial.X
        rwa [Polynomial.aeval_X] at h
      · rw [Set.mem_singleton_iff] at hw; subst hw
        change w ∈ (RatFunc ℂ)⟮w⟯
        exact IntermediateField.mem_adjoin_simple_self _ _
    exact hle hz
  have hadj : Algebra.adjoin (RatFunc ℂ) {y} = ⊤ := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hlo_123.isAlgebraic, htop,
      IntermediateField.top_toSubalgebra]
  have : FiniteDimensional (RatFunc ℂ) L := (PowerBasis.ofAdjoinEqTop hlo_123 hadj).finite
  have h_loc_16134 := traceForm_dualSubmodule_adjoin (Polynomial ℂ) (RatFunc ℂ) hadj hyA
  have h_loc_4937 : e ∈ (Algebra.traceForm (RatFunc ℂ) L).dualSubmodule
      (Subalgebra.toSubmodule (Algebra.adjoin (Polynomial ℂ) {y})) := by
    rw [LinearMap.BilinForm.mem_dualSubmodule]
    intro w hw
    rw [Algebra.traceForm_apply, Submodule.mem_one]
    have hw' : IsIntegral (Polynomial ℂ) w := adjoin_le_integralClosure hyA hw
    have h_loc_21868 : IsIntegral (Polynomial ℂ) (e * w) := IsIntegral.mul he hw'
    exact IsIntegrallyClosed.isIntegral_iff.mp (Algebra.isIntegral_trace h_loc_21868)
  rw [h_loc_16134, Submodule.mem_smul_pointwise_iff_exists] at h_loc_4937
  obtain ⟨z, hz, h_le_5623⟩ := h_loc_4937
  have hsep : (minpoly (RatFunc ℂ) y).Separable := Algebra.IsSeparable.isSeparable (RatFunc ℂ) y
  have eva_108 := hsep.aeval_derivative_ne_zero (minpoly.aeval (RatFunc ℂ) y)
  have h_loc_22619 := minpoly.isIntegrallyClosed_eq_field_fractions' (RatFunc ℂ) hyA
  rw [h_loc_22619, Polynomial.derivative_map, Polynomial.aeval_map_algebraMap] at eva_108 h_le_5623
  have hz' : Polynomial.aeval y (Polynomial.derivative (minpoly (Polynomial ℂ) y)) * e = z := by
    rw [← h_le_5623, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ eva_108, one_mul]
  obtain ⟨h, hh⟩ := minpoly.isIntegrallyClosed_dvd hyA (p := H) h_mem_1209
  have h_loc_12911 := minpoly.aeval (Polynomial ℂ) y
  have h_loc_20960 : Polynomial.aeval y (Polynomial.derivative H) * e = Polynomial.aeval y h * z := by
    rw [hh, Polynomial.derivative_mul, map_add, map_mul, map_mul, h_loc_12911, zero_mul, add_zero, ← hz']
    ring
  have hmem : Polynomial.aeval y h * z ∈ Algebra.adjoin (Polynomial ℂ) {y} :=
    Subalgebra.mul_mem _ (Polynomial.aeval_mem_adjoin_singleton _ _) hz
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hmem
  obtain ⟨P, hP⟩ := hmem
  exact ⟨P, by rw [exi_115, exi_115]; exact hP.trans h_loc_20960.symm⟩

theorem degree_second_of_first_eval (a : Polynomial ℂ) :
    degreeOf 1 (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) a) = 0 := by
  refine Nat.le_zero.mp ?_
  induction a using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact (degreeOf_add_le _ _ _).trans (max_le hp hq)
  | monomial k r =>
    rw [Polynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
    refine (degreeOf_mul_le _ _ _).trans ?_
    rw [degreeOf_C, zero_add]
    refine (degreeOf_pow_le _ _ _).trans ?_
    rw [degreeOf_X]; simp

theorem exists_bounded_bivariate_representative {L : Type} [Field L] [Algebra ℂ L] (x y : L) (Q : Polynomial (Polynomial ℂ))
    (d : ℕ) (hQ : Q.natDegree < d) : ∃ P : MvPolynomial (Fin 2) ℂ, (∀ m ∈ P.support, m 1 < d) ∧
      aeval ![x, y] P = Polynomial.eval₂ (Polynomial.aeval x).toRingHom y Q := by
  refine ⟨∑ j ∈ Finset.range d,
    Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) (Q.coeff j) * X 1 ^ j, ?_, ?_⟩
  · intro m hm
    have h1 : degreeOf 1 (∑ j ∈ Finset.range d,
        Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) (Q.coeff j) * X 1 ^ j) ≤ d - 1 := by
      refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun j hj => ?_)
      refine (degreeOf_mul_le _ _ _).trans ?_
      rw [degree_second_of_first_eval, zero_add]
      refine (degreeOf_pow_le _ _ _).trans ?_
      rw [degreeOf_X, Finset.mem_range] at *
      simp only [↓reduceIte, mul_one]
      omega
    have := monomial_le_degreeOf 1 hm
    have hd : 0 < d := by omega
    omega
  · conv_rhs => rw [Polynomial.as_sum_range' Q d hQ]
    rw [Polynomial.eval₂_finsetSum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Polynomial.eval₂_monomial, map_mul, map_pow, MvPolynomial.aeval_X,
      ← Polynomial.aeval_algHom_apply, MvPolynomial.aeval_X]
    simp

theorem curve_at_infinity_polynomial_relation {n : ℕ} {c : Fin 4 → Fin 3 → ℤ} {f : Polynomial ℤ} {Φ : MvPolynomial (Fin 2) ℂ} {L : Type} [Field L]
    [Algebra ℂ L] {x y : L} (hP : PlaneCurveAtInfinity n c f Φ L x y) : plane_curve_relation n Φ f x y := by
  intro e he
  obtain ⟨-, hx, hgen, hΦ, -⟩ := hP.field
  have hd := irreducible_total_degree_pos hP.minimal_relation_of_independent_eval.1
  have hc := pure_top_coeff_ne_zero (hP.inf _ rfl).1 hd
  have h_le_4599 : Φ.totalDegree ≤ n := hP.minimal_relation_of_independent_eval.2
  have hdn : (Φ.totalDegree + (Φ.totalDegree - 1)) * Φ.totalDegree ≤ 2 * n ^ 2 := by
    have h1 : Φ.totalDegree + (Φ.totalDegree - 1) ≤ 2 * n := by omega
    calc (Φ.totalDegree + (Φ.totalDegree - 1)) * Φ.totalDegree ≤ (2 * n) * n :=
          Nat.mul_le_mul h1 h_le_4599
      _ = 2 * n ^ 2 := by ring
  have eq_zero_of_rat_mul_integral : f.map (Int.castRingHom ℂ) ≠ 0 := by
    intro h
    have hf : f = 0 := (Polynomial.map_eq_zero_iff (Int.castRingHom ℂ).injective_int).mp h
    exact hP.cover.1.1.ne_zero (by rw [hf, Polynomial.map_zero])
  set φ : Polynomial ℂ →+* L := (Polynomial.aeval x).toRingHom with hφ
  set G := bivariate_to_iterated_3 Φ with hG
  set ConvexEquivariantParametrization := Polynomial.C (Polynomial.C (Φ.coeff (Finsupp.single 1 Φ.totalDegree))⁻¹) * G
    with h_measurable_43
  have h_monic_8 : ConvexEquivariantParametrization.Monic := normalized_iterated_monic hc
  have h_loc_7876 : Polynomial.eval₂ φ y G = 0 := by
    rw [hφ, hG, iterated_polynomial_evaluation]; exact hΦ
  have h_loc_11279 : Polynomial.eval₂ φ y ConvexEquivariantParametrization = 0 := by rw [h_measurable_43, Polynomial.eval₂_mul, h_loc_7876, mul_zero]
  obtain ⟨scaled_corrections_mem_valuation_subring, hP1⟩ := monic_eval_relation hx hgen ConvexEquivariantParametrization h_monic_8 h_loc_11279 G h_loc_7876 e he
  obtain ⟨hlo_118, W, hW⟩ := exists_regular_specialization_1 (n := n) hP.cover.2 eq_zero_of_rat_mul_integral hc hdn
  have h_le_8386 : G.natDegree = Φ.totalDegree := iterated_degree_eq_total_degree hc
  obtain ⟨p, q, -, -, hpq⟩ := Polynomial.exists_mul_add_mul_eq_C_resultant G
    (Polynomial.derivative G) (m := Φ.totalDegree) (n := Φ.totalDegree - 1) h_le_8386.le
    ((Polynomial.natDegree_derivative_le G).trans (by rw [h_le_8386])) (Or.inl (by omega))
  have hres := congrArg (Polynomial.eval₂ φ y) hpq
  rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_mul, h_loc_7876, zero_mul, zero_add,
    Polynomial.eval₂_C] at hres
  have hfx : Polynomial.aeval x f ^ (2 * n ^ 2) =
      φ ((f.map (Int.castRingHom ℂ)) ^ (2 * n ^ 2)) := by
    rw [hφ, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_pow, ← algebraMap_int_eq,
      Polynomial.aeval_map_algebraMap]
  have key : Polynomial.aeval x f ^ (2 * n ^ 2) * e =
      Polynomial.eval₂ φ y (Polynomial.C W * q * scaled_corrections_mem_valuation_subring) := by
    rw [hfx, hW, map_mul, ← hres, Polynomial.eval₂_mul, Polynomial.eval₂_mul, Polynomial.eval₂_C,
      hP1]
    ring
  set BinaryPolynomial_1 := Polynomial.C W * q * scaled_corrections_mem_valuation_subring
  have h_loc_1210 : ConvexEquivariantParametrization ≠ 1 := by
    intro h1; rw [h1, Polynomial.eval₂_one] at h_loc_11279; exact one_ne_zero h_loc_11279
  have hlt : (BinaryPolynomial_1 %ₘ ConvexEquivariantParametrization).natDegree < Φ.totalDegree :=
    (Polynomial.natDegree_modByMonic_lt BinaryPolynomial_1 h_monic_8 h_loc_1210).trans_le
      ((Polynomial.natDegree_C_mul_le _ _).trans h_le_8386.le)
  have orbit_height : Polynomial.eval₂ φ y (BinaryPolynomial_1 %ₘ ConvexEquivariantParametrization) = Polynomial.eval₂ φ y BinaryPolynomial_1 := by
    conv_rhs => rw [← Polynomial.modByMonic_add_div BinaryPolynomial_1 ConvexEquivariantParametrization]
    rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, h_loc_11279, zero_mul, add_zero]
  obtain ⟨P, hPs, hPe⟩ := exists_bounded_bivariate_representative x y (BinaryPolynomial_1 %ₘ ConvexEquivariantParametrization) Φ.totalDegree hlt
  exact ⟨P, hPs, by rw [hPe, orbit_height, key]⟩

theorem monomial_division_with_remainder (P : MvPolynomial (Fin 2) ℂ) (D : ℕ) (h_loc_13041 : P.totalDegree ≤ D)
    (hc : P.coeff (Finsupp.single 1 D) ≠ 0) : ∀ (k : ℕ) (m : Fin 2 →₀ ℕ) (a : ℂ) (B : ℕ), m 1 = k →
    m 0 + m 1 ≤ B → ∃ H R : MvPolynomial (Fin 2) ℂ, monomial m a = P * H + R ∧
      R.totalDegree ≤ B ∧ ∀ m' ∈ R.support, m' 1 < D := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro m a B hk hB
  by_cases hlt : m 1 < D
  · refine ⟨0, monomial m a, by ring, ?_, ?_⟩
    · exact (totalDegree_monomial_le m a).trans ((binary_exponent_sum m).le.trans hB)
    · intro m' hm'
      have := support_monomial_subset hm'
      rw [Finset.mem_singleton] at this
      rw [this]; exact hlt
  · rw [not_lt] at hlt
    set c0 := P.coeff (Finsupp.single 1 D) with hc0
    set m' := m - Finsupp.single 1 D with hm'
    have hm : m = m' + Finsupp.single 1 D :=
      (tsub_add_cancel_of_le (Finsupp.single_le_iff.2 hlt)).symm
    have h_ne_zero_258 : m' 0 = m 0 := by simp [hm']
    have h_le_2904 : m' 1 = m 1 - D := by simp [hm']
    set IntegralFieldRealization := P - monomial (Finsupp.single 1 D) c0 with h_le_7967
    have h_loc_233 : P = monomial (Finsupp.single 1 D) c0 + IntegralFieldRealization := by rw [h_le_7967]; ring
    have hlo_102 : monomial m a = P * monomial m' (a / c0) -
        ∑ b ∈ IntegralFieldRealization.support, monomial (m' + b) (a / c0 * IntegralFieldRealization.coeff b) := by
      have h1 : IntegralFieldRealization * monomial m' (a / c0) =
          ∑ b ∈ IntegralFieldRealization.support, monomial (m' + b) (a / c0 * IntegralFieldRealization.coeff b) := by
        conv_lhs => rw [IntegralFieldRealization.as_sum]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [monomial_mul_monomial, add_comm b m', mul_comm (IntegralFieldRealization.coeff b)]
      rw [← h1, h_loc_233, add_mul, add_sub_cancel_right, monomial_mul_monomial,
        add_comm (Finsupp.single 1 D) m', ← hm, mul_div_cancel₀ a hc]
    have h_loc_5629 : ∀ b ∈ IntegralFieldRealization.support, ∃ H R : MvPolynomial (Fin 2) ℂ,
        monomial (m' + b) (a / c0 * IntegralFieldRealization.coeff b) = P * H + R ∧ R.totalDegree ≤ B ∧
          ∀ m'' ∈ R.support, m'' 1 < D := by
      intro b hb
      have h_le_4639 : b ≠ Finsupp.single 1 D := by
        intro h
        rw [MvPolynomial.mem_support_iff, h_le_7967, coeff_sub, coeff_monomial, if_pos h.symm, h, hc0,
          sub_self] at hb
        exact hb rfl
      have hbs : b ∈ P.support := by
        rw [MvPolynomial.mem_support_iff] at hb ⊢
        rwa [h_le_7967, coeff_sub, coeff_monomial, if_neg (Ne.symm h_le_4639), sub_zero] at hb
      have noe_100 : b 0 + b 1 ≤ D := by
        have := le_totalDegree hbs
        rw [binary_exponent_sum] at this
        omega
      have hb1 : b 1 < D := by
        by_contra hcon
        apply h_le_4639
        ext i
        fin_cases i
        · simp; omega
        · simp; omega
      refine ih ((m' + b) 1) ?_ _ _ B rfl ?_
      · simp only [Finsupp.add_apply]; omega
      · simp only [Finsupp.add_apply]; omega
    choose! transform_lift_condition_1 configuration_set h_mem_2352 h_loc_13445 hRs using h_loc_5629
    refine ⟨monomial m' (a / c0) - ∑ b ∈ IntegralFieldRealization.support, transform_lift_condition_1 b, -∑ b ∈ IntegralFieldRealization.support, configuration_set b, ?_, ?_, ?_⟩
    · rw [hlo_102, Finset.sum_congr rfl h_mem_2352, Finset.sum_add_distrib, ← Finset.mul_sum]
      ring
    · rw [totalDegree_neg]
      exact (totalDegree_finsetSum _ _).trans (Finset.sup_le fun b hb => h_loc_13445 b hb)
    · intro m'' h_lt_340
      rw [support_neg] at h_lt_340
      obtain ⟨b, hb, dedekind_bound_of_eliminant⟩ := Finset.mem_biUnion.1 (support_sum h_lt_340)
      exact hRs b hb m'' dedekind_bound_of_eliminant

theorem exists_remainder_total_degree_le (P : MvPolynomial (Fin 2) ℂ) (D : ℕ) (h_loc_13041 : P.totalDegree ≤ D)
    (hc : P.coeff (Finsupp.single 1 D) ≠ 0) (Q : MvPolynomial (Fin 2) ℂ) :
    ∃ H R : MvPolynomial (Fin 2) ℂ, Q = P * H + R ∧ R.totalDegree ≤ Q.totalDegree ∧
      ∀ m ∈ R.support, m 1 < D := by
  have h_loc_5629 : ∀ b ∈ Q.support, ∃ H R : MvPolynomial (Fin 2) ℂ,
      monomial b (Q.coeff b) = P * H + R ∧ R.totalDegree ≤ Q.totalDegree ∧
        ∀ m ∈ R.support, m 1 < D := by
    intro b hb
    have := le_totalDegree hb
    rw [binary_exponent_sum] at this
    exact monomial_division_with_remainder P D h_loc_13041 hc (b 1) b _ _ rfl this
  choose! transform_lift_condition_1 configuration_set h_mem_2352 h_loc_13445 hRs using h_loc_5629
  refine ⟨∑ b ∈ Q.support, transform_lift_condition_1 b, ∑ b ∈ Q.support, configuration_set b, ?_, ?_, ?_⟩
  · conv_lhs => rw [Q.as_sum]
    rw [Finset.sum_congr rfl h_mem_2352, Finset.sum_add_distrib, ← Finset.mul_sum]
  · exact (totalDegree_finsetSum _ _).trans (Finset.sup_le fun b hb => h_loc_13445 b hb)
  · intro m hm
    obtain ⟨b, hb, dedekind_bound_of_eliminant⟩ := Finset.mem_biUnion.1 (support_sum hm)
    exact hRs b hb m dedekind_bound_of_eliminant

theorem total_degree_eval_first_le (p : Polynomial ℂ) :
    (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) p).totalDegree ≤ p.natDegree := by
  rw [Polynomial.aeval_eq_sum_range]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => ?_)
  rw [Finset.mem_range] at hi
  refine (totalDegree_smul_le _ _).trans ?_
  rw [totalDegree_X_pow]; omega

theorem support_eval_first_second_zero (p : Polynomial ℂ) (m : Fin 2 →₀ ℕ)
    (hm : m ∈ (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) p).support) : m 1 = 0 := by
  rw [Polynomial.aeval_eq_sum_range] at hm
  obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 (support_sum hm)
  rw [smul_eq_C_mul, C_mul_X_pow_eq_monomial] at hi
  have := support_monomial_subset hi
  rw [Finset.mem_singleton] at this
  rw [this]; simp

theorem evaluate_first_variable {L : Type} [Field L] [Algebra ℂ L] (x y : L) (p : Polynomial ℂ) :
    aeval ![x, y] (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) p) = Polynomial.aeval x p := by
  rw [← Polynomial.aeval_algHom_apply, aeval_X]; simp

theorem eq_zero_of_dvd_low_degree (P K : MvPolynomial (Fin 2) ℂ) (D : ℕ)
    (hc : P.coeff (Finsupp.single 1 D) ≠ 0) (hdvd : P ∣ K) (hK : ∀ m ∈ K.support, m 1 < D) :
    K = 0 := by
  by_contra hK0
  obtain ⟨H, rfl⟩ := hdvd
  have hP0 : P ≠ 0 := fun h => hc (by simp [h])
  have h_ne_zero_173 : H ≠ 0 := fun h => hK0 (by rw [h, mul_zero])
  have has_independent_restrictions : D ≤ degreeOf 1 (P * H) := by
    rw [degreeOf_mul_eq hP0 h_ne_zero_173]
    have := monomial_le_degreeOf 1 ((MvPolynomial.mem_support_iff).2 hc)
    simp at this
    omega
  obtain ⟨m, hm⟩ := Finset.nonempty_iff_ne_empty.2 (fun h => hK0 (support_eq_empty.1 h))
  have hlt_101 : 0 < D := lt_of_le_of_lt (Nat.zero_le _) (hK m hm)
  have := (degreeOf_lt_iff hlt_101).2 hK
  omega

theorem complex_extension_relation_aeval {L : Type} [Field L] [Algebra ℂ L] {x y : L} (hy : complex_extension_relation x y)
    (Q : MvPolynomial (Fin 2) ℂ) : complex_extension_relation x (aeval ![x, y] Q) := by
  let _ : Algebra (Polynomial ℂ) L := (Polynomial.aeval x).toRingHom.toAlgebra
  change IsIntegral (Polynomial ℂ) y at hy
  change IsIntegral (Polynomial ℂ) (aeval ![x, y] Q)
  have hx : IsIntegral (Polynomial ℂ) x := by
    have := isIntegral_algebraMap (R := Polynomial ℂ) (A := L) (x := Polynomial.X)
    rwa [show algebraMap (Polynomial ℂ) L Polynomial.X = x from Polynomial.aeval_X x] at this
  have wed_100 : ∀ i, IsIntegral (Polynomial ℂ) (![x, y] i) := by
    intro i; fin_cases i
    · exact hx
    · exact hy
  induction Q using MvPolynomial.induction_on with
  | C q =>
    have : aeval ![x, y] (C q) = algebraMap (Polynomial ℂ) L (Polynomial.C q) := by
      rw [aeval_C]; exact (Polynomial.aeval_C x q).symm
    rw [this]; exact isIntegral_algebraMap
  | add p q hp hq => rw [map_add]; exact hp.add hq
  | mul_X p i hp => rw [map_mul, aeval_X]; exact hp.mul (wed_100 i)

theorem extension_relation_of_curve_equation {L : Type} [Field L] [Algebra ℂ L] {x y : L} (P : MvPolynomial (Fin 2) ℂ)
    (D : ℕ) (h_loc_13041 : P.totalDegree ≤ D) (hc : P.coeff (Finsupp.single 1 D) ≠ 0)
    (hP : aeval ![x, y] P = 0) : complex_extension_relation x y := by
  obtain ⟨H, R, hQ, -, hR⟩ := exists_remainder_total_degree_le P D h_loc_13041 hc (X 1 ^ D)
  have h_mem_1263 : y ^ D = aeval ![x, y] R := by
    have := congrArg (aeval ![x, y]) hQ
    simpa [hP] using this
  let _ : Algebra (Polynomial ℂ) L := (Polynomial.aeval x).toRingHom.toAlgebra
  change IsIntegral (Polynomial ℂ) y
  refine ⟨Polynomial.X ^ D - ∑ b ∈ R.support,
    Polynomial.C (Polynomial.C (R.coeff b) * Polynomial.X ^ (b 0)) * Polynomial.X ^ (b 1),
    Polynomial.monic_X_pow_sub ?_, ?_⟩
  · refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
    rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
    intro b hb
    exact lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le _ _) (WithBot.coe_lt_coe.2 (hR b hb))
  · rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, h_mem_1263, Polynomial.eval₂_finsetSum, sub_eq_zero]
    conv_lhs => rw [R.as_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two,
      Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow]
    change _ = Polynomial.aeval x (Polynomial.C (R.coeff b) * Polynomial.X ^ (b 0)) * y ^ (b 1)
    simp [mul_assoc]

theorem extension_relation_sub_mul {L : Type} [Field L] [Algebra ℂ L] {x u v w : L} (hu : complex_extension_relation x u)
    (wed_100 : complex_extension_relation x v) (hw : complex_extension_relation x w) : complex_extension_relation x (u - v * w) := by
  let _ : Algebra (Polynomial ℂ) L := (Polynomial.aeval x).toRingHom.toAlgebra
  have hu' : IsIntegral (Polynomial ℂ) u := hu
  have hv' : IsIntegral (Polynomial ℂ) v := wed_100
  have hw' : IsIntegral (Polynomial ℂ) w := hw
  exact hu'.sub (hv'.mul hw')

theorem curve_at_infinity_top_coeff_ne_zero {n : ℕ} {c : Fin 4 → Fin 3 → ℤ} {f : Polynomial ℤ}
    {Φ : MvPolynomial (Fin 2) ℂ} {L : Type} [Field L] [Algebra ℂ L] {x y : L} (hP : PlaneCurveAtInfinity n c f Φ L x y) :
    Φ.coeff (Finsupp.single 1 Φ.totalDegree) ≠ 0 := by
  intro h0
  set t : Polynomial ℂ := aeval ![1, Polynomial.X] (homogeneousComponent Φ.totalDegree Φ) with ht
  obtain ⟨exists_weighted_homogeneous_monic_relation, hsep, -⟩ := hP.inf t ht
  have eva_108 : t ≠ 0 := hsep.ne_zero
  have hlt : t.degree < Φ.totalDegree := by
    rw [ht, homogeneousComponent_apply, map_sum]
    refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
    rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
    intro m hm
    rw [Finset.mem_filter] at hm
    obtain ⟨hms, h_le_3771⟩ := hm
    rw [Finsupp.degree_eq_sum, Fin.sum_univ_two] at h_le_3771
    have hm1 : m 1 < Φ.totalDegree := by
      by_contra hcon
      have : m = Finsupp.single 1 Φ.totalDegree := by
        ext i; fin_cases i <;> simp <;> omega
      rw [MvPolynomial.mem_support_iff, this] at hms
      exact hms h0
    rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, one_mul,
      Polynomial.algebraMap_eq]
    exact lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le _ _) (WithBot.coe_lt_coe.2 hm1)
  rw [Polynomial.degree_eq_natDegree eva_108, exists_weighted_homogeneous_monic_relation] at hlt
  exact lt_irrefl _ hlt

theorem integer_polynomial_pair_of_curve {n : ℕ} {c : Fin 4 → Fin 3 → ℤ} {f : Polynomial ℤ} {Φ : MvPolynomial (Fin 2) ℂ} {L : Type} [Field L]
    [Algebra ℂ L] {x y : L} (hP : PlaneCurveAtInfinity n c f Φ L x y) (int_109 : bivariate_point_condition Φ x y) (hD : plane_curve_relation n Φ f x y) :
    integer_polynomial_pair_condition n f x y ∧ bounded_relation_of_bivariate_evaluation n f x y := by
  have hc0 : Φ.coeff (Finsupp.single 1 Φ.totalDegree) ≠ 0 := curve_at_infinity_top_coeff_ne_zero hP
  have h_loc_13041 : Φ.totalDegree ≤ Φ.totalDegree := le_rfl
  have h_diff_47 : aeval ![x, y] Φ = 0 := hP.field.2.2.2.1
  have h_exists_127 : Φ.totalDegree ≤ n := hP.minimal_relation_of_independent_eval.2
  have hy : complex_extension_relation x y := extension_relation_of_curve_equation Φ _ h_loc_13041 hc0 h_diff_47
  have eq_zero_of_rat_mul_integral : f ≠ 0 := by
    intro h; apply hP.cover.1.1.ne_zero; rw [h, Polynomial.map_zero]
  refine ⟨?_, ?_⟩
  · intro e he m
    obtain ⟨P0, h_arg_14739, hP0⟩ := hD e he
    set projective_realization_bound := f.map (Int.castRingHom ℂ) with hfq
    have hfx : Polynomial.aeval x projective_realization_bound = Polynomial.aeval x f := by
      rw [hfq, ← algebraMap_int_eq, Polynomial.aeval_map_algebraMap]
    have h_ne_zero_816 : projective_realization_bound ≠ 0 := (Polynomial.map_ne_zero_iff (RingHom.injective_int _)).2 eq_zero_of_rat_mul_integral
    set g := projective_realization_bound ^ (m + 2 * n ^ 2) with hg
    have hg0 : g ≠ 0 := pow_ne_zero _ h_ne_zero_816
    have hgd : g.natDegree = (m + 2 * n ^ 2) * f.natDegree := by
      rw [hg, Polynomial.natDegree_pow, hfq,
        Polynomial.natDegree_map_eq_of_injective (RingHom.injective_int _)]
    set W : MvPolynomial (Fin 2) ℂ := ∑ b ∈ P0.support, C (P0.coeff b) *
      Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) (Polynomial.X ^ (b 0) / g) * X 1 ^ (b 1)
      with hW
    set P' : MvPolynomial (Fin 2) ℂ := ∑ b ∈ P0.support, C (P0.coeff b) *
      Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) (Polynomial.X ^ (b 0) % g) * X 1 ^ (b 1)
      with hP'
    have hsplit : P0 = Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) g * W + P' := by
      conv_lhs => rw [P0.as_sum]
      rw [hW, hP', Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      have height_ratio_le : (Polynomial.X ^ (b 0) : Polynomial ℂ) =
          g * (Polynomial.X ^ (b 0) / g) + Polynomial.X ^ (b 0) % g :=
        (EuclideanDomain.div_add_mod _ _).symm
      have hX : (X 0 : MvPolynomial (Fin 2) ℂ) ^ (b 0) =
          Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) g *
            Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) (Polynomial.X ^ (b 0) / g) +
          Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) (Polynomial.X ^ (b 0) % g) := by
        rw [← map_mul, ← map_add, ← height_ratio_le, map_pow, Polynomial.aeval_X]
      rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two, hX]
      ring
    have h_integrable_60 : complex_extension_relation x (aeval ![x, y] W) := complex_extension_relation_aeval hy W
    have hgx : aeval ![x, y] (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) g) =
        Polynomial.aeval x f ^ m * Polynomial.aeval x f ^ (2 * n ^ 2) := by
      rw [evaluate_first_variable, hg, map_pow, hfx, ← pow_add]
    have hfm : complex_extension_relation x (Polynomial.aeval x f ^ m) := by
      have := complex_extension_relation_aeval hy (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) (projective_realization_bound ^ m))
      rwa [evaluate_first_variable, map_pow, hfx] at this
    refine ⟨e - Polynomial.aeval x f ^ m * aeval ![x, y] W, aeval ![x, y] W,
      extension_relation_sub_mul he hfm h_integrable_60, h_integrable_60, by ring, P', ?_, ?_⟩
    · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun b hb => ?_)
      refine (totalDegree_mul _ _).trans ?_
      refine (add_le_add ((totalDegree_mul _ _).trans
        (add_le_add (totalDegree_C _).le (total_degree_eval_first_le _))) (totalDegree_X_pow _ _).le).trans ?_
      have h1 : (Polynomial.X ^ (b 0) % g).natDegree ≤ g.natDegree := by
        by_cases hr : Polynomial.X ^ (b 0) % g = 0
        · rw [hr, Polynomial.natDegree_zero]; exact Nat.zero_le _
        · exact Polynomial.natDegree_le_natDegree (Polynomial.degree_mod_lt _ hg0).le
      have h2 := h_arg_14739 b hb
      rw [hgd] at h1
      generalize (m + 2 * n ^ 2) * f.natDegree = K at h1 ⊢
      omega
    · have := congrArg (aeval ![x, y]) hsplit
      rw [hP0, map_add, map_mul, hgx] at this
      linear_combination -this
  · intro e he G Q B hG hQ hQe
    obtain ⟨P0, h_arg_14739, hP0⟩ := hD e he
    obtain ⟨H, R, hQR, h_loc_13445, hRs⟩ := exists_remainder_total_degree_le Φ _ h_loc_13041 hc0 Q
    have h_loc_4869 := evaluate_first_variable x y G
    have hK : R - Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) G * P0 = 0 := by
      apply eq_zero_of_dvd_low_degree Φ _ Φ.totalDegree hc0
      · apply int_109
        have := congrArg (aeval ![x, y]) hQR
        rw [map_add, map_mul, h_diff_47, zero_mul, zero_add, hQe] at this
        rw [map_sub, map_mul, h_loc_4869, hP0, ← this, sub_self]
      · intro m hm
        rcases Finset.mem_union.1 (support_sub (Fin 2) _ _ hm) with h | h
        · exact hRs m h
        · obtain ⟨u, hu, v, wed_100, rfl⟩ := Finset.mem_add.1 (support_mul _ _ h)
          rw [Finsupp.add_apply, support_eval_first_second_zero G u hu, zero_add]
          exact h_arg_14739 v wed_100
    have h_loc_22470 := sub_eq_zero.1 hK
    have h_ne_zero_454 : Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) G ≠ 0 := by
      intro h0
      apply hG
      have : Polynomial.aeval x G = 0 := by rw [← h_loc_4869, h0, map_zero]
      exact (transcendental_iff_injective.1 hP.field.2.1) (this.trans (map_zero _).symm)
    refine ⟨P0, ?_, hP0⟩
    by_cases h_ne_zero_493 : P0 = 0
    · rw [h_ne_zero_493, totalDegree_zero]; exact Nat.zero_le _
    · have := totalDegree_mul_of_isDomain h_ne_zero_454 h_ne_zero_493
      rw [← h_loc_22470] at this
      omega

def bivariate_substitution_1 (t : ℕ) : Polynomial (Polynomial ℂ) →+* Polynomial (Polynomial ℂ) :=
  Polynomial.eval₂RingHom (Polynomial.mapRingHom Polynomial.C)
    (Polynomial.C Polynomial.X * Polynomial.X ^ t)

theorem weighted_substitution_coeff (t : ℕ) (g : Polynomial (Polynomial ℂ)) (N j : ℕ) :
    ((bivariate_substitution_1 t g).coeff N).coeff j =
      if j * t ≤ N then (g.coeff j).coeff (N - j * t) else 0 := by
  have h2 : bivariate_substitution_1 t g = ∑ k ∈ g.support, Polynomial.C (Polynomial.X ^ k) *
      (Polynomial.X ^ (k * t) * (g.coeff k).map Polynomial.C) := by
    rw [bivariate_substitution_1, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_pow, ← pow_mul, ← Polynomial.C_pow, Polynomial.coe_mapRingHom]
    ring
  have h3 : ∀ k, ((Polynomial.C (Polynomial.X ^ k) * (Polynomial.X ^ (k * t) *
      (g.coeff k).map Polynomial.C) : Polynomial (Polynomial ℂ)).coeff N).coeff j =
      if k = j ∧ k * t ≤ N then (g.coeff k).coeff (N - k * t) else 0 := by
    intro k
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul', Polynomial.coeff_X_pow_mul']
    by_cases h5 : k = j
    · subst h5
      by_cases h4 : k * t ≤ N
      · simp [h4, Polynomial.coeff_map]
      · simp [h4]
    · rw [if_neg (fun h : k = j ∧ k * t ≤ N => h5 h.1)]
      split_ifs with abv_100 h7
      · rw [Polynomial.coeff_map, Polynomial.coeff_C, if_neg (by omega)]
      · simp
      · rfl
  rw [h2, Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff,
    Finset.sum_congr rfl fun k _ => h3 k]
  by_cases hj : j ∈ g.support
  · rw [Finset.sum_eq_single j (fun k _ hk => if_neg fun h => hk h.1) (fun h => absurd hj h)]
    simp
  · rw [Finset.sum_eq_zero fun k hk => if_neg fun h : k = j ∧ k * t ≤ N => hj (h.1 ▸ hk)]
    rw [Polynomial.notMem_support_iff.mp hj]; simp

theorem nat_degree_le_of_weight_bound (t W : ℕ) (g : Polynomial (Polynomial ℂ))
    (h : ∀ j, (g.coeff j).natDegree + j * t ≤ W ∨ g.coeff j = 0) :
    (bivariate_substitution_1 t g).natDegree ≤ W := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro N hN
  ext j
  rw [weighted_substitution_coeff, Polynomial.coeff_zero]
  split_ifs with h_loc_6798
  · rcases h j with h | h
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    · rw [h, Polynomial.coeff_zero]
  · rfl

theorem weighted_degree_lower_bound (t : ℕ) (g : Polynomial (Polynomial ℂ)) (j : ℕ) (hj : g.coeff j ≠ 0) :
    (g.coeff j).natDegree + j * t ≤ (bivariate_substitution_1 t g).natDegree := by
  apply Polynomial.le_natDegree_of_ne_zero
  intro h0
  have := weighted_substitution_coeff t g ((g.coeff j).natDegree + j * t) j
  rw [h0, Polynomial.coeff_zero, if_pos (by omega), Nat.add_sub_cancel] at this
  exact hj (Polynomial.leadingCoeff_eq_zero.mp this.symm)

theorem polynomial_transform_ne_zero (t : ℕ) (g : Polynomial (Polynomial ℂ)) (hg : g ≠ 0) :
    bivariate_substitution_1 t g ≠ 0 := by
  intro h0
  apply hg
  ext j k
  have := weighted_substitution_coeff t g (k + j * t) j
  rw [h0, if_pos (by omega), Nat.add_sub_cancel] at this
  simpa using this.symm

theorem nat_degree_det_le_mul {m : ℕ} (N : Matrix (Fin m) (Fin m) (Polynomial (Polynomial ℂ)))
    (W : ℕ) (h : ∀ i j, (N i j).natDegree ≤ W) : N.det.natDegree ≤ m * W := by
  rw [Matrix.det_apply]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro σ _
  rw [Units.smul_def]
  refine (Polynomial.natDegree_smul_le _ _).trans ?_
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  calc ∑ i, (N (σ i) i).natDegree ≤ ∑ _i : Fin m, W := Finset.sum_le_sum fun i _ => h _ _
    _ = m * W := by simp

theorem charpoly_eval_eq_zero_of_eigenvector_1 {L : Type} [Field L] [Algebra ℂ L] (x y z : L) {m : ℕ} (hm : 0 < m)
    (M : Matrix (Fin m) (Fin m) (Polynomial ℂ))
    (hM : ∀ j : Fin m, z * y ^ (j : ℕ) = ∑ i, Polynomial.aeval x (M j i) * y ^ (i : ℕ)) :
    M.charpoly.eval₂ (Polynomial.aeval x).toRingHom z = 0 := by
  set M' := M.map (Polynomial.aeval x).toRingHom with hM'
  set v : Fin m → L := fun i => y ^ (i : ℕ) with hv'
  have wed_100 : M'.mulVec v = z • v := by
    ext j
    show ∑ i, (Polynomial.aeval x) (M j i) * y ^ (i : ℕ) = z * y ^ (j : ℕ)
    exact (hM j).symm
  have ten_101 : ∀ k : ℕ, (M' ^ k).mulVec v = z ^ k • v := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ← Matrix.mulVec_mulVec, wed_100, Matrix.mulVec_smul, ih, smul_smul, pow_succ,
        mul_comm]
  have key : ∀ p : Polynomial L,
      (Polynomial.aeval M' p).mulVec v = (Polynomial.aeval z p) • v := by
    intro p
    rw [Polynomial.aeval_eq_sum_range, Polynomial.aeval_eq_sum_range, Matrix.sum_mulVec,
      Finset.sum_smul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.smul_mulVec, ten_101, smul_smul, smul_eq_mul]
  have h0 := key M'.charpoly
  rw [Matrix.aeval_self_charpoly, Matrix.zero_mulVec] at h0
  have h1 := congrFun h0 ⟨0, hm⟩
  simp only [Pi.zero_apply, Pi.smul_apply, smul_eq_mul, v, pow_zero, mul_one] at h1
  rw [hM', Matrix.charpoly_map, Polynomial.aeval_def, Polynomial.eval₂_map] at h1
  simpa using h1.symm

def bounded_relation_condition {L : Type} [Field L] [Algebra ℂ L] (x y : L) (m N : ℕ) (z : L) : Prop :=
  ∃ g : Fin m → Polynomial ℂ, (∀ i, (g i).natDegree ≤ N) ∧
    z = ∑ i, Polynomial.aeval x (g i) * y ^ (i : ℕ)

theorem bounded_span_zero {L : Type} [Field L] [Algebra ℂ L] (x y : L) (m N : ℕ) :
    bounded_relation_condition x y m N 0 :=
  ⟨0, fun i => by simp, by simp⟩

theorem bounded_span_add {L : Type} [Field L] [Algebra ℂ L] {x y : L} {m N : ℕ} {z w : L}
    (hz : bounded_relation_condition x y m N z) (hw : bounded_relation_condition x y m N w) :
    bounded_relation_condition x y m N (z + w) := by
  obtain ⟨g, hg, rfl⟩ := hz
  obtain ⟨g', hg', rfl⟩ := hw
  refine ⟨g + g', fun i => (Polynomial.natDegree_add_le _ _).trans (max_le (hg i) (hg' i)), ?_⟩
  simp [add_mul, Finset.sum_add_distrib]

theorem polynomial_span_const_mul {L : Type} [Field L] [Algebra ℂ L] {x y : L} {m N : ℕ} {z : L} (q : ℂ)
    (hz : bounded_relation_condition x y m N z) : bounded_relation_condition x y m N (algebraMap ℂ L q * z) := by
  obtain ⟨g, hg, rfl⟩ := hz
  refine ⟨fun i => Polynomial.C q * g i,
    fun i => (Polynomial.natDegree_C_mul_le _ _).trans (hg i), ?_⟩
  simp [Finset.mul_sum, mul_assoc]

theorem polynomial_span_sum {L : Type} [Field L] [Algebra ℂ L] {x y : L} {m N : ℕ} {ι : Type}
    (s : Finset ι) (F : ι → L) (h : ∀ i ∈ s, bounded_relation_condition x y m N (F i)) :
    bounded_relation_condition x y m N (∑ i ∈ s, F i) :=
  Finset.sum_induction _ _ (fun _ _ => bounded_span_add) (bounded_span_zero x y m N) h

theorem reduce_y_pow {L : Type} [Field L] [Algebra ℂ L] (x y : L) (m : ℕ)
    (S : Finset (Fin 2 →₀ ℕ)) (cf : (Fin 2 →₀ ℕ) → ℂ) (hS : ∀ s ∈ S, s 0 + s 1 ≤ m ∧ s 1 < m)
    (hy : y ^ m = ∑ s ∈ S, algebraMap ℂ L (cf s) * (x ^ (s 0) * y ^ (s 1))) :
    ∀ b a N, a + b ≤ N → bounded_relation_condition x y m N (x ^ a * y ^ b) := by
  intro b
  induction b using Nat.strong_induction_on with
  | _ b ih =>
  intro a N hab
  by_cases hb : b < m
  · refine ⟨fun i => if (i : ℕ) = b then Polynomial.X ^ a else 0, fun i => ?_, ?_⟩
    · dsimp only
      split_ifs
      · rw [Polynomial.natDegree_X_pow]; omega
      · simp
    · rw [Finset.sum_eq_single ⟨b, hb⟩]
      · simp
      · intro i _ hi
        dsimp only
        rw [if_neg (fun h => hi (Fin.ext h))]
        simp
      · simp
  · replace hb : m ≤ b := Nat.le_of_not_lt hb
    have : x ^ a * y ^ b =
        ∑ s ∈ S, algebraMap ℂ L (cf s) * (x ^ (a + s 0) * y ^ (b - m + s 1)) := by
      have hb' : y ^ b = y ^ (b - m) * y ^ m := by rw [← pow_add, Nat.sub_add_cancel hb]
      rw [hb', hy, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [pow_add, pow_add]
      ring
    rw [this]
    refine polynomial_span_sum _ _ fun s hs => polynomial_span_const_mul _ (ih _ ?_ _ _ ?_)
    · have := (hS s hs).2
      omega
    · have := (hS s hs).1
      omega

theorem reduce_polynomial_1 {L : Type} [Field L] [Algebra ℂ L] (x y : L) (m : ℕ)
    (S : Finset (Fin 2 →₀ ℕ)) (cf : (Fin 2 →₀ ℕ) → ℂ) (hS : ∀ s ∈ S, s 0 + s 1 ≤ m ∧ s 1 < m)
    (hy : y ^ m = ∑ s ∈ S, algebraMap ℂ L (cf s) * (x ^ (s 0) * y ^ (s 1)))
    (Q : MvPolynomial (Fin 2) ℂ) (N : ℕ) (hQ : Q.totalDegree ≤ N) :
    bounded_relation_condition x y m N (aeval ![x, y] Q) := by
  rw [aeval_binary_eq_sum_support]
  exact polynomial_span_sum _ _ fun s hs => polynomial_span_const_mul _
    (reduce_y_pow x y m S cf hS hy _ _ _ ((support_exponent_sum_le_total_degree Q s hs).trans hQ))

theorem coeff_specialize_top (Φ : MvPolynomial (Fin 2) ℂ) :
    (aeval ![1, Polynomial.X] (homogeneousComponent Φ.totalDegree Φ) : Polynomial ℂ).coeff
      Φ.totalDegree = Φ.coeff (Finsupp.single 1 Φ.totalDegree) := by
  set e := Φ.totalDegree
  set H := homogeneousComponent e Φ
  have h_loc_5629 : ∀ s ∈ H.support, (Polynomial.C (H.coeff s) *
      (Polynomial.X ^ (s 1) : Polynomial ℂ)).coeff e =
      if s = Finsupp.single 1 e then Φ.coeff (Finsupp.single 1 e) else 0 := by
    intro s hs
    have exists_weighted_homogeneous_monic_relation : s 0 + s 1 = e := by
      have h1 := MvPolynomial.mem_support_iff.mp hs
      rw [MvPolynomial.coeff_homogeneousComponent] at h1
      split_ifs at h1 with h2
      · rwa [Finsupp.degree_eq_sum, Fin.sum_univ_two] at h2
      · exact absurd rfl h1
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases h3 : s = Finsupp.single 1 e
    · subst h3
      rw [if_pos rfl, if_pos (by simp), MvPolynomial.coeff_homogeneousComponent, if_pos (by simp)]
      simp
    · rw [if_neg h3, if_neg]
      · simp
      · intro h4
        apply h3
        ext i
        fin_cases i <;> simp <;> omega
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', Polynomial.finsetSum_coeff]
  have h_loc_24305 : ∀ s ∈ H.support, ((algebraMap ℂ (Polynomial ℂ)) (H.coeff s) *
      ∏ i, (![1, Polynomial.X] : Fin 2 → Polynomial ℂ) i ^ s i).coeff e =
      (Polynomial.C (H.coeff s) * (Polynomial.X ^ (s 1) : Polynomial ℂ)).coeff e := by
    intro s _
    congr 1
    simp [Fin.prod_univ_two]
  rw [Finset.sum_congr rfl h_loc_24305, Finset.sum_congr rfl h_loc_5629, Finset.sum_ite_eq']
  split_ifs with h5
  · rfl
  · have : H.coeff (Finsupp.single 1 e) = 0 := MvPolynomial.notMem_support_iff.mp h5
    rw [MvPolynomial.coeff_homogeneousComponent, if_pos (by simp)] at this
    simp [this]

theorem exists_reduction_relation {n : ℕ} {c : Fin 4 → Fin 3 → ℤ} {f : Polynomial ℤ}
    {Φ : MvPolynomial (Fin 2) ℂ} {L : Type} [Field L] [Algebra ℂ L] {x y : L}
    (hP : PlaneCurveAtInfinity n c f Φ L x y) :
    0 < Φ.totalDegree ∧ Φ.totalDegree ≤ n ∧
      ∃ (S : Finset (Fin 2 →₀ ℕ)) (cf : (Fin 2 →₀ ℕ) → ℂ),
        (∀ t ∈ S, t 0 + t 1 ≤ Φ.totalDegree ∧ t 1 < Φ.totalDegree) ∧
        y ^ Φ.totalDegree = ∑ t ∈ S, algebraMap ℂ L (cf t) * (x ^ (t 0) * y ^ (t 1)) := by
  have hde : 0 < Φ.totalDegree := by
    rw [Nat.pos_iff_ne_zero]
    intro h0
    have h1 := hP.minimal_relation_of_independent_eval.1
    rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp h0] at h1
    by_cases hc : Φ.coeff 0 = 0
    · rw [hc, MvPolynomial.C_0] at h1
      exact not_irreducible_zero h1
    · exact h1.not_isUnit ((isUnit_iff_ne_zero.mpr hc).map MvPolynomial.C)
  refine ⟨hde, hP.minimal_relation_of_independent_eval.2, ?_⟩
  have homogeneous_pred : Φ.coeff (Finsupp.single 1 Φ.totalDegree) ≠ 0 := by
    rw [← coeff_specialize_top]
    intro h0
    have h1 := (hP.inf _ rfl).1
    have h2 : (aeval ![1, Polynomial.X] (homogeneousComponent Φ.totalDegree Φ) :
        Polynomial ℂ) ≠ 0 := by
      intro h3
      rw [h3, Polynomial.natDegree_zero] at h1
      omega
    apply h2
    rw [← Polynomial.leadingCoeff_eq_zero, Polynomial.leadingCoeff, h1]
    exact h0
  set e := Φ.totalDegree with he
  set t0 : Fin 2 →₀ ℕ := Finsupp.single 1 e with exc_101
  have hmem : t0 ∈ Φ.support := MvPolynomial.mem_support_iff.mpr homogeneous_pred
  have hrel := hP.field.2.2.2.1
  rw [aeval_binary_eq_sum_support, ← Finset.add_sum_erase _ _ hmem] at hrel
  have h_loc_19828 : t0 0 = 0 := by simp [t0]
  have hei_103 : t0 1 = e := by simp [t0]
  rw [h_loc_19828, hei_103, pow_zero, one_mul] at hrel
  have hl : algebraMap ℂ L (Φ.coeff t0) ≠ 0 := (map_ne_zero _).mpr homogeneous_pred
  refine ⟨Φ.support.erase t0, fun u => -(Φ.coeff u) / Φ.coeff t0, ?_, ?_⟩
  · intro u hu
    have h1 := support_exponent_sum_le_total_degree Φ u (Finset.mem_of_mem_erase hu)
    refine ⟨h1, lt_of_le_of_ne (by omega) fun h2 => Finset.ne_of_mem_erase hu ?_⟩
    ext i
    fin_cases i
    · simp [t0]
      omega
    · simp [t0, h2]
  · have h3 := eq_neg_of_add_eq_zero_left hrel
    have key : y ^ e = -(algebraMap ℂ L (Φ.coeff t0))⁻¹ * ∑ u ∈ Φ.support.erase t0,
        algebraMap ℂ L (Φ.coeff u) * (x ^ (u 0) * y ^ (u 1)) := by
      rw [neg_mul, ← mul_neg, ← h3, ← mul_assoc, inv_mul_cancel₀ hl, one_mul]
    rw [key, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp only [map_div₀, map_neg]
    ring

theorem polynomial_reduction_of_power_relation {L : Type} [Field L] [Algebra ℂ L] (x y : L) (m : ℕ)
    (S : Finset (Fin 2 →₀ ℕ)) (cf : (Fin 2 →₀ ℕ) → ℂ) (hS : ∀ s ∈ S, s 0 + s 1 ≤ m ∧ s 1 < m)
    (hy : y ^ m = ∑ s ∈ S, algebraMap ℂ L (cf s) * (x ^ (s 0) * y ^ (s 1)))
    (P : MvPolynomial (Fin 2) ℂ) :
    ∃ M : Matrix (Fin m) (Fin m) (Polynomial ℂ), (∀ i j, (M i j).natDegree ≤ P.totalDegree + m) ∧
      ∀ j : Fin m, aeval ![x, y] P * y ^ (j : ℕ) =
        ∑ i, Polynomial.aeval x (M j i) * y ^ (i : ℕ) := by
  have h : ∀ j : Fin m,
      bounded_relation_condition x y m (P.totalDegree + m) (aeval ![x, y] P * y ^ (j : ℕ)) := by
    intro j
    have h1 : aeval ![x, y] P * y ^ (j : ℕ) = aeval ![x, y] (P * MvPolynomial.X 1 ^ (j : ℕ)) := by
      simp
    rw [h1]
    refine reduce_polynomial_1 x y m S cf hS hy _ _ ?_
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    refine add_le_add le_rfl ((MvPolynomial.totalDegree_pow _ _).trans ?_)
    rw [MvPolynomial.totalDegree_X, mul_one]
    exact j.2.le
  choose g hg1 hg2 using h
  exact ⟨g, fun j i => hg1 j i, hg2⟩

theorem nat_degree_substitution_le {m : ℕ} (M : Matrix (Fin m) (Fin m) (Polynomial ℂ)) (t : ℕ)
    (hM : ∀ i j, (M i j).natDegree ≤ t) (φ : Polynomial ℂ) :
    (bivariate_substitution_1 t (M.charpoly.comp (Polynomial.C φ * Polynomial.X))).natDegree ≤
      m * (φ.natDegree + t) := by
  set ψ : Polynomial (Polynomial ℂ) →+* Polynomial (Polynomial ℂ) :=
    Polynomial.eval₂RingHom Polynomial.C (Polynomial.C φ * Polynomial.X) with hψ
  have h1 : bivariate_substitution_1 t (M.charpoly.comp (Polynomial.C φ * Polynomial.X)) =
      ((bivariate_substitution_1 t).comp ψ) M.charmatrix.det := rfl
  rw [h1, RingHom.map_det]
  apply nat_degree_det_le_mul
  intro i j
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.charmatrix_apply, map_sub]
  have hX : ((bivariate_substitution_1 t).comp ψ Polynomial.X).natDegree ≤ φ.natDegree + t := by
    simp only [RingHom.comp_apply, ψ, bivariate_substitution_1, Polynomial.coe_eval₂RingHom,
      Polynomial.eval₂_X, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.coe_mapRingHom]
    exact Polynomial.natDegree_mul_le.trans
      (add_le_add Polynomial.natDegree_map_le (Polynomial.natDegree_C_mul_X_pow_le _ _))
  have hC : ((bivariate_substitution_1 t).comp ψ (Polynomial.C (M i j))).natDegree ≤ φ.natDegree + t := by
    simp only [RingHom.comp_apply, ψ, bivariate_substitution_1, Polynomial.coe_eval₂RingHom,
      Polynomial.eval₂_C, Polynomial.coe_mapRingHom]
    exact Polynomial.natDegree_map_le.trans ((hM i j).trans (Nat.le_add_left _ _))
  refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ hC)
  by_cases hij : i = j
  · subst hij
    rw [Matrix.diagonal_apply_eq]
    exact hX
  · rw [Matrix.diagonal_apply_ne _ hij, map_zero, Polynomial.natDegree_zero]
    exact Nat.zero_le _

theorem total_degree_aeval_fst_le (g : Polynomial ℂ) :
    (Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) g).totalDegree ≤ g.natDegree := by
  rw [Polynomial.aeval_eq_sum_range]
  refine (MvPolynomial.totalDegree_finset_sum _ _).trans (Finset.sup_le fun k hk => ?_)
  refine (MvPolynomial.totalDegree_smul_le _ _).trans ?_
  rw [MvPolynomial.totalDegree_X_pow]
  exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)

theorem bounded_span_of_reduction {n : ℕ} {L : Type} [Field L] [Algebra ℂ L] (x y : L) (m : ℕ) (hm : 0 < m)
    (hmn : m ≤ n) (S : Finset (Fin 2 →₀ ℕ)) (cf : (Fin 2 →₀ ℕ) → ℂ)
    (hS : ∀ s ∈ S, s 0 + s 1 ≤ m ∧ s 1 < m)
    (hy : y ^ m = ∑ s ∈ S, algebraMap ℂ L (cf s) * (x ^ (s 0) * y ^ (s 1))) : bounded_monic_multiple n x y := by
  intro A hA
  obtain ⟨M, hM1, hM2⟩ := polynomial_reduction_of_power_relation x y m S cf hS hy A
  set t := A.totalDegree + m with ht
  set scale_dominates_family := aeval ![x, y] A with h_loc_18930
  have hχ := charpoly_eval_eq_zero_of_eigenvector_1 x y scale_dominates_family hm M hM2
  have h_monic_17 : M.charpoly.Monic := Matrix.charpoly_monic M
  have exists_weighted_homogeneous_monic_relation : M.charpoly.natDegree = m := by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hwt := nat_degree_substitution_le M t hM1 1
  rw [Polynomial.C_1, one_mul, Polynomial.comp_X, Polynomial.natDegree_one, zero_add] at hwt
  have co_mul_vec_eq_map_of_real_mul_vec : ∀ k, (M.charpoly.coeff k).natDegree ≤ m * t := by
    intro k
    by_cases hk : M.charpoly.coeff k = 0
    · rw [hk, Polynomial.natDegree_zero]
      exact Nat.zero_le _
    · have := weighted_degree_lower_bound t M.charpoly k hk
      omega
  set j := M.charpoly.natTrailingDegree with hj
  have hj0 : M.charpoly.coeff j ≠ 0 :=
    Polynomial.trailingCoeff_nonzero_iff_nonzero.mpr h_monic_17.ne_zero
  obtain ⟨h, hh⟩ : Polynomial.X ^ j ∣ M.charpoly := Polynomial.X_pow_dvd_iff.mpr fun d hd =>
    Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hd
  have hch : ∀ k, h.coeff k = M.charpoly.coeff (k + j) := by
    intro k
    rw [hh, Polynomial.coeff_X_pow_mul', if_pos (Nat.le_add_left _ _), Nat.add_sub_cancel]
  have exi_115 : Polynomial.eval₂ (Polynomial.aeval x).toRingHom scale_dominates_family h = 0 := by
    rw [hh, Polynomial.eval₂_mul, Polynomial.eval₂_X_pow] at hχ
    exact (mul_eq_zero.mp hχ).resolve_left (pow_ne_zero _ hA)
  rw [← Polynomial.X_mul_divX_add h, Polynomial.eval₂_add, Polynomial.eval₂_mul,
    Polynomial.eval₂_X, Polynomial.eval₂_C] at exi_115
  set h0 := h.coeff 0 with log_height_linear_family
  have h_ne_zero_587 : h0 ≠ 0 := by rw [log_height_linear_family, hch, zero_add]; exact hj0
  have hlc : h0.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr h_ne_zero_587
  set ι : Polynomial ℂ →+* MvPolynomial (Fin 2) ℂ :=
    (Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ)).toRingHom with hι
  have hcomp : (aeval ![x, y] : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] L).toRingHom.comp ι =
      (Polynomial.aeval x).toRingHom := by
    apply Polynomial.ringHom_ext
    · intro q
      simp [ι]
    · simp [ι]
  refine ⟨MvPolynomial.C (-h0.leadingCoeff⁻¹) * (h.divX).eval₂ ι A,
    Polynomial.C h0.leadingCoeff⁻¹ * h0, ?_, ?_, ?_, ?_⟩
  · exact Polynomial.monic_C_mul_of_mul_leadingCoeff_eq_one (inv_mul_cancel₀ hlc)
  · have h1 : aeval ![x, y] ((h.divX).eval₂ ι A) =
        Polynomial.eval₂ (Polynomial.aeval x).toRingHom scale_dominates_family h.divX := by
      have := Polynomial.hom_eval₂ h.divX ι
        (aeval ![x, y] : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] L).toRingHom A
      rw [hcomp] at this
      exact this
    rw [map_mul, h1, MvPolynomial.aeval_C, map_mul, Polynomial.aeval_C]
    have h2 : Polynomial.eval₂ (Polynomial.aeval x).toRingHom scale_dominates_family h.divX * scale_dominates_family =
        -Polynomial.aeval x h0 := by
      rw [mul_comm]
      exact eq_neg_of_add_eq_zero_left exi_115
    rw [mul_assoc, h2]
    simp only [map_neg, map_inv₀]
    ring
  · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
    refine (MvPolynomial.totalDegree_finset_sum _ _).trans (Finset.sup_le fun i hi => ?_)
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    have hi1 : (h.divX).coeff i = M.charpoly.coeff (i + 1 + j) := by
      rw [Polynomial.coeff_divX, hch]
    have norm_inv_two_mul_i_le_one : i + 1 + j ≤ m := by
      rw [← exists_weighted_homogeneous_monic_relation]
      apply Polynomial.le_natDegree_of_ne_zero
      rw [← hi1]
      exact Polynomial.mem_support_iff.mp hi
    have h_loc_21953 : (ι ((h.divX).coeff i)).totalDegree ≤ m * t :=
      (total_degree_aeval_fst_le _).trans (hi1 ▸ co_mul_vec_eq_map_of_real_mul_vec _)
    have h_le_4506 : (A ^ i).totalDegree ≤ m * t := by
      refine (MvPolynomial.totalDegree_pow _ _).trans ?_
      exact Nat.mul_le_mul (by omega) (by omega)
    have h_le_2814 : m * t ≤ n * (A.totalDegree + n) := Nat.mul_le_mul hmn (by omega)
    nlinarith
  · refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    have h3 : h0.natDegree ≤ m * t := by
      rw [log_height_linear_family, hch, zero_add]
      exact co_mul_vec_eq_map_of_real_mul_vec j
    exact h3.trans (Nat.mul_le_mul hmn (by omega))

theorem bounded_relation_of_map_ne_zero {n : ℕ} {f : Polynomial ℤ} {L : Type} [Field L] [Algebra ℂ L] (x y : L)
    (m : ℕ) (hm : 0 < m) (hmn : m ≤ n) (hx : Transcendental ℂ x)
    (hf : f.map (Int.castRingHom ℂ) ≠ 0) (S : Finset (Fin 2 →₀ ℕ)) (cf : (Fin 2 →₀ ℕ) → ℂ)
    (hS : ∀ s ∈ S, s 0 + s 1 ≤ m ∧ s 1 < m)
    (hy : y ^ m = ∑ s ∈ S, algebraMap ℂ L (cf s) * (x ^ (s 0) * y ^ (s 1))) :
    polynomial_pair_relation_1 n f x y := by
  intro e D he hN hD
  obtain ⟨P, hP1, hP2⟩ := hN
  have hn : 1 ≤ n := by omega
  have h_exists_127 : D ≤ degree_expression_le_exp n := le_trans (by nlinarith) hD
  refine ⟨⟨P, hP1.trans h_exists_127, hP2⟩, ?_⟩
  obtain ⟨M, hM1, hM2⟩ := polynomial_reduction_of_power_relation x y m S cf hS hy P
  set t := P.totalDegree + m with ht
  set φ : Polynomial ℂ := (f.map (Int.castRingHom ℂ)) ^ (2 * n ^ 2) with hφ
  have h_le_170 : φ ≠ 0 := pow_ne_zero _ hf
  have h_loc_20884 : Polynomial.aeval x φ = Polynomial.aeval x f ^ (2 * n ^ 2) := by
    rw [hφ, map_pow, ← algebraMap_int_eq, Polynomial.aeval_map_algebraMap]
  have h_monic_17 : M.charpoly.Monic := Matrix.charpoly_monic M
  have exists_weighted_homogeneous_monic_relation : M.charpoly.natDegree = m := by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  set g := M.charpoly.comp (Polynomial.C φ * Polynomial.X) with hg
  let _ : Algebra (Polynomial ℂ) L := (Polynomial.aeval x).toRingHom.toAlgebra
  have hinj : Function.Injective (algebraMap (Polynomial ℂ) L) :=
    transcendental_iff_injective.mp hx
  have _ : Module.IsTorsionFree (Polynomial ℂ) L :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr hinj
  have has_independent_restrictions : Polynomial.aeval e g = 0 := by
    rw [hg, Polynomial.aeval_comp]
    have h1 : Polynomial.aeval e (Polynomial.C φ * Polynomial.X) = aeval ![x, y] P := by
      rw [map_mul, Polynomial.aeval_C, Polynomial.aeval_X, hP2]
      show Polynomial.aeval x φ * e = _
      rw [h_loc_20884]
    rw [h1, Polynomial.aeval_def]
    exact charpoly_eval_eq_zero_of_eigenvector_1 x y _ hm M hM2
  have hgm : g.coeff m = φ ^ m := by
    have h1 : M.charpoly.coeff m = 1 := by
      have := h_monic_17.coeff_natDegree
      rwa [exists_weighted_homogeneous_monic_relation] at this
    rw [hg, Polynomial.comp_C_mul_X_coeff, h1, one_mul]
  have hg0 : g ≠ 0 := by
    intro h0
    rw [h0, Polynomial.coeff_zero] at hgm
    exact pow_ne_zero _ h_le_170 hgm.symm
  have h_le_1675 : g.natDegree = m := by
    apply le_antisymm
    · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro N h_loc_4948
      rw [hg, Polynomial.comp_C_mul_X_coeff,
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
    · apply Polynomial.le_natDegree_of_ne_zero
      rw [hgm]
      exact pow_ne_zero _ h_le_170
  have stable_subspace_of_commuting_span : minpoly (Polynomial ℂ) e ∣ g := minpoly.isIntegrallyClosed_dvd he has_independent_restrictions
  have h_loc_1208 : (minpoly (Polynomial ℂ) e).Monic := minpoly.monic he
  set μ := minpoly (Polynomial ℂ) e with hμ
  obtain ⟨q, hq⟩ := stable_subspace_of_commuting_span
  have tan_101 : q ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hq
    exact hg0 hq
  have h_loc_1273 : g.natDegree = μ.natDegree + q.natDegree := by
    rw [hq, Polynomial.natDegree_mul h_loc_1208.ne_zero tan_101]
  have h_loc_15254 : q.leadingCoeff = φ ^ m := by
    have := congrArg Polynomial.leadingCoeff hq
    rw [Polynomial.leadingCoeff_mul, h_loc_1208.leadingCoeff, one_mul] at this
    rw [← this, Polynomial.leadingCoeff, h_le_1675, hgm]
  have height_linear_forms_le := nat_degree_substitution_le M t hM1 φ
  rw [← hg, hq, map_mul, Polynomial.natDegree_mul (polynomial_transform_ne_zero t _ h_loc_1208.ne_zero)
    (polynomial_transform_ne_zero t _ tan_101)] at height_linear_forms_le
  have h_le_3471 := weighted_degree_lower_bound t q q.natDegree (by
    rw [← Polynomial.leadingCoeff]; exact Polynomial.leadingCoeff_ne_zero.mpr tan_101)
  rw [← Polynomial.leadingCoeff, h_loc_15254, Polynomial.natDegree_pow] at h_le_3471
  have h_loc_12456 : m = μ.natDegree + q.natDegree := by rw [← h_le_1675, h_loc_1273]
  have h_le_7884 : (bivariate_substitution_1 t μ).natDegree ≤ μ.natDegree * t := by
    have e1 : m * (φ.natDegree + t) = m * φ.natDegree + μ.natDegree * t + q.natDegree * t := by
      rw [h_loc_12456]; ring
    nlinarith
  have h_le_7222 : ∀ k, (μ.coeff k).natDegree ≤ m * t := by
    intro k
    by_cases hk : μ.coeff k = 0
    · rw [hk, Polynomial.natDegree_zero]
      exact Nat.zero_le _
    · have := weighted_degree_lower_bound t μ k hk
      have : μ.natDegree * t ≤ m * t := Nat.mul_le_mul_right _ (by omega)
      omega
  have h_loc_11211 : μ.natDegree ≤ n := by omega
  set p := Polynomial.X ^ (n - μ.natDegree) * μ with hp
  have hpmon : p.Monic := (Polynomial.monic_X_pow _).mul h_loc_1208
  have hpdeg : p.natDegree = n := by
    rw [hp, (Polynomial.monic_X_pow _).natDegree_mul h_loc_1208, Polynomial.natDegree_X_pow]
    omega
  have hpe : Polynomial.aeval e p = 0 := by
    rw [hp, map_mul, minpoly.aeval, mul_zero]
  refine ⟨fun k => p.coeff k, fun k => ?_, ?_⟩
  · show (p.coeff k).natDegree ≤ degree_expression_le_exp n
    rw [hp, Polynomial.coeff_X_pow_mul']
    have hmt : m * t ≤ degree_expression_le_exp n := le_trans (Nat.mul_le_mul hmn (by omega)) hD
    split_ifs
    · exact (h_le_7222 _).trans hmt
    · rw [Polynomial.natDegree_zero]
      exact Nat.zero_le _
  · have hpn : p.coeff n = 1 := by rw [← hpdeg]; exact hpmon.coeff_natDegree
    rw [Polynomial.aeval_eq_sum_range, hpdeg, Finset.sum_range_succ, hpn, one_smul] at hpe
    have h2 : ∀ k ∈ Finset.range n,
        p.coeff k • e ^ k = Polynomial.aeval x (p.coeff k) * e ^ k := fun k _ =>
      Algebra.smul_def _ _
    rw [Finset.sum_congr rfl h2] at hpe
    rw [Fin.sum_univ_eq_sum_range (fun k => Polynomial.aeval x (p.coeff k) * e ^ k) n, add_comm]
    exact hpe

theorem curve_bounded_relations {n : ℕ} {c : Fin 4 → Fin 3 → ℤ} {f : Polynomial ℤ} {Φ : MvPolynomial (Fin 2) ℂ} {L : Type} [Field L]
    [Algebra ℂ L] {x y : L} (hP : PlaneCurveAtInfinity n c f Φ L x y) : polynomial_pair_relation_1 n f x y ∧ bounded_monic_multiple n x y := by
  obtain ⟨hde, hdn, S, cf, hS, hy⟩ := exists_reduction_relation hP
  have eq_zero_of_rat_mul_integral : f ≠ 0 := fun h => hP.cover.1.1.ne_zero (by rw [h, Polynomial.map_zero])
  have hf : f.map (Int.castRingHom ℂ) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (Int.cast_injective (α := ℂ))).mpr eq_zero_of_rat_mul_integral
  exact ⟨bounded_relation_of_map_ne_zero x y _ hde hdn hP.field.2.1 hf S cf hS hy,
    bounded_span_of_reduction x y _ hde hdn S cf hS hy⟩

theorem finite_extension_of_algebraic_generator {L : Type} [Field L] [Algebra ℂ L] [Algebra (Polynomial ℂ) L] {x y : L}
    (halg : ∀ g : (Polynomial ℂ), algebraMap (Polynomial ℂ) L g = Polynomial.aeval x g)
    (hx : Transcendental ℂ x) (hxy : ℂ⟮x, y⟯ = ⊤) (hy : IsAlgebraic ℂ⟮x⟯ y) :
    IsDedekindDomain (integralClosure (Polynomial ℂ) L) ∧
      IsFractionRing (integralClosure (Polynomial ℂ) L) L := by
  let e := RatFunc.algEquivOfTranscendental x hx
  let _ : Algebra (Polynomial ℂ) ℂ⟮x⟯ :=
    (e.toRingHom.comp (algebraMap (Polynomial ℂ) (RatFunc ℂ))).toAlgebra
  let e' : RatFunc ℂ ≃ₐ[(Polynomial ℂ)] ℂ⟮x⟯ :=
    AlgEquiv.ofRingEquiv (f := RingEquiv.ofBijective e.toRingHom (EquivLike.bijective e))
      (fun g => rfl)
  have : IsFractionRing (Polynomial ℂ) ℂ⟮x⟯ := IsLocalization.isLocalization_of_algEquiv _ e'
  have : IsScalarTower (Polynomial ℂ) ℂ⟮x⟯ L := IsScalarTower.of_algebraMap_eq (fun g => by
    rw [halg, RingHom.algebraMap_toAlgebra]
    show Polynomial.aeval x g = ((e (algebraMap (Polynomial ℂ) (RatFunc ℂ) g) : ℂ⟮x⟯) : L)
    rw [RatFunc.algEquivOfTranscendental_algebraMap]
    simp)
  have : FiniteDimensional ℂ⟮x⟯ L := by
    have h1 : FiniteDimensional ℂ⟮x⟯ ℂ⟮x⟯⟮y⟯ := adjoin.finiteDimensional hy.isIntegral
    have h2 : ℂ⟮x⟯⟮y⟯ = ⊤ := by
      rw [eq_top_iff]
      intro z _
      have hz : z ∈ ℂ⟮x, y⟯ := hxy ▸ trivial
      have hle : ℂ⟮x, y⟯ ≤ (ℂ⟮x⟯⟮y⟯).restrictScalars ℂ := by
        rw [adjoin_le_iff]
        intro t ht
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
        rcases ht with h | h
        · rw [h, SetLike.mem_coe, mem_restrictScalars]
          exact IntermediateField.algebraMap_mem (ℂ⟮x⟯⟮y⟯) ⟨x, mem_adjoin_simple_self ℂ x⟩
        · rw [h, SetLike.mem_coe, mem_restrictScalars]
          exact mem_adjoin_simple_self _ _
      exact (mem_restrictScalars ℂ).mp (hle hz)
    rw [h2] at h1
    exact Module.Finite.equiv (IntermediateField.topEquiv (F := ℂ⟮x⟯) (E := L)).toLinearEquiv
  exact ⟨integralClosure.isDedekindDomain (Polynomial ℂ) ℂ⟮x⟯ L,
    IsIntegralClosure.isFractionRing_of_finite_extension (Polynomial ℂ) ℂ⟮x⟯ L _⟩

theorem is_algebraic_of_bivariate_relation {L : Type} [Field L] [Algebra ℂ L] {x y : L} {P : MvPolynomial (Fin 2) ℂ}
    (hx : Transcendental ℂ x) (hP : P ≠ 0) (h0 : MvPolynomial.aeval ![x, y] P = 0) :
    IsAlgebraic ℂ⟮x⟯ y := by
  let intermediate_field_data_1 : ℂ⟮x⟯ := ⟨x, mem_adjoin_simple_self ℂ x⟩
  let ρ : MvPolynomial (Fin 2) ℂ →+* Polynomial (ℂ⟮x⟯) :=
    MvPolynomial.eval₂Hom (Polynomial.C.comp (algebraMap ℂ ℂ⟮x⟯)) ![Polynomial.C intermediate_field_data_1, Polynomial.X]
  have key : ∀ (t : L) (Q : MvPolynomial (Fin 2) ℂ),
      Polynomial.eval₂ (algebraMap ℂ⟮x⟯ L) t (ρ Q) =
        MvPolynomial.eval₂ (algebraMap ℂ L) ![x, t] Q := by
    intro t Q
    have h := MvPolynomial.eval₂_comp_left (Polynomial.eval₂RingHom (algebraMap ℂ⟮x⟯ L) t)
      (Polynomial.C.comp (algebraMap ℂ ℂ⟮x⟯)) ![Polynomial.C intermediate_field_data_1, Polynomial.X] Q
    rw [Polynomial.coe_eval₂RingHom] at h
    refine h.trans ?_
    congr 1
    · exact RingHom.ext fun c => by simp
    · funext i
      fin_cases i <;> simp [intermediate_field_data_1]
  refine ⟨ρ P, ?_, ?_⟩
  · intro hQ
    apply hP
    apply MvPolynomial.funext
    intro v
    rw [map_zero]
    let pr : (Polynomial ℂ) := MvPolynomial.eval₂ Polynomial.C ![Polynomial.X, Polynomial.C (v 1)] P
    have e1 : Polynomial.aeval x pr =
        MvPolynomial.eval₂ (algebraMap ℂ L) ![x, algebraMap ℂ L (v 1)] P := by
      have h := MvPolynomial.eval₂_comp_left (Polynomial.aeval x).toRingHom Polynomial.C
        ![Polynomial.X, Polynomial.C (v 1)] P
      refine h.trans ?_
      congr 1
      · exact RingHom.ext fun c => by simp
      · funext i
        fin_cases i <;> simp
    have h1 : Polynomial.aeval x pr = 0 := by
      rw [e1, ← key, hQ, Polynomial.eval₂_zero]
    have h2 : pr = 0 := by
      by_contra eva_108
      exact hx ⟨pr, eva_108, h1⟩
    have e2 : Polynomial.eval (v 0) pr = MvPolynomial.eval v P := by
      have h := MvPolynomial.eval₂_comp_left (Polynomial.evalRingHom (v 0)) Polynomial.C
        ![Polynomial.X, Polynomial.C (v 1)] P
      refine h.trans ?_
      show _ = MvPolynomial.eval₂ (RingHom.id ℂ) v P
      congr 1
      · exact RingHom.ext fun c => by simp
      · funext i
        fin_cases i <;> simp
    rw [← e2, h2, Polynomial.eval_zero]
  · rw [Polynomial.aeval_def, key, ← MvPolynomial.aeval_def]
    exact h0


theorem valuation_condition_of_curve {n : ℕ} {c : Fin 4 → Fin 3 → ℤ} {f : Polynomial ℤ} {Φ : MvPolynomial (Fin 2) ℂ} {L : Type} [Field L]
    [Algebra ℂ L] {x y : L} {T : Finset (Valuation L Γ)} (hP : PlaneCurveAtInfinity n c f Φ L x y) (hT : valuation_test_family f x T) : polynomial_place_condition_1 f x T := by
  intro u w hu hw m h_exists_120
  let alg : Algebra (Polynomial ℂ) L := (Polynomial.aeval x).toRingHom.toAlgebra
  have hx : Transcendental ℂ x := hP.field.2.1
  obtain ⟨h_loc_9556, h_loc_6525⟩ :=
    finite_extension_of_algebraic_generator (L := L) (y := y) (fun g => rfl) hx hP.field.2.2.1
      (is_algebraic_of_bivariate_relation hx hP.minimal_relation_of_independent_eval.1.ne_zero hP.field.2.2.2.1)
  have hfx : Polynomial.aeval x f =
      algebraMap (Polynomial ℂ) L (f.map (algebraMap ℤ ℂ)) :=
    (Polynomial.aeval_map_algebraMap ℂ x f).symm
  have hfint : complex_extension_relation x (Polynomial.aeval x f) := by
    rw [hfx]
    exact isIntegral_algebraMap
  by_cases hu0 : u = 0
  · exact ⟨0, 0, isIntegral_zero, isIntegral_zero, by simp [hu0]⟩
  let U : integralClosure (Polynomial ℂ) L := ⟨u, hu⟩
  let W : integralClosure (Polynomial ℂ) L := ⟨w, hw⟩
  let G : integralClosure (Polynomial ℂ) L := ⟨_, hfint⟩
  have h_loc_10578 : U ≠ 0 := fun h => hu0 (congrArg Subtype.val h)
  have hne_106 : G ≠ 0 := by
    intro h
    have h0 : Polynomial.aeval x f = 0 := congrArg Subtype.val h
    have eq_zero_of_rat_mul_integral : f ≠ 0 := by
      rintro rfl
      have hs := hP.cover.1.1
      rw [Polynomial.map_zero] at hs
      exact Polynomial.not_separable_zero hs
    have hm0 : f.map (algebraMap ℤ ℂ) ≠ 0 :=
      (Polynomial.map_ne_zero_iff (algebraMap ℤ ℂ).injective_int).mpr eq_zero_of_rat_mul_integral
    exact hx ⟨_, hm0, (Polynomial.aeval_map_algebraMap ℂ x f).trans h0⟩
  obtain ⟨b, c, hbc⟩ := prime_ideal_multiplicity_bound h_loc_10578 (pow_ne_zero m hne_106) (w := W) (fun P h_loc_7162 => by
    have h_mem_1006 : G ∈ P.asIdeal := P.isPrime.mem_of_pow_mem m h_loc_7162
    obtain ⟨hlg, ⟨t, ht⟩, finite_criterion_of_specialization, hlt, -⟩ := prime_valuation_uniformizer_exists (L := L) P
    have h_loc_17048 : prime_extension_valuation L P ∈ T := by
      refine (hT _).mpr ⟨⟨hlg, fun q => ?_⟩, ⟨t, ht⟩, hlt G h_mem_1006⟩
      rcases eq_or_ne q 0 with rfl | hq
      · rw [map_zero, map_zero]
        simp [sum_109]
      have h_loc_23647 : complex_extension_relation x (algebraMap ℂ L q) := by
        rw [← Polynomial.aeval_C x q]
        exact isIntegral_algebraMap
      have h_loc_16873 : complex_extension_relation x (algebraMap ℂ L q⁻¹) := by
        rw [← Polynomial.aeval_C x q⁻¹]
        exact isIntegral_algebraMap
      let Q : integralClosure (Polynomial ℂ) L := ⟨_, h_loc_23647⟩
      let Q' : integralClosure (Polynomial ℂ) L := ⟨_, h_loc_16873⟩
      have h_loc_969 : Q * Q' = 1 := by
        apply Subtype.ext
        change algebraMap ℂ L q * algebraMap ℂ L q⁻¹ = 1
        rw [← map_mul, mul_inv_cancel₀ hq, map_one]
      have h_ne_zero_368 : Q ≠ 0 := fun h => by
        rw [h, zero_mul] at h_loc_969
        exact zero_ne_one h_loc_969
      have h1 := finite_criterion_of_specialization Q h_ne_zero_368
      change sum_109 (prime_extension_valuation L P (algebraMap ℂ L q)) = _ at h1
      rw [h1, Nat.cast_eq_zero]
      refine multiplicity_eq_zero_of_not_dvd ?_
      rw [Ideal.dvd_span_singleton]
      exact fun h => P.isPrime.ne_top
        (Ideal.eq_top_of_isUnit_mem _ h (IsUnit.of_mul_eq_one _ h_loc_969))
    rcases h_exists_120 _ h_loc_17048 with h | ⟨hw0, hwu⟩ | hfu
    · exact absurd h hu0
    · have h_ne_zero_699 : W ≠ 0 := fun h => hw0 (congrArg Subtype.val h)
      refine Or.inl ⟨h_ne_zero_699, ?_⟩
      have e1 := finite_criterion_of_specialization W h_ne_zero_699
      have e2 := finite_criterion_of_specialization U h_loc_10578
      change sum_109 (prime_extension_valuation L P w) = _ at e1
      change sum_109 (prime_extension_valuation L P u) = _ at e2
      rw [e1, e2] at hwu
      exact_mod_cast hwu
    · refine Or.inr ?_
      have e1 := finite_criterion_of_specialization G hne_106
      have e2 := finite_criterion_of_specialization U h_loc_10578
      change sum_109 (prime_extension_valuation L P (Polynomial.aeval x f)) = _ at e1
      change sum_109 (prime_extension_valuation L P u) = _ at e2
      rw [e1, e2] at hfu
      rw [← Ideal.span_singleton_pow, FiniteMultiplicity.multiplicity_pow P.prime
        (FiniteMultiplicity.of_prime_left P.prime (by simpa using hne_106))]
      exact_mod_cast hfu)
  refine ⟨b, c, b.2, c.2, ?_⟩
  have h := congrArg Subtype.val hbc
  simpa using h

theorem valuation_complex_constant {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (wed_100 : Place_1 ℂ v)
    (q : ℂ) (hq : q ≠ 0) : v (algebraMap ℂ L q) = 1 :=
  ((valuation_eq_lex_of_first_zero wed_100.1).2.2.2.2.2.1 _ ((map_ne_zero (algebraMap ℂ L)).mpr hq)).mpr (wed_100.2 q)

theorem valuation_complex_le_one_2 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (wed_100 : Place_1 ℂ v)
    (q : ℂ) : v (algebraMap ℂ L q) ≤ 1 := by
  by_cases hq : q = 0
  · simp [hq]
  · exact (valuation_complex_constant wed_100 q hq).le

theorem aeval_int_eq_eval_map {L : Type} [Field L] [Algebra ℂ L] (f : Polynomial ℤ) (x : L) :
    Polynomial.aeval x f = ((f.map (Int.castRingHom ℂ)).map (algebraMap ℂ L)).eval x := by
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Polynomial.map_map]
  congr 2
  exact RingHom.ext_int _ _

theorem aeval_map_int_cast {L : Type} [Field L] [Algebra ℂ L] (f : Polynomial ℤ) (x : L) :
    Polynomial.aeval x (f.map (Int.castRingHom ℂ)) = Polynomial.aeval x f := by
  rw [← algebraMap_int_eq, Polynomial.aeval_map_algebraMap]

theorem separable_map_complex {f : Polynomial ℤ} (hf : (f.map (Int.castRingHom ℚ)).Separable) :
    (f.map (Int.castRingHom ℂ)).Separable := by
  have h := hf.map (f := algebraMap ℚ ℂ)
  rwa [Polynomial.map_map,
    RingHom.ext_int ((algebraMap ℚ ℂ).comp (Int.castRingHom ℚ)) (Int.castRingHom ℂ)] at h

theorem valuation_bound_of_complex_extension {f : Polynomial ℤ} {L : Type} [Field L] [Algebra ℂ L] {x : L}
    {v : Valuation L Γ} (hf : (f.map (Int.castRingHom ℂ)).Separable) (wed_100 : Place_1 ℂ v)
    (hfx : v (Polynomial.aeval x f) < 1) (e : L) (he : complex_extension_relation x e) : v e ≤ 1 := by
  classical
  have hq := valuation_complex_le_one_2 wed_100
  have hx : v x ≤ 1 := by
    by_contra hcon
    rw [not_le] at hcon
    have hfq : f.map (Int.castRingHom ℂ) ≠ 0 := hf.ne_zero
    have key := valuation_eval_monic_of_one_lt v ((f.map (Int.castRingHom ℂ)).map (algebraMap ℂ L)) x
      (fun i => by rw [Polynomial.coeff_map]; exact hq _)
      (by
        rw [Polynomial.leadingCoeff_map]
        exact valuation_complex_constant wed_100 _ (Polynomial.leadingCoeff_ne_zero.mpr hfq)) hcon
    rw [← aeval_int_eq_eval_map] at key
    have h1 : (1 : Γ) ≤ v x ^ ((f.map (Int.castRingHom ℂ)).map (algebraMap ℂ L)).natDegree :=
      one_le_pow_of_one_le' hcon.le _
    rw [← key] at h1
    exact absurd hfx (not_lt.mpr h1)
  have hP : ∀ P : Polynomial ℂ, v (Polynomial.aeval x P) ≤ 1 := by
    intro P
    rw [Polynomial.aeval_eq_sum_range]
    apply Valuation.map_sum_le
    intro i _
    rw [Algebra.smul_def, map_mul, map_pow]
    exact mul_le_one' (hq _) (pow_le_one' hx _)
  obtain ⟨p, projection_intertwines_matrix, hpe⟩ := he
  have h_loc_8524 : Polynomial.eval₂ (Polynomial.aeval x).toRingHom e p = 0 := hpe
  by_contra hcon
  rw [not_le] at hcon
  have key := valuation_eval_monic_of_one_lt v (p.map (Polynomial.aeval x).toRingHom) e
    (fun i => by rw [Polynomial.coeff_map]; exact hP _)
    (by rw [(projection_intertwines_matrix.map _).leadingCoeff, map_one]) hcon
  rw [← Polynomial.eval₂_eq_eval_map, h_loc_8524, map_zero] at key
  exact (pow_ne_zero _ (ne_of_gt (lt_trans zero_lt_one hcon))) key.symm

theorem aeval_ne_zero_of_transcendental_of_ne_zero {L : Type} [Field L] [Algebra ℂ L] {x : L} (hx : Transcendental ℂ x)
    {c : Polynomial ℂ} (hc : c ≠ 0) : Polynomial.aeval x c ≠ 0 :=
  fun h => hc (transcendental_iff.mp hx c h)

theorem order_aeval_mul {L : Type} [Field L] [Algebra ℂ L] {x : L} {v : Valuation L Γ}
    (hx : Transcendental ℂ x) (wed_100 : Place_1 ℂ v) {a b : Polynomial ℂ} (ha : a ≠ 0) (hb : b ≠ 0) :
    sum_109 (v (Polynomial.aeval x (a * b))) =
      sum_109 (v (Polynomial.aeval x a)) + sum_109 (v (Polynomial.aeval x b)) := by
  rw [map_mul]
  exact (valuation_eq_lex_of_first_zero wed_100.1).2.1 _ _ (aeval_ne_zero_of_transcendental_of_ne_zero hx ha) (aeval_ne_zero_of_transcendental_of_ne_zero hx hb)

theorem unit_polynomial_order_zero {L : Type} [Field L] [Algebra ℂ L] {x : L} {v : Valuation L Γ}
    (wed_100 : Place_1 ℂ v) {c : Polynomial ℂ} (hc : IsUnit c) : sum_109 (v (Polynomial.aeval x c)) = 0 := by
  obtain ⟨r, -, rfl⟩ := Polynomial.isUnit_iff.mp hc
  rw [Polynomial.aeval_C]
  exact wed_100.2 r

theorem polynomial_evaluation_place_bound {f : Polynomial ℤ} {L : Type} [Field L] [Algebra ℂ L] {x : L}
    {v : Valuation L Γ} (hf : (f.map (Int.castRingHom ℂ)).Separable) (wed_100 : Place_1 ℂ v)
    (hfx : v (Polynomial.aeval x f) < 1) (q : Polynomial ℂ) : v (Polynomial.aeval x q) ≤ 1 :=
  valuation_bound_of_complex_extension hf wed_100 hfx (Polynomial.aeval x q)
    (@isIntegral_algebraMap (Polynomial ℂ) L _ _ (Polynomial.aeval x).toRingHom.toAlgebra q)

theorem coprime_evaluation_bound {f : Polynomial ℤ} {L : Type} [Field L] [Algebra ℂ L] {x : L}
    {v : Valuation L Γ} (hf : (f.map (Int.castRingHom ℂ)).Separable) (wed_100 : Place_1 ℂ v)
    (hfx : v (Polynomial.aeval x f) < 1) {a b : Polynomial ℂ} (hab : IsCoprime a b)
    (ha : 0 < sum_109 (v (Polynomial.aeval x a))) : sum_109 (v (Polynomial.aeval x b)) ≤ 0 := by
  by_contra hb
  push Not at hb
  obtain ⟨u, w, h⟩ := hab
  have hA := valuation_eq_lex_of_first_zero wed_100.1
  have eva_108 : ∀ q : Polynomial ℂ, 0 < sum_109 (v (Polynomial.aeval x q)) →
      Polynomial.aeval x q ≠ 0 := by
    intro q hq h0
    rw [h0, map_zero, sum_compl_coordinates_zero_eq_zero] at hq
    exact lt_irrefl 0 hq
  have key : ∀ q r : Polynomial ℂ, 0 < sum_109 (v (Polynomial.aeval x q)) →
      v (Polynomial.aeval x (r * q)) < 1 := by
    intro q r hq
    rw [map_mul, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' (polynomial_evaluation_place_bound hf wed_100 hfx r))
      ((hA.2.2.2.2.1 _ (eva_108 q hq)).mpr hq)
  have h1 := Valuation.map_add_lt v (key a u ha) (key b w hb)
  have h2 : Polynomial.aeval x (u * a) + Polynomial.aeval x (w * b) = 1 := by
    rw [← map_add, h, map_one]
  rw [h2, map_one] at h1
  exact lt_irrefl _ h1

theorem valuation_aeval_at_small_value {f : Polynomial ℤ} {L : Type} [Field L] [Algebra ℂ L] {x : L}
    {v : Valuation L Γ} (hf : (f.map (Int.castRingHom ℂ)).Separable) (hx : Transcendental ℂ x)
    (wed_100 : Place_1 ℂ v) (hfx : v (Polynomial.aeval x f) < 1) (c : Polynomial ℂ) :
    sum_109 (v (Polynomial.aeval x f)) ∣ sum_109 (v (Polynomial.aeval x c)) := by
  have hA := valuation_eq_lex_of_first_zero wed_100.1
  have h_ne_zero_818 := aeval_map_int_cast f x
  have hF0 : f.map (Int.castRingHom ℂ) ≠ 0 := hf.ne_zero
  have hpos : 0 < sum_109 (v (Polynomial.aeval x (f.map (Int.castRingHom ℂ)))) := by
    rw [h_ne_zero_818]
    exact (hA.2.2.2.2.1 _ (by rw [← h_ne_zero_818]; exact aeval_ne_zero_of_transcendental_of_ne_zero hx hF0)).mp hfx
  have hex : ∀ g : Polynomial ℂ, 0 < sum_109 (v (Polynomial.aeval x g)) →
      ∃ p, Prime p ∧ p ∣ g ∧ 0 < sum_109 (v (Polynomial.aeval x p)) := by
    intro g
    refine UniqueFactorizationMonoid.induction_on_prime (P := fun g : Polynomial ℂ =>
      0 < sum_109 (v (Polynomial.aeval x g)) → ∃ p, Prime p ∧ p ∣ g ∧
        0 < sum_109 (v (Polynomial.aeval x p))) g ?_ ?_ ?_
    · intro h
      rw [map_zero, map_zero, sum_compl_coordinates_zero_eq_zero] at h
      exact absurd h (lt_irrefl 0)
    · intro u hu h
      rw [unit_polynomial_order_zero wed_100 hu] at h
      exact absurd h (lt_irrefl 0)
    · intro a q ha hq ih h
      rw [order_aeval_mul hx wed_100 hq.ne_zero ha] at h
      by_cases hq' : 0 < sum_109 (v (Polynomial.aeval x q))
      · exact ⟨q, hq, dvd_mul_right q a, hq'⟩
      · obtain ⟨p, hp, hpa, hp'⟩ := ih (by omega)
        exact ⟨p, hp, dvd_mul_of_dvd_right hpa q, hp'⟩
  obtain ⟨p, hp, ⟨g, hg⟩, hpp⟩ := hex _ hpos
  have hg0 : g ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hg
    exact hF0 hg
  have hpg : ¬ p ∣ g := by
    rintro ⟨k, rfl⟩
    exact hp.not_isUnit (hf.squarefree p ⟨k, by rw [hg]; ring⟩)
  have hg1 := coprime_evaluation_bound hf wed_100 hfx
    ((Irreducible.coprime_iff_not_dvd hp.irreducible).mpr hpg) hpp
  have hg2 := (hA.2.2.2.1 _ (aeval_ne_zero_of_transcendental_of_ne_zero hx hg0)).mp (polynomial_evaluation_place_bound hf wed_100 hfx g)
  rw [← h_ne_zero_818, hg, order_aeval_mul hx wed_100 hp.ne_zero hg0,
    show sum_109 (v (Polynomial.aeval x g)) = 0 by omega, add_zero]
  refine UniqueFactorizationMonoid.induction_on_prime (P := fun c : Polynomial ℂ =>
    sum_109 (v (Polynomial.aeval x p)) ∣ sum_109 (v (Polynomial.aeval x c))) c ?_ ?_ ?_
  · show sum_109 (v (Polynomial.aeval x p)) ∣ sum_109 (v (Polynomial.aeval x 0))
    rw [map_zero, map_zero, sum_compl_coordinates_zero_eq_zero]
    exact dvd_zero _
  · intro u hu
    show sum_109 (v (Polynomial.aeval x p)) ∣ sum_109 (v (Polynomial.aeval x u))
    rw [unit_polynomial_order_zero wed_100 hu]
    exact dvd_zero _
  · intro a q ha hq ih
    show sum_109 (v (Polynomial.aeval x p)) ∣ sum_109 (v (Polynomial.aeval x (q * a)))
    rw [order_aeval_mul hx wed_100 hq.ne_zero ha]
    refine dvd_add ?_ ih
    by_cases hpq : p ∣ q
    · obtain ⟨r, rfl⟩ := hpq
      have hr : IsUnit r := (hq.irreducible.isUnit_or_isUnit rfl).resolve_left hp.not_isUnit
      rw [order_aeval_mul hx wed_100 hp.ne_zero hr.ne_zero, unit_polynomial_order_zero wed_100 hr, add_zero]
    · have h1 := coprime_evaluation_bound hf wed_100 hfx
        ((Irreducible.coprime_iff_not_dvd hp.irreducible).mpr hpq) hpp
      have h2 := (hA.2.2.2.1 _ (aeval_ne_zero_of_transcendental_of_ne_zero hx hq.ne_zero)).mp (polynomial_evaluation_place_bound hf wed_100 hfx q)
      rw [show sum_109 (v (Polynomial.aeval x q)) = 0 by omega]
      exact dvd_zero _

theorem order_dvd_adjoin_singleton {L : Type} [Field L] [Algebra ℂ L] {x : L} {v : Valuation L Γ}
    (wed_100 : ∀ g, eta_100 (v g) = 0) (k : ℕ)
    (hk : ∀ c : Polynomial ℂ, (k : ℤ) ∣ sum_109 (v (Polynomial.aeval x c))) (q : ℂ⟮x⟯) (hq : q ≠ 0) :
    (k : ℤ) ∣ sum_109 (v (q : L)) := by
  obtain ⟨-, hA2, complex_derivative_eq, -⟩ := valuation_eq_lex_of_first_zero wed_100
  obtain ⟨r, s, hrs⟩ := (mem_adjoin_simple_iff (F := ℂ) (α := x) (q : L)).1 q.2
  have hq' : (q : L) ≠ 0 := by simpa using hq
  have hs : Polynomial.aeval x s ≠ 0 := by
    intro h
    apply hq'
    rw [hrs, h, div_zero]
  have hr : Polynomial.aeval x r ≠ 0 := by
    intro h
    apply hq'
    rw [hrs, h, zero_div]
  rw [hrs, div_eq_mul_inv, hA2 _ _ hr (inv_ne_zero hs), complex_derivative_eq _ hs]
  exact dvd_add (hk r) (dvd_neg.2 (hk s))

theorem order_dvd_of_aeval {L : Type} [Field L] [Algebra ℂ L] {x : L} {v : Valuation L Γ}
    (wed_100 : ∀ g, eta_100 (v g) = 0) (hfin : FiniteDimensional ℂ⟮x⟯ L) (k : ℕ)
    (hk : ∀ c : Polynomial ℂ, (k : ℤ) ∣ sum_109 (v (Polynomial.aeval x c))) (t : L) (ht : sum_109 (v t) = 1) :
    k ≤ finrank ℂ⟮x⟯ L := by
  rcases Nat.eq_zero_or_pos k with rfl | _
  · exact Nat.zero_le _
  obtain ⟨-, hA2, -, -, -, -, -, -, h_le_13⟩ := valuation_eq_lex_of_first_zero wed_100
  have exc_101 : t ≠ 0 := by
    rintro rfl
    rw [Valuation.map_zero] at ht
    simp [sum_109] at ht
  have hli : LinearIndependent ℂ⟮x⟯ (fun j : Fin k => t ^ (j : ℕ)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    by_contra eva_108
    push Not at eva_108
    simp only [IntermediateField.smul_def, smul_eq_mul] at hg
    let o : Fin k → ℤ := fun j => sum_109 (v ((g j : L) * t ^ (j : ℕ)))
    have h_loc_22759 : (Finset.univ.filter (fun j => g j ≠ 0)).Nonempty := by
      obtain ⟨i, hi⟩ := eva_108
      exact ⟨i, by simp [hi]⟩
    obtain ⟨i0, h_mem_1855, mul_vec_mem_kernel⟩ := (Finset.univ.filter (fun j => g j ≠ 0)).exists_min_image o h_loc_22759
    have h_le_8294 : g i0 ≠ 0 := by simpa using h_mem_1855
    have h_loc_5664 : (g i0 : L) ≠ 0 := by simpa using h_le_8294
    have h_loc_11950 : ∀ j, g j ≠ 0 → ∃ m : ℤ, o j = k * m + ((j : ℕ) : ℤ) := by
      intro j hj
      have hj' : (g j : L) ≠ 0 := by simpa using hj
      obtain ⟨m, hm⟩ := order_dvd_adjoin_singleton wed_100 k hk (g j) hj
      refine ⟨m, ?_⟩
      simp only [o]
      rw [hA2 _ _ hj' (pow_ne_zero _ exc_101), hm, valuation_order_pow wed_100 exc_101, ht, mul_one]
    have hgt : ∀ j ∈ Finset.univ.erase i0, g j = 0 ∨ o i0 + 1 ≤ o j := by
      intro j hj
      by_cases h_ne_zero_181 : g j = 0
      · exact Or.inl h_ne_zero_181
      right
      have hle := mul_vec_mem_kernel j (by simp [h_ne_zero_181])
      have hji : j ≠ i0 := Finset.ne_of_mem_erase hj
      rcases lt_or_eq_of_le hle with h | h
      · omega
      · exfalso
        obtain ⟨m0, hm0⟩ := h_loc_11950 i0 h_le_8294
        obtain ⟨m1, hm1⟩ := h_loc_11950 j h_ne_zero_181
        rw [hm0, hm1] at h
        have h0 : ((i0 : ℕ) : ℤ) < k := by exact_mod_cast i0.2
        have h1 : ((j : ℕ) : ℤ) < k := by exact_mod_cast j.2
        have h_loc_23187 : (0 : ℤ) ≤ ((i0 : ℕ) : ℤ) := Int.natCast_nonneg _
        have h_loc_21736 : (0 : ℤ) ≤ ((j : ℕ) : ℤ) := Int.natCast_nonneg _
        have hd : m0 - m1 = 0 := by
          by_contra hd
          rcases lt_or_gt_of_ne hd with hd | hd
          · have : (k : ℤ) * (m0 - m1) ≤ -k := by nlinarith
            nlinarith
          · have : (k : ℤ) ≤ k * (m0 - m1) := by nlinarith
            nlinarith
        have h_lt_1247 : m0 = m1 := by linarith
        rw [h_lt_1247] at h
        exact hji (Fin.ext (by omega))
    have hsplit := Finset.add_sum_erase Finset.univ (fun j => (g j : L) * t ^ (j : ℕ))
      (Finset.mem_univ i0)
    have h_mem_588 := h_le_13 (Finset.univ.erase i0) (fun j => (g j : L) * t ^ (j : ℕ)) (o i0 + 1) (by
      intro j hj
      rcases hgt j hj with h | h
      · left
        simp [h]
      · exact Or.inr h)
    rw [← hsplit] at hg
    rcases h_mem_588 with h | h
    · rw [h, add_zero] at hg
      exact mul_ne_zero h_loc_5664 (pow_ne_zero _ exc_101) hg
    · have heq := eq_neg_of_add_eq_zero_left hg
      have ho : o i0 = sum_109 (v (∑ j ∈ Finset.univ.erase i0, (g j : L) * t ^ (j : ℕ))) := by
        simp only [o]
        rw [heq, Valuation.map_neg]
      linarith
  simpa using hli.fintype_card_le_finrank

theorem specialization_degree_and_coeff {R : Type} [CommRing R] [Algebra ℂ R] (P : MvPolynomial (Fin 2) ℂ) (D : ℕ)
    (u : R) (hP : ∀ m ∈ P.support, m 0 + m 1 ≤ D) :
    (aeval ![Polynomial.C u, Polynomial.X] P).natDegree ≤ D ∧
      (aeval ![Polynomial.C u, Polynomial.X] P).coeff D =
        algebraMap ℂ R (P.coeff (Finsupp.single 1 D)) := by
  have hsum : aeval ![Polynomial.C u, Polynomial.X] P = ∑ m ∈ P.support,
      Polynomial.C (algebraMap ℂ R (P.coeff m) * u ^ (m 0)) * Polynomial.X ^ (m 1) := by
    conv_lhs => rw [P.as_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _), Fin.prod_univ_two]
    simp [Polynomial.C_mul, Polynomial.C_pow, mul_assoc, Polynomial.algebraMap_apply]
  refine ⟨?_, ?_⟩
  · rw [hsum]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
    exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by have := hP m hm; omega)
  · rw [hsum, Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single (Finsupp.single 1 D)]
    · simp
    · intro m hm eva_108
      rw [if_neg]
      intro hD
      have h0 : m 0 = 0 := by have := hP m hm; omega
      apply eva_108
      ext i
      fin_cases i <;> simp [h0, hD]
    · intro hm
      rw [MvPolynomial.notMem_support_iff] at hm
      simp [hm]

theorem aeval_specialize_fst {K E : Type} [Field K] [Field E] [Algebra ℂ K] [Algebra ℂ E] [Algebra K E]
    [IsScalarTower ℂ K E] (x' : K) (y : E) (P : MvPolynomial (Fin 2) ℂ) :
    Polynomial.aeval y (aeval ![Polynomial.C x', Polynomial.X] P) =
      aeval ![algebraMap K E x', y] P := by
  rw [show Polynomial.aeval y (aeval ![Polynomial.C x', Polynomial.X] P) =
    ((Polynomial.aeval y).restrictScalars ℂ) (aeval ![Polynomial.C x', Polynomial.X] P) from rfl,
    MvPolynomial.comp_aeval_apply]
  refine congrArg (fun g : Fin 2 → E => aeval g P) (funext fun i => ?_)
  fin_cases i <;> simp

theorem finrank_le_total_degree {n : ℕ} {c : Fin 4 → Fin 3 → ℤ} {f : Polynomial ℤ}
    {Φ : MvPolynomial (Fin 2) ℂ} {L : Type} [Field L] [Algebra ℂ L] {x y : L}
    (hP : PlaneCurveAtInfinity n c f Φ L x y) : FiniteDimensional ℂ⟮x⟯ L ∧ finrank ℂ⟮x⟯ L ≤ Φ.totalDegree := by
  obtain ⟨-, -, hxy, hΦ, -⟩ := hP.field
  have h_monic_17 : ∀ m ∈ Φ.support, m 0 + m 1 ≤ Φ.totalDegree := fun m hm => by
    have := MvPolynomial.le_totalDegree hm
    rwa [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at this
  have hlt_101 : 0 < Φ.totalDegree := by
    rcases Nat.eq_zero_or_pos Φ.totalDegree with h0 | h0
    · exfalso
      have hC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp h0
      rw [hC, aeval_C] at hΦ
      have hc : Φ.coeff 0 = 0 := (map_eq_zero_iff _ (algebraMap ℂ L).injective).mp hΦ
      have : Φ = 0 := by rw [hC, hc, map_zero]
      exact hP.minimal_relation_of_independent_eval.1.ne_zero this
    · exact h0
  have hc0 : Φ.coeff (Finsupp.single 1 Φ.totalDegree) ≠ 0 := by
    intro h0
    have hhom : ∀ m ∈ (homogeneousComponent Φ.totalDegree Φ).support,
        m 0 + m 1 ≤ Φ.totalDegree := fun m hm => by
      rw [MvPolynomial.mem_support_iff, coeff_homogeneousComponent] at hm
      split_ifs at hm with exists_weighted_homogeneous_monic_relation
      · rw [Finsupp.degree_eq_sum, Fin.sum_univ_two] at exists_weighted_homogeneous_monic_relation; omega
      · exact absurd rfl hm
    obtain ⟨-, co_mul_vec_eq_map_of_real_mul_vec⟩ := specialization_degree_and_coeff (homogeneousComponent Φ.totalDegree Φ) Φ.totalDegree
      (1 : ℂ) hhom
    have htop : aeval ![1, Polynomial.X] (homogeneousComponent Φ.totalDegree Φ) =
        aeval ![Polynomial.C (1 : ℂ), Polynomial.X] (homogeneousComponent Φ.totalDegree Φ) := by
      rw [map_one]
    have hnd := (hP.inf _ rfl).1
    have eva_108 : aeval ![1, Polynomial.X] (homogeneousComponent Φ.totalDegree Φ) ≠ 0 := fun h => by
      rw [h, Polynomial.natDegree_zero] at hnd; omega
    have hlc := Polynomial.leadingCoeff_ne_zero.mpr eva_108
    rw [Polynomial.leadingCoeff, hnd, htop, co_mul_vec_eq_map_of_real_mul_vec, coeff_homogeneousComponent,
      Finsupp.degree_single, if_pos rfl, h0] at hlc
    exact hlc (by simp)
  obtain ⟨h_le_3407, h_arg_7973⟩ := specialization_degree_and_coeff Φ Φ.totalDegree (AdjoinSimple.gen ℂ x) h_monic_17
  have h_ne_zero_368 : aeval ![Polynomial.C (AdjoinSimple.gen ℂ x), Polynomial.X] Φ ≠ 0 := fun h => by
    rw [h, Polynomial.coeff_zero] at h_arg_7973
    exact hc0 ((map_eq_zero_iff _ (algebraMap ℂ ℂ⟮x⟯).injective).mp h_arg_7973.symm)
  have h_loc_22216 :
      Polynomial.aeval y (aeval ![Polynomial.C (AdjoinSimple.gen ℂ x), Polynomial.X] Φ) = 0 := by
    rw [aeval_specialize_fst, AdjoinSimple.algebraMap_gen]
    exact hΦ
  have hint : IsIntegral ℂ⟮x⟯ y := IsAlgebraic.isIntegral ⟨_, h_ne_zero_368, h_loc_22216⟩
  have exists_weighted_homogeneous_monic_relation : (minpoly ℂ⟮x⟯ y).natDegree ≤ Φ.totalDegree :=
    (Polynomial.natDegree_le_natDegree (minpoly.degree_le_of_ne_zero ℂ⟮x⟯ y h_ne_zero_368 h_loc_22216)).trans h_le_3407
  have htop : IntermediateField.adjoin ℂ⟮x⟯ {y} = ⊤ := by
    rw [eq_top_iff]
    intro z _
    have hz : z ∈ ℂ⟮x, y⟯ := by
      rw [hxy]
      exact IntermediateField.mem_top
    rw [← IntermediateField.adjoin_simple_adjoin_simple] at hz
    exact hz
  have hfd := IntermediateField.adjoin.finiteDimensional hint
  have hfr := IntermediateField.adjoin.finrank hint
  rw [htop] at hfd hfr
  rw [IntermediateField.finrank_top'] at hfr
  exact ⟨IntermediateField.topEquiv.toLinearEquiv.finiteDimensional, hfr ▸ exists_weighted_homogeneous_monic_relation⟩

theorem is_algebraic_over_polynomial {L : Type} [Field L] [Algebra ℂ L] {x : L}
    (hfin : FiniteDimensional ℂ⟮x⟯ L) (g : L) :
    @IsAlgebraic (Polynomial ℂ) L _ _ (Polynomial.aeval x).toRingHom.toAlgebra g := by
  letI coefficient_ring_hom_1 : Algebra (Polynomial ℂ) ℂ⟮x⟯ :=
    (Polynomial.aeval (IntermediateField.AdjoinSimple.gen ℂ x)).toRingHom.toAlgebra
  letI iA : Algebra (Polynomial ℂ) L := (Polynomial.aeval x).toRingHom.toAlgebra
  have co_mul_vec_eq_map_of_real_mul_vec : ∀ p : Polynomial ℂ,
      algebraMap ℂ⟮x⟯ L (algebraMap (Polynomial ℂ) ℂ⟮x⟯ p) = Polynomial.aeval x p := by
    intro p
    show ((Polynomial.aeval (IntermediateField.AdjoinSimple.gen ℂ x) p : ℂ⟮x⟯) : L) = _
    convert IntermediateField.AdjoinSimple.coe_aeval_gen_apply (F := ℂ) (α := x) p
  have : IsScalarTower (Polynomial ℂ) ℂ⟮x⟯ L :=
    IsScalarTower.of_algebraMap_eq fun p => (co_mul_vec_eq_map_of_real_mul_vec p).symm
  have : Algebra.IsAlgebraic (Polynomial ℂ) ℂ⟮x⟯ := ⟨fun k => by
    obtain ⟨r, s, hk⟩ := (IntermediateField.mem_adjoin_simple_iff (F := ℂ) (α := x) (k : L)).1 k.2
    by_cases hs : Polynomial.aeval x s = 0
    · have matrix_comparison_of_local_data : k = 0 := Subtype.ext (by simp [hk, hs])
      rw [matrix_comparison_of_local_data]
      exact isAlgebraic_zero
    · refine ⟨Polynomial.C s * Polynomial.X - Polynomial.C r, ?_, ?_⟩
      · intro h
        apply hs
        have h1 := congrArg (fun q => Polynomial.coeff q 1) h
        simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul_X, Polynomial.coeff_C,
          Polynomial.coeff_zero, ite_true] at h1
        simp at h1
        simp [h1]
      · apply (algebraMap ℂ⟮x⟯ L).injective
        simp only [Polynomial.aeval_C,
          Polynomial.aeval_X, map_sub, map_mul, co_mul_vec_eq_map_of_real_mul_vec, map_zero]
        have hk' : algebraMap ℂ⟮x⟯ L k = Polynomial.aeval x r / Polynomial.aeval x s := hk
        rw [hk']
        field_simp
        ring⟩
  have := hfin
  have hg : IsAlgebraic ℂ⟮x⟯ g := (IsIntegral.of_finite ℂ⟮x⟯ g).isAlgebraic
  exact hg.restrictScalars (Polynomial ℂ)

theorem exists_integral_fraction_1 {L : Type} [Field L] [Algebra ℂ L] {x : L} (hx : Transcendental ℂ x)
    (hfin : FiniteDimensional ℂ⟮x⟯ L) (g : L) :
    ∃ a s : L, complex_extension_relation x a ∧ complex_extension_relation x s ∧ s ≠ 0 ∧ g = a / s := by
  let iA : Algebra (Polynomial ℂ) L := (Polynomial.aeval x).toRingHom.toAlgebra
  obtain ⟨y, hy, hint⟩ := (is_algebraic_over_polynomial hfin g).exists_integral_multiple
  have hyx : Polynomial.aeval x y ≠ 0 := fun h =>
    hy ((transcendental_iff_injective.1 hx) (by simpa using h))
  refine ⟨y • g, Polynomial.aeval x y, hint, ?_, hyx, ?_⟩
  · show IsIntegral (Polynomial ℂ) (algebraMap (Polynomial ℂ) L y)
    exact isIntegral_algebraMap
  · rw [Algebra.smul_def]
    show g = Polynomial.aeval x y * g / Polynomial.aeval x y
    field_simp


theorem curve_aeval_ne_zero {n : ℕ} {c : Fin 4 → Fin 3 → ℤ} {f : Polynomial ℤ} {Φ : MvPolynomial (Fin 2) ℂ} {L : Type} [Field L]
    [Algebra ℂ L] {x y : L} {T : Finset (Valuation L Γ)} (hP : PlaneCurveAtInfinity n c f Φ L x y) (hT : valuation_test_family f x T) :
    Polynomial.aeval x f ≠ 0 ∧ (∀ v ∈ T, ∀ e, complex_extension_relation x e → v e ≤ 1) ∧
      (∀ v ∈ T, sum_109 (v (Polynomial.aeval x f)) ≤ Φ.totalDegree) ∧
      ∀ g : L, ∃ a s : L, complex_extension_relation x a ∧ complex_extension_relation x s ∧ s ≠ 0 ∧ g = a / s := by
  have hx : Transcendental ℂ x := hP.field.2.1
  have hsep := separable_map_complex hP.cover.1.1
  have hfx : Polynomial.aeval x f ≠ 0 := by
    intro h0
    apply hx
    refine ⟨f.map (Int.castRingHom ℂ), hsep.ne_zero, ?_⟩
    rw [aeval_map_int_cast]
    exact h0
  obtain ⟨hfin, hrank⟩ := finrank_le_total_degree hP
  refine ⟨hfx, fun v wed_100 e he => valuation_bound_of_complex_extension hsep ((hT v).1 wed_100).1 ((hT v).1 wed_100).2.2 e he, ?_,
    exists_integral_fraction_1 hx hfin⟩
  intro v wed_100
  obtain ⟨mat_106, ⟨t, ht⟩, hlt⟩ := (hT v).1 wed_100
  have hA := valuation_eq_lex_of_first_zero mat_106.1
  have hpos : 0 < sum_109 (v (Polynomial.aeval x f)) := (hA.2.2.2.2.1 _ hfx).1 hlt
  have hk := order_dvd_of_aeval mat_106.1 hfin (sum_109 (v (Polynomial.aeval x f))).toNat
    (fun c => by
      rw [Int.toNat_of_nonneg hpos.le]
      exact valuation_aeval_at_small_value hsep hx mat_106 hlt c) t ht
  omega

theorem valuation_constant_of_mem_family {f : Polynomial ℤ} {L : Type} [Field L] [Algebra ℂ L] {x : L}
    {T : Finset (Valuation L Γ)} (hT : valuation_test_family f x T) {u : Valuation L Γ} (hu : u ∈ T) (c : ℂ)
    (hc : c ≠ 0) : u (algebraMap ℂ L c) = 1 := by
  obtain ⟨⟨hlg, finite_criterion_of_specialization⟩, -, -⟩ := (hT u).1 hu
  exact ((valuation_eq_lex_of_first_zero hlg).2.2.2.2.2.1 _ ((map_ne_zero _).2 hc)).2 (finite_criterion_of_specialization c)

theorem valuation_nat_cast_le_one_3 {f : Polynomial ℤ} {L : Type} [Field L] [Algebra ℂ L] {x : L}
    {T : Finset (Valuation L Γ)} (hT : valuation_test_family f x T) {u : Valuation L Γ} (hu : u ∈ T) (q : ℕ) :
    u (q : L) ≤ 1 := by
  rcases eq_or_ne q 0 with h | h
  · simp [h]
  · rw [show (q : L) = algebraMap ℂ L (q : ℂ) by simp]
    exact (valuation_constant_of_mem_family hT hu _ (by exact_mod_cast h)).le

theorem integral_add_nat_mul {L : Type} [Field L] [Algebra ℂ L] {x a s : L} (ha : complex_extension_relation x a)
    (hs : complex_extension_relation x s) (q : ℕ) : complex_extension_relation x (a + (q : L) * s) := by
  let _ : Algebra (Polynomial ℂ) L := (Polynomial.aeval x).toRingHom.toAlgebra
  unfold complex_extension_relation at ha hs ⊢
  have hq : IsIntegral (Polynomial ℂ) (q : L) := by
    have h := isIntegral_algebraMap (R := Polynomial ℂ) (A := L) (x := (q : Polynomial ℂ))
    have e : algebraMap (Polynomial ℂ) L (q : Polynomial ℂ) = (q : L) := map_natCast _ _
    rwa [e] at h
  exact IsIntegral.add ha (IsIntegral.mul hq hs)


theorem integral_valuation_bound {f : Polynomial ℤ} {L : Type} [Field L] [Algebra ℂ L] {x : L}
    {T : Finset (Valuation L Γ)} (hT : valuation_test_family f x T) (hfx : Polynomial.aeval x f ≠ 0)
    (hM : polynomial_place_condition_1 f x T) (hI : ∀ v ∈ T, ∀ e, complex_extension_relation x e → v e ≤ 1)
    (h_loc_19293 : ∀ g : L, ∃ a s : L, complex_extension_relation x a ∧ complex_extension_relation x s ∧ s ≠ 0 ∧ g = a / s)
    {v v' : Valuation L Γ} (wed_100 : v ∈ T) (hv' : v' ∈ T) (eva_108 : v ≠ v') :
    ∃ β, complex_extension_relation x β ∧ v β = 1 ∧ v' β < 1 := by
  classical
  obtain ⟨⟨hlv, -⟩, htv, hfv⟩ := (hT v).1 wed_100
  obtain ⟨⟨h_arg_12430, -⟩, h_arg_14465, hfv'⟩ := (hT v').1 hv'
  obtain ⟨g, hg, hg'⟩ := exists_separating_element hlv h_arg_12430 htv h_arg_14465 eva_108
  obtain ⟨a, s, ha, hs, hs0, rfl⟩ := h_loc_19293 g
  let reduction_of_canonical_height_hypotheses : Valuation L Γ → Finset ℕ := fun u =>
    (Finset.range (T.card + 1)).filter (fun q => u (a / s + (q : L)) < 1)
  have h_loc_9509 : ∀ u ∈ T, (reduction_of_canonical_height_hypotheses u).card ≤ 1 := by
    intro u hu
    rw [Finset.card_le_one]
    intro q hq q' hq'
    simp only [reduction_of_canonical_height_hypotheses, Finset.mem_filter] at hq hq'
    by_contra hlo_172
    have h1 : u ((q : L) - q') < 1 := by
      have e : (q : L) - q' = (a / s + q) - (a / s + q') := by ring
      rw [e]; exact Valuation.map_sub_lt u hq.2 hq'.2
    have h2 : u ((q : L) - q') = 1 := by
      have e : (q : L) - q' = algebraMap ℂ L ((q : ℂ) - q') := by
        rw [map_sub, map_natCast, map_natCast]
      rw [e]
      exact valuation_constant_of_mem_family hT hu _ (sub_ne_zero.2 (by exact_mod_cast hlo_172))
    exact absurd h2 (ne_of_lt h1)
  obtain ⟨q, hqr, hq⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := T.biUnion reduction_of_canonical_height_hypotheses)
    (t := Finset.range (T.card + 1)) (by
      calc (T.biUnion reduction_of_canonical_height_hypotheses).card ≤ T.card * 1 := Finset.card_biUnion_le_card_mul _ _ _ h_loc_9509
        _ < _ := by simp)
  have tangent_size_one_of_height_axioms : ∀ u ∈ T, ¬ u (a / s + q) < 1 := by
    intro u hu h
    exact hq (Finset.mem_biUnion.2 ⟨u, hu, Finset.mem_filter.2 ⟨hqr, h⟩⟩)
  set z : L := a / s + q with hz
  have h_loc_8439 : z ≠ 0 := by
    intro h; apply tangent_size_one_of_height_axioms v wed_100; rw [h, map_zero]; exact zero_lt_one
  have bounded_specialize_integer_variables : v z = 1 :=
    le_antisymm ((Valuation.map_add v _ _).trans (max_le hg (valuation_nat_cast_le_one_3 hT wed_100 q)))
      (not_lt.1 (tangent_size_one_of_height_axioms v wed_100))
  have h_lt_912 : 1 < v' z := by
    rw [hz, Valuation.map_add_eq_of_lt_left v' (lt_of_le_of_lt (valuation_nat_cast_le_one_3 hT hv' q) hg')]
    exact hg'
  set w : L := a + (q : L) * s with hw
  have hwz : w = s * z := by rw [hw, hz]; field_simp
  have hw0 : w ≠ 0 := by rw [hwz]; exact mul_ne_zero hs0 h_loc_8439
  have hwI : complex_extension_relation x w := integral_add_nat_mul ha hs q
  set m : ℕ := 1 + (sum_109 (v s)).toNat + (sum_109 (v' s)).toNat with hm
  obtain ⟨b, c, hb, hc, qua_113⟩ := hM s w hs hwI m (by
    intro u hu
    right; left
    refine ⟨hw0, ?_⟩
    obtain ⟨⟨hlu, -⟩, -, -⟩ := (hT u).1 hu
    have fib_100 := valuation_eq_lex_of_first_zero hlu
    rw [hwz, fib_100.2.1 _ _ hs0 h_loc_8439]
    have : ¬ 0 < sum_109 (u z) := fun h => tangent_size_one_of_height_axioms u hu ((fib_100.2.2.2.2.1 _ h_loc_8439).2 h)
    omega)
  have hfm : ∀ u ∈ T, sum_109 (u s) < m → u (Polynomial.aeval x f ^ m * c) < u s := by
    intro u hu hlt
    obtain ⟨⟨hlu, -⟩, -, hfu⟩ := (hT u).1 hu
    have fib_100 := valuation_eq_lex_of_first_zero hlu
    have hf1 : 0 < sum_109 (u (Polynomial.aeval x f)) := (fib_100.2.2.2.2.1 _ hfx).1 hfu
    have ten_101 := place_order_pow hlu hfx m
    have h_le_4818 : (m : ℤ) ≤ m * sum_109 (u (Polynomial.aeval x f)) :=
      le_mul_of_one_le_right (Nat.cast_nonneg m) hf1
    have hlt' : u (Polynomial.aeval x f ^ m) < u s := by
      refine lt_of_not_ge fun h => ?_
      have := (fib_100.2.2.2.2.2.2.1 _ _ hs0 (pow_ne_zero _ hfx)).1 h
      omega
    calc u (Polynomial.aeval x f ^ m * c) = u (Polynomial.aeval x f ^ m) * u c := map_mul _ _ _
      _ ≤ u (Polynomial.aeval x f ^ m) * 1 := mul_le_mul_right (hI u hu c hc) _
      _ = u (Polynomial.aeval x f ^ m) := mul_one _
      _ < u s := hlt'
  refine ⟨b, hb, ?_, ?_⟩
  · have h1 : v (w * b) = v s := by
      have e : w * b = s + -(Polynomial.aeval x f ^ m * c) := by rw [qua_113]; ring
      rw [e, Valuation.map_add_eq_of_lt_left v
        (by rw [Valuation.map_neg]; exact hfm v wed_100 (by omega))]
    rw [map_mul, hwz, map_mul, bounded_specialize_integer_variables, mul_one] at h1
    have hvs : v s ≠ 0 := (Valuation.ne_zero_iff v).2 hs0
    exact mul_left_cancel₀ hvs (h1.trans (mul_one _).symm)
  · rcases eq_or_ne b 0 with analytic_polynomial_condition_of_special_linear | analytic_polynomial_condition_of_special_linear
    · rw [analytic_polynomial_condition_of_special_linear, map_zero]; exact zero_lt_one
    have fib_100 := valuation_eq_lex_of_first_zero h_arg_12430
    have h1 : v' (w * b) ≤ v' s := by
      have e : w * b = s - Polynomial.aeval x f ^ m * c := by rw [qua_113]; ring
      rw [e]
      exact (Valuation.map_sub v' _ _).trans (max_le le_rfl (hfm v' hv' (by omega)).le)
    have h2 := (fib_100.2.2.2.2.2.2.1 _ _ (mul_ne_zero hw0 analytic_polynomial_condition_of_special_linear) hs0).1 h1
    rw [fib_100.2.1 _ _ hw0 analytic_polynomial_condition_of_special_linear, hwz, fib_100.2.1 _ _ hs0 h_loc_8439] at h2
    have h3 : sum_109 (v' z) < 0 := by
      have : ¬ 0 ≤ sum_109 (v' z) := fun h => absurd ((fib_100.2.2.2.1 _ h_loc_8439).2 h) (not_le.2 h_lt_912)
      omega
    exact (fib_100.2.2.2.2.1 _ analytic_polynomial_condition_of_special_linear).2 (by omega)

theorem integral_mul {L : Type} [Field L] [Algebra ℂ L] {x a b : L} (ha : complex_extension_relation x a)
    (hb : complex_extension_relation x b) : complex_extension_relation x (a * b) := by
  unfold complex_extension_relation at *
  let _ : Algebra (Polynomial ℂ) L := (Polynomial.aeval (R := ℂ) x).toRingHom.toAlgebra
  exact IsIntegral.mul (R := Polynomial ℂ) ha hb

theorem complex_extension_relation_pow_1 {L : Type} [Field L] [Algebra ℂ L] {x a : L} (ha : complex_extension_relation x a) (k : ℕ) :
    complex_extension_relation x (a ^ k) := by
  unfold complex_extension_relation at *
  let _ : Algebra (Polynomial ℂ) L := (Polynomial.aeval (R := ℂ) x).toRingHom.toAlgebra
  exact IsIntegral.pow (R := Polynomial ℂ) ha k

theorem integral_prod_1 {L : Type} [Field L] [Algebra ℂ L] {x : L} {ι : Type} {S : Finset ι}
    {g : ι → L} (h : ∀ i ∈ S, complex_extension_relation x (g i)) : complex_extension_relation x (∏ i ∈ S, g i) := by
  unfold complex_extension_relation at *
  let _ : Algebra (Polynomial ℂ) L := (Polynomial.aeval (R := ℂ) x).toRingHom.toAlgebra
  exact IsIntegral.prod (R := Polynomial ℂ) g h

theorem valuation_family_approximation {f : Polynomial ℤ} {L : Type} [Field L] [Algebra ℂ L] {x : L}
    {T : Finset (Valuation L Γ)} {D : ℕ} (hT : valuation_test_family f x T) (hfx : Polynomial.aeval x f ≠ 0)
    (hM : polynomial_place_condition_1 f x T) (hI : ∀ v ∈ T, ∀ e, complex_extension_relation x e → v e ≤ 1)
    (hD : ∀ v ∈ T, sum_109 (v (Polynomial.aeval x f)) ≤ D)
    (hβ : ∀ v ∈ T, ∀ v' ∈ T, v ≠ v' → ∃ β, complex_extension_relation x β ∧ v β = 1 ∧ v' β < 1)
    {v : Valuation L Γ} (wed_100 : v ∈ T) (M : ℕ) :
    ∃ ε, complex_extension_relation x ε ∧ (ε = 1 ∨ (M : ℤ) ≤ sum_109 (v (ε - 1))) ∧
      ∀ v' ∈ T, v' ≠ v → ε = 0 ∨ (M : ℤ) ≤ sum_109 (v' ε) := by
  classical
  obtain ⟨coordinate_pair_polynomial_1, -, hvf⟩ := (hT v).1 wed_100
  have h_ne_zero_17 : ∀ g, eta_100 (v g) = 0 := coordinate_pair_polynomial_1.1
  have hlg : ∀ v' ∈ T, ∀ g, eta_100 (v' g) = 0 := fun v' hv' => ((hT v').1 hv').1.1
  have hβ' : ∀ v' : Valuation L Γ, ∃ β : L,
      v' ∈ T → v' ≠ v → complex_extension_relation x β ∧ v β = 1 ∧ v' β < 1 := by
    intro v'
    by_cases h : v' ∈ T ∧ v' ≠ v
    · obtain ⟨β, h1⟩ := hβ v wed_100 v' h.1 (Ne.symm h.2)
      exact ⟨β, fun _ _ => h1⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose B hB using hβ'
  have hBe : ∀ v' ∈ T.erase v, complex_extension_relation x (B v') ∧ v (B v') = 1 ∧ v' (B v') < 1 := fun v' h =>
    hB v' (Finset.mem_of_mem_erase h) (Finset.ne_of_mem_erase h)
  have hB0 : ∀ v' ∈ T.erase v, B v' ≠ 0 := by
    intro v' h h0
    have := (hBe v' h).2.1
    rw [h0, map_zero] at this
    exact zero_ne_one this
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = M * D + M := ⟨_, rfl⟩
  obtain ⟨P, h_loc_20177⟩ : ∃ P : L, P = ∏ v' ∈ T.erase v, B v' := ⟨_, rfl⟩
  have h_loc_12157 : complex_extension_relation x P := h_loc_20177 ▸ integral_prod_1 (fun v' h => (hBe v' h).1)
  have h_loc_18998 : v P = 1 := by
    rw [h_loc_20177, map_prod]
    exact Finset.prod_eq_one (fun v' h => (hBe v' h).2.1)
  have hP0 : P ≠ 0 := by
    intro h
    rw [h, map_zero] at h_loc_18998
    exact zero_ne_one h_loc_18998
  have h_loc_10913 : ∀ v' ∈ T, v' ≠ v → 1 ≤ sum_109 (v' P) := by
    intro v' h_arg_7814 eva_108
    have hmem : v' ∈ T.erase v := Finset.mem_erase.2 ⟨eva_108, h_arg_7814⟩
    have hlo_118 : ∏ v'' ∈ (T.erase v).erase v', B v'' ≠ 0 :=
      Finset.prod_ne_zero_iff.2 (fun v'' h => hB0 v'' (Finset.mem_of_mem_erase h))
    have h_loc_14013 : v' (∏ v'' ∈ (T.erase v).erase v', B v'') ≤ 1 := by
      rw [map_prod]
      exact Finset.prod_le_one
        (fun v'' h => hI v' h_arg_7814 _ (hBe v'' (Finset.mem_of_mem_erase h)).1)
    have fib_100 := valuation_eq_lex_of_first_zero (hlg v' h_arg_7814)
    rw [h_loc_20177, ← Finset.mul_prod_erase _ _ hmem, fib_100.2.1 _ _ (hB0 v' hmem) hlo_118]
    have h1 := (fib_100.2.2.2.2.1 _ (hB0 v' hmem)).1 (hBe v' hmem).2.2
    have h2 := (fib_100.2.2.2.1 _ hlo_118).1 h_loc_14013
    omega
  obtain ⟨w, hw⟩ : ∃ w : L, w = P ^ K := ⟨_, rfl⟩
  have h_loc_14257 : complex_extension_relation x w := hw ▸ complex_extension_relation_pow_1 h_loc_12157 K
  have hw0 : w ≠ 0 := hw ▸ pow_ne_zero _ hP0
  have hvw : v w = 1 := by rw [hw, map_pow, h_loc_18998, one_pow]
  have h_loc_4747 := valuation_eq_lex_of_first_zero h_ne_zero_17
  have h_loc_4873 : sum_109 (v w) = 0 := (h_loc_4747.2.2.2.2.2.1 _ hw0).1 hvw
  have hwo : ∀ v' ∈ T, v' ≠ v → (K : ℤ) ≤ sum_109 (v' w) := by
    intro v' h_arg_7814 eva_108
    rw [hw, order_valuation_pow_1 (hlg v' h_arg_7814) hP0]
    exact le_mul_of_one_le_right (Nat.cast_nonneg K) (h_loc_10913 v' h_arg_7814 eva_108)
  have hKM : (M : ℤ) ≤ K := by
    rw [hK]
    push_cast
    nlinarith [Int.natCast_nonneg M, Int.natCast_nonneg D]
  obtain ⟨b, c, hb, hc, heq⟩ := hM w (w ^ 2) h_loc_14257 (complex_extension_relation_pow_1 h_loc_14257 2) M (by
    intro v' h_arg_7814
    rcases eq_or_ne v' v with rfl | eva_108
    · right; left
      refine ⟨pow_ne_zero _ hw0, ?_⟩
      rw [map_pow, hvw, one_pow]
    · right; right
      have h1 := hwo v' h_arg_7814 eva_108
      have hd := hD v' h_arg_7814
      have h2 : (M : ℤ) * sum_109 (v' (Polynomial.aeval x f)) ≤ M * D :=
        mul_le_mul_of_nonneg_left hd (Int.natCast_nonneg M)
      have h3 : (M : ℤ) * D ≤ K := by rw [hK]; push_cast; omega
      omega)
  refine ⟨w * b, integral_mul h_loc_14257 hb, ?_, ?_⟩
  · have key : (w * b - 1) * w = -(Polynomial.aeval x f ^ M * c) := by
      linear_combination (-1 : L) * heq
    by_cases hc0 : Polynomial.aeval x f ^ M * c = 0
    · left
      rw [hc0, neg_zero] at key
      have := (mul_eq_zero.1 key).resolve_right hw0
      exact sub_eq_zero.1 this
    · right
      have hε0 : w * b - 1 ≠ 0 := by
        intro h
        rw [h, zero_mul] at key
        exact hc0 (neg_eq_zero.1 key.symm)
      have eq_zero_of_rat_mul_integral : Polynomial.aeval x f ^ M ≠ 0 := left_ne_zero_of_mul hc0
      have h_le_6229 : c ≠ 0 := right_ne_zero_of_mul hc0
      have hk := congrArg (fun g => sum_109 (v g)) key
      simp only [Valuation.map_neg] at hk
      rw [h_loc_4747.2.1 _ _ hε0 hw0, h_loc_4747.2.1 _ _ eq_zero_of_rat_mul_integral h_le_6229, h_loc_4873,
        order_valuation_pow_1 h_ne_zero_17 hfx M] at hk
      have h_loc_15643 : 0 < sum_109 (v (Polynomial.aeval x f)) := (h_loc_4747.2.2.2.2.1 _ hfx).1 hvf
      have h_le_4142 : 0 ≤ sum_109 (v c) := (h_loc_4747.2.2.2.1 _ h_le_6229).1 (hI v wed_100 c hc)
      have : (M : ℤ) ≤ M * sum_109 (v (Polynomial.aeval x f)) :=
        le_mul_of_one_le_right (Int.natCast_nonneg M) h_loc_15643
      omega
  · intro v' h_arg_7814 eva_108
    by_cases analytic_polynomial_condition_of_special_linear : b = 0
    · left
      rw [analytic_polynomial_condition_of_special_linear, mul_zero]
    · right
      have fib_100 := valuation_eq_lex_of_first_zero (hlg v' h_arg_7814)
      rw [fib_100.2.1 _ _ hw0 analytic_polynomial_condition_of_special_linear]
      have h1 := hwo v' h_arg_7814 eva_108
      have h2 := (fib_100.2.2.2.1 _ analytic_polynomial_condition_of_special_linear).1 (hI v' h_arg_7814 b hb)
      omega

theorem integral_approximation_bound {f : Polynomial ℤ} {L : Type} [Field L] [Algebra ℂ L] {x : L}
    {T : Finset (Valuation L Γ)} {D : ℕ} (hT : valuation_test_family f x T) (hfx : Polynomial.aeval x f ≠ 0)
    (hM : polynomial_place_condition_1 f x T) (hI : ∀ v ∈ T, ∀ e, complex_extension_relation x e → v e ≤ 1)
    (hD : ∀ v ∈ T, sum_109 (v (Polynomial.aeval x f)) ≤ D)
    (h_loc_19293 : ∀ g : L, ∃ a s : L, complex_extension_relation x a ∧ complex_extension_relation x s ∧ s ≠ 0 ∧ g = a / s)
    (hε : ∀ v ∈ T, ∀ M : ℕ, ∃ ε, complex_extension_relation x ε ∧ (ε = 1 ∨ (M : ℤ) ≤ sum_109 (v (ε - 1))) ∧
      ∀ v' ∈ T, v' ≠ v → ε = 0 ∨ (M : ℤ) ≤ sum_109 (v' ε))
    {v : Valuation L Γ} (wed_100 : v ∈ T) (τ : L) (hτ : v τ ≤ 1) (M : ℕ) :
    ∃ b, complex_extension_relation x b ∧ (b = τ ∨ (M : ℤ) ≤ sum_109 (v (b - τ))) ∧
      ∀ v' ∈ T, v' ≠ v → b = 0 ∨ (M : ℤ) ≤ sum_109 (v' b) := by
  classical
  obtain ⟨a, s, ha, hs, hs0, h_mem_2368⟩ := h_loc_19293 τ
  by_cases ha0 : a = 0
  · refine ⟨0, (by
      letI : Algebra (Polynomial ℂ) L := (Polynomial.aeval x).toRingHom.toAlgebra
      exact isIntegral_zero),
    Or.inl ?_, fun _ _ _ => Or.inl rfl⟩
    rw [h_mem_2368, ha0, zero_div]
  have mat_106 : ∀ w ∈ T, ∀ g, eta_100 (w g) = 0 := fun w hw => ((hT w).1 hw).1.1
  have hint : ∀ w ∈ T, ∀ e, complex_extension_relation x e → e ≠ 0 → 0 ≤ sum_109 (w e) := fun w hw e he he0 =>
    ((valuation_eq_lex_of_first_zero (mat_106 w hw)).2.2.2.1 e he0).1 (hI w hw e he)
  have hf1 : ∀ w ∈ T, 1 ≤ sum_109 (w (Polynomial.aeval x f)) := by
    intro w hw
    have := ((valuation_eq_lex_of_first_zero (mat_106 w hw)).2.2.2.2.1 _ hfx).1 ((hT w).1 hw).2.2
    omega
  obtain ⟨S0, hS0⟩ : ∃ S0 : ℕ, S0 = ∑ w ∈ T, (sum_109 (w s)).toNat := ⟨_, rfl⟩
  have hsS : ∀ w ∈ T, sum_109 (w s) ≤ S0 := by
    intro w hw
    have h1 : (sum_109 (w s)).toNat ≤ S0 := hS0 ▸
      Finset.single_le_sum (f := fun w => (sum_109 (w s)).toNat) (fun _ _ => Nat.zero_le _) hw
    have h2 := Int.self_le_toNat (sum_109 (w s))
    omega
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = M + S0 + 1 := ⟨_, rfl⟩
  obtain ⟨ε, h_mem_957, congruent_one_pow, hε0⟩ := hε v wed_100 (m * D + M + S0 + 1)
  obtain ⟨-, h_loc_5607, -, h_arg_5264, h_arg_2545, -, -, h_arg_6713, -⟩ := valuation_eq_lex_of_first_zero (mat_106 v wed_100)
  have h_le_4907 : τ ≠ 0 := by rw [h_mem_2368]; exact div_ne_zero ha0 hs0
  have h_le_552 : 0 ≤ sum_109 (v τ) := (h_arg_5264 τ h_le_4907).1 hτ
  have is_unit_of_invertible_change : sum_109 (v s) ≤ sum_109 (v a) := by
    have := valuation_order_div (mat_106 v wed_100) ha0 hs0
    rw [← h_mem_2368] at this
    omega
  have h_lt_363 : v ε = 1 := by
    rcases congruent_one_pow with h | h
    · rw [h, map_one]
    · by_cases h0 : ε - 1 = 0
      · rw [sub_eq_zero.mp h0, map_one]
      · have hlt : v (ε - 1) < 1 := (h_arg_2545 _ h0).2
          (lt_of_lt_of_le (Nat.cast_pos.mpr (Nat.succ_pos _)) h)
        have := Valuation.map_one_add_of_lt v hlt
        rwa [add_sub_cancel] at this
  have h_exists_120 : ∀ w ∈ T, a * ε = 0 ∨ (s ≠ 0 ∧ sum_109 (w s) ≤ sum_109 (w (a * ε))) ∨
      (m : ℤ) * sum_109 (w (Polynomial.aeval x f)) ≤ sum_109 (w (a * ε)) := by
    intro w hw
    by_cases hwv : w = v
    · rw [hwv]
      refine Or.inr (Or.inl ⟨hs0, ?_⟩)
      rw [Valuation.map_mul, h_lt_363, mul_one]
      exact is_unit_of_invertible_change
    · rcases hε0 w hw hwv with h0 | has_independent_restrictions
      · left
        rw [h0, mul_zero]
      · by_cases h_ne_zero_451 : ε = 0
        · left
          rw [h_ne_zero_451, mul_zero]
        right; right
        rw [(valuation_eq_lex_of_first_zero (mat_106 w hw)).2.1 a ε ha0 h_ne_zero_451]
        have h1 := hint w hw a ha ha0
        have h2 := mul_le_mul_of_nonneg_left (hD w hw) (Nat.cast_nonneg (α := ℤ) m)
        push_cast at has_independent_restrictions
        linarith
  obtain ⟨b, c, hb, hc, hbc⟩ := hM (a * ε) s
    (by
      letI : Algebra (Polynomial ℂ) L := (Polynomial.aeval x).toRingHom.toAlgebra
      exact IsIntegral.mul ha h_mem_957) hs m h_exists_120
  have hbe : b = (a * ε - Polynomial.aeval x f ^ m * c) / s := by
    rw [eq_div_iff hs0, hbc]
    ring
  have htail : ∀ w ∈ T, -(Polynomial.aeval x f ^ m * c / s) = 0 ∨
      (M : ℤ) ≤ sum_109 (w (-(Polynomial.aeval x f ^ m * c / s))) := by
    intro w hw
    by_cases hc0 : c = 0
    · left
      rw [hc0, mul_zero, zero_div, neg_zero]
    right
    have hF0 : Polynomial.aeval x f ^ m ≠ 0 := pow_ne_zero _ hfx
    rw [Valuation.map_neg, valuation_order_div (mat_106 w hw) (mul_ne_zero hF0 hc0) hs0,
      (valuation_eq_lex_of_first_zero (mat_106 w hw)).2.1 _ _ hF0 hc0, order_valuation_pow (mat_106 w hw) hfx]
    have h1 := hint w hw c hc hc0
    have h2 := mul_le_mul_of_nonneg_left (hf1 w hw) (Nat.cast_nonneg (α := ℤ) m)
    have h3 := hsS w hw
    have h4 : (m : ℤ) = M + S0 + 1 := by rw [hm]; push_cast; ring
    linarith
  refine ⟨b, hb, ?_, ?_⟩
  ·
    have hsplit : b - τ = τ * (ε - 1) + -(Polynomial.aeval x f ^ m * c / s) := by
      rw [hbe, h_mem_2368]
      ring
    have h_loc_15793 : τ * (ε - 1) = 0 ∨ (M : ℤ) ≤ sum_109 (v (τ * (ε - 1))) := by
      by_cases h0 : ε - 1 = 0
      · left
        rw [h0, mul_zero]
      right
      rcases congruent_one_pow with h | h
      · exact absurd (sub_eq_zero.mpr h) h0
      rw [h_loc_5607 _ _ h_le_4907 h0]
      have h4 : 0 ≤ (m : ℤ) * (D : ℤ) := by positivity
      have h5 : (0 : ℤ) ≤ S0 := Nat.cast_nonneg _
      push_cast at h
      linarith
    rcases h_arg_6713 M _ _ h_loc_15793 (htail v wed_100) with h | h
    · left
      rw [← hsplit] at h
      exact sub_eq_zero.mp h
    · right
      rwa [hsplit]
  ·
    intro w hw hwv
    obtain ⟨-, h_arg_9460, -, -, -, -, -, h_arg_143, -⟩ := valuation_eq_lex_of_first_zero (mat_106 w hw)
    have hsplit : b = a * ε / s + -(Polynomial.aeval x f ^ m * c / s) := by
      rw [hbe]
      ring
    have h_loc_15793 : a * ε / s = 0 ∨ (M : ℤ) ≤ sum_109 (w (a * ε / s)) := by
      rcases hε0 w hw hwv with h | h
      · left
        rw [h, mul_zero, zero_div]
      by_cases h_ne_zero_451 : ε = 0
      · left
        rw [h_ne_zero_451, mul_zero, zero_div]
      right
      rw [valuation_order_div (mat_106 w hw) (mul_ne_zero ha0 h_ne_zero_451) hs0, h_arg_9460 _ _ ha0 h_ne_zero_451]
      have h1 := hint w hw a ha ha0
      have h2 := mul_le_mul_of_nonneg_left (hD w hw) (Nat.cast_nonneg (α := ℤ) m)
      have h3 := hsS w hw
      have h4 : 0 ≤ (m : ℤ) * (D : ℤ) := by positivity
      push_cast at h
      linarith
    rw [hsplit]
    exact h_arg_143 M _ _ h_loc_15793 (htail w hw)

theorem exists_integral_separator {f : Polynomial ℤ} {L : Type} [Field L] [Algebra ℂ L] {x : L}
    {T : Finset (Valuation L Γ)} (hT : valuation_test_family f x T)
    (hb : ∀ v ∈ T, ∀ τ : L, v τ ≤ 1 → ∀ M : ℕ, ∃ b, complex_extension_relation x b ∧ (b = τ ∨ (M : ℤ) ≤ sum_109 (v (b - τ))) ∧
      ∀ v' ∈ T, v' ≠ v → b = 0 ∨ (M : ℤ) ≤ sum_109 (v' b)) :
    ∀ (τ : Valuation L Γ → L) (m : ℕ), (∀ v ∈ T, v (τ v) ≤ 1) →
      ∃ e, complex_extension_relation x e ∧ ∀ v ∈ T, e = τ v ∨ (m : ℤ) ≤ sum_109 (v (e - τ v)) := by
  intro τ m hτ
  have hb' : ∀ v ∈ T, ∃ b, complex_extension_relation x b ∧ (b = τ v ∨ (m : ℤ) ≤ sum_109 (v (b - τ v))) ∧
      ∀ v' ∈ T, v' ≠ v → b = 0 ∨ (m : ℤ) ≤ sum_109 (v' b) := fun v wed_100 => hb v wed_100 (τ v) (hτ v wed_100) m
  choose! finite_closure_of_mul_sub_mul h_loc_14671 h_loc_13544 hbo using hb'
  refine ⟨∑ v ∈ T, finite_closure_of_mul_sub_mul v, ?_, ?_⟩
  · letI : Algebra (Polynomial ℂ) L := (Polynomial.aeval (R := ℂ) x).toRingHom.toAlgebra
    exact IsIntegral.sum (R := Polynomial ℂ) _ fun v wed_100 => h_loc_14671 v wed_100
  · intro v wed_100
    have hlg : ∀ g, eta_100 (v g) = 0 := ((hT v).mp wed_100).1.1
    have hA := valuation_eq_lex_of_first_zero hlg
    have hsplit : ∑ v' ∈ T, finite_closure_of_mul_sub_mul v' - τ v = (finite_closure_of_mul_sub_mul v - τ v) + ∑ v' ∈ T.erase v, finite_closure_of_mul_sub_mul v' := by
      rw [← Finset.add_sum_erase T finite_closure_of_mul_sub_mul wed_100]; ring
    have h_mem_588 : ∑ v' ∈ T.erase v, finite_closure_of_mul_sub_mul v' = 0 ∨ (m : ℤ) ≤ sum_109 (v (∑ v' ∈ T.erase v, finite_closure_of_mul_sub_mul v')) :=
      hA.2.2.2.2.2.2.2.2 _ _ _ fun v' hv' =>
        hbo v' (Finset.mem_of_mem_erase hv') v wed_100 (Finset.ne_of_mem_erase hv').symm
    have h_loc_15793 : finite_closure_of_mul_sub_mul v - τ v = 0 ∨ (m : ℤ) ≤ sum_109 (v (finite_closure_of_mul_sub_mul v - τ v)) := by
      rcases h_loc_13544 v wed_100 with h | h
      · exact Or.inl (sub_eq_zero.mpr h)
      · exact Or.inr h
    rcases hA.2.2.2.2.2.2.2.1 (m : ℤ) _ _ h_loc_15793 h_mem_588 with h | h
    · exact Or.inl (sub_eq_zero.mp (hsplit ▸ h))
    · exact Or.inr (hsplit ▸ h)

theorem simultaneous_integral_approximation {f : Polynomial ℤ} {L : Type} [Field L] [Algebra ℂ L] {x : L} {T : Finset (Valuation L Γ)}
    {D : ℕ} (hT : valuation_test_family f x T) (hfx : Polynomial.aeval x f ≠ 0) (hM : polynomial_place_condition_1 f x T)
    (hI : ∀ v ∈ T, ∀ e, complex_extension_relation x e → v e ≤ 1) (hD : ∀ v ∈ T, sum_109 (v (Polynomial.aeval x f)) ≤ D)
    (h_loc_19293 : ∀ g : L, ∃ a s : L, complex_extension_relation x a ∧ complex_extension_relation x s ∧ s ≠ 0 ∧ g = a / s) :
    ∀ (τ : Valuation L Γ → L) (m : ℕ), (∀ v ∈ T, v (τ v) ≤ 1) →
      ∃ e, complex_extension_relation x e ∧ ∀ v ∈ T, e = τ v ∨ (m : ℤ) ≤ sum_109 (v (e - τ v)) := by
  have hβ : ∀ v ∈ T, ∀ v' ∈ T, v ≠ v' → ∃ β, complex_extension_relation x β ∧ v β = 1 ∧ v' β < 1 :=
    fun v wed_100 v' hv' eva_108 => integral_valuation_bound hT hfx hM hI h_loc_19293 wed_100 hv' eva_108
  have hε := fun v (wed_100 : v ∈ T) (M : ℕ) => valuation_family_approximation hT hfx hM hI hD hβ wed_100 M
  exact exists_integral_separator hT fun v wed_100 τ hτ M => integral_approximation_bound hT hfx hM hI hD h_loc_19293 hε wed_100 τ hτ M

theorem lt_one_of_order_pos_3 {γ : Γ} (hl : eta_100 γ = 0) (ho : 1 ≤ sum_109 γ) : γ < 1 := by
  by_cases h0 : γ = 0
  · rw [h0]; exact zero_lt_one
  · rw [vertical_representation_of_zero_weight h0 hl, ← place_value_zero, vertical_value_lt_iff]; omega

theorem place_complex_constant_eq_one {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (wed_100 : Place_1 ℂ v)
    {c : ℂ} (hc : c ≠ 0) : v (algebraMap ℂ L c) = 1 := by
  have h0 : v (algebraMap ℂ L c) ≠ 0 := by
    rw [Valuation.ne_zero_iff]; exact (map_ne_zero (algebraMap ℂ L)).mpr hc
  rw [vertical_representation_of_zero_weight h0 (wed_100.1 _), wed_100.2 c, neg_zero, place_value_zero]

theorem complex_constant_valuation_le_one {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (wed_100 : Place_1 ℂ v)
    (c : ℂ) : v (algebraMap ℂ L c) ≤ 1 := by
  by_cases hc : c = 0
  · rw [hc, map_zero, map_zero]; exact zero_le_one
  · exact le_of_eq (place_complex_constant_eq_one wed_100 hc)

theorem valuation_aeval_le_one_12 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (wed_100 : Place_1 ℂ v)
    {x : L} (hx : v x ≤ 1) (h : Polynomial ℂ) : v (Polynomial.aeval x h) ≤ 1 := by
  rw [Polynomial.aeval_eq_sum_range]
  apply v.map_sum_le
  intro i _
  rw [Algebra.smul_def, map_mul, map_pow]
  exact mul_le_one' (complex_constant_valuation_le_one wed_100 _) (pow_le_one' hx i)

theorem exists_small_factor_of_small_product {L : Type} [Field L] [Algebra ℂ L] (v : Valuation L Γ) (z : L)
    (s : Multiset ℂ) (h : v ((s.map fun β => z - algebraMap ℂ L β).prod) < 1) :
    ∃ β ∈ s, v (z - algebraMap ℂ L β) < 1 := by
  induction s using Multiset.induction_on with
  | empty => simp at h
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, map_mul] at h
    by_cases ha : v (z - algebraMap ℂ L a) < 1
    · exact ⟨a, Multiset.mem_cons_self _ _, ha⟩
    · push Not at ha
      have hs : v ((s.map fun β => z - algebraMap ℂ L β).prod) < 1 := by
        by_contra hs
        push Not at hs
        exact absurd h (not_lt.mpr ((le_of_eq (one_mul 1).symm).trans (mul_le_mul' ha hs)))
      obtain ⟨β, hβ, wed_100⟩ := ih hs
      exact ⟨β, Multiset.mem_cons_of_mem hβ, wed_100⟩

theorem exists_close_complex_root {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (wed_100 : Place_1 ℂ v)
    {f : Polynomial ℤ} (hf : f ≠ 0) {x : L} (hfx : v (Polynomial.aeval x f) < 1) :
    ∃ α : ℂ, v (x - algebraMap ℂ L α) < 1 := by
  set F := f.map (Int.castRingHom ℂ) with hF
  have hF0 : F ≠ 0 := (Polynomial.map_ne_zero_iff (RingHom.injective_int _)).mpr hf
  have height_bound_prod := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
    (IsAlgClosed.card_roots_eq_natDegree (p := F))
  have hx : Polynomial.aeval x f = algebraMap ℂ L F.leadingCoeff *
      (F.roots.map fun β => x - algebraMap ℂ L β).prod := by
    rw [← Polynomial.aeval_map_algebraMap ℂ x f, algebraMap_int_eq, ← hF]
    conv_lhs => rw [← height_bound_prod]
    simp [map_multiset_prod, Multiset.map_map]
  rw [hx, map_mul, place_complex_constant_eq_one wed_100 (Polynomial.leadingCoeff_ne_zero.mpr hF0), one_mul] at hfx
  obtain ⟨α, _, hα⟩ := exists_small_factor_of_small_product v x _ hfx
  exact ⟨α, hα⟩

theorem exists_integral_residue {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (wed_100 : Place_1 ℂ v)
    {x e : L} {α : ℂ} (hx : v x ≤ 1) (he1 : v e ≤ 1) (hxa : v (x - algebraMap ℂ L α) < 1)
    (he : complex_extension_relation x e) : ∃ β : ℂ, v (e - algebraMap ℂ L β) < 1 := by
  obtain ⟨p, projection_intertwines_matrix, hp⟩ := he
  change Polynomial.eval₂ (Polynomial.aeval x).toRingHom e p = 0 at hp
  set q := p.map (Polynomial.evalRingHom α) with hq
  have hqm : q.Monic := projection_intertwines_matrix.map _
  have h_loc_5629 : ∀ c : Polynomial ℂ, (Polynomial.aeval x).toRingHom c -
      ((algebraMap ℂ L).comp (Polynomial.evalRingHom α)) c = (x - algebraMap ℂ L α) *
        Polynomial.aeval x ((c - Polynomial.C (c.eval α)) /ₘ (Polynomial.X - Polynomial.C α)) := by
    intro c
    have hr : (Polynomial.X - Polynomial.C α) *
        ((c - Polynomial.C (c.eval α)) /ₘ (Polynomial.X - Polynomial.C α)) =
          c - Polynomial.C (c.eval α) :=
      Polynomial.mul_divByMonic_eq_iff_isRoot.mpr (by simp)
    have h2 := congrArg (Polynomial.aeval x) hr
    simp only [map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C] at h2
    rw [h2]
    simp
  have hdiff : Polynomial.eval₂ (Polynomial.aeval x).toRingHom e p -
      Polynomial.aeval e q = ∑ i ∈ Finset.range (p.natDegree + 1), (x - algebraMap ℂ L α) *
        (Polynomial.aeval x ((p.coeff i - Polynomial.C ((p.coeff i).eval α)) /ₘ
          (Polynomial.X - Polynomial.C α)) * e ^ i) := by
    rw [hq, Polynomial.aeval_def, Polynomial.eval₂_map, Polynomial.eval₂_eq_sum_range,
      Polynomial.eval₂_eq_sum_range, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← sub_mul, h_loc_5629, mul_assoc]
  have h_loc_18716 : v (Polynomial.aeval e q) < 1 := by
    have hle : v (Polynomial.eval₂ (Polynomial.aeval x).toRingHom e p - Polynomial.aeval e q) ≤
        v (x - algebraMap ℂ L α) := by
      rw [hdiff]
      apply v.map_sum_le
      intro i _
      rw [map_mul]
      apply mul_le_of_le_one_right'
      rw [map_mul, map_pow]
      exact mul_le_one' (valuation_aeval_le_one_12 wed_100 hx _) (pow_le_one' he1 i)
    rw [hp, zero_sub, Valuation.map_neg] at hle
    exact lt_of_le_of_lt hle hxa
  have height_bound_prod := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hqm
    (IsAlgClosed.card_roots_eq_natDegree (p := q))
  have exi_115 : Polynomial.aeval e q = (q.roots.map fun β => e - algebraMap ℂ L β).prod := by
    conv_lhs => rw [← height_bound_prod]
    simp [map_multiset_prod, Multiset.map_map]
  rw [exi_115] at h_loc_18716
  obtain ⟨β, _, hβ⟩ := exists_small_factor_of_small_product v e _ h_loc_18716
  exact ⟨β, hβ⟩

theorem curve_residue_condition {n : ℕ} {c : Fin 4 → Fin 3 → ℤ} {f : Polynomial ℤ} {Φ : MvPolynomial (Fin 2) ℂ} {L : Type} [Field L]
    [Algebra ℂ L] {x y : L} {T : Finset (Valuation L Γ)} (hP : PlaneCurveAtInfinity n c f Φ L x y) (hT : valuation_test_family f x T) (hI : polynomial_place_condition Φ f x T) :
    ∀ v ∈ T, ∀ g : Fin 2 → L, (∀ j, v (g j) ≤ 1) → ∃ q : Fin 2 → ℂ, q ≠ 0 ∧ v (∑ j, q j • g j) < 1 := by
  intro v wed_100 g hg
  have h_loc_17048 := (hT v).mp wed_100
  have mat_106 := h_loc_17048.1
  have hxI : complex_extension_relation x x := by
    unfold complex_extension_relation
    refine ⟨Polynomial.X - Polynomial.C Polynomial.X, Polynomial.monic_X_sub_C _, ?_⟩
    change Polynomial.eval₂ (Polynomial.aeval x).toRingHom x _ = 0
    simp
  have hx : v x ≤ 1 := hI.1 v wed_100 x hxI
  have hf : f ≠ 0 := by
    intro h0
    have := hP.cover.1.1.ne_zero
    rw [h0, Polynomial.map_zero] at this
    exact this rfl
  obtain ⟨α, hα⟩ := exists_close_complex_root mat_106 hf h_loc_17048.2.2
  have res : ∀ h : L, v h ≤ 1 → ∃ β : ℂ, v (h - algebraMap ℂ L β) < 1 := by
    intro h hh
    obtain ⟨e, he, hE⟩ := hI.2.2 (fun v' => if v' = v then h else 0) 1 (by
      intro v' _
      split_ifs with hv'
      · subst hv'; exact hh
      · rw [map_zero]; exact zero_le_one)
    have h1 : v (e - h) < 1 := by
      rcases hE v wed_100 with h' | h' <;> rw [if_pos rfl] at h'
      · rw [h', sub_self, map_zero]; exact zero_lt_one
      · exact lt_one_of_order_pos_3 (mat_106.1 _) (by exact_mod_cast h')
    obtain ⟨β, hβ⟩ := exists_integral_residue mat_106 hx (hI.1 v wed_100 e he) hα he
    refine ⟨β, ?_⟩
    have hs : h - algebraMap ℂ L β = (e - algebraMap ℂ L β) - (e - h) := by ring
    rw [hs]
    exact lt_of_le_of_lt (v.map_sub _ _) (max_lt hβ h1)
  obtain ⟨c0, hc0⟩ := res (g 0) (hg 0)
  obtain ⟨c1, hc1⟩ := res (g 1) (hg 1)
  by_cases hz : c0 = 0 ∧ c1 = 0
  · refine ⟨![1, 0], ?_, ?_⟩
    · intro h0
      have := congrFun h0 0
      simp at this
    · rw [hz.1, map_zero, sub_zero] at hc0
      simpa [Fin.sum_univ_two] using hc0
  · refine ⟨![c1, -c0], ?_, ?_⟩
    · intro h0
      apply hz
      have e0 := congrFun h0 0
      have e1 := congrFun h0 1
      simp at e0 e1
      exact ⟨e1, e0⟩
    · have hs : ∑ j, ![c1, -c0] j • g j = algebraMap ℂ L c1 * (g 0 - algebraMap ℂ L c0) -
          algebraMap ℂ L c0 * (g 1 - algebraMap ℂ L c1) := by
        simp only [Fin.sum_univ_two, Algebra.smul_def, Matrix.cons_val_zero, Matrix.cons_val_one,
          map_neg]
        ring
      rw [hs]
      refine lt_of_le_of_lt (v.map_sub _ _) (max_lt ?_ ?_)
      · rw [map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_left' (complex_constant_valuation_le_one mat_106 c1)) hc0
      · rw [map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_left' (complex_constant_valuation_le_one mat_106 c0)) hc1

theorem place_eq_order_value {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ}
    (wed_100 : Place_1 ℂ v) {g : L} (hg : g ≠ 0) : v g = integer_valuation_weight (-sum_109 (v g)) :=
  vertical_representation_of_zero_weight ((Valuation.ne_zero_iff v).mpr hg) (wed_100.1 g)

theorem nonzero_complex_constant_valuation_eq_one {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ}
    (wed_100 : Place_1 ℂ v) {q : ℂ} (hq : q ≠ 0) : v (algebraMap ℂ L q) = 1 := by
  rw [place_eq_order_value wed_100 ((map_ne_zero _).mpr hq), wed_100.2 q, neg_zero, place_value_zero]

theorem valuation_complex_le_one_1 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ}
    (wed_100 : Place_1 ℂ v) (q : ℂ) : v (algebraMap ℂ L q) ≤ 1 := by
  by_cases hq : q = 0
  · simp [hq]
  · exact (nonzero_complex_constant_valuation_eq_one wed_100 hq).le

theorem uniformizer_value_pow {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ}
    (wed_100 : Place_1 ℂ v) {t : L} (ht : sum_109 (v t) = 1) (k : ℕ) :
    v t ^ k = integer_valuation_weight (-k) := by
  induction k with
  | zero => simp [place_value_zero]
  | succ k ih =>
    rw [pow_succ, ih, place_eq_order_value wed_100 (ne_zero_of_order_eq_one_1 ht), ht, discrete_value_mul]
    congr 1
    push_cast
    ring

theorem valuation_le_uniformizer {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ}
    (wed_100 : Place_1 ℂ v) {t : L} (ht : sum_109 (v t) = 1) {z : L} (hz : v z < 1) :
    v z ≤ v t := by
  by_cases z0 : z = 0
  · simp [z0]
  have h := uniformizer_value_pow wed_100 ht 1
  rw [pow_one] at h
  rw [place_eq_order_value wed_100 z0, ← place_value_zero, vertical_value_lt_iff] at hz
  rw [h, place_eq_order_value wed_100 z0, vertical_value_le_iff]
  push_cast
  omega

theorem order_ge_of_le_pow {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ}
    (wed_100 : Place_1 ℂ v) {t : L} (ht : sum_109 (v t) = 1) {z : L} (z0 : z ≠ 0) {k : ℕ}
    (h : v z ≤ v t ^ k) : (k : ℤ) ≤ sum_109 (v z) := by
  rw [uniformizer_value_pow wed_100 ht, place_eq_order_value wed_100 z0, vertical_value_le_iff] at h
  omega

def local_order_submodule {L : Type} [Field L] [Algebra ℂ L] (v : Valuation L Γ) (wed_100 : Place_1 ℂ v) (t : L)
    (k : ℕ) : Submodule ℂ L where
  carrier := {z | v z ≤ v t ^ k}
  add_mem' := fun {a b} ha hb => (v.map_add a b).trans (max_le ha hb)
  zero_mem' := by simp
  smul_mem' := fun q z hz => by
    show v (q • z) ≤ _
    rw [Algebra.smul_def, map_mul]
    exact (mul_le_of_le_one_left' (valuation_complex_le_one_1 wed_100 q)).trans hz

theorem uniformizer_linear_constraints {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} {D : Type}
    [AddCommGroup D] [Module ℂ D] [FiniteDimensional ℂ D] (wed_100 : Place_1 ℂ v) {t : L}
    (ht : sum_109 (v t) = 1) (hm : ∀ g : Fin 2 → L, (∀ j, v (g j) ≤ 1) →
      ∃ q : Fin 2 → ℂ, q ≠ 0 ∧ v (∑ j, q j • g j) < 1) (e : D →ₗ[ℂ] L) (m : ℕ) :
    finrank ℂ ((local_order_submodule v wed_100 t m).comap e) ≤
      finrank ℂ ((local_order_submodule v wed_100 t (m + 1)).comap e) + 1 := by
  set U := (local_order_submodule v wed_100 t m).comap e
  set U' := (local_order_submodule v wed_100 t (m + 1)).comap e
  have hut := ne_zero_of_order_eq_one_1 ht
  let W : Submodule ℂ U := U'.comap U.subtype
  have h1 := Submodule.finrank_quotient_add_finrank W
  have h2 : finrank ℂ W ≤ finrank ℂ U' := by
    rw [← Submodule.finrank_map_subtype_eq U W]
    exact Submodule.finrank_mono (Submodule.map_le_iff_le_comap.mpr le_rfl)
  by_contra hlt
  push Not at hlt
  have hq : 2 ≤ finrank ℂ (U ⧸ W) := by omega
  let b := Module.finBasis ℂ (U ⧸ W)
  let w : Fin 2 → U ⧸ W := fun j => b (Fin.castLE hq j)
  have hw : LinearIndependent ℂ w := b.linearIndependent.comp _ (Fin.castLE_injective hq)
  choose u hu using fun j => Submodule.Quotient.mk_surjective W (w j)
  let g : Fin 2 → L := fun j => e (u j) / t ^ m
  have hg : ∀ j, v (g j) ≤ 1 := by
    intro j
    have hmem : v (e (u j)) ≤ v t ^ m := (u j).2
    rw [map_div₀, map_pow]
    exact div_le_one_of_le₀ hmem zero_le
  obtain ⟨q, tan_101, hqv⟩ := hm g hg
  have hsum : ((∑ j, q j • u j : U) : D) ∈ U' := by
    show v (e _) ≤ v t ^ (m + 1)
    have he : e ((∑ j, q j • u j : U) : D) = t ^ m * ∑ j, q j • g j := by
      simp only [Submodule.coe_sum, Submodule.coe_smul, map_sum, map_smul, Finset.mul_sum, g]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_smul_comm, mul_div_cancel₀ _ (pow_ne_zero _ hut)]
    rw [he, map_mul, map_pow, pow_succ]
    gcongr
    exact valuation_le_uniformizer wed_100 ht hqv
  have hz : ∑ j, q j • w j = 0 := by
    have hW : (∑ j, q j • u j : U) ∈ W := hsum
    calc ∑ j, q j • w j = W.mkQ (∑ j, q j • u j : U) := by
          simp only [map_sum, map_smul, Submodule.mkQ_apply, hu]
      _ = 0 := (Submodule.Quotient.mk_eq_zero W).mpr hW
  exact tan_101 (funext (Fintype.linearIndependent_iff.mp hw q hz))

theorem uniformizer_order_constraints {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} {D : Type}
    [AddCommGroup D] [Module ℂ D] [FiniteDimensional ℂ D] (wed_100 : Place_1 ℂ v) {t : L}
    (ht : sum_109 (v t) = 1) (hm : ∀ g : Fin 2 → L, (∀ j, v (g j) ≤ 1) →
      ∃ q : Fin 2 → ℂ, q ≠ 0 ∧ v (∑ j, q j • g j) < 1) (e : D →ₗ[ℂ] L)
    (hint : ∀ d, v (e d) ≤ 1) (k : ℕ) :
    finrank ℂ D ≤ finrank ℂ ((local_order_submodule v wed_100 t k).comap e) + k := by
  induction k with
  | zero =>
    have h0 : (local_order_submodule v wed_100 t 0).comap e = ⊤ := by
      ext d
      simp only [Submodule.mem_comap, Submodule.mem_top, iff_true]
      show v (e d) ≤ v t ^ 0
      rw [pow_zero]
      exact hint d
    rw [h0, finrank_top]
    simp
  | succ k ih =>
    have h := uniformizer_linear_constraints wed_100 ht hm e k
    omega

theorem finrank_le_inf_add_sum {D : Type} [AddCommGroup D] [Module ℂ D] [FiniteDimensional ℂ D] {ι : Type}
    (T : Finset ι) (P : ι → Submodule ℂ D) (c : ι → ℕ)
    (h : ∀ i ∈ T, finrank ℂ D ≤ finrank ℂ (P i) + c i) :
    finrank ℂ D ≤ finrank ℂ ↥(T.inf P) + ∑ i ∈ T, c i := by
  induction T using Finset.induction_on with
  | empty =>
    rw [Finset.inf_empty, finrank_top]
    simp
  | @insert a T ha ih =>
    rw [Finset.inf_insert, Finset.sum_insert ha]
    have h1 := h a (Finset.mem_insert_self _ _)
    have h2 := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    have h3 := Submodule.finrank_sup_add_finrank_inf_eq (P a) (T.inf P)
    have h4 := Submodule.finrank_le (P a ⊔ T.inf P)
    omega

theorem valuation_le_one_of_aeval_lt {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (wed_100 : Place_1 ℂ v)
    {f : Polynomial ℤ} (hf : 0 < f.natDegree) {x : L} (h : v (Polynomial.aeval x f) < 1) :
    v x ≤ 1 := by
  by_contra hx
  push Not at hx
  have eq_zero_of_rat_mul_integral : f ≠ 0 := Polynomial.ne_zero_of_natDegree_gt hf
  have hd := valuation_sum_eq_dominant_term hx (Finset.range (f.natDegree + 1)) (fun i => (f.coeff i : L)) id
    f.natDegree (by simp) ?_ ?_
  · rw [Polynomial.aeval_eq_sum_range] at h
    simp only [zsmul_eq_mul, id] at h hd
    rw [hd] at h
    exact absurd h (not_lt.mpr (one_le_pow₀ hx.le))
  · show v ((f.coeff f.natDegree : ℤ) : L) = 1
    rw [← map_intCast (algebraMap ℂ L)]
    refine nonzero_complex_constant_valuation_eq_one wed_100 ?_
    exact_mod_cast Polynomial.leadingCoeff_ne_zero.mpr eq_zero_of_rat_mul_integral
  · intro i hi _
    simp only [Finset.mem_range] at hi
    refine ⟨by simp only [id]; omega, ?_⟩
    show v ((f.coeff i : ℤ) : L) ≤ 1
    rw [← map_intCast (algebraMap ℂ L)]
    exact valuation_complex_le_one_1 wed_100 _

theorem aeval_pair_eq_sum {L : Type} [Field L] [Algebra ℂ L] (Φ : MvPolynomial (Fin 2) ℂ)
    (x y : L) :
    aeval ![x, y] Φ = ∑ m ∈ Φ.support, (algebraMap ℂ L (Φ.coeff m) * x ^ m 0) * y ^ m 1 := by
  rw [aeval_def, eval₂_eq']
  refine Finset.sum_congr rfl fun m _ => ?_
  simp [Fin.prod_univ_two, mul_assoc]

theorem valuation_snd_le_one {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (wed_100 : Place_1 ℂ v)
    {Φ : MvPolynomial (Fin 2) ℂ} {x y : L} (hx : v x ≤ 1) (h0 : aeval ![x, y] Φ = 0)
    (hm : Finsupp.single 1 Φ.totalDegree ∈ Φ.support) : v y ≤ 1 := by
  by_contra hy
  push Not at hy
  have hd := valuation_sum_eq_dominant_term hy Φ.support (fun m => algebraMap ℂ L (Φ.coeff m) * x ^ m 0)
    (fun m => m 1) (Finsupp.single 1 Φ.totalDegree) hm ?_ ?_
  · have hpos : 0 < v y ^ Φ.totalDegree := pow_pos (zero_lt_one.trans hy) _
    rw [← aeval_pair_eq_sum, h0, map_zero, Finsupp.single_eq_same] at hd
    exact hpos.ne hd
  · have h_loc_19828 : (Finsupp.single (1 : Fin 2) Φ.totalDegree) 0 = 0 := by simp
    simp only [h_loc_19828, pow_zero, mul_one]
    exact nonzero_complex_constant_valuation_eq_one wed_100 (MvPolynomial.mem_support_iff.mp hm)
  · intro m hm' eva_108
    have htd := le_totalDegree hm'
    rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at htd
    refine ⟨?_, ?_⟩
    · show m 1 < (Finsupp.single 1 Φ.totalDegree) 1
      rw [Finsupp.single_eq_same]
      by_contra hc
      apply eva_108
      ext i
      fin_cases i <;> simp <;> omega
    · rw [map_mul, map_pow]
      exact mul_le_one' (valuation_complex_le_one_1 wed_100 _) (pow_le_one' hx _)

theorem single_mem_support_of_degree {Φ : MvPolynomial (Fin 2) ℂ}
    (h : (aeval ![1, Polynomial.X] (homogeneousComponent Φ.totalDegree Φ) :
      Polynomial ℂ).natDegree = Φ.totalDegree)
    (hde : 0 < Φ.totalDegree) : Finsupp.single 1 Φ.totalDegree ∈ Φ.support := by
  by_contra hn
  have szp_100 : ∀ m ∈ (homogeneousComponent Φ.totalDegree Φ).support, m 1 < Φ.totalDegree := by
    intro m hm
    rw [MvPolynomial.mem_support_iff, coeff_homogeneousComponent] at hm
    split_ifs at hm with exists_weighted_homogeneous_monic_relation
    · have h_mem_1932 : m ∈ Φ.support := MvPolynomial.mem_support_iff.mpr hm
      have htd := le_totalDegree h_mem_1932
      rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at htd
      by_contra hc
      apply hn
      convert h_mem_1932
      ext i
      fin_cases i <;> simp <;> omega
    · exact absurd rfl hm
  have hle : (aeval ![1, Polynomial.X] (homogeneousComponent Φ.totalDegree Φ) :
      Polynomial ℂ).natDegree ≤ Φ.totalDegree - 1 := by
    rw [aeval_def, eval₂_eq']
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro m hm
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, one_mul]
    have := szp_100 m hm
    calc _ ≤ (algebraMap ℂ (Polynomial ℂ)
            ((homogeneousComponent Φ.totalDegree Φ).coeff m)).natDegree
          + (Polynomial.X ^ m 1 : Polynomial ℂ).natDegree := Polynomial.natDegree_mul_le
      _ ≤ 0 + m 1 := add_le_add (by simp) (Polynomial.natDegree_X_pow_le _)
      _ ≤ Φ.totalDegree - 1 := by omega
  omega

theorem degree_of_snd_le_mul (Φ Q : MvPolynomial (Fin 2) ℂ) (hΦ : Φ ≠ 0) (hQ : Q ≠ 0) :
    degreeOf 1 Φ ≤ degreeOf 1 (Φ * Q) := by
  have key : ∀ P : MvPolynomial (Fin 2) ℂ,
      degreeOf 1 P = (finSuccEquiv ℂ 1 (rename (Equiv.swap (0 : Fin 2) 1) P)).natDegree := by
    intro P
    rw [natDegree_finSuccEquiv]
    have h := degreeOf_rename_of_injective (p := P) (Equiv.swap (0 : Fin 2) 1).injective 1
    rw [Equiv.swap_apply_right] at h
    exact h.symm
  have eva_108 : ∀ P : MvPolynomial (Fin 2) ℂ, P ≠ 0 →
      finSuccEquiv ℂ 1 (rename (Equiv.swap (0 : Fin 2) 1) P) ≠ 0 := by
    intro P hP
    rw [map_ne_zero_iff _ (finSuccEquiv ℂ 1).injective]
    exact (map_ne_zero_iff _ (rename_injective _ (Equiv.swap (0 : Fin 2) 1).injective)).mpr hP
  rw [key Φ, key (Φ * Q), map_mul, map_mul, Polynomial.natDegree_mul (eva_108 Φ hΦ) (eva_108 Q hQ)]
  omega

theorem independent_of_snd_degree {L : Type} [Field L] [Algebra ℂ L] {Φ : MvPolynomial (Fin 2) ℂ} {x y : L}
    (int_109 : bivariate_point_condition Φ x y) {de : ℕ} (hde : 0 < de) (exists_weighted_homogeneous_monic_relation : Finsupp.single 1 de ∈ Φ.support)
    (I : Finset (ℕ × ℕ)) (hI : ∀ p ∈ I, p.2 < de) (g : I → ℂ)
    (hg : ∑ p, g p • (x ^ p.1.1 * y ^ p.1.2) = 0) : g = 0 := by
  set P : MvPolynomial (Fin 2) ℂ :=
    ∑ p : I, monomial (Finsupp.single 0 p.1.1 + Finsupp.single 1 p.1.2) (g p) with h_loc_20177
  have h_loc_16179 : ∀ p : I, P.coeff (Finsupp.single 0 p.1.1 + Finsupp.single 1 p.1.2) = g p := by
    intro p
    rw [h_loc_20177, coeff_sum, Finset.sum_eq_single p]
    · rw [coeff_monomial, if_pos rfl]
    · intro b _ hb
      rw [coeff_monomial, if_neg]
      intro h
      apply hb
      have h0 := congrArg (fun m => m 0) h
      have h1 := congrArg (fun m => m 1) h
      simp at h0 h1
      exact Subtype.ext (Prod.ext h0 h1)
    · intro h
      exact absurd (Finset.mem_univ p) h
  have heval : aeval ![x, y] P = 0 := by
    rw [← hg, h_loc_20177, map_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [aeval_monomial, Algebra.smul_def,
      Finsupp.prod_add_index' (by simp) (by intros; rw [pow_add]),
      Finsupp.prod_single_index (by simp), Finsupp.prod_single_index (by simp)]
    simp
  by_contra eva_108
  have hP : P ≠ 0 := by
    intro h
    apply eva_108
    funext p
    rw [← h_loc_16179 p, h]
    simp
  obtain ⟨Q, hQ⟩ := int_109 P heval
  have h_ne_zero_368 : Q ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hQ
    exact hP hQ
  have h_loc_3015 : Φ ≠ 0 := by
    intro h
    rw [h, zero_mul] at hQ
    exact hP hQ
  have h1 := degree_of_snd_le_mul _ _ h_loc_3015 h_ne_zero_368
  rw [← hQ] at h1
  have h2 : de ≤ degreeOf 1 Φ := by simpa using le_degreeOf_of_mem_support 1 exists_weighted_homogeneous_monic_relation
  have h3 : degreeOf 1 P < de := by
    rw [degreeOf_lt_iff hde]
    intro m hm
    obtain ⟨p, _, hp⟩ := Finset.mem_biUnion.mp (support_sum hm)
    have hm' := support_monomial_subset hp
    rw [Finset.mem_singleton] at hm'
    subst hm'
    simpa using hI p.1 p.2
  omega

theorem curve_valuation_partition {n : ℕ} {c : Fin 4 → Fin 3 → ℤ} {f : Polynomial ℤ} {Φ : MvPolynomial (Fin 2) ℂ} {L : Type} [Field L]
    [Algebra ℂ L] {x y : L} {T : Finset (Valuation L Γ)} {cl : Valuation L Γ → Fin 4 × Fin 7}
    (hP : PlaneCurveAtInfinity n c f Φ L x y) (hT : valuation_test_family f x T) (hm : valuation_classification_condition c x y T cl)
    (hs : ∑ v ∈ T, 84 / encard_ge_of_short_vector (cl v).2 + 168 * Φ.totalDegree < 84 * Φ.totalDegree * f.natDegree) :
    valuation_coloring_condition n f x y T cl := by
  obtain ⟨R, hR⟩ : ∃ R, R = n ^ 2 + n + 1 := ⟨_, rfl⟩
  have h_ne_zero_609 : 0 < Φ.totalDegree := by
    by_contra h
    have h0 : Φ.totalDegree = 0 := by omega
    rw [h0] at hs
    simp at hs
  have hden : Φ.totalDegree ≤ n := hP.minimal_relation_of_independent_eval.2
  have hN : scale_dominates_zero n = 84 * R := by rw [hR]; rfl
  obtain ⟨h_loc_9726, h_arg_1670, polynomial_data_16⟩ := dimension_inequalities hR hden h_ne_zero_609 hs
  have hsupp := single_mem_support_of_degree (hP.inf _ rfl).1 h_ne_zero_609
  have int_109 := (valuation_operator_bounds_of_relation hP).1
  have h0 : aeval ![x, y] Φ = 0 := hP.field.2.2.2.1
  set de := Φ.totalDegree with h_arg_313
  set M := 84 * R * f.natDegree - 2 * (84 * R) - 1 with h_arg_5284
  let I : Finset (ℕ × ℕ) := Finset.range (M + 2 - de) ×ˢ Finset.range de
  let e : (I → ℂ) →ₗ[ℂ] L := Fintype.linearCombination ℂ (fun p : I => x ^ p.1.1 * y ^ p.1.2)
  have hinj : ∀ g, e g = 0 → g = 0 := fun g hg =>
    independent_of_snd_degree int_109 h_ne_zero_609 hsupp I
      (fun p hp => Finset.mem_range.mp (Finset.mem_product.mp hp).2) g hg
  have mat_106 : ∀ v ∈ T, Place_1 ℂ v ∧ (∃ t, sum_109 (v t) = 1) ∧ v (Polynomial.aeval x f) < 1 :=
    fun v wed_100 => (hT v).mp wed_100
  let tt : Valuation L Γ → L := fun v => if h : ∃ t, sum_109 (v t) = 1 then h.choose else 0
  have h_loc_16547 : ∀ v ∈ T, sum_109 (v (tt v)) = 1 := fun v wed_100 => by
    simp only [tt, dif_pos (mat_106 v wed_100).2.1]
    exact (mat_106 v wed_100).2.1.choose_spec
  have hint : ∀ v ∈ T, ∀ g, v (e g) ≤ 1 := by
    intro v wed_100 g
    have hvx := valuation_le_one_of_aeval_lt (mat_106 v wed_100).1 (by omega : 0 < f.natDegree) (mat_106 v wed_100).2.2
    have hvy := valuation_snd_le_one (mat_106 v wed_100).1 hvx h0 hsupp
    rw [Fintype.linearCombination_apply]
    apply v.map_sum_le
    intro p _
    rw [Algebra.smul_def, map_mul, map_mul, map_pow, map_pow]
    exact mul_le_one' (valuation_complex_le_one_1 (mat_106 v wed_100).1 _)
      (mul_le_one' (pow_le_one' hvx _) (pow_le_one' hvy _))
  let K : Valuation L Γ → ℕ := fun v => scale_dominates_zero n / encard_ge_of_short_vector (cl v).2
  let P : T → Submodule ℂ (I → ℂ) := fun v =>
    (local_order_submodule v.1 (mat_106 v.1 v.2).1 (tt v.1) (K v.1)).comap e
  have h_mem_2244 := finrank_le_inf_add_sum T.attach P (fun v => K v.1) (fun v _ =>
    uniformizer_order_constraints (mat_106 v.1 v.2).1 (h_loc_16547 v.1 v.2) (hm v.1 v.2).2 e (hint v.1 v.2) (K v.1))
  have h_loc_743 : ∑ v ∈ T.attach, K v.1 = R * ∑ v ∈ T, 84 / encard_ge_of_short_vector (cl v).2 := by
    rw [Finset.sum_attach T (fun v => K v), Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [K, short_vector_scale_identity, ← hR]
    ring
  have hfr : finrank ℂ (I → ℂ) = (M + 2 - de) * de := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, Finset.card_product,
      Finset.card_range, Finset.card_range]
  have eva_108 : T.attach.inf P ≠ ⊥ := by
    intro h
    rw [h, finrank_bot] at h_mem_2244
    omega
  obtain ⟨g, hgmem, hg0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot eva_108
  set A : MvPolynomial (Fin 2) ℂ := ∑ p : I, C (g p) * X 0 ^ p.1.1 * X 1 ^ p.1.2 with h_arg_14139
  have exi_115 : aeval ![x, y] A = e g := by
    simp [h_arg_14139, e, Fintype.linearCombination_apply, Algebra.smul_def, map_sum, mul_assoc]
  refine ⟨A, ?_, ?_, ?_⟩
  · have hA : A.totalDegree ≤ M := by
      refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun p _ => ?_)
      have hp := Finset.mem_product.mp p.2
      rw [Finset.mem_range, Finset.mem_range] at hp
      calc _ ≤ (C (g p) * X 0 ^ p.1.1 : MvPolynomial (Fin 2) ℂ).totalDegree
            + (X 1 ^ p.1.2 : MvPolynomial (Fin 2) ℂ).totalDegree := totalDegree_mul _ _
        _ ≤ (C (g p) : MvPolynomial (Fin 2) ℂ).totalDegree
            + (X 0 ^ p.1.1 : MvPolynomial (Fin 2) ℂ).totalDegree
            + (X 1 ^ p.1.2 : MvPolynomial (Fin 2) ℂ).totalDegree := by
          gcongr
          exact totalDegree_mul _ _
        _ = p.1.1 + p.1.2 := by simp [totalDegree_C, totalDegree_X_pow]
        _ ≤ M := by omega
    rw [hN]
    omega
  · rw [exi_115]
    exact fun h => hg0 (hinj g h)
  · intro v wed_100
    have hmem : g ∈ P ⟨v, wed_100⟩ := SetLike.le_def.mp
      (Finset.inf_le (f := P) (Finset.mem_attach T ⟨v, wed_100⟩)) hgmem
    have hle : v (e g) ≤ v (tt v) ^ K v := hmem
    rw [exi_115]
    exact order_ge_of_le_pow (mat_106 v wed_100).1 (h_loc_16547 v wed_100) (fun h => hg0 (hinj g h)) hle

theorem total_degree_int_aeval_le (f : Polynomial ℤ) :
    (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) f).totalDegree ≤ f.natDegree := by
  rw [Polynomial.aeval_eq_sum_range]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => ?_)
  refine (totalDegree_smul_le _ _).trans ?_
  rw [totalDegree_X_pow]
  exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)

theorem integral_bounded_relation {n : ℕ} {f : Polynomial ℤ} {L : Type} [Field L] [Algebra ℂ L]
    {x y u w b e : L} {m rational_matrix_prime_condition map_mem_valuation_subring_of_integrality block_fractional_action : ℕ} (hf : f.map (Int.castRingHom ℂ) ≠ 0)
    (hN : bounded_relation_of_bivariate_evaluation n f x y) (he : complex_extension_relation x e)
    (hu : bounded_polynomial_relation n f x y rational_matrix_prime_condition u) (hw : bounded_polynomial_relation n f x y map_mem_valuation_subring_of_integrality w) (hb : bounded_polynomial_relation n f x y block_fractional_action b)
    (heq : u = w * b + Polynomial.aeval x f ^ m * e) :
    bounded_polynomial_relation n f x y (2 * n ^ 2 * f.natDegree + rational_matrix_prime_condition + map_mem_valuation_subring_of_integrality + block_fractional_action) e := by
  obtain ⟨matrix_index_condition, h_loc_14659, hu⟩ := hu
  obtain ⟨TupleClosureAxioms, h_loc_2631, hw⟩ := hw
  obtain ⟨Int_100, hPb, hb⟩ := hb
  have height_linear_forms_le : aeval ![x, y] (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) f) =
      Polynomial.aeval x f := by
    have h := Polynomial.aeval_algHom_apply ((aeval ![x, y]).restrictScalars ℤ)
      (X 0 : MvPolynomial (Fin 2) ℂ) f
    simpa using h.symm
  refine hN e he ((f.map (Int.castRingHom ℂ)) ^ (m + 2 * n ^ 2))
    ((Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) f) ^ (2 * n ^ 2) * matrix_index_condition - TupleClosureAxioms * Int_100) _
    (pow_ne_zero _ hf) ?_ ?_
  · refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
    · refine (totalDegree_mul _ _).trans ?_
      have h1 := (totalDegree_pow (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) f)
        (2 * n ^ 2)).trans (Nat.mul_le_mul_left (2 * n ^ 2) (total_degree_int_aeval_le f))
      linarith
    · refine (totalDegree_mul _ _).trans ((Nat.add_le_add h_loc_2631 hPb).trans ?_)
      generalize 2 * n ^ 2 * f.natDegree = K
      omega
  · rw [map_sub, map_mul, map_mul, map_pow, height_linear_forms_le, hu, hw, hb, map_pow, ← algebraMap_int_eq,
      Polynomial.aeval_map_algebraMap, heq]
    ring

theorem bounded_relation_of_integer_pair {n : ℕ} {f : Polynomial ℤ} {L : Type} [Field L] [Algebra ℂ L] {x y : L}
    {T : Finset (Valuation L Γ)} (hf : f.map (Int.castRingHom ℂ) ≠ 0)
    (exists_weighted_homogeneous_monic_relation : f.natDegree ≤ 6 * n ^ 2) (hM : polynomial_place_condition_1 f x T) (hR : integer_polynomial_pair_condition n f x y)
    (hN : bounded_relation_of_bivariate_evaluation n f x y) (hW : polynomial_pair_relation_1 n f x y) : valuation_set_relation n f x y T := by
  intro u w hu hw m rational_matrix_prime_condition map_mem_valuation_subring_of_integrality h_le_634 h_le_1960 hm hB hloc
  obtain ⟨b₀, c₀, hb₀, hc₀, huw⟩ := hM u w hu hw m hloc
  obtain ⟨b, w', hb, hw', hbw, h_le_2509⟩ := hR b₀ hb₀ m
  have hc : complex_extension_relation x (c₀ + w * w') := by
    let _ : Algebra (Polynomial ℂ) L := (Polynomial.aeval x).toRingHom.toAlgebra
    exact hc₀.add (hw.mul hw')
  have heq : u = w * b + Polynomial.aeval x f ^ m * (c₀ + w * w') := by
    rw [huw, hbw]; ring
  have h_le_2560 := integral_bounded_relation hf hN hc h_le_634 h_le_1960 h_le_2509 heq
  have hc' := auxiliary_degree_le_exponential exists_weighted_homogeneous_monic_relation hm hB
  refine ⟨b, c₀ + w * w', hW _ _ hb h_le_2509 ?_, hW _ _ hc h_le_2560 hc', heq⟩
  refine le_trans (Nat.mul_le_mul_left n ?_) hc'
  omega

theorem bounded_polynomial_relation_mono {n : ℕ} {f : Polynomial ℤ} {L : Type} [Field L] [Algebra ℂ L] {x y e : L}
    {B B' : ℕ} (h : bounded_polynomial_relation n f x y B e) (hB : B ≤ B') : bounded_polynomial_relation n f x y B' e := by
  obtain ⟨P, hP, hE⟩ := h
  exact ⟨P, hP.trans hB, hE⟩


theorem curve_test_family_bound {n : ℕ} {c : Fin 4 → Fin 3 → ℤ} {f : Polynomial ℤ} {Φ : MvPolynomial (Fin 2) ℂ} {L : Type} [Field L]
    [Algebra ℂ L] {x y : L} {T : Finset (Valuation L Γ)} (hP : PlaneCurveAtInfinity n c f Φ L x y) (hT : valuation_test_family f x T) (hM : polynomial_place_condition_1 f x T)
    (hI : polynomial_place_condition Φ f x T) (hR : integer_polynomial_pair_condition n f x y) (hN : bounded_relation_of_bivariate_evaluation n f x y) (hW : polynomial_pair_relation_1 n f x y)
    (cl : Valuation L Γ → Fin 4 × Fin 7) :
    valuation_set_relation n f x y T ∧ ∃ (ϖ : L) (ε : Fin 4 → Fin 7 → L), classified_places_condition n f x y T cl ϖ ε := by
  have hsep := hP.cover.1.1
  have exists_weighted_homogeneous_monic_relation : f.natDegree ≤ 6 * n ^ 2 := hP.cover.1.2.1
  have hf : f.map (Int.castRingHom ℂ) ≠ 0 := by
    have hq : f.map (Int.castRingHom ℚ) ≠ 0 := hsep.ne_zero
    have eq_zero_of_rat_mul_integral : f ≠ 0 := fun h => hq (by rw [h, Polynomial.map_zero])
    exact (Polynomial.map_ne_zero_iff (RingHom.injective_int (Int.castRingHom ℂ))).2 eq_zero_of_rat_mul_integral
  refine ⟨bounded_relation_of_integer_pair hf exists_weighted_homogeneous_monic_relation hM hR hN hW, ?_⟩
  have mat_106 : ∀ v ∈ T, (∀ g, eta_100 (v g) = 0) ∧ sum_109 (v 1) = 0 := fun v wed_100 => by
    obtain ⟨hp, -, -⟩ := (hT v).1 wed_100
    exact ⟨hp.1, by simpa using hp.2 1⟩
  have hfv : ∀ v ∈ T, v (Polynomial.aeval x f) < 1 := fun v wed_100 => ((hT v).1 wed_100).2.2
  let τ : Valuation L Γ → L := fun v => if h : ∃ t, sum_109 (v t) = 1 then h.choose else 0
  have hτ : ∀ v ∈ T, sum_109 (v (τ v)) = 1 := fun v wed_100 => by
    have h := ((hT v).1 wed_100).2.1
    simp only [τ]
    split_ifs with h'
    · exact h'.choose_spec
    · exact absurd h h'
  have h_le_4907 : ∀ v ∈ T, τ v ≠ 0 := fun v wed_100 h => by
    have := hτ v wed_100
    rw [h, map_zero] at this
    simp [sum_109] at this
  have hτ1 : ∀ v ∈ T, v (τ v) ≤ 1 := fun v wed_100 =>
    ((valuation_le_iff_order_ge (mat_106 v wed_100).1 (h_le_4907 v wed_100) one_ne_zero).2
      (by rw [(mat_106 v wed_100).2, hτ v wed_100]; norm_num)).trans_eq (map_one v)
  obtain ⟨e, he, h_loc_7203⟩ := hI.2.2 τ 2 hτ1
  obtain ⟨ϖ, w, hϖ, hw, hee, hnum⟩ := hR e he 2
  have h_loc_11459 : ∀ v ∈ T, sum_109 (v ϖ) = 1 := by
    intro v wed_100
    rcases order_bound_of_congruent (mat_106 v wed_100).1 (mat_106 v wed_100).2 (hfv v wed_100) (hI.1 v wed_100 w hw) hee (h_loc_7203 v wed_100)
      with h | h
    · rw [h]
      exact hτ v wed_100
    · have eva_108 : ϖ - τ v ≠ 0 := by
        intro h0
        rw [h0, map_zero] at h
        simp [sum_109] at h
      have hlt : v (ϖ - τ v) < v (τ v) := by
        rw [← not_le, valuation_le_iff_order_ge (mat_106 v wed_100).1 (h_le_4907 v wed_100) eva_108, hτ v wed_100]
        push_cast at h
        omega
      have := Valuation.map_add_eq_of_lt_right v hlt
      rw [sub_add_cancel] at this
      rw [this]
      exact hτ v wed_100
  let σ : Fin 4 → Fin 7 → Valuation L Γ → L := fun i a v => if cl v = (i, a) then 1 else 0
  have hσ1 : ∀ i a, ∀ v ∈ T, v (σ i a v) ≤ 1 := by
    intro i a v _
    simp only [σ]
    split_ifs <;> simp
  have hE : ∀ i a, ∃ e', complex_extension_relation x e' ∧ bounded_polynomial_relation n f x y ((scale_dominates_zero n + 2 * n ^ 2) * f.natDegree + n) e' ∧
      ∀ v ∈ T, e' = σ i a v ∨ (scale_dominates_zero n : ℤ) ≤ sum_109 (v (e' - σ i a v)) := by
    intro i a
    obtain ⟨e, he, h_loc_7203⟩ := hI.2.2 (σ i a) (scale_dominates_zero n) (hσ1 i a)
    obtain ⟨e', w, lie_bracket_eq_zero_of_ne, hw, hee, hnum⟩ := hR e he (scale_dominates_zero n)
    exact ⟨e', lie_bracket_eq_zero_of_ne, hnum, fun v wed_100 =>
      order_bound_of_congruent (mat_106 v wed_100).1 (mat_106 v wed_100).2 (hfv v wed_100) (hI.1 v wed_100 w hw) hee (h_loc_7203 v wed_100)⟩
  choose ε congruent_one_pow hε2 h_le_1798 using hE
  have h_loc_20460 : bounded_polynomial_relation n f x y (30 * n ^ 4) ϖ := bounded_polynomial_relation_mono hnum (quadratic_degree_le_quartic exists_weighted_homogeneous_monic_relation)
  have h_lt_168 : ∀ i a, bounded_polynomial_relation n f x y (1600 * n ^ 4) (ε i a) :=
    fun i a => bounded_polynomial_relation_mono (hε2 i a) (scaled_degree_le_quartic exists_weighted_homogeneous_monic_relation)
  refine ⟨ϖ, ε, hϖ, h_loc_20460, hW ϖ _ hϖ h_loc_20460 (degree_expression_bound (by norm_num)),
    fun i a => ⟨congruent_one_pow i a, h_lt_168 i a, hW _ _ (congruent_one_pow i a) (h_lt_168 i a) (degree_expression_bound (by norm_num))⟩,
    fun v wed_100 => ⟨h_loc_11459 v wed_100, fun i a => ⟨fun h => ?_, fun h => ?_⟩⟩⟩
  · have := h_le_1798 i a v wed_100
    simpa only [σ, h, ↓reduceIte] using this
  · have := h_le_1798 i a v wed_100
    simpa only [σ, h, ↓reduceIte, sub_zero] using this

theorem complex_extension_relation_add {L : Type} [Field L] [Algebra ℂ L] {x g h : L} (hg : complex_extension_relation x g)
    (hh : complex_extension_relation x h) : complex_extension_relation x (g + h) := by
  let _ : Algebra (Polynomial ℂ) L := (Polynomial.aeval (R := ℂ) x).toRingHom.toAlgebra
  exact IsIntegral.add hg hh

theorem complex_extension_mul {L : Type} [Field L] [Algebra ℂ L] {x g h : L} (hg : complex_extension_relation x g)
    (hh : complex_extension_relation x h) : complex_extension_relation x (g * h) := by
  let _ : Algebra (Polynomial ℂ) L := (Polynomial.aeval (R := ℂ) x).toRingHom.toAlgebra
  exact IsIntegral.mul hg hh

theorem integral_sub_2 {L : Type} [Field L] [Algebra ℂ L] {x g h : L} (hg : complex_extension_relation x g)
    (hh : complex_extension_relation x h) : complex_extension_relation x (g - h) := by
  let _ : Algebra (Polynomial ℂ) L := (Polynomial.aeval (R := ℂ) x).toRingHom.toAlgebra
  exact IsIntegral.sub hg hh

theorem complex_extension_relation_pow {L : Type} [Field L] [Algebra ℂ L] {x g : L} (hg : complex_extension_relation x g) (k : ℕ) :
    complex_extension_relation x (g ^ k) := by
  let _ : Algebra (Polynomial ℂ) L := (Polynomial.aeval (R := ℂ) x).toRingHom.toAlgebra
  exact IsIntegral.pow hg k

theorem complex_extension_relation_aeval_1 {L : Type} [Field L] [Algebra ℂ L] (x : L) (p : Polynomial ℂ) :
    complex_extension_relation x (Polynomial.aeval x p) := by
  let _ : Algebra (Polynomial ℂ) L := (Polynomial.aeval (R := ℂ) x).toRingHom.toAlgebra
  exact isIntegral_algebraMap (x := p)

theorem complex_extension_relation_int_cast {L : Type} [Field L] [Algebra ℂ L] (x : L) (k : ℤ) : complex_extension_relation x (k : L) := by
  have := complex_extension_relation_aeval_1 x (k : Polynomial ℂ)
  rwa [map_intCast] at this

theorem complex_extension_relation_sum {L : Type} [Field L] [Algebra ℂ L] {x : L} {ι : Type} (s : Finset ι)
    (g : ι → L) (hg : ∀ i ∈ s, complex_extension_relation x (g i)) : complex_extension_relation x (∑ i ∈ s, g i) := by
  let _ : Algebra (Polynomial ℂ) L := (Polynomial.aeval (R := ℂ) x).toRingHom.toAlgebra
  exact IsIntegral.sum _ hg

theorem complex_extension_relation_zero {L : Type} [Field L] [Algebra ℂ L] (x : L) : complex_extension_relation x 0 := by
  have := complex_extension_relation_aeval_1 x 0
  rwa [map_zero] at this

theorem one_le_total_degree_of_irreducible {Φ : MvPolynomial (Fin 2) ℂ} (hi : Irreducible Φ) :
    1 ≤ Φ.totalDegree := by
  by_contra h
  have h0 : Φ.totalDegree = 0 := by omega
  rw [totalDegree_eq_zero_iff_eq_C.1 h0] at hi
  by_cases hq : Φ.coeff 0 = 0
  · rw [hq, C_0] at hi; exact not_irreducible_zero hi
  · exact hi.not_isUnit ((Ne.isUnit hq).map C)

theorem total_degree_aeval_var_le (p : Polynomial ℂ) :
    (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) p).totalDegree ≤ p.natDegree := by
  rw [Polynomial.aeval_eq_sum_range]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => ?_)
  refine (totalDegree_smul_le _ _).trans ?_
  rw [totalDegree_X_pow]
  exact Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)

theorem aeval_pair_map_pow {L : Type} [Field L] [Algebra ℂ L] (x y : L) (f : Polynomial ℤ) (k : ℕ) :
    aeval ![x, y]
        (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) (f.map (Int.castRingHom ℂ)) ^ k) =
      Polynomial.aeval x f ^ k := by
  rw [map_pow, ← Polynomial.aeval_algHom_apply, aeval_X, ← algebraMap_int_eq,
    Polynomial.aeval_map_algebraMap]
  simp

theorem aeval_map_pow {L : Type} [Field L] [Algebra ℂ L] (x : L) (f : Polynomial ℤ) (k : ℕ) :
    Polynomial.aeval x (f.map (Int.castRingHom ℂ) ^ k) = Polynomial.aeval x f ^ k := by
  rw [map_pow, ← algebraMap_int_eq, Polynomial.aeval_map_algebraMap]

theorem bounded_polynomial_relation_mono_1 {n : ℕ} {f : Polynomial ℤ} {L : Type} [Field L] [Algebra ℂ L]
    {x y e : L} {B B' : ℕ} (hB : B ≤ B') (h : bounded_polynomial_relation n f x y B e) : bounded_polynomial_relation n f x y B' e := by
  obtain ⟨P, hP, hPe⟩ := h
  exact ⟨P, hP.trans hB, hPe⟩

theorem bounded_relation_add {n : ℕ} {f : Polynomial ℤ} {L : Type} [Field L] [Algebra ℂ L]
    {x y g h : L} {B : ℕ} (hg : bounded_polynomial_relation n f x y B g) (hh : bounded_polynomial_relation n f x y B h) :
    bounded_polynomial_relation n f x y B (g + h) := by
  obtain ⟨P, hP, hPe⟩ := hg
  obtain ⟨Q, hQ, hQe⟩ := hh
  exact ⟨P + Q, (totalDegree_add _ _).trans (max_le hP hQ), by rw [map_add, hPe, hQe]; ring⟩

theorem bounded_relation_sub {n : ℕ} {f : Polynomial ℤ} {L : Type} [Field L] [Algebra ℂ L]
    {x y g h : L} {B : ℕ} (hg : bounded_polynomial_relation n f x y B g) (hh : bounded_polynomial_relation n f x y B h) :
    bounded_polynomial_relation n f x y B (g - h) := by
  obtain ⟨P, hP, hPe⟩ := hg
  obtain ⟨Q, hQ, hQe⟩ := hh
  exact ⟨P - Q, (totalDegree_sub _ _).trans (max_le hP hQ), by rw [map_sub, hPe, hQe]; ring⟩

theorem bounded_polynomial_relation_zero {n : ℕ} {f : Polynomial ℤ} {L : Type} [Field L] [Algebra ℂ L] (x y : L)
    (B : ℕ) : bounded_polynomial_relation n f x y B 0 :=
  ⟨0, by rw [totalDegree_zero]; exact Nat.zero_le _, by rw [map_zero, mul_zero]⟩

theorem bounded_polynomial_relation_sum {n : ℕ} {f : Polynomial ℤ} {L : Type} [Field L] [Algebra ℂ L] {x y : L}
    {B : ℕ} {ι : Type} (s : Finset ι) (g : ι → L) (hg : ∀ i ∈ s, bounded_polynomial_relation n f x y B (g i)) :
    bounded_polynomial_relation n f x y B (∑ i ∈ s, g i) :=
  Finset.sum_induction g (bounded_polynomial_relation n f x y B) (fun _ _ => bounded_relation_add)
    (bounded_polynomial_relation_zero x y B) hg

theorem bounded_polynomial_relation_aeval {n : ℕ} (f : Polynomial ℤ) {L : Type} [Field L] [Algebra ℂ L] (x y : L)
    (Q : MvPolynomial (Fin 2) ℂ) :
    bounded_polynomial_relation n f x y (Q.totalDegree + 2 * n ^ 2 * f.natDegree) (aeval ![x, y] Q) := by
  refine ⟨Q * Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) (f.map (Int.castRingHom ℂ)) ^
      (2 * n ^ 2),
    (totalDegree_mul _ _).trans (Nat.add_le_add_left ?_ _), ?_⟩
  · refine (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ ?_)
    exact (total_degree_aeval_var_le _).trans (Polynomial.natDegree_map_le)
  · rw [map_mul, aeval_pair_map_pow, mul_comm]

theorem bounded_polynomial_relation_combination {n : ℕ} {f : Polynomial ℤ} {L : Type} [Field L] [Algebra ℂ L]
    {x y g h : L} {B B' : ℕ} (hf : f.map (Int.castRingHom ℂ) ≠ 0) (hN : bounded_relation_of_bivariate_evaluation n f x y)
    (hgh : complex_extension_relation x (g * h)) (hg : bounded_polynomial_relation n f x y B g) (hh : bounded_polynomial_relation n f x y B' h) :
    bounded_polynomial_relation n f x y (B + B') (g * h) := by
  obtain ⟨P, hP, hPe⟩ := hg
  obtain ⟨Q, hQ, hQe⟩ := hh
  refine hN _ hgh (f.map (Int.castRingHom ℂ) ^ (2 * n ^ 2)) (P * Q) _
    (pow_ne_zero _ hf) ((totalDegree_mul _ _).trans (Nat.add_le_add hP hQ)) ?_
  rw [map_mul, hPe, hQe, aeval_map_pow]
  ring

theorem bounded_polynomial_relation_pow {n : ℕ} {f : Polynomial ℤ} {L : Type} [Field L] [Algebra ℂ L]
    {x y g : L} {B : ℕ} (hf : f.map (Int.castRingHom ℂ) ≠ 0) (hN : bounded_relation_of_bivariate_evaluation n f x y) (h_loc_6318 : complex_extension_relation x g)
    (hg : bounded_polynomial_relation n f x y B g) (k : ℕ) : bounded_polynomial_relation n f x y ((k + 1) * B) (g ^ (k + 1)) := by
  induction k with
  | zero => simpa using hg
  | succ k ih =>
    have := bounded_polynomial_relation_combination hf hN
      (by rw [← pow_succ]; exact complex_extension_relation_pow h_loc_6318 _) ih hg
    rw [← pow_succ] at this
    convert this using 2
    ring

theorem zero_polynomial_relation {n : ℕ} {f : Polynomial ℤ} {L : Type} [Field L] [Algebra ℂ L] (x y : L)
    (hn : 1 ≤ n) : complex_algebraic_relation n f x y 0 := by
  refine ⟨bounded_polynomial_relation_zero x y _, fun _ => 0, fun _ => by simp, ?_⟩
  simp [zero_pow (by omega : n ≠ 0)]

theorem support_exponent_sum_le_total_degree_2 {Φ : MvPolynomial (Fin 2) ℂ} {m : Fin 2 →₀ ℕ} (hm : m ∈ Φ.support) :
    m 0 + m 1 ≤ Φ.totalDegree := by
  have := le_totalDegree hm
  rwa [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at this

theorem pure_coeff_ne_zero_of_degree {Φ : MvPolynomial (Fin 2) ℂ} (hi : Irreducible Φ)
    (ht : (aeval ![1, Polynomial.X] (homogeneousComponent Φ.totalDegree Φ) :
      Polynomial ℂ).natDegree = Φ.totalDegree) :
    Φ.coeff (Finsupp.single 1 Φ.totalDegree) ≠ 0 := by
  intro h0
  have hde := one_le_total_degree_of_irreducible hi
  have h_loc_16179 : (aeval ![1, Polynomial.X] (homogeneousComponent Φ.totalDegree Φ) :
      Polynomial ℂ).coeff Φ.totalDegree = 0 := by
    simp only [homogeneousComponent_apply, map_sum, aeval_monomial, Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero fun m hm => ?_
    have hm' := support_exponent_sum_le_total_degree_2 (Finset.mem_filter.1 hm).1
    by_cases h1 : m 1 = Φ.totalDegree
    · have : m = Finsupp.single 1 Φ.totalDegree := by
        ext i; fin_cases i <;> simp <;> omega
      rw [this, h0]
      simp
    · simp [Polynomial.coeff_X_pow, Ne.symm h1]
  have : (aeval ![1, Polynomial.X] (homogeneousComponent Φ.totalDegree Φ) : Polynomial ℂ) = 0 := by
    rw [← Polynomial.leadingCoeff_eq_zero, Polynomial.leadingCoeff, ht, h_loc_16179]
  rw [this, Polynomial.natDegree_zero] at ht
  omega

theorem integral_of_pure_coeff_ne_zero {Φ : MvPolynomial (Fin 2) ℂ} {L : Type} [Field L] [Algebra ℂ L] {x y : L}
    (hc : Φ.coeff (Finsupp.single 1 Φ.totalDegree) ≠ 0) (h0 : aeval ![x, y] Φ = 0) : complex_extension_relation x y := by
  let _ : Algebra (Polynomial ℂ) L := (Polynomial.aeval (R := ℂ) x).toRingHom.toAlgebra
  refine ⟨∑ m ∈ Φ.support, Polynomial.C (Polynomial.C
    ((Φ.coeff (Finsupp.single 1 Φ.totalDegree))⁻¹ * Φ.coeff m) * Polynomial.X ^ (m 0)) *
    Polynomial.X ^ (m 1), ?_, ?_⟩
  · apply Polynomial.monic_of_natDegree_le_of_coeff_eq_one Φ.totalDegree
    · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
      exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by have := support_exponent_sum_le_total_degree_2 hm; omega)
    · rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single (Finsupp.single 1 Φ.totalDegree)]
      · have e1 : (Finsupp.single 1 Φ.totalDegree : Fin 2 →₀ ℕ) 1 = Φ.totalDegree := by simp
        have e0 : (Finsupp.single 1 Φ.totalDegree : Fin 2 →₀ ℕ) 0 = 0 := by simp
        rw [e1, e0, Polynomial.coeff_C_mul_X_pow]
        simp only [↓reduceIte, pow_zero, mul_one]
        rw [inv_mul_cancel₀ hc, map_one]
      · intro m hm eva_108
        rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right_iff.2 (fun h => ?_)]
        exfalso
        have := support_exponent_sum_le_total_degree_2 hm
        exact eva_108 (by ext i; fin_cases i <;> simp <;> omega)
      · intro hn
        exact absurd (MvPolynomial.mem_support_iff.2 hc) hn
  · have hs : aeval ![x, y] Φ =
        ∑ m ∈ Φ.support, algebraMap ℂ L (Φ.coeff m) * (x ^ (m 0) * y ^ (m 1)) := by
      rw [aeval_def, eval₂_eq']
      simp [Fin.prod_univ_two]
    rw [hs] at h0
    rw [Polynomial.eval₂_finsetSum]
    simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow,
      RingHom.algebraMap_toAlgebra]
    calc _ = algebraMap ℂ L (Φ.coeff (Finsupp.single 1 Φ.totalDegree))⁻¹ *
          ∑ m ∈ Φ.support, algebraMap ℂ L (Φ.coeff m) * (x ^ (m 0) * y ^ (m 1)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ => ?_
          simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, Polynomial.aeval_C,
            map_pow, Polynomial.aeval_X]
          ring
      _ = 0 := by rw [h0, mul_zero]

theorem affine_form_eq {L : Type} [Field L] [Algebra ℂ L] (c : Fin 4 → Fin 3 → ℤ) (x y : L)
    (i : Fin 4) :
    polynomial_expression_bound_map_of_monomials c 1 x y i = aeval ![x, y] (C (c i 0 : ℂ) + C (c i 1 : ℂ) * X 0 + C (c i 2 : ℂ) * X 1 :
      MvPolynomial (Fin 2) ℂ) := by
  simp [polynomial_expression_bound_map_of_monomials]

theorem total_degree_affine_le_one (c : Fin 4 → Fin 3 → ℤ) (i : Fin 4) :
    (C (c i 0 : ℂ) + C (c i 1 : ℂ) * X 0 + C (c i 2 : ℂ) * X 1 :
      MvPolynomial (Fin 2) ℂ).totalDegree ≤ 1 := by
  have h1 : ∀ (q : ℂ) (j : Fin 2), (C q * X j : MvPolynomial (Fin 2) ℂ).totalDegree ≤ 1 :=
    fun q j =>
    (totalDegree_mul _ _).trans (by rw [totalDegree_C, totalDegree_X])
  refine (totalDegree_add _ _).trans
    (max_le ((totalDegree_add _ _).trans (max_le ?_ (h1 _ _))) (h1 _ _))
  rw [totalDegree_C]; exact Nat.zero_le _

theorem integral_affine_generator {L : Type} [Field L] [Algebra ℂ L] (c : Fin 4 → Fin 3 → ℤ) {x y : L}
    (hy : complex_extension_relation x y) (i : Fin 4) : complex_extension_relation x (polynomial_expression_bound_map_of_monomials c 1 x y i) := by
  have hx : complex_extension_relation x x := by
    have := complex_extension_relation_aeval_1 x Polynomial.X
    rwa [Polynomial.aeval_X] at this
  have h1 : complex_extension_relation x 1 := by
    have := complex_extension_relation_aeval_1 x 1
    rwa [map_one] at this
  unfold polynomial_expression_bound_map_of_monomials
  exact complex_extension_relation_add (complex_extension_relation_add (complex_extension_mul (complex_extension_relation_int_cast x _) h1)
    (complex_extension_mul (complex_extension_relation_int_cast x _) hx))
    (complex_extension_mul (complex_extension_relation_int_cast x _) hy)

theorem classified_valuation_bound {n : ℕ} {c : Fin 4 → Fin 3 → ℤ} {f : Polynomial ℤ} {Φ : MvPolynomial (Fin 2) ℂ} {L : Type} [Field L]
    [Algebra ℂ L] {x y : L} {T : Finset (Valuation L Γ)} {cl : Valuation L Γ → Fin 4 × Fin 7} {ϖ : L}
    {ε : Fin 4 → Fin 7 → L} (hP : PlaneCurveAtInfinity n c f Φ L x y) (hT : valuation_test_family f x T) (hm : valuation_classification_condition c x y T cl)
    (hI : polynomial_place_condition Φ f x T) (h_arg_4676 : valuation_set_relation n f x y T) (hN : bounded_relation_of_bivariate_evaluation n f x y) (hp : classified_places_condition n f x y T cl ϖ ε) :
    auxiliary_coefficient_relations n c f x y ϖ ε := by
  have hn : 1 ≤ n := (one_le_total_degree_of_irreducible hP.minimal_relation_of_independent_eval.1).trans hP.minimal_relation_of_independent_eval.2
  have hφ : 2 * n ^ 2 * f.natDegree ≤ 12 * n ^ 4 := by
    have := Nat.mul_le_mul_left (2 * n ^ 2) hP.cover.1.2.1
    nlinarith
  have hf : f.map (Int.castRingHom ℂ) ≠ 0 := by
    have eq_zero_of_rat_mul_integral : f ≠ 0 := fun h => hP.cover.1.1.ne_zero (by rw [h, Polynomial.map_zero])
    exact (Polynomial.map_ne_zero_iff (Int.castRingHom ℂ).injective_int).2 eq_zero_of_rat_mul_integral
  have h_le_4618 : 1 ≤ n ^ 4 := Nat.one_le_pow _ _ hn
  have h_le_8757 : n ^ 4 ≤ n ^ 6 := Nat.pow_le_pow_right hn (by norm_num)
  have h_le_7403 : n ^ 5 ≤ n ^ 6 := Nat.pow_le_pow_right hn (by norm_num)
  have hnN : 7 * n ≤ scale_dominates_zero n := by unfold scale_dominates_zero; nlinarith
  obtain ⟨h_mem_2515, h_loc_20460, -, h_loc_9311, h_lt_1271⟩ := hp
  have hy : complex_extension_relation x y := integral_of_pure_coeff_ne_zero (pure_coeff_ne_zero_of_degree hP.minimal_relation_of_independent_eval.1 (hP.inf _ rfl).1) hP.field.2.2.2.1
  have h_loc_12333 : ∀ i, complex_extension_relation x (polynomial_expression_bound_map_of_monomials c 1 x y i) := integral_affine_generator c hy
  have h_loc_12617 : ∀ i, bounded_polynomial_relation n f x y (1 + 12 * n ^ 4) (polynomial_expression_bound_map_of_monomials c 1 x y i) := fun i => by
    rw [affine_form_eq]
    exact bounded_polynomial_relation_mono_1 (Nat.add_le_add (total_degree_affine_le_one c i) hφ)
      (bounded_polynomial_relation_aeval f x y _)
  have h_loc_13461 : complex_extension_relation x 1 := by
    have := complex_extension_relation_aeval_1 x 1
    rwa [map_one] at this
  have h_le_3777 : bounded_polynomial_relation n f x y (1600 * n ^ 4) 1 := by
    have := bounded_polynomial_relation_aeval (n := n) f x y 1
    rw [map_one, totalDegree_one, zero_add] at this
    exact bounded_polynomial_relation_mono_1 (by omega) this
  have mat_106 : ∀ v ∈ T, ∀ g, eta_100 (v g) = 0 := fun v wed_100 => ((hT v).1 wed_100).1.1
  have hfo : ∀ v ∈ T, sum_109 (v (Polynomial.aeval x f)) ≤ n := fun v wed_100 =>
    (hI.2.1 v wed_100).trans (by exact_mod_cast hP.minimal_relation_of_independent_eval.2)
  have h_loc_19816 : ∀ v ∈ T, valuation_cutoff v 1 ϖ := fun v wed_100 => Or.inr (h_lt_1271 v wed_100).1.ge
  have hz : ∀ v ∈ T, ∀ e, complex_extension_relation x e → valuation_cutoff v 0 e := fun v wed_100 e he =>
    valuation_cutoff_zero_of_le_one (mat_106 v wed_100) (hI.1 v wed_100 e he)
  obtain ⟨_b, γ, _hb, hγ, h_loc_15429⟩ := h_arg_4676 (ϖ ^ n) 0 (complex_extension_relation_pow h_mem_2515 n)
    (complex_extension_relation_zero x) 1 (n * (30 * n ^ 4)) 0
    (by
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      exact bounded_polynomial_relation_pow hf hN h_mem_2515 h_loc_20460 k)
    (bounded_polynomial_relation_zero x y 0) (by unfold scale_dominates_zero; nlinarith) (by nlinarith)
    (fun v wed_100 => valuation_order_dichotomy (valuation_cutoff_pow (h_loc_19816 v wed_100) n)
      (by have := hfo v wed_100; push_cast; linarith))
  have hsum : ∀ v ∈ T, valuation_cutoff v (scale_dominates_zero n) ((∑ i, ∑ a, ε i a) - 1) := by
    intro v wed_100
    have h1 : ∑ i : Fin 4, ∑ a : Fin 7, (if (i, a) = cl v then (1 : L) else 0) = 1 := by
      rw [← Fintype.sum_prod_type' (fun i a => if (i, a) = cl v then (1 : L) else 0)]
      simp
    have h2 : (∑ i, ∑ a, ε i a) - 1 =
        ∑ i, ∑ a, (ε i a - if (i, a) = cl v then (1 : L) else 0) := by
      simp only [Finset.sum_sub_distrib, h1]
    rw [h2]
    refine valuation_cutoff_sum (mat_106 v wed_100) _ _ fun i _ => valuation_cutoff_sum (mat_106 v wed_100) _ _ fun a _ => ?_
    by_cases h : (i, a) = cl v
    · simp only [h, ↓reduceIte]
      rcases ((h_lt_1271 v wed_100).2 i a).1 h.symm with h1 | h1
      · exact Or.inl (by rw [h1, sub_self])
      · exact Or.inr h1
    · simp only [h, ↓reduceIte, sub_zero]
      exact ((h_lt_1271 v wed_100).2 i a).2 (Ne.symm h)
  obtain ⟨_b', η, h_arg_3094, hη, h_loc_8659⟩ := h_arg_4676 ((∑ i, ∑ a, ε i a) - 1) 0
    (integral_sub_2
      (complex_extension_relation_sum _ _ fun i _ => complex_extension_relation_sum _ _ fun a _ => (h_loc_9311 i a).1) h_loc_13461)
    (complex_extension_relation_zero x) 1 (1600 * n ^ 4) 0
    (bounded_relation_sub (bounded_polynomial_relation_sum _ _ fun i _ => bounded_polynomial_relation_sum _ _ fun a _ =>
      (h_loc_9311 i a).2.1) h_le_3777)
    (bounded_polynomial_relation_zero x y 0) (by unfold scale_dominates_zero; nlinarith) (by nlinarith)
    (fun v wed_100 => valuation_order_dichotomy (hsum v wed_100) (by have := hfo v wed_100; push_cast; linarith))
  have hE : ∀ i a, ∃ e : Fin 4 → L, (∀ j, complex_algebraic_relation n f x y (e j)) ∧ (a ≠ 0 →
      ε i a * polynomial_expression_bound_map_of_monomials c 1 x y i = ϖ * e 0 + Polynomial.aeval x f * e 1 ∧
      ε i a * ϖ ^ (a : ℕ) = polynomial_expression_bound_map_of_monomials c 1 x y i * e 2 + Polynomial.aeval x f ^ 7 * e 3) := by
    intro i a
    by_cases ha : a = 0
    · exact ⟨0, fun _ => zero_polynomial_relation x y hn, fun h => absurd ha h⟩
    have harnack_imaginary_part : (1 : ℤ) ≤ ((a : ℕ) : ℤ) := by
      have : (a : ℕ) ≠ 0 := fun h => ha (Fin.ext h)
      omega
    have h_loc_15258 : (a : ℕ) ≤ 6 := Nat.lt_succ_iff.1 a.isLt
    obtain ⟨k, hk⟩ : ∃ k, (a : ℕ) = k + 1 := ⟨(a : ℕ) - 1, by omega⟩
    have h_exists_167 : bounded_polynomial_relation n f x y (180 * n ^ 4) (ϖ ^ (a : ℕ)) := by
      rw [hk]
      exact bounded_polynomial_relation_mono_1 (by nlinarith) (bounded_polynomial_relation_pow hf hN h_mem_2515 h_loc_20460 k)
    have nonvanishing_on_closed_ball_of_frequently : ∀ v ∈ T, cl v = (i, a) → sum_109 (v (polynomial_expression_bound_map_of_monomials c 1 x y i)) = ((a : ℕ) : ℤ) := by
      intro v wed_100 h
      have hl := (hm v wed_100).1
      rw [h] at hl
      exact hl.resolve_left ha
    obtain ⟨evr_100, c1, hb1, hc1, h1⟩ := h_arg_4676 (ε i a * polynomial_expression_bound_map_of_monomials c 1 x y i) ϖ
      (complex_extension_mul (h_loc_9311 i a).1 (h_loc_12333 i)) h_mem_2515 1 (1600 * n ^ 4 + (1 + 12 * n ^ 4)) (30 * n ^ 4)
      (bounded_polynomial_relation_combination hf hN (complex_extension_mul (h_loc_9311 i a).1 (h_loc_12333 i)) (h_loc_9311 i a).2.1 (h_loc_12617 i))
      h_loc_20460 (by unfold scale_dominates_zero; nlinarith) (by nlinarith) (fun v wed_100 => by
        refine order_le_of_power_bound ?_ (ne_zero_of_order_ne_zero_2 (v := v) (by rw [(h_lt_1271 v wed_100).1]; norm_num))
        rw [(h_lt_1271 v wed_100).1]
        by_cases h : cl v = (i, a)
        · refine valuation_cutoff_antitone (by linarith) (valuation_cutoff_mul (hz v wed_100 _ (h_loc_9311 i a).1)
            (Or.inr (nonvanishing_on_closed_ball_of_frequently v wed_100 h).ge : valuation_cutoff v ((a : ℕ) : ℤ) (polynomial_expression_bound_map_of_monomials c 1 x y i)))
        · refine valuation_cutoff_antitone ?_
            (valuation_cutoff_mul (((h_lt_1271 v wed_100).2 i a).2 h) (hz v wed_100 _ (h_loc_12333 i)))
          have : 7 * (n : ℤ) ≤ scale_dominates_zero n := by exact_mod_cast hnN
          linarith)
    obtain ⟨blm_100, c2, hb2, nor_101, h2⟩ := h_arg_4676 (ε i a * ϖ ^ (a : ℕ)) (polynomial_expression_bound_map_of_monomials c 1 x y i)
      (complex_extension_mul (h_loc_9311 i a).1 (complex_extension_relation_pow h_mem_2515 _)) (h_loc_12333 i) 7
      (1600 * n ^ 4 + 180 * n ^ 4) (1 + 12 * n ^ 4)
      (bounded_polynomial_relation_combination hf hN (complex_extension_mul (h_loc_9311 i a).1 (complex_extension_relation_pow h_mem_2515 _))
        (h_loc_9311 i a).2.1 h_exists_167) (h_loc_12617 i)
      (by unfold scale_dominates_zero; nlinarith) (by nlinarith) (fun v wed_100 => by
        by_cases h : cl v = (i, a)
        · refine order_le_of_power_bound ?_ (ne_zero_of_order_ne_zero_2 (v := v) (by rw [nonvanishing_on_closed_ball_of_frequently v wed_100 h]; omega))
          rw [nonvanishing_on_closed_ball_of_frequently v wed_100 h]
          refine valuation_cutoff_antitone (by linarith) (valuation_cutoff_mul (hz v wed_100 _ (h_loc_9311 i a).1)
            (valuation_cutoff_pow (h_loc_19816 v wed_100) (a : ℕ)))
        · refine valuation_order_dichotomy (valuation_cutoff_antitone ?_ (valuation_cutoff_mul (((h_lt_1271 v wed_100).2 i a).2 h)
            (valuation_cutoff_pow (h_loc_19816 v wed_100) (a : ℕ)))) (le_refl _)
          have := hfo v wed_100
          have : 7 * (n : ℤ) ≤ scale_dominates_zero n := by exact_mod_cast hnN
          push_cast
          linarith)
    refine ⟨![evr_100, c1, blm_100, c2], fun j => ?_, fun _ => ⟨?_, ?_⟩⟩
    · fin_cases j
      · exact hb1
      · exact hc1
      · exact hb2
      · exact nor_101
    · rw [h1, pow_one]; rfl
    · rw [h2]; rfl
  choose E hE using hE
  refine ⟨γ, η, E, hγ, hη, fun i a j => (hE i a).1 j, ?_, ?_, fun i a ha => (hE i a).2 ha⟩
  · linear_combination h_loc_15429
  · linear_combination h_loc_8659

theorem order_nonneg_of_le_one_1 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ}
    (wed_100 : Place_1 ℂ v) {g : L} (hg : v g ≤ 1) : 0 ≤ sum_109 (v g) := by
  by_cases h0 : v g = 0
  · simp [sum_109, h0]
  obtain ⟨t, ht⟩ := WithZero.ne_zero_iff_exists.1 h0
  have hl := wed_100.1 g
  rw [← ht] at hg hl ⊢
  have h1 : (1 : Γ) = ((1 : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := rfl
  rw [h1, WithZero.coe_le_coe, ← Multiplicative.toAdd_le, toAdd_one, Prod.Lex.le_iff,
    ofLex_zero] at hg
  simp only [eta_100, sum_109, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hl ⊢
  rcases hg with hg | ⟨-, hg⟩
  · rw [hl] at hg
    exact absurd hg (lt_irrefl _)
  · simp only [Prod.snd_zero] at hg
    omega

theorem specialize_degree_and_coeff {R : Type} [CommRing R] [Algebra ℂ R] (P : MvPolynomial (Fin 2) ℂ)
    (u : R) (D : ℕ) (hP : ∀ m ∈ P.support, m 0 + m 1 ≤ D) :
    (aeval ![Polynomial.C u, Polynomial.X] P).natDegree ≤ D ∧
    (aeval ![Polynomial.C u, Polynomial.X] P).coeff D =
      algebraMap ℂ R (P.coeff (Finsupp.single 1 D)) := by
  have hsum : aeval ![Polynomial.C u, Polynomial.X] P =
      ∑ m ∈ P.support,
        Polynomial.C (algebraMap ℂ R (P.coeff m) * u ^ m 0) * Polynomial.X ^ m 1 := by
    rw [aeval_def, eval₂_eq']
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Polynomial.algebraMap_apply, Polynomial.C_mul, Polynomial.C_pow]
    simp
    ring
  rw [hsum]
  refine ⟨Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm =>
    (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by have := hP m hm; omega), ?_⟩
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  by_cases hm : Finsupp.single 1 D ∈ P.support
  · rw [Finset.sum_eq_single (Finsupp.single 1 D)]
    · simp
    · intro m hm' eva_108
      split_ifs with hD
      · exfalso
        apply eva_108
        have h0 : m 0 = 0 := by have := hP m hm'; omega
        ext i
        fin_cases i <;> simp [h0, hD]
      · rfl
    · intro h; exact absurd hm h
  · rw [MvPolynomial.notMem_support_iff.1 hm, map_zero]
    apply Finset.sum_eq_zero
    intro m hm'
    split_ifs with hD
    · exfalso
      apply hm
      have h0 : m 0 = 0 := by have := hP m hm'; omega
      have : m = Finsupp.single 1 D := by
        ext i
        fin_cases i <;> simp [h0, hD]
      rwa [← this]
    · rfl

theorem curve_snd_integral {n : ℕ} {c : Fin 4 → Fin 3 → ℤ} {f : Polynomial ℤ}
    {Φ : MvPolynomial (Fin 2) ℂ} {L : Type} [Field L] [Algebra ℂ L] {x y : L}
    (hP : PlaneCurveAtInfinity n c f Φ L x y) : complex_extension_relation x y := by
  let _ : Algebra (Polynomial ℂ) L := (Polynomial.aeval x).toRingHom.toAlgebra
  unfold complex_extension_relation
  set D := Φ.totalDegree with hD
  have hc0 : Φ.coeff (Finsupp.single 1 D) ≠ 0 := by
    intro h0
    have exists_weighted_homogeneous_monic_relation : Finsupp.degree (Finsupp.single (1 : Fin 2) D) = D := by simp
    have htop := specialize_degree_and_coeff (R := ℂ) (homogeneousComponent D Φ) 1 D (fun m hm => by
      rw [MvPolynomial.mem_support_iff, coeff_homogeneousComponent] at hm
      split_ifs at hm with h
      · rw [Finsupp.degree_eq_sum, Fin.sum_univ_two] at h
        omega
      · exact absurd rfl hm)
    rw [Polynomial.C_1] at htop
    obtain ⟨hnd, hsep, -⟩ := hP.inf _ rfl
    rw [coeff_homogeneousComponent, ite_eq_left_iff.2 (fun h => absurd exists_weighted_homogeneous_monic_relation h),
      Algebra.algebraMap_self_apply, h0] at htop
    rw [← hD] at hnd hsep
    have h2 : (aeval ![1, Polynomial.X] (homogeneousComponent D Φ) :
        Polynomial ℂ).leadingCoeff = 0 := by
      rw [Polynomial.leadingCoeff, hnd]
      exact htop.2
    rw [Polynomial.leadingCoeff_eq_zero] at h2
    exact Polynomial.not_separable_zero (h2 ▸ hsep)
  let ι : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] Polynomial (Polynomial ℂ) :=
    aeval ![Polynomial.C Polynomial.X, Polynomial.X]
  have hι : Polynomial.aeval y (ι Φ) = aeval ![x, y] Φ := by
    have hh : (Polynomial.aeval y : Polynomial (Polynomial ℂ) →ₐ[Polynomial ℂ] L).toRingHom.comp
        ι.toRingHom = (aeval ![x, y] : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] L).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro r
        simp [ι, RingHom.algebraMap_toAlgebra]
      · intro i
        fin_cases i <;> simp [ι, RingHom.algebraMap_toAlgebra]
    exact congrArg (fun φ => φ Φ) hh
  obtain ⟨hle, co_mul_vec_eq_map_of_real_mul_vec⟩ := specialize_degree_and_coeff (R := Polynomial ℂ) Φ Polynomial.X D
    (fun m hm => support_sum_le_total_degree hm)
  have eva_108 : (ι Φ).coeff D ≠ 0 := by
    simp only [ι]
    rw [co_mul_vec_eq_map_of_real_mul_vec, Polynomial.algebraMap_apply, Algebra.algebraMap_self_apply]
    simpa using hc0
  have log_height_nat_cast_le_finrank_mul : (ι Φ).natDegree = D := Polynomial.natDegree_eq_of_le_of_coeff_ne_zero hle eva_108
  have hlc : (ι Φ).leadingCoeff = Polynomial.C (Φ.coeff (Finsupp.single 1 D)) := by
    rw [Polynomial.leadingCoeff, log_height_nat_cast_le_finrank_mul]
    simp only [ι]
    rw [co_mul_vec_eq_map_of_real_mul_vec, Polynomial.algebraMap_apply, Algebra.algebraMap_self_apply]
  have hint := isIntegral_leadingCoeff_smul (ι Φ) y (by rw [hι]; exact hP.field.2.2.2.1)
  rw [hlc] at hint
  have := hint.smul (Polynomial.C (Φ.coeff (Finsupp.single 1 D))⁻¹)
  rwa [smul_smul, ← Polynomial.C_mul, inv_mul_cancel₀ hc0, Polynomial.C_1, one_smul] at this

theorem curve_aeval_integral {L : Type} [Field L] [Algebra ℂ L] {x y : L} (hy : complex_extension_relation x y)
    (A : MvPolynomial (Fin 2) ℂ) : complex_extension_relation x (aeval ![x, y] A) := by
  let _ : Algebra (Polynomial ℂ) L := (Polynomial.aeval x).toRingHom.toAlgebra
  unfold complex_extension_relation at hy ⊢
  have hx : IsIntegral (Polynomial ℂ) x := by
    have : algebraMap (Polynomial ℂ) L Polynomial.X = x := by simp [RingHom.algebraMap_toAlgebra]
    rw [← this]
    exact isIntegral_algebraMap
  induction A using MvPolynomial.induction_on with
  | C q =>
    have : algebraMap (Polynomial ℂ) L (Polynomial.C q) =
        aeval ![x, y] (C q : MvPolynomial (Fin 2) ℂ) := by
      simp [RingHom.algebraMap_toAlgebra]
    rw [← this]
    exact isIntegral_algebraMap
  | add p q hp hq =>
    rw [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    rw [map_mul]
    refine hp.mul ?_
    fin_cases i <;> simpa

theorem curve_integral_mul {L : Type} [Field L] [Algebra ℂ L] {x e e' : L} (h : complex_extension_relation x e)
    (h' : complex_extension_relation x e') : complex_extension_relation x (e * e') := by
  let _ : Algebra (Polynomial ℂ) L := (Polynomial.aeval x).toRingHom.toAlgebra
  unfold complex_extension_relation at h h' ⊢
  exact h.mul h'

theorem complex_extension_pow_closed {L : Type} [Field L] [Algebra ℂ L] {x e : L} (h : complex_extension_relation x e) (k : ℕ) :
    complex_extension_relation x (e ^ k) := by
  let _ : Algebra (Polynomial ℂ) L := (Polynomial.aeval x).toRingHom.toAlgebra
  unfold complex_extension_relation at h ⊢
  exact h.pow k

theorem classified_curve_estimate {n : ℕ} {c : Fin 4 → Fin 3 → ℤ} {f : Polynomial ℤ} {Φ : MvPolynomial (Fin 2) ℂ} {L : Type} [Field L]
    [Algebra ℂ L] {x y : L} {T : Finset (Valuation L Γ)} {cl : Valuation L Γ → Fin 4 × Fin 7} {ϖ : L}
    {ε : Fin 4 → Fin 7 → L} (hP : PlaneCurveAtInfinity n c f Φ L x y) (hT : valuation_test_family f x T) (hI : polynomial_place_condition Φ f x T)
    (h_arg_4676 : valuation_set_relation n f x y T) (hN : bounded_relation_of_bivariate_evaluation n f x y) (hA : valuation_coloring_condition n f x y T cl) (h_loc_4955 : bounded_monic_multiple n x y)
    (hp : classified_places_condition n f x y T cl ϖ ε) : auxiliary_polynomial_relations n f x y ϖ ε := by
  obtain ⟨A, h_mem_1346, h_ne_zero_861, hAv⟩ := hA
  obtain ⟨U, r, hr, hme_110, h_mem_969, h_le_4856⟩ := h_loc_4955 A h_ne_zero_861
  obtain ⟨h_mem_2515, ⟨h_arg_11340, h_arg_2572, h_arg_1661⟩, -, hε, wed_100⟩ := hp
  obtain ⟨hn, hDA, h_arg_2507, h_arg_11959, h_arg_2897, h_le_7275⟩ := degree_and_scale_bounds h_mem_1346 hP.cover.1.2.1
  have hAI : complex_extension_relation x (aeval ![x, y] A) := curve_aeval_integral (curve_snd_integral hP) A
  have eq_zero_of_rat_mul_integral : f ≠ 0 := by
    rintro rfl
    simp at h_mem_1346
  have hfm : f.map (Int.castRingHom ℂ) ≠ 0 := (Polynomial.map_ne_zero_iff Int.cast_injective).2 eq_zero_of_rat_mul_integral
  have h_loc_4977 : Polynomial.aeval x (f.map (Int.castRingHom ℂ)) = Polynomial.aeval x f := by
    rw [← algebraMap_int_eq]
    exact Polynomial.aeval_map_algebraMap ℂ x f
  have key : ∀ i a, ∃ e0 e1 : L, complex_algebraic_relation n f x y e0 ∧ complex_algebraic_relation n f x y e1 ∧
      ε i a * aeval ![x, y] A = ϖ ^ (scale_dominates_zero n / encard_ge_of_short_vector a) * e0 + Polynomial.aeval x f ^ scale_dominates_zero n * e1 := by
    intro i a
    obtain ⟨h_mem_957, ⟨h_arg_12469, hPε, h_arg_1675⟩, -⟩ := hε i a
    have hm1 : 1 ≤ encard_ge_of_short_vector a := by fin_cases a <;> simp [encard_ge_of_short_vector]
    have h_le_2842 : encard_ge_of_short_vector a ≤ 7 := by fin_cases a <;> simp [encard_ge_of_short_vector]
    have h_le_7666 : 84 ≤ scale_dominates_zero n := by unfold scale_dominates_zero; omega
    generalize hk : scale_dominates_zero n / encard_ge_of_short_vector a = k
    have val_151 : 1 ≤ k := by
      rw [← hk]
      exact (Nat.le_div_iff_mul_le hm1).2 (by omega)
    have h_loc_21313 : k ≤ scale_dominates_zero n := hk ▸ Nat.div_le_self _ _
    have h_le_5601 : bounded_polynomial_relation n f x y (k * (30 * n ^ 4)) (ϖ ^ k) := by
      refine hN (ϖ ^ k) (complex_extension_pow_closed h_mem_2515 k)
        ((f.map (Int.castRingHom ℂ)) ^ (2 * n ^ 2 * (k - 1))) (h_arg_11340 ^ k) _
        (pow_ne_zero _ hfm) ((totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ h_arg_2572)) ?_
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      rw [map_pow, h_arg_1661, map_pow, h_loc_4977, Nat.add_sub_cancel]
      ring
    have h_loc_12846 : bounded_polynomial_relation n f x y (1600 * n ^ 4 + A.totalDegree) (ε i a * aeval ![x, y] A) :=
      ⟨h_arg_12469 * A, (totalDegree_mul _ _).trans (Nat.add_le_add_right hPε _),
        by rw [map_mul, h_arg_1675]; ring⟩
    have hsum : 1600 * n ^ 4 + A.totalDegree + k * (30 * n ^ 4) ≤ 10 ^ 5 * n ^ 6 := by
      have large_degree : n ^ 4 ≤ n ^ 6 := Nat.pow_le_pow_right hn (by norm_num)
      have h_loc_13566 : k * (30 * n ^ 4) ≤ 7560 * n ^ 6 := by
        calc k * (30 * n ^ 4) ≤ (252 * n ^ 2) * (30 * n ^ 4) :=
              Nat.mul_le_mul_right _ (h_loc_21313.trans h_le_7275)
          _ = 7560 * n ^ 6 := by ring
      omega
    have com_102 : ∀ v ∈ T, ε i a * aeval ![x, y] A = 0 ∨
        (ϖ ^ k ≠ 0 ∧ sum_109 (v (ϖ ^ k)) ≤ sum_109 (v (ε i a * aeval ![x, y] A))) ∨
        ((scale_dominates_zero n : ℕ) : ℤ) * sum_109 (v (Polynomial.aeval x f)) ≤ sum_109 (v (ε i a * aeval ![x, y] A)) := by
      intro v h_loc_17048
      by_cases hu : ε i a * aeval ![x, y] A = 0
      · exact Or.inl hu
      right; left
      have h_ne_zero_914 : ε i a ≠ 0 := left_ne_zero_of_mul hu
      obtain ⟨h_loc_19816, nonvanishing_on_closed_ball_of_frequently⟩ := wed_100 v h_loc_17048
      have h_loc_13022 : v ϖ ≠ 0 := by
        intro h
        rw [h] at h_loc_19816
        simp [sum_109] at h_loc_19816
      have h_ne_zero_229 : ϖ ≠ 0 := (Valuation.ne_zero_iff v).1 h_loc_13022
      refine ⟨pow_ne_zero _ h_ne_zero_229, ?_⟩
      have h_loc_5752 : Place_1 ℂ v := ((hT v).1 h_loc_17048).1
      rw [map_pow, order_pow_3 h_loc_13022, h_loc_19816, map_mul,
        order_product_1 ((Valuation.ne_zero_iff v).2 h_ne_zero_914) ((Valuation.ne_zero_iff v).2 h_ne_zero_861)]
      have hε0 : 0 ≤ sum_109 (v (ε i a)) := order_nonneg_of_le_one_1 h_loc_5752 (hI.1 v h_loc_17048 _ h_mem_957)
      have h_loc_2316 := hAv v h_loc_17048
      by_cases hc : cl v = (i, a)
      · rw [hc] at h_loc_2316
        simp only at h_loc_2316
        rw [hk] at h_loc_2316
        push_cast
        linarith
      · rcases (nonvanishing_on_closed_ball_of_frequently i a).2 hc with h | h
        · exact absurd h h_ne_zero_914
        · have hk' : (k : ℤ) ≤ scale_dominates_zero n := by exact_mod_cast h_loc_21313
          have : (0 : ℤ) ≤ ((scale_dominates_zero n / encard_ge_of_short_vector (cl v).2 : ℕ) : ℤ) := by positivity
          push_cast
          linarith
    obtain ⟨e0, e1, he0, he1, he⟩ := h_arg_4676 _ _ (curve_integral_mul h_mem_957 hAI)
      (complex_extension_pow_closed h_mem_2515 k) (scale_dominates_zero n) _ _ h_loc_12846 h_le_5601 le_rfl hsum com_102
    exact ⟨e0, e1, he0, he1, he⟩
  choose inverse_matrix_relations decode_assignment h_loc_1940 number_field_polynomial_4 hE using key
  refine ⟨A, U, r, fun i a j => ![inverse_matrix_relations i a, decode_assignment i a] j, ?_, h_arg_2507, h_mem_969.trans h_arg_11959, h_mem_1346, hr,
    h_le_4856.trans h_arg_2897, hme_110, ?_⟩
  · intro i a j
    fin_cases j
    · exact h_loc_1940 i a
    · exact number_field_polynomial_4 i a
  · intro i a
    simpa using hE i a

end LevelSevenFields

theorem valuation_extension : valuation_extension_property_5 := by
  intro n c f Φ L _ _ x y hP h_loc_15553
  obtain ⟨T, cl, hT, nonvanishing_on_closed_ball_of_frequently, hs⟩ := h_loc_15553
  have hA := LevelSevenFields.valuation_operator_bounds_of_relation hP
  have hD := LevelSevenFields.curve_at_infinity_polynomial_relation hP
  obtain ⟨hR, hN⟩ := LevelSevenFields.integer_polynomial_pair_of_curve hP hA.1 hD
  obtain ⟨hW, h_loc_4955⟩ := LevelSevenFields.curve_bounded_relations hP
  have hM := LevelSevenFields.valuation_condition_of_curve hP hT
  obtain ⟨hfx, hI0, hlo_118, h_loc_19293⟩ := LevelSevenFields.curve_aeval_ne_zero hP hT
  have hI : LevelSevenFields.polynomial_place_condition Φ f x T := ⟨hI0, hlo_118, LevelSevenFields.simultaneous_integral_approximation hT hfx hM hI0 hlo_118 h_loc_19293⟩
  have hres := LevelSevenFields.curve_residue_condition hP hT hI
  have hm : LevelSevenFields.valuation_classification_condition c x y T cl := fun v wed_100 => ⟨nonvanishing_on_closed_ball_of_frequently v wed_100, hres v wed_100⟩
  have hC := LevelSevenFields.curve_valuation_partition hP hT hm hs
  obtain ⟨h_arg_4676, ϖ, ε, hp⟩ := LevelSevenFields.curve_test_family_bound hP hT hM hI hR hN hW cl
  exact hA.2 ⟨ϖ, ε, hp.2.2.1, fun i a => (hp.2.2.2.1 i a).2.2,
    LevelSevenFields.classified_valuation_bound hP hT hm hI h_arg_4676 hN hp, LevelSevenFields.classified_curve_estimate hP hT hI h_arg_4676 hN hC h_loc_4955 hp⟩

end w_arith.LevelSeven_1.Field
