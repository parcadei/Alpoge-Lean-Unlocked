module
public import P.FinitePrimeHeight_M17654
public import P.CoordinateMinor_M82343
public import P.InvariantSiegelFamily_M34407
public import P.PolynomialSizeBounds_M51912
public import P.Sized_M66245

@[expose] public section

noncomputable section

namespace Corollaries_1

namespace has_equivariant_lift

open NumberField Height IsDedekindDomain Real Module MvPolynomial AbcStatement_1 dedekind_domain_field_condition_2 w_arith.V.EffectiveForm_1

def arithmetic_rank_bound (E m : ℕ) : ℕ := (2 ^ (E + 1) + 1) ^ ((m + 1) ^ E)

def derivation_order_bound (E m : ℕ) : ℕ := E * arithmetic_rank_bound E m ^ (E + 1)

def bounded_field_values {F σ : Type} [Field F] (E : ℕ) (y : σ → F) : Set F :=
  {c | ∃ q : Polynomial (MvPolynomial σ ℤ), height_polynomial_bound E q ∧
    q.map (aeval y).toRingHom ≠ 0 ∧ (q.map (aeval y).toRingHom).eval c = 0}

def previous_coordinates {F : Type} {k n : ℕ} (p : Fin k → Fin n → F) (j : Fin k) :
    {l : Fin k × Fin n // l.1 < j} → F :=
  fun l => p l.1.1 l.1.2

def arithmetic_size_bound_4 (n d : ℕ) (H : ℝ) : ℝ :=
  ((d : ℝ) ^ 2 * (2 ^ (d + 2) * exp (d * H)) ^ (d + 1)) ^ n

def mixed_iterated_derivation {K : Type} [CommRing K] {r : ℕ} (d : Fin r → Derivation ℤ K K) (α : Fin r → ℕ)
    (y : K) : K :=
  (List.finRange r).foldr (fun a z => (⇑(d a))^[α a] z) y

def iterated_log_derivative {K : Type} [Field K] {r : ℕ} (d : Fin r → Derivation ℤ K K) (y : K) :
    List (Fin r) → K
  | [] => y
  | s :: w => d s (iterated_log_derivative d y w) / iterated_log_derivative d y w

def coordinate_growth_bound_1 (a : ℕ) : ℕ := a * a + a

def arithmetic_size_bound (n b : ℕ) : ℕ := (n + 1).factorial * 2 ^ (n * b + n + 1)

def derivation_growth_condition (G : ℕ → ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (n κ : ℕ) (V : ℝ)
    (Adj_101 : Finset (HeightOneSpectrum (𝓞 F))), 1 ≤ n → 1 ≤ V → prime_weight Adj_101 ≤ κ * V →
      bounded_vector_set (bounded_local_vectors (n := n) Adj_101 V κ)
        (G (n + κ + finrank ℚ F + (discr F).natAbs))

def ideal_extension_condition_2 : Prop := ∀ G : ℕ → ℕ, derivation_growth_condition G → bounded_local_vectors_of_prime_weight

def ideal_contraction_condition_2 : Prop :=
  ∀ G G' : ℕ → ℕ, theta_locus_at 4 G G' → uniform_arithmetic_bounds_1 G (faltings_coset_bound G) → Pol_100.EquivariantRadialContraction G → Field.independent_specialization →
    Field.coordinate_condition_of_specialization → Field.uniform_polynomial_condition → derivation_growth_condition G'

def coordinate_family_condition_4 : Prop :=
  ∀ (F σ : Type) [Field F] [Fintype σ] (E : ℕ) (y : σ → F),
    (bounded_field_values E y).Finite ∧ (bounded_field_values E y).ncard ≤ derivation_order_bound E (Fintype.card σ)

def coordinate_growth_condition_1 : Prop :=
  ∀ (F : Type) [Field F] (n k E : ℕ) (T : Set (Fin n → F)), 1 ≤ n →
    ¬ bounded_vector_set T (derivation_order_bound E (k * n) ^ n) →
    ∃ p : Fin k → Fin n → F, (∀ j, p j ∈ T) ∧ ∀ (j : Fin k) (c : Fin n → F), c ≠ 0 →
      (∀ i, c i ∈ bounded_field_values E (previous_coordinates p j)) → ∑ i, c i * p j i ≠ 0

def ideal_norm_condition_25 : Prop := coordinate_family_condition_4 → coordinate_growth_condition_1

def ideal_factorization_condition_6 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (H : ℝ),
    {t : Fin n → F | tuple_height_1 t ≤ H}.Finite ∧
      (({t : Fin n → F | tuple_height_1 t ≤ H}.ncard : ℕ) : ℝ) ≤ arithmetic_size_bound_4 n (finrank ℚ F) H

def ideal_degree_condition_11 : Prop :=
  ∀ (K : Type) [Field K] (r n : ℕ) (d : Fin r → Derivation ℤ K K),
    (∀ a b y, d a (d b y) = d b (d a y)) →
    ∀ u : Fin n → K, (∀ c : Fin n → K, (∀ i a, d a (c i) = 0) → ∑ i, c i * u i = 0 → c = 0) →
      ∃ α : Fin n → Fin r → ℕ, (∀ l, ∑ a, α l a ≤ (l : ℕ)) ∧
        (Matrix.of fun l i => mixed_iterated_derivation d (α l) (u i)).det ≠ 0

def ideal_height_condition_12 : Prop :=
  ∀ (K : Type) [Field K] (r : ℕ) (d : Fin r → Derivation ℤ K K),
    (∀ a b y, d a (d b y) = d b (d a y)) → ∀ (α : Fin r → ℕ) (y : K),
      ∃ P : MvPolynomial (List (Fin r)) ℤ, Bounded_1 (coordinate_growth_bound_1 (∑ a, α a)) P ∧
        (∀ w ∈ P.vars, 1 ≤ w.length ∧ w.length ≤ ∑ a, α a) ∧
          mixed_iterated_derivation d α y = y * aeval (iterated_log_derivative d y) P

def ideal_comparison_condition : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (N : ℕ) (y : Fin N → F)
    (Adj_101 : Finset (HeightOneSpectrum (𝓞 F))) (L : Finset (Fin N)), (∀ l, y l ≠ 0) →
    (∀ l ∉ L, integral_outside_places Adj_101 (y l)) →
      coordinate_height_1 y ≤ prime_weight Adj_101 + 2 * ∑ l ∈ L, logHeight₁ (y l) / finrank ℚ F

def dedekind_coordinate_condition_1 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (n b : ℕ) (κ : Type) [Fintype κ]
    (P : Fin n → Fin n → MvPolynomial κ ℤ), (∀ l i, Bounded_1 b (P l i)) →
    ∀ (z : κ → F) (t : Fin n → F), (Matrix.of fun l i => aeval z (P l i)).det ≠ 0 →
      (∀ l, ∑ i, aeval z (P l i) * t i = if (l : ℕ) = 0 then 1 else 0) →
        tuple_height_1 t ≤ arithmetic_size_bound n b * (∑ c, logHeight₁ (z c) / finrank ℚ F + 1)

end has_equivariant_lift

end Corollaries_1
