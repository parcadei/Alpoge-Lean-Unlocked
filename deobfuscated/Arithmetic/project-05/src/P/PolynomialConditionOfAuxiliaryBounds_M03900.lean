module
public import P.DifferentialExactness_M42899

@[expose] public section

noncomputable section

open scoped Classical

namespace Corollaries_1.four_term_relation

open NumberField IsDedekindDomain Real Module Polynomial AbcStatement_1 Filter Topology

def subfield_compatibility (k : ℕ) (v : ℤ) : Prop := ∀ p : ℕ, p.Prime → ¬ ((p : ℤ) ^ k ∣ v)

def polynomial_residue_count (f : ℤ[X]) (q : ℕ) : ℕ :=
  ((Finset.range q).filter fun m : ℕ => (q : ℤ) ∣ f.eval (m : ℤ)).card

def local_polynomial_bound (f : ℤ[X]) (k p : ℕ) : ℝ :=
  1 - (polynomial_residue_count f (p ^ k) : ℝ) / ((p : ℝ) ^ k)

def polynomial_arithmetic_weight (f : ℤ[X]) (k z : ℕ) : ℝ :=
  ∏ p ∈ (Finset.range (z + 1)).filter Nat.Prime, local_polynomial_bound f k p

def logarithmic_coefficient_size (f : ℤ[X]) (k : ℕ) : ℝ := ⨅ z : ℕ, polynomial_arithmetic_weight f k z

def polynomial_interval_count (f : ℤ[X]) (k : ℕ) (X h : ℝ) : ℕ :=
  ((Finset.Ioc ⌊X⌋ ⌊X + h⌋).filter fun m : ℤ => subfield_compatibility k (f.eval m)).card

def bounded_lattice_points {n : ℕ} (a b : Fin n → ℤ) : Finset (Fin n → ℤ) :=
  Fintype.piFinset fun i => Finset.Icc (a i) (b i)

def integer_vector_approximation {n : ℕ} (X η : ℝ) (a b : Fin n → ℤ) : Prop :=
  ∀ i, -X ≤ (a i : ℝ) ∧ (b i : ℝ) ≤ X ∧ X ^ η ≤ ((b i - a i + 1 : ℤ) : ℝ)

def residue_box (n q : ℕ) : Finset (Fin n → ℤ) :=
  Fintype.piFinset fun _ => Finset.Ico (0 : ℤ) q

def polynomial_complexity {n : ℕ} (F : MvPolynomial (Fin n) ℤ) (q : ℕ) : ℕ :=
  ((residue_box n q).filter fun x => (q : ℤ) ∣ MvPolynomial.eval x F).card

def local_polynomial_weight {n : ℕ} (F : MvPolynomial (Fin n) ℤ) (k p : ℕ) : ℝ :=
  1 - (polynomial_complexity F (p ^ k) : ℝ) / ((p : ℝ) ^ k) ^ n

def truncated_local_density {n : ℕ} (F : MvPolynomial (Fin n) ℤ) (k z : ℕ) : ℝ :=
  ∏ p ∈ (Finset.range (z + 1)).filter Nat.Prime, local_polynomial_weight F k p

def local_density_product {n : ℕ} (F : MvPolynomial (Fin n) ℤ) (k : ℕ) : ℝ := ⨅ z : ℕ, truncated_local_density F k z

def multivariate_box_count {n : ℕ} (F : MvPolynomial (Fin n) ℤ) (k : ℕ) (a b : Fin n → ℤ) : ℕ :=
  ((bounded_lattice_points a b).filter fun x => subfield_compatibility k (MvPolynomial.eval x F)).card

def polynomial_short_interval_asymptotic : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ k : ℕ, 2 ≤ k → ∀ η > (0 : ℝ), ∀ δ > (0 : ℝ),
    ∃ X₀ : ℝ, ∀ X h : ℝ, X₀ ≤ X → X ^ η ≤ h → h ≤ X →
      |(polynomial_interval_count f k X h : ℝ) - logarithmic_coefficient_size f k * h| ≤ δ * h

def local_density_condition : Prop := differential_exactness_dedekind_property → polynomial_short_interval_asymptotic

def density_product_convergence : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ k : ℕ, 2 ≤ k →
    (0 < logarithmic_coefficient_size f k ↔ ∀ p : ℕ, p.Prime → ∃ m : ℤ, ¬ ((p : ℤ) ^ k ∣ f.eval m))

def number_field_divisor_bound : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ k : ℕ, 2 ≤ k →
    (∀ p : ℕ, p.Prime → ∃ m : ℤ, ¬ ((p : ℤ) ^ k ∣ f.eval m)) → {m : ℤ | subfield_compatibility k (f.eval m)}.Infinite

def dedekind_integrality_condition_29 : Prop := differential_exactness_dedekind_property → number_field_divisor_bound

def squarefree_count_short_interval_asymptotic : Prop :=
  ∀ η > (0 : ℝ), η ≤ 1 → ∀ δ > (0 : ℝ), ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X →
    |(((Finset.Ioc ⌊X⌋ ⌊X + X ^ η⌋).filter fun m : ℤ => Squarefree m).card : ℝ) - 6 / π ^ 2 * X ^ η|
      ≤ δ * X ^ η

def number_ring_arithmetic_bound : Prop := differential_exactness_dedekind_property → squarefree_count_short_interval_asymptotic

def ideal_factorization_condition_36 : Prop :=
  ∀ η > (0 : ℝ), ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → ∃ m : ℤ, X < m ∧ (m : ℝ) ≤ X + X ^ η ∧ Squarefree m

def dedekind_degree_condition_1 : Prop := differential_exactness_dedekind_property → ideal_factorization_condition_36

def arithmetic_counting_estimate : Prop :=
  ∀ (n : ℕ) (F : MvPolynomial (Fin n) ℤ), Squarefree (MvPolynomial.map (Int.castRingHom ℚ) F) →
    ∀ k : ℕ, 2 ≤ k → ∀ η > (0 : ℝ), ∀ δ > (0 : ℝ), ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → ∀ a b : Fin n → ℤ,
      integer_vector_approximation X η a b →
        |(multivariate_box_count F k a b : ℝ) - local_density_product F k * (bounded_lattice_points a b).card| ≤ δ * (bounded_lattice_points a b).card

def dedekind_height_condition_29 : Prop := differential_exactness_dedekind_prime_condition → arithmetic_counting_estimate

def large_prime_square_tail_condition {n : ℕ} (F : MvPolynomial (Fin n) ℤ) (η : ℝ) : Prop :=
  ∀ δ > (0 : ℝ), ∃ z : ℕ, ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → ∀ a b : Fin n → ℤ, integer_vector_approximation X η a b →
    (((bounded_lattice_points a b).filter fun x =>
        ∃ p : ℕ, p.Prime ∧ z < p ∧ (p : ℤ) ^ 2 ∣ MvPolynomial.eval x F).card : ℝ)
      ≤ δ * (bounded_lattice_points a b).card

def polynomial_density_condition_2 (f : ℤ[X]) (η : ℝ) : Prop :=
  ∀ δ > (0 : ℝ), ∃ z : ℕ, ∃ X₀ : ℝ, ∀ X h : ℝ, X₀ ≤ X → X ^ η ≤ h → h ≤ X →
    (((Finset.Ioc ⌊X⌋ ⌊X + h⌋).filter fun m : ℤ =>
        ∃ p : ℕ, p.Prime ∧ z < p ∧ (p : ℤ) ^ 2 ∣ f.eval m).card : ℝ) ≤ δ * h

def prime_power_product_up_to (k z : ℕ) : ℕ := ∏ p ∈ (Finset.range (z + 1)).filter Nat.Prime, p ^ k

def number_ring_arithmetic_condition_2 : Prop :=
  ∀ (n Q : ℕ), 0 < Q → ∀ P : (Fin n → ℤ) → Prop,
    (∀ x y : Fin n → ℤ, (∀ i, (Q : ℤ) ∣ x i - y i) → (P x ↔ P y)) →
      ∀ δ > (0 : ℝ), ∃ L : ℤ, ∀ a b : Fin n → ℤ, (∀ i, L ≤ b i - a i + 1) →
        |(((bounded_lattice_points a b).filter P).card : ℝ)
            - (((residue_box n Q).filter P).card : ℝ) / (Q : ℝ) ^ n * (bounded_lattice_points a b).card|
          ≤ δ * (bounded_lattice_points a b).card

def prime_ideal_count_condition : Prop :=
  ∀ (n : ℕ) (F : MvPolynomial (Fin n) ℤ) (k z : ℕ),
    (((residue_box n (prime_power_product_up_to k z)).filter fun x =>
        ∀ p : ℕ, p.Prime → p ≤ z → ¬ ((p : ℤ) ^ k ∣ MvPolynomial.eval x F)).card : ℝ)
      / (prime_power_product_up_to k z : ℝ) ^ n = truncated_local_density F k z

def dedekind_ideal_condition_12 : Prop :=
  ∀ (n : ℕ) (F : MvPolynomial (Fin n) ℤ) (k : ℕ),
    Tendsto (fun z => truncated_local_density F k z) atTop (𝓝 (local_density_product F k))

def local_divisibility_condition : Prop :=
  ∀ (f : ℤ[X]) (k : ℕ), Tendsto (fun z => polynomial_arithmetic_weight f k z) atTop (𝓝 (logarithmic_coefficient_size f k))

def power_free_sieve_condition : Prop :=
  ∀ (n : ℕ) (F : MvPolynomial (Fin n) ℤ) (k : ℕ), 2 ≤ k → ∀ η > (0 : ℝ), large_prime_square_tail_condition F η →
    ∀ δ > (0 : ℝ), ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → ∀ a b : Fin n → ℤ, integer_vector_approximation X η a b →
      |(multivariate_box_count F k a b : ℝ) - local_density_product F k * (bounded_lattice_points a b).card| ≤ δ * (bounded_lattice_points a b).card

def number_ring_arithmetic_condition : Prop :=
  number_ring_arithmetic_condition_2 → prime_ideal_count_condition → dedekind_ideal_condition_12 → power_free_sieve_condition

def density_tail_bound : Prop :=
  ∀ (f : ℤ[X]) (k : ℕ), 2 ≤ k → ∀ η > (0 : ℝ), polynomial_density_condition_2 f η →
    ∀ δ > (0 : ℝ), ∃ X₀ : ℝ, ∀ X h : ℝ, X₀ ≤ X → X ^ η ≤ h → h ≤ X →
      |(polynomial_interval_count f k X h : ℝ) - logarithmic_coefficient_size f k * h| ≤ δ * h

def number_ring_height_condition : Prop :=
  number_ring_arithmetic_condition_2 → prime_ideal_count_condition → local_divisibility_condition → density_tail_bound

def power_free_density_condition : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable →
    ∃ (u v : ℤ[X]) (D : ℤ), D ≠ 0 ∧ u * f + v * derivative f = Polynomial.C D

def number_field_ideal_condition_4 : Prop :=
  ∀ (f u v : ℤ[X]) (D : ℤ) (p k : ℕ), p.Prime → 1 ≤ k → u * f + v * derivative f = Polynomial.C D →
    ¬ ((p : ℤ) ∣ D) → polynomial_residue_count f (p ^ k) ≤ f.natDegree

def ideal_height_condition_3 : Prop :=
  ∀ (f u v : ℤ[X]) (D : ℤ), u * f + v * derivative f = Polynomial.C D → ∀ (A : ℤ) (H z : ℕ), 1 ≤ z →
    (((Finset.Ioc A (A + H)).filter fun m : ℤ => ∃ p : ℕ, p.Prime ∧ z < p ∧ (p : ℝ) ≤ (H : ℝ) / z ∧
        ¬ ((p : ℤ) ∣ D) ∧ (p : ℤ) ^ 2 ∣ f.eval m).card : ℝ) ≤ 2 * f.natDegree * H / z

def uniform_prime_estimate : Prop := number_field_ideal_condition_4 → ideal_height_condition_3

def card_bound_of_progression_intersections : Prop :=
  ∀ (S : Finset ℤ) (A : ℤ) (H l J j : ℕ), 0 < J → S ⊆ Finset.Ioc A (A + H) →
    (∀ m : ℤ, A - (J : ℤ) * l < m → m ≤ A + H →
      ((Finset.range J).filter fun i => m + (i : ℤ) * l ∈ S).card ≤ j) →
        (S.card : ℝ) * J ≤ j * ((H : ℝ) + J * l)

def global_divisibility_condition : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∃ l : ℕ, 0 < l ∧ ∀ J : ℕ,
    ((∏ i ∈ Finset.range J, f.comp (Polynomial.X + Polynomial.C ((i : ℤ) * l))).map
      (Int.castRingHom ℚ)).Separable

def ideal_norm_bound_11 : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ η > (0 : ℝ), ∃ j₀ : ℕ, ∃ l : ℕ, 0 < l ∧
    ∀ J : ℕ, ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → ∀ m : ℤ, X / 2 ≤ m → (m : ℝ) ≤ 2 * X →
      ((Finset.range J).filter fun i => ∃ p : ℕ, p.Prime ∧ X ^ (η / 2) < p ∧
        (p : ℤ) ^ 2 ∣ f.eval (m + (i : ℤ) * l)).card ≤ j₀

def dedekind_polynomial_condition_9 : Prop := global_divisibility_condition → differential_exactness_dedekind_property → ideal_norm_bound_11

def arithmetic_density_condition : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ η > (0 : ℝ), polynomial_density_condition_2 f η

def dedekind_extension_condition_75 : Prop :=
  power_free_density_condition → ideal_height_condition_3 → card_bound_of_progression_intersections → ideal_norm_bound_11 → arithmetic_density_condition

def number_ring_prime_condition_1 : Prop :=
  power_free_density_condition → number_field_ideal_condition_4 → local_divisibility_condition → density_product_convergence

def auxiliary_dedekind_bound_condition : Prop := logarithmic_coefficient_size Polynomial.X 2 = 6 / π ^ 2

def number_field_sieve_condition : Prop := ∀ v : ℤ, subfield_compatibility 2 v ↔ Squarefree v

def dedekind_valuation_condition_5 : Prop :=
  polynomial_short_interval_asymptotic → density_product_convergence → number_field_divisor_bound

def dedekind_coefficient_condition_1 : Prop :=
  polynomial_short_interval_asymptotic → auxiliary_dedekind_bound_condition → number_field_sieve_condition → squarefree_count_short_interval_asymptotic

def dedekind_norm_condition_35 : Prop :=
  squarefree_count_short_interval_asymptotic → ideal_factorization_condition_36

def dedekind_discriminant_condition_2 : Prop :=
  ∀ (n : ℕ) (R : MvPolynomial (Fin n) ℤ), ∃ c : ℝ, ∀ p : ℕ, p.Prime → (∃ s, ¬ ((p : ℤ) ∣ R.coeff s)) →
    ∀ a b : Fin n → ℤ, (∀ i, (p : ℤ) ≤ b i - a i + 1) →
      (((bounded_lattice_points a b).filter fun x => (p : ℤ) ∣ MvPolynomial.eval x R).card : ℝ)
        ≤ c * (bounded_lattice_points a b).card / p

def polynomial_zero_count_in_integer_box : Prop :=
  ∀ (n : ℕ) (R : MvPolynomial (Fin n) ℤ), R ≠ 0 → ∃ c : ℝ, ∀ L : ℤ, 0 < L → ∀ a b : Fin n → ℤ,
    (∀ i, L ≤ b i - a i + 1) →
      (((bounded_lattice_points a b).filter fun x => MvPolynomial.eval x R = 0).card : ℝ) ≤ c * (bounded_lattice_points a b).card / L

def integral_polynomial_system_condition {n s : ℕ} (G : Fin s → MvPolynomial (Fin n) ℤ) : Prop :=
  ∀ d : MvPolynomial (Fin n) ℚ, (∀ i, d ∣ MvPolynomial.map (Int.castRingHom ℚ) (G i)) → IsUnit d

def bounded_extension_condition (n : ℕ) : Prop :=
  ∀ (s : ℕ) (G : Fin s → MvPolynomial (Fin n) ℤ), integral_polynomial_system_condition G → ∀ η > (0 : ℝ), ∃ c : ℝ,
    ∀ z : ℕ, 1 ≤ z → ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → ∀ a b : Fin n → ℤ, integer_vector_approximation X η a b →
      (((bounded_lattice_points a b).filter fun x =>
          ∃ p : ℕ, p.Prime ∧ z < p ∧ ∀ i, (p : ℤ) ∣ MvPolynomial.eval x (G i)).card : ℝ)
        ≤ c * (bounded_lattice_points a b).card / z

def bounded_extension_all_indices : Prop := ∀ n, bounded_extension_condition n

def dedekind_factorization_condition : Prop := bounded_extension_condition 0

def dedekind_local_condition_21 : Prop :=
  ∀ (n s : ℕ) (G : Fin s → MvPolynomial (Fin (n + 1)) ℤ), integral_polynomial_system_condition G →
    ∃ (u : Fin s → MvPolynomial (Fin (n + 1)) ℤ) (R : MvPolynomial (Fin n) ℤ), R ≠ 0 ∧
      ∑ i, u i * G i = MvPolynomial.rename Fin.succ R

def dedekind_global_condition_11 : Prop :=
  ∀ (n s : ℕ) (G : Fin s → MvPolynomial (Fin (n + 1)) ℤ), integral_polynomial_system_condition G →
    ∀ d : MvPolynomial (Fin n) ℚ,
      (∀ i j, d ∣ MvPolynomial.map (Int.castRingHom ℚ) ((MvPolynomial.finSuccEquiv ℤ n (G i)).coeff j)) →
        IsUnit d

def prime_power_divisibility_condition : Prop := ∀ n, bounded_extension_condition n → bounded_extension_condition (n + 1)

def number_ring_local_condition : Prop :=
  dedekind_discriminant_condition_2 → polynomial_zero_count_in_integer_box → dedekind_local_condition_21 → dedekind_global_condition_11 → prime_power_divisibility_condition

def dedekind_uniformity : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (f : ℤ[X]) (α : K), f ≠ 0 → aeval α f = 0 →
    ht α ≤ log (∑ i ∈ Finset.range (f.natDegree + 1), |(f.coeff i : ℝ)|)

def ideal_support_condition : Prop :=
  ∀ r : ℕ, ∃ c : ℝ, ∀ (K : Type) [Field K] [NumberField K] (f : ℤ[X]) (α : K), f ≠ 0 → f.natDegree ≤ r →
    aeval α f = 0 → IntermediateField.adjoin ℚ {α} = ⊤ →
      log |(discr K : ℝ)| ≤ c * (1 + log (∑ i ∈ Finset.range (f.natDegree + 1), |(f.coeff i : ℝ)|))

def ramification_bound_condition_2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (f u v φ : ℤ[X]) (D : ℤ) (α : K) (m : ℤ) (p : ℕ), p.Prime →
    u * f + v * derivative f = Polynomial.C D → ¬ ((p : ℤ) ∣ D) → φ ∣ f →
      Irreducible (φ.map (Int.castRingHom ℚ)) → aeval α φ = 0 → (p : ℤ) ∣ φ.eval m → (p : ℤ) ^ 2 ∣ f.eval m →
        ∃ w : HeightOneSpectrum (𝓞 K),
          w.valuation K (p : K) < 1 ∧ w.valuation K (α - m) ≤ w.valuation K (p : K) ^ 2

def residue_degree_condition_5 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (x : K) (J : ℕ), (∀ i : ℕ, i < J → x ≠ (i : K)) →
    ∀ (I : Finset ℕ) (w : ℕ → HeightOneSpectrum (𝓞 K)) (y : ℕ → K), I ⊆ Finset.range J →
      (∀ i ∈ I, (w i).valuation K (y i) < 1 ∧ (w i).valuation K (x - i) ≤ (w i).valuation K (y i) ^ 2) →
        projective_height_1 (∏ i ∈ Finset.range J, (Polynomial.X - Polynomial.C (i : ℚ))) x
          ≤ ((J : ℝ) + 1) * ht x + J * log (2 * J)
            - (∑ i ∈ I, log (Ideal.absNorm (w i).asIdeal)) / finrank ℚ K

def exceptional_prime_condition : Prop :=
  ∀ (r : ℕ) (a η : ℝ), 0 < η → ∃ j₀ : ℕ, ∀ J : ℕ, ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X →
    ∀ (f u v : ℤ[X]) (D : ℤ), 1 ≤ f.natDegree → f.natDegree ≤ r → (∀ i, |(f.coeff i : ℝ)| ≤ X ^ a) →
      u * f + v * derivative f = Polynomial.C D → D ≠ 0 → ∀ m : ℤ, |(m : ℝ)| ≤ 2 * X →
        (∀ i : ℕ, i < J → f.eval (m + i) ≠ 0) →
          ((Finset.range J).filter fun i => ∃ p : ℕ, p.Prime ∧ X ^ (η / 2) < p ∧ ¬ ((p : ℤ) ∣ D) ∧
            (p : ℤ) ^ 2 ∣ f.eval (m + i)).card ≤ j₀

def dedekind_reduction_condition_2 : Prop :=
  differential_exactness_dedekind_prime_condition → dedekind_uniformity → ideal_support_condition → ramification_bound_condition_2 → residue_degree_condition_5 → exceptional_prime_condition

def field_discriminant_condition : Prop :=
  ∀ (r : ℕ) (a η : ℝ), 0 < η → ∀ δ > (0 : ℝ), ∃ z : ℕ, ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X →
    ∀ (f u v : ℤ[X]) (D : ℤ), f.natDegree ≤ r → (∀ i, |(f.coeff i : ℝ)| ≤ X ^ a) →
      u * f + v * derivative f = Polynomial.C D → D ≠ 0 → ∀ A B : ℤ, -X ≤ (A : ℝ) → (B : ℝ) ≤ X →
        X ^ η ≤ ((B - A + 1 : ℤ) : ℝ) →
          (((Finset.Icc A B).filter fun m : ℤ => ∃ p : ℕ, p.Prime ∧ z < p ∧ ¬ ((p : ℤ) ∣ D) ∧
            (p : ℤ) ^ 2 ∣ f.eval m).card : ℝ) ≤ δ * ((B - A + 1 : ℤ) : ℝ)

def dedekind_uniformity_condition_1 : Prop := ideal_height_condition_3 → card_bound_of_progression_intersections → exceptional_prime_condition → field_discriminant_condition

def integral_element_condition_5 : Prop :=
  ∀ (n : ℕ) (F : MvPolynomial (Fin (n + 1)) ℤ), Squarefree (MvPolynomial.map (Int.castRingHom ℚ) F) →
    ∃ (u v : Polynomial (MvPolynomial (Fin n) ℤ)) (D : MvPolynomial (Fin n) ℤ), D ≠ 0 ∧
      u * MvPolynomial.finSuccEquiv ℤ n F + v * derivative (MvPolynomial.finSuccEquiv ℤ n F) = Polynomial.C D

def arithmetic_height_condition : Prop :=
  ∀ (n : ℕ) (F : MvPolynomial (Fin (n + 1)) ℤ), Squarefree (MvPolynomial.map (Int.castRingHom ℚ) F) →
    (MvPolynomial.finSuccEquiv ℤ n F).IsPrimitive → ∀ η > (0 : ℝ), large_prime_square_tail_condition F η

def dedekind_auxiliary_condition : Prop := integral_element_condition_5 → field_discriminant_condition → bounded_extension_all_indices → polynomial_zero_count_in_integer_box → arithmetic_height_condition

def finite_place_condition_14 : Prop :=
  ∀ n : ℕ, (∀ G : MvPolynomial (Fin n) ℤ, Squarefree (MvPolynomial.map (Int.castRingHom ℚ) G) →
      ∀ η > (0 : ℝ), large_prime_square_tail_condition G η) →
    ∀ F : MvPolynomial (Fin (n + 1)) ℤ, Squarefree (MvPolynomial.map (Int.castRingHom ℚ) F) →
      ∀ η > (0 : ℝ), large_prime_square_tail_condition F η

def dedekind_field_hypothesis_2 : Prop := arithmetic_height_condition → bounded_extension_all_indices → finite_place_condition_14

def uniform_ideal_bound_3 : Prop :=
  ∀ F : MvPolynomial (Fin 0) ℤ, Squarefree (MvPolynomial.map (Int.castRingHom ℚ) F) →
    ∀ η > (0 : ℝ), large_prime_square_tail_condition F η

def effective_number_field_bound_1 : Prop :=
  ∀ (n : ℕ) (F : MvPolynomial (Fin n) ℤ), Squarefree (MvPolynomial.map (Int.castRingHom ℚ) F) →
    ∀ η > (0 : ℝ), large_prime_square_tail_condition F η

theorem dedekind_condition_of_joint_conditions (h₀ : dedekind_factorization_condition) (hs : prime_power_divisibility_condition) : bounded_extension_all_indices := by
  intro n
  induction n with
  | zero => exact h₀
  | succ n ih => exact hs n ih

theorem polynomial_condition_of_auxiliary_bounds_1 (h₀ : uniform_ideal_bound_3) (hs : finite_place_condition_14) : effective_number_field_bound_1 := by
  intro n
  induction n with
  | zero => exact h₀
  | succ n ih => exact hs n ih

theorem dedekind_field_condition_of_integral_bound (hs : density_tail_bound) (ht : arithmetic_density_condition) :
    polynomial_short_interval_asymptotic :=
  fun f hf k hk η hη => hs f k hk η hη (ht f hf η hη)

theorem polynomial_criterion_of_combined_conditions (hs : power_free_sieve_condition) (ht : effective_number_field_bound_1) : arithmetic_counting_estimate :=
  fun n F hF k hk η hη => hs n F k hk η hη (ht n F hF η hη)

theorem dedekind_bound_of_prime_and_polynomial_bounds (hS : density_tail_bound) (hB : power_free_density_condition)
    (hM : ideal_height_condition_3) (hD : card_bound_of_progression_intersections) (hP : global_divisibility_condition) (hT : dedekind_extension_condition_75)
    (hL : dedekind_polynomial_condition_9) : local_density_condition :=
  fun hR => dedekind_field_condition_of_integral_bound hS (hT hB hM hD (hL hP hR))

theorem dedekind_reduction_of_interpolation (hS : power_free_sieve_condition) (hM : ideal_height_condition_3) (hD : card_bound_of_progression_intersections)
    (hH : dedekind_uniformity) (hC : ideal_support_condition) (hQ : ramification_bound_condition_2) (hU : residue_degree_condition_5)
    (hL : dedekind_reduction_condition_2) (hF : dedekind_uniformity_condition_1) (hB : integral_element_condition_5) (hE : bounded_extension_all_indices) (int_109 : polynomial_zero_count_in_integer_box)
    (hP : dedekind_auxiliary_condition) (h₀ : uniform_ideal_bound_3) (hI : dedekind_field_hypothesis_2) : dedekind_height_condition_29 :=
  fun hR => polynomial_criterion_of_combined_conditions hS
    (polynomial_condition_of_auxiliary_bounds_1 h₀ (hI (hP hB (hF hM hD (hL hR hH hC hQ hU)) hE int_109) hE))

theorem dedekind_bound_of_prime_condition (hK : local_density_condition) (hI : dedekind_valuation_condition_5)
    (hP : density_product_convergence) : dedekind_integrality_condition_29 :=
  fun hR => hI (hK hR) hP

theorem number_ring_arithmetic_bound_of_polynomial_bounds (hK : local_density_condition) (hF : dedekind_coefficient_condition_1)
    (hV : auxiliary_dedekind_bound_condition) (hT : number_field_sieve_condition) : number_ring_arithmetic_bound :=
  fun hR => hF (hK hR) hV hT

theorem dedekind_estimate_of_number_ring_bound (hS : number_ring_arithmetic_bound)
    (hF : dedekind_norm_condition_35) : dedekind_degree_condition_1 :=
  fun hR => hF (hS hR)

end Corollaries_1.four_term_relation
