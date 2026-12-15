module
public import P.DifferentialExactness_M42899

@[expose] public section

noncomputable section

namespace Corollaries_1

open NumberField IsDedekindDomain Real Module MvPolynomial AbcStatement_1

def pair_determinant {K : Type} [Field K] (x y : Fin 2 → K) : K := x 0 * y 1 - x 1 * y 0

structure ProjectiveLineMap (F : Type) [Field F] (d : ℕ) where
  form : Fin 2 → MvPolynomial (Fin 2) F
  homogeneous : ∀ e, (form e).IsHomogeneous d
  polynomial_system_1 : ∀ x : Fin 2 → AlgebraicClosure F, (∀ e, aeval x (form e) = 0) → x = 0

namespace ProjectiveLineMap

variable {F : Type} [Field F] {d : ℕ} (f : ProjectiveLineMap F d)

def apply (x : Fin 2 → F) : Fin 2 → F := fun e => eval x (f.form e)

def algebraic_pair_transform (x : Fin 2 → AlgebraicClosure F) : Fin 2 → AlgebraicClosure F :=
  fun e => aeval x (f.form e)

def theta_bound_of_reduced_periods (α : Fin 2 → F) (n : ℕ) : Fin 2 → F := f.apply^[n] α

def exists_zero_pair_determinant (α : Fin 2 → F) : Prop :=
  ∃ i j : ℕ, i < j ∧ pair_determinant (f.theta_bound_of_reduced_periods α i) (f.theta_bound_of_reduced_periods α j) = 0

def height_parameter_condition_1 (β : F) : Prop :=
  ∃ γ : Fin 2 → AlgebraicClosure F, γ ≠ 0 ∧
    (f.algebraic_pair_transform^[2] γ) 0 = algebraMap F _ β * (f.algebraic_pair_transform^[2] γ) 1 ∧ γ 0 ≠ algebraMap F _ β * γ 1

def iterate_forms (φ : ProjectiveLineMap F d) : ℕ → Fin 2 → MvPolynomial (Fin 2) F
  | 0 => X
  | i + 1 => fun e => bind₁ (iterate_forms φ i) (φ.form e)

def binary_auxiliary_polynomial_1 (β : F) (i : ℕ) : MvPolynomial (Fin 2) F :=
  f.iterate_forms i 0 - MvPolynomial.C β * f.iterate_forms i 1

def conjugate_pair_condition (β : F) (i : ℕ) (γ : Fin 2 → AlgebraicClosure F) : Prop :=
  aeval γ (f.binary_auxiliary_polynomial_1 β i) = 0 ∧ ∃ k, aeval γ (pderiv k (f.binary_auxiliary_polynomial_1 β i)) ≠ 0

def is_admissible_element (β : F) : Prop :=
  {P : Projectivization (AlgebraicClosure F) (Fin 2 → AlgebraicClosure F) |
    ∃ i, f.conjugate_pair_condition β i P.rep}.Infinite

variable [NumberField F]

def ideal_relation_condition (v : HeightOneSpectrum (𝓞 F)) (β : F) (x : Fin 2 → F) : Prop :=
  v.valuation F (x 0 - β * x 1) < v.valuation F (x 1)

def is_maximal_valuation_ratio_error (v : HeightOneSpectrum (𝓞 F)) (β : F) (x : Fin 2 → F) : Prop :=
  ideal_relation_condition v β x ∧ ∀ y : F, v.valuation F y < 1 → v.valuation F y ≤ v.valuation F (x 0 / x 1 - β)

def local_pair_congruence (α : Fin 2 → F) (β : F) (n : ℕ) (v : HeightOneSpectrum (𝓞 F)) : Prop :=
  ideal_relation_condition v β (f.theta_bound_of_reduced_periods α n) ∧
    ∀ m < n, (f.theta_bound_of_reduced_periods α m) 0 ≠ β * (f.theta_bound_of_reduced_periods α m) 1 → ¬ ideal_relation_condition v β (f.theta_bound_of_reduced_periods α m)

end ProjectiveLineMap

def field_prime_bound (F : Type) [Field F] [NumberField F] : Prop :=
  ∀ (d : ℕ) (f : ProjectiveLineMap F d) (α : Fin 2 → F) (β : F), 2 ≤ d → α ≠ 0 → ¬ f.exists_zero_pair_determinant α →
    f.height_parameter_condition_1 β → ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ v, f.local_pair_congruence α β n v

def number_field_arithmetic_condition_4 (F : Type) [Field F] [NumberField F] : Prop :=
  ∀ (d : ℕ) (f : ProjectiveLineMap F d) (α : Fin 2 → F) (β : F), 2 ≤ d → α ≠ 0 → ¬ f.exists_zero_pair_determinant α →
    f.is_admissible_element β → ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ v,
      f.local_pair_congruence α β n v ∧ ProjectiveLineMap.is_maximal_valuation_ratio_error v β (f.theta_bound_of_reduced_periods α n)

def uniform_field_prime_bound : Prop :=
  ∀ (f : Polynomial ℤ) (α : ℤ), 2 ≤ f.natDegree →
    (∀ c : ℤ, f ≠ Polynomial.C c * Polynomial.X ^ f.natDegree) →
    (Set.range fun n : ℕ => (fun t => f.eval t)^[n] α).Infinite →
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ p : ℕ, p.Prime ∧ (p : ℤ) ∣ (fun t => f.eval t)^[n] α ∧
      ∀ m < n, (fun t => f.eval t)^[m] α ≠ 0 → ¬ (p : ℤ) ∣ (fun t => f.eval t)^[m] α

def dedekind_local_condition_4 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], separable_polynomial_estimate_condition F → field_prime_bound F

def number_field_prime_condition_21 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], separable_polynomial_estimate_condition F → number_field_arithmetic_condition_4 F

def number_field_arithmetic_condition : Prop := separable_polynomial_estimate_condition ℚ → uniform_field_prime_bound

namespace ProjectiveLineMap

variable {F : Type} [Field F] {d : ℕ} (f : ProjectiveLineMap F d)

def exists_nonzero_integer_specialization (G : MvPolynomial (Fin 2) F) : Polynomial F := aeval ![Polynomial.X, 1] G

def hypersurface_of_finite_trdeg (x : Fin 2 → F) : F := x 0 / x 1

def root_multiplicity_condition (β : F) (i : ℕ) (g : Polynomial F) : Prop :=
  g.Monic ∧ g.Separable ∧ g ∣ exists_nonzero_integer_specialization (f.binary_auxiliary_polynomial_1 β i) ∧
    (∀ s < i, IsCoprime g (exists_nonzero_integer_specialization (f.binary_auxiliary_polynomial_1 β s))) ∧
    ∀ k : ℕ, (f.apply^[k] ![β, 1]) 1 ≠ 0 → g.eval (hypersurface_of_finite_trdeg (f.apply^[k] ![β, 1])) ≠ 0

variable [NumberField F]

def pair_height (x : Fin 2 → F) : ℝ := Height.logHeight x / finrank ℚ F

def local_coordinate_relation (v : HeightOneSpectrum (𝓞 F)) (x y : Fin 2 → F) : Prop :=
  v.valuation F (pair_determinant x y) <
    max (v.valuation F (x 0)) (v.valuation F (x 1)) *
      max (v.valuation F (y 0)) (v.valuation F (y 1))

def polynomial_complexity (g : Polynomial F) (x : F) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : v.valuation F x ≤ 1 ∧ v.valuation F (g.eval x) < 1),
    log (Ideal.absNorm v.asIdeal)) / finrank ℚ F

def polynomial_value_height (g : Polynomial F) (x : F) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : v.valuation F x ≤ 1 ∧ v.valuation F (g.eval x) < 1 ∧
      ∀ y : F, v.valuation F y < 1 → v.valuation F y ≤ v.valuation F (g.eval x)),
    log (Ideal.absNorm v.asIdeal)) / finrank ℚ F

def polynomial_local_weight (α : Fin 2 → F) (β : F) (i : ℕ) (g : Polynomial F) (n : ℕ) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : v.valuation F (hypersurface_of_finite_trdeg (f.theta_bound_of_reduced_periods α (n - i))) ≤ 1 ∧
      v.valuation F (g.eval (hypersurface_of_finite_trdeg (f.theta_bound_of_reduced_periods α (n - i)))) < 1 ∧
      ∃ m < n, (f.theta_bound_of_reduced_periods α m) 0 ≠ β * (f.theta_bound_of_reduced_periods α m) 1 ∧ ideal_relation_condition v β (f.theta_bound_of_reduced_periods α m)),
    log (Ideal.absNorm v.asIdeal)) / finrank ℚ F

end ProjectiveLineMap

open ProjectiveLineMap

def eval_iterate_forms_eq_iterate_lift : Prop :=
  ∀ (F : Type) [Field F] (d : ℕ) (f : ProjectiveLineMap F d) (i : ℕ) (x : Fin 2 → F),
    f.apply^[i] x = fun e => eval x (f.iterate_forms i e)

def prime_height_condition : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x : Fin 2 → F), x 1 ≠ 0 → ht (hypersurface_of_finite_trdeg x) = pair_height x

def dedekind_uniform_condition_1 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d : ℕ) (f : ProjectiveLineMap F d), ∃ C : ℝ,
    ∀ x : Fin 2 → F, x ≠ 0 → |pair_height (f.apply x) - d * pair_height x| ≤ C

def local_weight_condition : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (B : ℝ),
    {P : Projectivization F (Fin 2 → F) | pair_height P.rep ≤ B}.Finite

def dedekind_height_condition_6 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d : ℕ) (f : ProjectiveLineMap F d), 2 ≤ d → ∃ C : ℝ,
    ∀ y : Fin 2 → F, y ≠ 0 → ∀ n : ℕ, pair_height (f.apply^[n] y) ≤ (d : ℝ) ^ n * (pair_height y + C)

def finite_place_hypothesis : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d : ℕ) (f : ProjectiveLineMap F d) (α : Fin 2 → F),
    2 ≤ d → α ≠ 0 → ¬ f.exists_zero_pair_determinant α → ∃ c C : ℝ, 0 < c ∧ ∃ n₁ : ℕ, ∀ n ≥ n₁,
      c * (d : ℝ) ^ n ≤ pair_height (f.theta_bound_of_reduced_periods α n) ∧ pair_height (f.theta_bound_of_reduced_periods α n) ≤ C * (d : ℝ) ^ n

def number_field_ideal_condition_14 : Prop := dedekind_uniform_condition_1 → dedekind_height_condition_6

def number_field_extension_condition_23 : Prop := dedekind_uniform_condition_1 → local_weight_condition → finite_place_hypothesis

def GoodReduction_1 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d : ℕ) (f : ProjectiveLineMap F d) (β : F),
    ∃ S : Finset (HeightOneSpectrum (𝓞 F)), ∀ v ∉ S, ∀ x y : Fin 2 → F, x ≠ 0 → y ≠ 0 →
      (local_coordinate_relation v x y → local_coordinate_relation v (f.apply x) (f.apply y)) ∧ (ideal_relation_condition v β x ↔ local_coordinate_relation v x ![β, 1])

def FramePoleData : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d : ℕ) (f : ProjectiveLineMap F d) (β : F), 2 ≤ d →
    f.height_parameter_condition_1 β → ∀ D : ℕ, ∃ (i : ℕ) (g : Polynomial F),
      D ≤ g.natDegree ∧ f.root_multiplicity_condition β i g

def prime_ideal_bound_condition_3 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d : ℕ) (f : ProjectiveLineMap F d) (β : F), 2 ≤ d →
    f.is_admissible_element β → ∀ D : ℕ, ∃ (i : ℕ) (g h : Polynomial F),
      D ≤ g.natDegree ∧ f.root_multiplicity_condition β i g ∧ exists_nonzero_integer_specialization (f.binary_auxiliary_polynomial_1 β i) = g * h ∧ IsCoprime g h

def field_dedekind_condition (F : Type) [Field F] [NumberField F] : Prop :=
  ∀ g : Polynomial F, g.Separable → ∃ C : ℝ, ∀ x : F, g.eval x ≠ 0 →
    ((g.natDegree : ℝ) - 3) * ht x ≤ polynomial_complexity g x + C

def number_field_local_property (F : Type) [Field F] [NumberField F] : Prop :=
  ∀ g : Polynomial F, g.Separable → ∃ C : ℝ, ∀ x : F, g.eval x ≠ 0 →
    ((g.natDegree : ℝ) - 6) * ht x ≤ polynomial_value_height g x + C

def dedekind_height_condition_20 : Prop := ∀ (F : Type) [Field F] [NumberField F], separable_polynomial_estimate_condition F → field_dedekind_condition F

def global_weight_condition : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], field_dedekind_condition F → number_field_local_property F

def dedekind_radical_condition : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d : ℕ) (f : ProjectiveLineMap F d) (α : Fin 2 → F) (β : F)
    (i : ℕ) (g : Polynomial F), 2 ≤ d → α ≠ 0 → ¬ f.exists_zero_pair_determinant α → f.root_multiplicity_condition β i g →
    ∃ C : ℝ, ∀ n ≥ i, f.polynomial_local_weight α β i g n ≤ C * (n + 1) * (d : ℝ) ^ ((n : ℝ) / 2)

def number_field_integrality_condition_33 : Prop :=
  eval_iterate_forms_eq_iterate_lift → prime_height_condition → finite_place_hypothesis → GoodReduction_1 → FramePoleData → dedekind_radical_condition → dedekind_height_condition_20 →
    dedekind_local_condition_4

def number_field_local_condition_20 : Prop :=
  eval_iterate_forms_eq_iterate_lift → prime_height_condition → finite_place_hypothesis → prime_ideal_bound_condition_3 → dedekind_radical_condition → dedekind_height_condition_20 →
    global_weight_condition → number_field_prime_condition_21

def number_field_global_condition : Prop := field_prime_bound ℚ → uniform_field_prime_bound

end Corollaries_1
