module
public import P.DedekindDegreeFactor_M40686
public import P.HomogeneousFamilyGrowthBound_M37195
public import P.DegreeHeightCondition_M54094

@[expose] public section

namespace w_arith.quadratic_field_conjugate_height_bound.ExplicitInequalities_1

open MvPolynomial

def quadratic_growth_sequence (Q : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | j + 1 => quadratic_growth_sequence Q j + Q (quadratic_growth_sequence Q j) * (Q (quadratic_growth_sequence Q j) + 1)

def arithmetic_rank_bound (m r : ℕ) : ℕ := (2 ^ (r + 1) + 1) ^ ((r + 1) ^ m)

def four_parameter_polynomial_complexity_bound (m r : ℕ) : ℕ := arithmetic_rank_bound m r * r

def growth_composition_bound (k n s e J : ℕ) : ℕ := (k + 3) * (n + 2) * (J + 1) + (k + 2) * (n + 2) + s + e

def growth_composition_bound_add_degree (G : ℕ → ℕ) (k n s e J : ℕ) : ℕ := G (growth_composition_bound k n s e J) + e

def recursive_degree_estimate (G : ℕ → ℕ) (B : ℕ → ℕ → ℕ) (N k e K : ℕ) : ℕ :=
  let m := ideal_size_bound N k K + 1
  let J := dedekind_degree_factor_1 N k
  let Q := fun s => G (growth_composition_bound k m s e J)
  B e (dedekind_complexity_bound N k e K (∑ j ∈ Finset.range (k + 1), growth_composition_bound_add_degree G k m (quadratic_growth_sequence Q j) e J)) +
    ∑ j ∈ Finset.range (k + 1), four_parameter_polynomial_complexity_bound (k + 1 + m) (Q (quadratic_growth_sequence Q j))

noncomputable section

open NumberField Height IsDedekindDomain Real Module w_arith.quadratic_field_conjugate_height_bound w_arith.V.EffectiveForm_1

def dedekind_number_field_condition_3 : Prop :=
  ∀ (Q : ℕ → ℕ) (k : ℕ) (F : Type) [Field F] [CharZero F] (ρ : Fin (k + 1) → F), ρ 0 = 1 →
    ∃ j ≤ k, ∃ (T : Finset (Fin (k + 1))) (E : Fin (k + 1) → MvPolynomial (Fin (k + 1)) ℤ),
      (∀ b, Bounded_1 (quadratic_growth_sequence Q j) (E b)) ∧ polynomial_coordinate_family_condition T E ρ ∧
        ∀ H : MvPolynomial T ℤ, Bounded_1 (Q (quadratic_growth_sequence Q j)) H → aeval (fun t : T => ρ t) H = 0 → H = 0

def bounded_independence_extension : Prop :=
  ∀ (k n r : ℕ) (F : Type) [Field F] (ρ : Fin (k + 1) → F) (T : Finset (Fin (k + 1))),
    (∀ H : MvPolynomial T ℤ, Bounded_1 r H → aeval (fun t : T => ρ t) H = 0 → H = 0) →
    ∀ Y : Finset F, four_parameter_polynomial_complexity_bound (k + 1 + n) r < Y.card → ∃ x : Fin n → F, (∀ i, x i ∈ Y) ∧
      ∀ H : MvPolynomial (T ⊕ Fin n) ℤ, Bounded_1 r H → aeval (Sum.elim (fun t : T => ρ t) x) H = 0 → H = 0

def polynomial_relation_or_tuple_local_size_bound (G : ℕ → ℕ) : Prop :=
  ∀ (k n s e J : ℕ) (L : Type) [Field L] [NumberField L], finrank ℚ L = e → ∀ ρ : Fin (k + 1) → L,
    field_tuple_condition ρ → ∀ (T : Finset (Fin (k + 1))) (E : Fin (k + 1) → MvPolynomial (Fin (k + 1)) ℤ),
    (∀ b, Bounded_1 s (E b)) → polynomial_coordinate_family_condition T E ρ → ∀ x : Fin n → L, (∀ i, specialized_monomial_linear_map ρ (x i) ≠ 0) →
      (∃ H : MvPolynomial (T ⊕ Fin n) ℤ, H ≠ 0 ∧ Bounded_1 (G (growth_composition_bound k n s e J)) H ∧
        aeval (Sum.elim (fun t : T => ρ t) x) H = 0) ∨
      ∑ i, tuple_local_size ρ (x i) ≤ prime_power_weight_bound (coordinate_prime_support ρ ∪ ⋃ i, exceptional_prime_set_1 ρ (x i)) +
        1 / ((J : ℝ) + 1) * (∑ i, logHeight₁ (x i) + projective_tuple_height ρ) + log |(discr L : ℝ)| +
          growth_composition_bound_add_degree G k n s e J

def dedekind_local_condition_22 : Prop := ∀ G : ℕ → ℕ, w_arith.V.EffectiveHeightBounds.degree_height_bound_condition G G → polynomial_relation_or_tuple_local_size_bound G

def dedekind_global_condition_6 : Prop :=
  ∀ (G : ℕ → ℕ) (B : ℕ → ℕ → ℕ), polynomial_relation_or_tuple_local_size_bound G → dedekind_number_field_condition_3 → bounded_independence_extension → dedekind_uniform_bound_condition →
    w_arith.uniform_boundedness_of_preperiodic_points.ExplicitInequalities_1.bounded_log_height_encard_bound B → uniform_number_field_polynomial_bound (recursive_degree_estimate G B)

end

end w_arith.quadratic_field_conjugate_height_bound.ExplicitInequalities_1
