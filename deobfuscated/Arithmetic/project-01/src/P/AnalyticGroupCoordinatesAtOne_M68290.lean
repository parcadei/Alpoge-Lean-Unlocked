import P.Local_M03524
import P.BihomogeneousAtlasHypotheses_M32477

noncomputable section

open MvPolynomial SmoothHypersurfaces_1 ProjectiveVarieties_1.BirationalCase_1 ProjectiveVarieties_1.FieldCase_1 ProjectiveVarieties_1.GeneralTypeCase_1 ValuedFieldExtensions_3.DifferentialGeneratingSystem.J

namespace ProjectiveVarieties_1.G

def valuation_compatible_subalgebra {K R : Type} [Field K] [Field R] [Algebra K R] (B : Subalgebra K R) (O : ValuationSubring R) : Prop :=
  ∀ a ∈ B, a ∈ O ∧ (O.valuation a = 1 → a⁻¹ ∈ B)

def CoordinateFrameHypotheses : Prop := ∀ (N : ℕ) (K R : Type) [Field K] [Field R] [Algebra K R] (x : Fin N → R) (O : ValuationSubring R),
  x ≠ 0 → Over K O → ∃ B : Subalgebra K R, (B : Set R) = Local_1 K x O ∧ valuation_compatible_subalgebra B O ∧
    (∃ l, x l ≠ 0 ∧ ∀ j, x j / x l ∈ O) ∧ ∀ l, x l ≠ 0 → ((∀ j, x j / x l ∈ O) → ∀ j, x j / x l ∈ B) ∧
      ∀ B' : Subalgebra K R, valuation_compatible_subalgebra B' O → (∀ j, x j / x l ∈ B') → B ≤ B'

def bounded_algebraic_relation {N : ℕ} {K R : Type} [Field K] [Field R] [Algebra K R] (n : ℕ) (x : Fin N → R) : Prop :=
  ∃ (d : ℕ) (I : Ideal (is_polynomial_map N K)), ShafarevichVarieties_2.FiberwisePrimePresentation n I ∧ (∀ f, f ∈ I ↔ IsSaturated_1 (Ideal.span {g | g ∈ I ∧ g.IsHomogeneous d}) f) ∧
    IsFunctionField_1 I x

def AnalyticGroupCoordinatesAtOne {N n : ℕ} {K R : Type} [Field K] [Field R] [Algebra K R] (x : Fin N → R) (D : Fin n → Derivation K R R)
    (O : ValuationSubring R) (u : Fin n → R) : Prop := (∀ j, u j ∈ Local_1 K x O) ∧ eval_complexity_bound D u ≠ 0 ∧
  ∀ u' : Fin n → R, (∀ j, u' j ∈ Local_1 K x O) → O.valuation (eval_complexity_bound D u') ≤ O.valuation (eval_complexity_bound D u)

def valuation_derivation_principle_1 (Q : ∀ (N n : ℕ) (K R : Type) [Field K] [Field R] [Algebra K R] (_ : Fin N → R) (_ : Fin n → Derivation K R R)
    (_ : ValuationSubring R), Prop) : Prop := ∀ (N n : ℕ) (K R : Type) [Field K] [CharZero K] [Field R] [Algebra K R]
  (x : Fin N → R) (z : Fin n → R) D (O : ValuationSubring R), bounded_algebraic_relation (K := K) n x → UniformBounds_1.OrthogonalTripotentDecomposition z D → Over K O → Q N n K R x D O

def polynomial_chart_condition_at_point : Prop := valuation_derivation_principle_1 fun _ _ K R _ _ _ x D O => (∃ u, AnalyticGroupCoordinatesAtOne x D O u ∧
  ∀ m g, GT.Regular_1 D m g → g / eval_complexity_bound D u ^ m ∈ Local_1 K x O) ∧
    ∀ a : R, (∀ O' : ValuationSubring R, Local_1 K x O ⊆ O' → a ∈ O') → a ∈ Local_1 K x O

def valuation_polynomial_bound_1 : Prop := valuation_derivation_principle_1 fun _ n K R _ _ _ x D O => ∀ (N' r : ℕ) (x' : Fin N' → R) (ψ : Fin r → R) u u',
  Generate_1 K n x' ψ → AnalyticGroupCoordinatesAtOne x D O u → (∀ j, u' j ∈ Local_1 K x' O) → O.valuation (eval_complexity_bound D u') ≤ O.valuation (eval_complexity_bound D u)

def polynomial_valuation_condition_58 : Prop := ∀ (N n r r' : ℕ) (K R : Type) [Field K] [CharZero K] [Field R] [Algebra K R] (x x' : Fin N → R)
  (ψ : Fin r → R) (ψ' : Fin r' → R), bounded_algebraic_relation (K := K) n x → bounded_algebraic_relation (K := K) n x' → Generate_1 K n x ψ → Generate_1 K n x' ψ' →
  SameModel_1 K x' ψ' → ∀ O, Over K O → Local_1 K x' O ⊆ Local_1 K x O

def eval_valuation_strict_comparison : Prop := ∀ (K R : Type) [Field K] [CharZero K] [Field R] [Algebra K R] (O : ValuationSubring R)
  (z w u : Fin 2 → R) (D : Fin 2 → Derivation K R R), UniformBounds_1.OrthogonalTripotentDecomposition z D → UniformBounds_1.is_valuation_minimal K O w 0 → UniformBounds_1.siegel_uniformization_1 O (w 0) →
  (∀ j, u j ∈ O ∧ ∃ P : Polynomial K, P ≠ 0 ∧ O.valuation (Polynomial.aeval (u j) P) < 1) →
    O.valuation (eval_complexity_bound D u) < O.valuation (eval_complexity_bound D w)

def valuative_polynomial_bound : Prop := ∀ (N : ℕ) (K R : Type) [Field K] [Field R] [Algebra K R] (B : Subalgebra K R) [IsFractionRing B R]
  (O : ValuationSubring R) (y : Fin N → R), valuation_compatible_subalgebra B O → (∀ a : R, (∀ O' : ValuationSubring R, (B : Set R) ⊆ O' → a ∈ O') →
    a ∈ B) → (∀ j, y j ∈ O) → (∀ O' : ValuationSubring R, valuation_compatible_subalgebra B O' → (∀ j, y j ∈ O') → ∀ j, ∃ P : Polynomial B,
      P.Monic ∧ O'.valuation (Polynomial.aeval (y j) P) < 1) → ∀ j, y j ∈ B

def valuation_specialization_condition_15 : Prop := ∀ (N r : ℕ) (K R : Type) [Field K] [CharZero K] [Field R] [Algebra K R] (x x' : Fin N → R)
  (ψ' : Fin r → R), bounded_algebraic_relation (K := K) 2 x → bounded_algebraic_relation (K := K) 2 x' → Generate_1 K 2 x' ψ' →
    ∀ O, Over K O → Local_1 K x' O ⊆ Local_1 K x O

def polynomial_valuation_condition_31 : Prop := ∀ (N n d : ℕ) (K : Type) [Field K] [CharZero K] (I : Ideal (is_polynomial_map N K)),
  saturated_prime_presentation_with_generators n d I → homogeneous_saturation_and_general_type n d I

def local_coordinates_polynomial_valuation_bound : Prop := ∀ (N : ℕ) (K : Type) [Field K] (𝓘 : Set (Ideal (is_polynomial_map N K))) (T : Finset (Ideal (is_polynomial_map N K))),
  (∀ I ∈ 𝓘, ∃ J ∈ T, Birational_1 K I J) → ∃ T' : Finset (Ideal (is_polynomial_map N K)), T'.card ≤ T.card ∧ ∀ I ∈ 𝓘, ∃ J ∈ T', J ∈ 𝓘 ∧
    ∃ (R : Type) (_ : Field R) (_ : Algebra K R) (x x' : Fin N → R), IsFunctionField_1 I x ∧ IsFunctionField_1 J x'

structure ValuedPolynomialConditions : Prop extends D.DedekindValuationHypotheses where
  witt_coordinate_lift_with_extra_var : recursive_weight_jacobian_identity
  polynomial_valuation_condition_63 : etale_solutions_and_general_type

structure ValuationChartHypotheses : Prop where
  nonneg_real_of_valuation : ValuedPolynomialConditions → CoordinateFrameHypotheses
  chartAt : ValuedPolynomialConditions → CoordinateFrameHypotheses → polynomial_chart_condition_at_point
  finite_condition_of_valuation_1 : ValuedPolynomialConditions → CoordinateFrameHypotheses → polynomial_chart_condition_at_point → valuation_polynomial_bound_1
  algebra_condition_of_bounds : ValuedPolynomialConditions → CoordinateFrameHypotheses → polynomial_chart_condition_at_point → valuation_polynomial_bound_1 → polynomial_valuation_condition_58
  number_field_extension_data : ValuedPolynomialConditions → eval_valuation_strict_comparison
  polynomial_valuation_condition_38 : ValuedPolynomialConditions → valuative_polynomial_bound
  algebra_condition_of_valuations : ValuedPolynomialConditions → CoordinateFrameHypotheses → polynomial_chart_condition_at_point → valuation_polynomial_bound_1 → eval_valuation_strict_comparison → valuative_polynomial_bound → valuation_specialization_condition_15
  ideal_condition_of_bound : ValuedPolynomialConditions → CoordinateFrameHypotheses → polynomial_valuation_condition_31
  pick : ValuedPolynomialConditions → local_coordinates_polynomial_valuation_bound
  inst : ValuedPolynomialConditions → CoordinateFrameHypotheses → polynomial_chart_condition_at_point → GeneralTypeCase_1.shafarevich_variety_condition

theorem ideal_bound_of_field_conditions (a : polynomial_valuation_condition_58) (s : valuation_specialization_condition_15) (g : polynomial_valuation_condition_31) {N n d : ℕ} {K : Type} [Field K] [CharZero K] :
    (∀ I : Ideal (is_polynomial_map N K), linear_forms_subspace_condition n d I → homogeneous_saturation_and_general_type n d I) ∧ ∀ (I J : Ideal (is_polynomial_map N K)) (R : Type) [Field R] [Algebra K R]
      (x x' : Fin N → R), linear_forms_subspace_condition n d I → linear_forms_subspace_condition n d J → IsFunctionField_1 I x → IsFunctionField_1 J x' → SameModel_1 K x x' := by
  have gen : ∀ I : Ideal (is_polynomial_map N K), linear_forms_subspace_condition n d I → homogeneous_saturation_and_general_type n d I := fun I h => h.elim (g N n d K I) fun h => h.1 ▸ h.2.1
  have fr : ∀ (I : Ideal (is_polynomial_map N K)) (R : Type) [Field R] [Algebra K R] (x : Fin N → R), linear_forms_subspace_condition n d I → IsFunctionField_1 I x →
      ∃ (r : ℕ) (ψ : Fin r → R), Generate_1 K n x ψ := fun I R _ _ x h f =>
    h.elim (fun h => (h.2.2 R x f).imp fun _ => Exists.imp fun _ k => k.1) fun h => h.1 ▸ h.2.2 R x f
  have le : ∀ (I J : Ideal (is_polynomial_map N K)) (R : Type) [Field R] [Algebra K R] (x x' : Fin N → R), linear_forms_subspace_condition n d I → linear_forms_subspace_condition n d J →
      IsFunctionField_1 I x → IsFunctionField_1 J x' → ∀ O, Over K O → Local_1 K x' O ⊆ Local_1 K x O := by
    intro I J R _ _ x x' h h' f f'
    have v : bounded_algebraic_relation (K := K) n x := ⟨d, I, (gen I h).1, (gen I h).2.1, f⟩
    have v' : bounded_algebraic_relation (K := K) n x' := ⟨d, J, (gen J h').1, (gen J h').2.1, f'⟩
    obtain ⟨r, ψ, k⟩ := fr I R x h f
    rcases h' with h' | ⟨rfl, h'⟩
    · obtain ⟨r', ψ', k', e⟩ := h'.2.2 R x' f'
      exact a N n r r' K R x x' ψ ψ' v v' k k' e
    · obtain ⟨r', ψ', k'⟩ := h'.2 R x' f'
      exact s N r' K R x x' ψ' v v' k'
  exact ⟨gen, fun I J R _ _ x x' h h' f f' O o => (le J I R x' x h' h f' f O o).antisymm (le I J R x x' h h' f f' O o)⟩

theorem arithmetic_growth_of_auxiliary_bounds (o : ValuedPolynomialConditions) (q : ValuationChartHypotheses) : (FieldCase_1.projective_valuation_matrix_condition → Count_1) ∧ (IntermediateFieldValuations_4.projective_valuation_matrix_condition → WeightedPolynomialBound) := by
  have h_loc_7199 := q.nonneg_real_of_valuation o
  have h_loc_9192 := q.chartAt o h_loc_7199
  have h_loc_11179 := q.finite_condition_of_valuation_1 o h_loc_7199 h_loc_9192
  have h_loc_23248 := q.algebra_condition_of_bounds o h_loc_7199 h_loc_9192 h_loc_11179
  have h_loc_4661 := q.number_field_extension_data o
  have h_loc_6742 := q.polynomial_valuation_condition_38 o
  have h_loc_1537 := q.algebra_condition_of_valuations o h_loc_7199 h_loc_9192 h_loc_11179 h_loc_4661 h_loc_6742
  have h_loc_3704 := q.ideal_condition_of_bound o h_loc_7199
  have h_loc_23824 := q.pick o
  refine ⟨Exists.imp fun G t => ⟨t.1, fun N n d K _ _ S => ?_⟩, fun t N n d K _ _ T fg => ?_⟩
  all_goals obtain ⟨gen, iso⟩ := ideal_bound_of_field_conditions h_loc_23248 h_loc_1537 h_loc_3704 (N := N) (n := n) (d := d) (K := K)
  · obtain ⟨T, c, h⟩ := (t.2 N n d K S _ rfl).2
    obtain ⟨T', c', h'⟩ := h_loc_23824 N K {I | linear_forms_subspace_condition n d I ∧ GoodOutside_1 n S I} T fun I k => h I (gen I k.1) k.2
    refine ⟨T', (Nat.cast_le.2 c').trans c, fun I a b => ?_⟩
    obtain ⟨J, m, k, R, _, _, x, x', f, f'⟩ := h' I ⟨a, b⟩
    exact ⟨J, m, R, _, _, x, x', f, f', iso I J R x x' a k.1 f f'⟩
  · obtain ⟨s, h⟩ := t N n d K T fg
    obtain ⟨T', -, h'⟩ := h_loc_23824 N K {I | linear_forms_subspace_condition n d I ∧ ∀ O : ValuationSubring K, (∀ t ∈ T, t ∈ O) →
      ShafarevichVarieties_2.exists_move_with_fiberwise_prime_comap n O I} s fun I k => h I ⟨(gen I k.1).1, (gen I k.1).2.1, (gen I k.1).2.2, k.2⟩
    refine ⟨T', fun I a b => ?_⟩
    obtain ⟨J, m, k, R, _, _, x, x', f, f'⟩ := h' I ⟨a, b⟩
    exact ⟨J, m, R, _, _, x, x', f, f', iso I J R x x' a k.1 f f'⟩

end ProjectiveVarieties_1.G
