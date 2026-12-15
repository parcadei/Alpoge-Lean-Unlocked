import P.TranscendentalParameter_M38694

noncomputable section

namespace w_arith.EffectiveForm_1

open MvPolynomial IntermediateFieldIndependence_2 Module IntermediateField
open scoped Classical

def tower_pairing_criterion (p : ∀ (k K : Type) [Field k] [Field K] [Algebra k K], Prop) : Prop :=
  ∀ (k K : Type) [Field k] [Field K] [Algebra k K] [IsCurveFunctionField k K], p k K

structure RelativeHeightLaws (k K : Type) [Field k] [Field K] [Algebra k K] : Prop where
  const (c : k) : frobenius_filtration_independence_bound k (algebraMap k K c) = 0
  add (f g : K) : frobenius_filtration_independence_bound k (f + g) ≤ frobenius_filtration_independence_bound k f + frobenius_filtration_independence_bound k g
  mul (f g : K) : frobenius_filtration_independence_bound k (f * g) ≤ frobenius_filtration_independence_bound k f + frobenius_filtration_independence_bound k g
  inv (f : K) : frobenius_filtration_independence_bound k f⁻¹ = frobenius_filtration_independence_bound k f
  rank (f : K) : (∀ c, f ≠ algebraMap k K c) → frobenius_filtration_independence_bound k f = finrank k⟮f⟯ K ∧ 0 < frobenius_filtration_independence_bound k f
  zeros (f : K) : f ≠ 0 → {P : Place_1 k K | P.finrank_le_sum_local_contributions 1 f}.Finite ∧ {P : Place_1 k K | P.finrank_le_sum_local_contributions 1 f}.ncard ≤ frobenius_filtration_independence_bound k f ∧
    {P : Place_1 k K | ¬P.finrank_le_sum_local_contributions 0 f}.Finite ∧ {P : Place_1 k K | ¬P.finrank_le_sum_local_contributions 0 f}.ncard ≤ frobenius_filtration_independence_bound k f
  ord (f : K) (P : Place_1 k K) : (P.valuation_pow_degree_le_of_total_degree_le f).natAbs ≤ frobenius_filtration_independence_bound k f
  le (f : K) (e : ℕ) : frobenius_filtration_independence_bound k f ≤ e ↔ ∃ E : CartierDivisor k K, 0 ≤ E ∧ E.finrank_adjoin_le_card_of_galois_labels ≤ e ∧ f ∈ galois_double_theta_translate k E
  list (f : K) (e : ℕ) : frobenius_filtration_independence_bound k f ≤ e ↔ ∃ Q : Fin e → Place_1 k K, ∀ P, ∃ A : Finset (Fin e), (∀ i ∈ A, Q i = P) ∧
    P.finrank_le_sum_local_contributions (-A.card) f

def intermediate_field_polynomial_condition_8 : Prop := tower_pairing_criterion RelativeHeightLaws

structure FrameHeightBounds (k K : Type) [Field k] [Field K] [Algebra k K] : Prop where
  exists_integral_tuple_nonvanishing (X : Frame k K) : {P | X.K P ≠ 0}.ncard ≤ 2 * prime_matrix_condition_of_siegel_geometry k K + 4 * frobenius_filtration_independence_bound k X.x
  form (X : Frame k K) (w : ℕ) : ∀ φ ∈ X.R w 0, frobenius_filtration_independence_bound k φ ≤ w * (2 * prime_matrix_condition_of_siegel_geometry k K + 2 * frobenius_filtration_independence_bound k X.x)
  aev_100 (X : Frame k K) (f : K) : frobenius_filtration_independence_bound k (X.D f) ≤ 2 * frobenius_filtration_independence_bound k f + 2 * prime_matrix_condition_of_siegel_geometry k K + 2 * frobenius_filtration_independence_bound k X.x
  single (P : Place_1 k K) : ∃ f : K, frobenius_filtration_independence_bound k f ≤ prime_matrix_condition_of_siegel_geometry k K + 1 ∧ ∀ Q : Place_1 k K, Q.finrank_le_sum_local_contributions 1 f ↔ Q = P
  param (P : Place_1 k K) : ∃ u : K, frobenius_filtration_independence_bound k u ≤ 2 * prime_matrix_condition_of_siegel_geometry k K + 1 ∧ P.valuation_pow_degree_le_of_total_degree_le u = 1
  mem (X : Frame k K) (w : ℕ) (φ : K) : φ ∈ X.R w 0 ↔ ∀ P : Place_1 k K, ∃ u : K, P.valuation_pow_degree_le_of_total_degree_le u = 1 ∧ P.finrank_le_sum_local_contributions 0 (φ / X.D u ^ w)
  rank (X : Frame k K) : finrank k (X.R 1 0) = prime_matrix_condition_of_siegel_geometry k K
  ext (X Y : Frame k K) : X.x = Y.x → X = Y

def submodule_model_field_polynomial_condition : Prop := tower_pairing_criterion FrameHeightBounds

def plane_relation_degree_and_genus_bounds : Prop := tower_pairing_criterion fun k K _ _ _ => ∀ (z : Fin 2 → K) (G : MvPolynomial (Fin 2) k) (n : ℕ),
  adjoin k (Set.range z) = ⊤ → G ≠ 0 → G.totalDegree ≤ n → aeval z G = 0 →
    (∀ j, frobenius_filtration_independence_bound k (z j) ≤ n) ∧ prime_matrix_condition_of_siegel_geometry k K ≤ n ^ 2 ∧ ∃ j, ∀ c, z j ≠ algebraMap k K c

structure BivariateEncodingLaws : Prop where
  exists_theta_mem_mul_with_smul_identity (p : MvPolynomial (Fin 2) ℂ) (D : ℕ) : (∀ j, p.degreeOf j ≤ D) → cont_diff_and_polynomial_of_linear_generators D (fun m => p.coeff
    (Finsupp.equivFunOnFinite.symm ![m.1, m.2])) = p
  deg (D : ℕ) (y) : (cont_diff_and_polynomial_of_linear_generators D y).totalDegree ≤ 2 * D
  null (C : ComplexFieldWithCoordinates) (p : MvPolynomial (Fin 2) ℂ) : aeval C.z p = 0 ↔ ∀ a, C.power_series_evaluation_condition a → eval a p = 0
  minimal_relation_of_independent_eval (C : ComplexFieldWithCoordinates) (G : MvPolynomial (Fin 2) ℂ) : G ≠ 0 → aeval C.z G = 0 →
    ∃ G', Irreducible G' ∧ G' ∣ G ∧ aeval C.z G' = 0
  on (C : ComplexFieldWithCoordinates) (G : MvPolynomial (Fin 2) ℂ) : Irreducible G → aeval C.z G = 0 → ∀ a, C.power_series_evaluation_condition a ↔ eval a G = 0
  has_100 (G : MvPolynomial (Fin 2) ℂ) : Irreducible G → ∃ C : ComplexFieldWithCoordinates, aeval C.z G = 0
  homogeneous_term_weight {Γ : AnalyticLocalSection} {D : Γ.P → ℕ} {y a} : SublatticeShiftAndTailConditions D → parameterized_family_condition Γ (fun _ => ℕ × ℕ) y → parameterized_family_condition Γ (fun _ => Fin 2) a →
    scalar_family_condition Γ fun π x => eval (a π x) (cont_diff_and_polynomial_of_linear_generators (D π) (y π x))
  h_arg_3870 {Γ : AnalyticLocalSection} {D : Γ.P → ℕ} {y} : SublatticeShiftAndTailConditions D → parameterized_family_condition Γ (fun _ => ℕ × ℕ) y →
    matrix_abs_value Γ fun π x => Irreducible (cont_diff_and_polynomial_of_linear_generators (D π) (y π x)) ∧ (cont_diff_and_polynomial_of_linear_generators (D π) (y π x)).totalDegree ≤ D π

def SubmoduleLimitModel : Prop := ∀ (C : ComplexFieldWithCoordinates) (n : ℕ), C.PolynomialGrowthFiltration n → (∀ D y, frobenius_filtration_independence_bound ℂ (C.bounded_aeval_of_common_denominator D y) ≤ 4 * D * n) ∧
  ∀ (f : C.K) (D : ℕ), frobenius_filtration_independence_bound ℂ f + (n + 1) ^ 2 ≤ D → ∃ y, f = C.bounded_aeval_of_common_denominator D y

def polynomial_absolute_value_bound : Prop := ∀ (K : Type) [Field K] [Algebra ℂ K] [IsCurveFunctionField ℂ K] (u v : K) (D : ℕ), frobenius_filtration_independence_bound ℂ u < D →
  frobenius_filtration_independence_bound ℂ v < D → ((∃ P : Place_1 ℂ K, P.finrank_le_sum_local_contributions 1 u ∧ P.finrank_le_sum_local_contributions 1 v) ↔ ∀ y, aeval ![u, v] (cont_diff_and_polynomial_of_linear_generators D y) = 0 → y (0, 0) = 0) ∧
    ∀ (X : Frame ℂ K) (ψ : K), X.x = u → (ψ = X.D v ↔ ∀ y, aeval ![u, v] (cont_diff_and_polynomial_of_linear_generators D y) = 0 →
      aeval ![u, v] (cont_diff_and_polynomial_of_linear_generators D fun m => if m.1 < D then (m.1 + 1) * y (m.1 + 1, m.2) else 0) +
        aeval ![u, v] (cont_diff_and_polynomial_of_linear_generators D fun m => if m.2 < D then (m.2 + 1) * y (m.1, m.2 + 1) else 0) * ψ = 0)

structure LocalSectionElimination : Prop where
  el {Γ : AnalyticLocalSection} {C} {D : Γ.P → ℕ} {y} : TranscendentalParameter Γ C → SublatticeShiftAndTailConditions D → parameterized_family_condition Γ (fun _ => Bool × ℕ × ℕ) y →
    compatible_field_section Γ C fun π x => (C π x).bounded_aeval_of_common_denominator (D π) (y π x)
  eq {Γ C φ ψ} : TranscendentalParameter Γ C → compatible_field_section Γ C φ → compatible_field_section Γ C ψ → matrix_abs_value Γ fun π x => φ π x = ψ π x
  const {Γ C a} : TranscendentalParameter Γ C → scalar_family_condition Γ a → compatible_field_section Γ C fun π x => algebraMap ℂ _ (a π x)
  gen {Γ : AnalyticLocalSection} {C} (j : Γ.P → Fin 2) : TranscendentalParameter Γ C → compatible_field_section Γ C fun π x => (C π x).z (j π)
  add {Γ C φ ψ} : TranscendentalParameter Γ C → compatible_field_section Γ C φ → compatible_field_section Γ C ψ → compatible_field_section Γ C fun π x => φ π x + ψ π x
  mul {Γ C φ ψ} : TranscendentalParameter Γ C → compatible_field_section Γ C φ → compatible_field_section Γ C ψ → compatible_field_section Γ C fun π x => φ π x * ψ π x
  inv {Γ C φ} : TranscendentalParameter Γ C → compatible_field_section Γ C φ → compatible_field_section Γ C fun π x => (φ π x)⁻¹
  graph {Γ : AnalyticLocalSection} {C} {φ : ∀ π x, (C π x).K} {e : Γ.P → ℕ} : TranscendentalParameter Γ C → SublatticeShiftAndTailConditions e → (∀ π x, frobenius_filtration_independence_bound ℂ (φ π x) ≤ e π) →
    (∀ (Γ' : AnalyticLocalSection) (ρ : Hom Γ' Γ) ψ, compatible_field_section Γ' (ρ.transcendental_second_coordinate C) ψ → matrix_abs_value Γ' fun π x => ψ π x = φ (ρ.par π) (ρ.pt x)) →
      compatible_field_section Γ C φ
  ex {Γ : AnalyticLocalSection} {C} {W : Γ.P → Type} {R : ∀ π x, (W π → (C π x).K) → Prop} (e : Γ.P → ℕ) : TranscendentalParameter Γ C → SublatticeShiftAndTailConditions e →
    (∀ π x f, R π x f → ∃ f', (∀ w, frobenius_filtration_independence_bound ℂ (f' w) ≤ e π) ∧ R π x f') → (∀ (Γ' : AnalyticLocalSection) (ρ : Hom Γ' Γ) f,
      coordinate_family_compatible Γ' (ρ.transcendental_second_coordinate C) (fun π => W (ρ.par π)) f → matrix_abs_value Γ' fun π x => R (ρ.par π) (ρ.pt x) (f π x)) →
        matrix_abs_value Γ fun π x => ∃ f, R π x f

structure TranscendentalParameterRules : Prop extends LocalSectionElimination where
  transcendental_place_condition {Γ C} : TranscendentalParameter Γ C → ∃ g : Γ.P → ℕ, SublatticeShiftAndTailConditions g ∧ ∀ π x, prime_matrix_condition_of_siegel_geometry ℂ (C π x).K ≤ g π
  zero {Γ C} : TranscendentalParameter Γ C → compatible_field_section Γ C fun _ _ => 0
  one {Γ C} : TranscendentalParameter Γ C → compatible_field_section Γ C fun _ _ => 1
  nat {Γ : AnalyticLocalSection} {C} {n : Γ.P → ℕ} : TranscendentalParameter Γ C → SublatticeShiftAndTailConditions n → compatible_field_section Γ C fun π _ => n π
  sub {Γ C φ ψ} : TranscendentalParameter Γ C → compatible_field_section Γ C φ → compatible_field_section Γ C ψ → compatible_field_section Γ C fun π x => φ π x - ψ π x
  div {Γ C φ ψ} : TranscendentalParameter Γ C → compatible_field_section Γ C φ → compatible_field_section Γ C ψ → compatible_field_section Γ C fun π x => φ π x / ψ π x
  smul {Γ C a φ} : TranscendentalParameter Γ C → scalar_family_condition Γ a → compatible_field_section Γ C φ → compatible_field_section Γ C fun π x => a π x • φ π x
  pow {Γ : AnalyticLocalSection} {C φ} {n : Γ.P → ℕ} : TranscendentalParameter Γ C → compatible_field_section Γ C φ → SublatticeShiftAndTailConditions n → compatible_field_section Γ C fun π x => φ π x ^ n π
  zpow {Γ : AnalyticLocalSection} {C φ} {n : Γ.P → ℤ} : TranscendentalParameter Γ C → compatible_field_section Γ C φ → SublatticeShiftAndTailConditions n → compatible_field_section Γ C fun π x => φ π x ^ n π
  sum {Γ : AnalyticLocalSection} {C} {J : Γ.P → Type} [∀ π, Fintype (J π)] {φ} : TranscendentalParameter Γ C → subgroup_growth_condition J → coordinate_family_compatible Γ C J φ →
    compatible_field_section Γ C fun π x => ∑ j, φ π x j
  prod {Γ : AnalyticLocalSection} {C} {J : Γ.P → Type} [∀ π, Fintype (J π)] {φ} : TranscendentalParameter Γ C → subgroup_growth_condition J → coordinate_family_compatible Γ C J φ →
    compatible_field_section Γ C fun π x => ∏ j, φ π x j
  cont_diff_and_polynomial_of_linear_generators {Γ : AnalyticLocalSection} {C φ ψ y} {D : Γ.P → ℕ} : TranscendentalParameter Γ C → SublatticeShiftAndTailConditions D → compatible_field_section Γ C φ → compatible_field_section Γ C ψ → parameterized_family_condition Γ (fun _ => ℕ × ℕ) y →
    compatible_field_section Γ C fun π x => aeval ![φ π x, ψ π x] (cont_diff_and_polynomial_of_linear_generators (D π) (y π x))
  exists_polynomial_witness {Γ : AnalyticLocalSection} {C} {R : ∀ π x, (C π x).K → Prop} (e : Γ.P → ℕ) : TranscendentalParameter Γ C → SublatticeShiftAndTailConditions e →
    (∀ π x f, R π x f → ∃ f', frobenius_filtration_independence_bound ℂ f' ≤ e π ∧ R π x f') → (∀ (Γ' : AnalyticLocalSection) (ρ : Hom Γ' Γ) f,
      compatible_field_section Γ' (ρ.transcendental_second_coordinate C) f → matrix_abs_value Γ' fun π x => R (ρ.par π) (ρ.pt x) (f π x)) → matrix_abs_value Γ fun π x => ∃ f, R π x f
  polynomial_bound_eq_2 {Γ : AnalyticLocalSection} {C} {R : ∀ π x, (C π x).K → Prop} (e : Γ.P → ℕ) : TranscendentalParameter Γ C → SublatticeShiftAndTailConditions e →
    (∀ π x, (∀ f, frobenius_filtration_independence_bound ℂ f ≤ e π → R π x f) → ∀ f, R π x f) → (∀ (Γ' : AnalyticLocalSection) (ρ : Hom Γ' Γ) f,
      compatible_field_section Γ' (ρ.transcendental_second_coordinate C) f → matrix_abs_value Γ' fun π x => R (ρ.par π) (ρ.pt x) (f π x)) → matrix_abs_value Γ fun π x => ∀ f, R π x f
  aev_100 {Γ : AnalyticLocalSection} {C φ} {X : ∀ π x, Frame ℂ (C π x).K} : TranscendentalParameter Γ C → (compatible_field_section Γ C fun π x => (X π x).x) → compatible_field_section Γ C φ →
    compatible_field_section Γ C fun π x => (X π x).D (φ π x)
  polynomial_matrix_witness {Γ : AnalyticLocalSection} {C} {R : ∀ π x, Frame ℂ (C π x).K → Prop} (e : Γ.P → ℕ) : TranscendentalParameter Γ C → SublatticeShiftAndTailConditions e →
    (∀ π x X, R π x X → ∃ X', frobenius_filtration_independence_bound ℂ X'.x ≤ e π ∧ R π x X') → (∀ (Γ' : AnalyticLocalSection) (ρ : Hom Γ' Γ)
      (X : ∀ π x, Frame ℂ (ρ.transcendental_second_coordinate C π x).K), (compatible_field_section Γ' (ρ.transcendental_second_coordinate C) fun π x => (X π x).x) →
        matrix_abs_value Γ' fun π x => R (ρ.par π) (ρ.pt x) (X π x)) → matrix_abs_value Γ fun π x => ∃ X, R π x X
  indep {Γ : AnalyticLocalSection} {C} {J : Γ.P → Type} {φ} : TranscendentalParameter Γ C → subgroup_growth_condition J → coordinate_family_compatible Γ C J φ →
    matrix_abs_value Γ fun π x => LinearIndependent ℂ (φ π x)
  span {Γ : AnalyticLocalSection} {C} {J : Γ.P → Type} {φ ψ} : TranscendentalParameter Γ C → subgroup_growth_condition J → coordinate_family_compatible Γ C J φ → compatible_field_section Γ C ψ →
    matrix_abs_value Γ fun π x => ψ π x ∈ Submodule.span ℂ (Set.range (φ π x))

structure PlacePredicateRules : Prop where
  zero {Γ C Q φ} : TranscendentalParameter Γ C → place_family_compatible Γ C Q → compatible_field_section Γ C φ → matrix_abs_value Γ fun π x => (Q π x).finrank_le_sum_local_contributions 1 (φ π x)
  ex {Γ : AnalyticLocalSection} {C} {W : Γ.P → Type} {R : ∀ π x, (W π → Place_1 ℂ (C π x).K) → Prop} : TranscendentalParameter Γ C → subgroup_growth_condition W →
    (∀ (Γ' : AnalyticLocalSection) (ρ : Hom Γ' Γ) Q, place_family_condition_1 Γ' (ρ.transcendental_second_coordinate C) (fun π => W (ρ.par π)) Q →
      matrix_abs_value Γ' fun π x => R (ρ.par π) (ρ.pt x) (Q π x)) → matrix_abs_value Γ fun π x => ∃ Q, R π x Q

structure TranscendentalSectionHypotheses : Prop extends PlacePredicateRules where
  exists_polynomial_witness {Γ : AnalyticLocalSection} {C} {R : ∀ π x, Place_1 ℂ (C π x).K → Prop} : TranscendentalParameter Γ C → (∀ (Γ' : AnalyticLocalSection) (ρ : Hom Γ' Γ) Q,
    place_family_compatible Γ' (ρ.transcendental_second_coordinate C) Q → matrix_abs_value Γ' fun π x => R (ρ.par π) (ρ.pt x) (Q π x)) → matrix_abs_value Γ fun π x => ∃ Q, R π x Q
  polynomial_bound_eq_2 {Γ : AnalyticLocalSection} {C} {R : ∀ π x, Place_1 ℂ (C π x).K → Prop} : TranscendentalParameter Γ C → (∀ (Γ' : AnalyticLocalSection) (ρ : Hom Γ' Γ) Q,
    place_family_compatible Γ' (ρ.transcendental_second_coordinate C) Q → matrix_abs_value Γ' fun π x => R (ρ.par π) (ρ.pt x) (Q π x)) → matrix_abs_value Γ fun π x => ∀ Q, R π x Q
  eq {Γ C Q Q'} : TranscendentalParameter Γ C → place_family_compatible Γ C Q → place_family_compatible Γ C Q' → matrix_abs_value Γ fun π x => Q π x = Q' π x
  val {Γ C Q φ} : TranscendentalParameter Γ C → place_family_compatible Γ C Q → compatible_field_section Γ C φ → scalar_family_condition Γ fun π x => (Q π x).val (φ π x)
  param {Γ C Q φ} : TranscendentalParameter Γ C → place_family_compatible Γ C Q → compatible_field_section Γ C φ → matrix_abs_value Γ fun π x => (Q π x).valuation_pow_degree_le_of_total_degree_le (φ π x) = 1
  ge {Γ : AnalyticLocalSection} {C Q φ} {n : Γ.P → ℤ} : TranscendentalParameter Γ C → SublatticeShiftAndTailConditions n → place_family_compatible Γ C Q → compatible_field_section Γ C φ →
    matrix_abs_value Γ fun π x => (Q π x).finrank_le_sum_local_contributions (n π) (φ π x)
  h_arg_7234 {Γ : AnalyticLocalSection} {C φ} {e : Γ.P → ℕ} : TranscendentalParameter Γ C → SublatticeShiftAndTailConditions e → compatible_field_section Γ C φ → matrix_abs_value Γ fun π x => frobenius_filtration_independence_bound ℂ (φ π x) ≤ e π
  integral_series_of_derivative_unit {Γ : AnalyticLocalSection} {C Q} {X : ∀ π x, Frame ℂ (C π x).K} : TranscendentalParameter Γ C → (compatible_field_section Γ C fun π x => (X π x).x) → place_family_compatible Γ C Q →
    matrix_abs_value Γ fun π x => (X π x).K (Q π x) = 0
  form {Γ : AnalyticLocalSection} {C φ} {X : ∀ π x, Frame ℂ (C π x).K} {w : Γ.P → ℕ} : TranscendentalParameter Γ C → (compatible_field_section Γ C fun π x => (X π x).x) →
    SublatticeShiftAndTailConditions w → compatible_field_section Γ C φ → matrix_abs_value Γ fun π x => φ π x ∈ (X π x).R (w π) 0
  filtered_piece_le_homogeneous_image {Γ : AnalyticLocalSection} {C} {J : Γ.P → Type} {φ} {X : ∀ π x, Frame ℂ (C π x).K} {w : Γ.P → ℕ} : TranscendentalParameter Γ C →
    (compatible_field_section Γ C fun π x => (X π x).x) → SublatticeShiftAndTailConditions w → subgroup_growth_condition J → coordinate_family_compatible Γ C J φ →
      matrix_abs_value Γ fun π x => Submodule.span ℂ (Set.range (φ π x)) = (X π x).R (w π) 0
  prime_matrix_condition_of_siegel_geometry {Γ : AnalyticLocalSection} {C} {g : Γ.P → ℕ} : TranscendentalParameter Γ C → SublatticeShiftAndTailConditions g → matrix_abs_value Γ fun π x => prime_matrix_condition_of_siegel_geometry ℂ (C π x).K = g π
  pointwise_sum_mem {Γ : AnalyticLocalSection} {C φ} {ψ : ∀ π x, Place_1 ℂ (C π x).K → ℂ} : TranscendentalParameter Γ C → compatible_field_section Γ C φ → (∀ π x, φ π x ≠ 0) →
    (∀ (Γ' : AnalyticLocalSection) (ρ : Hom Γ' Γ) Q, place_family_compatible Γ' (ρ.transcendental_second_coordinate C) Q → scalar_family_condition Γ' fun π x => ψ (ρ.par π) (ρ.pt x) (Q π x)) →
      scalar_family_condition Γ fun π x => ∑ᶠ (y : Place_1 ℂ (C π x).K) (_ : y.finrank_le_sum_local_contributions 1 (φ π x)), ψ π x y

def local_section_relation (Γ : AnalyticLocalSection) (R : ∀ π, Γ.X π → ComplexFieldWithCoordinates → Prop) : Prop := ∀ (Γ' : AnalyticLocalSection) (ρ : Hom Γ' Γ) C, TranscendentalParameter Γ' C →
  matrix_abs_value Γ' fun π x => R (ρ.par π) (ρ.pt x) (C π x)

structure ComplexFieldSelection : Prop where
  ex {Γ : AnalyticLocalSection} {R} {n : Γ.P → ℕ} : SublatticeShiftAndTailConditions n → local_section_relation Γ R → matrix_abs_value Γ fun π x => ∃ C : ComplexFieldWithCoordinates, C.PolynomialGrowthFiltration (n π) ∧ R π x C
  list (G : MvPolynomial (Fin 2) ℂ) : G ≠ 0 → ∃ (m : ℕ) (T : Fin m → ComplexFieldWithCoordinates), ∀ C : ComplexFieldWithCoordinates, aeval C.z G = 0 →
    ∃ i, ∀ Γ R, local_section_relation Γ R → ∀ π x, R π x C ↔ R π x (T i)
  all {P : Type} [Pol_100 P] {n : P → ℕ} : SublatticeShiftAndTailConditions n → ∃ (Γ : AnalyticLocalSection) (ρ : Hom Γ (.exists_valuation_adapted_coordinates P)) (C : _), TranscendentalParameter Γ C ∧
    ∃ s : P → Γ.P, SublatticeShiftAndTailConditions s ∧ (∀ π, ρ.par (s π) = π) ∧ ∀ π (C₀ : ComplexFieldWithCoordinates), C₀.PolynomialGrowthFiltration (n π) → ∃ x : Γ.X (s π), C _ x = C₀

def polynomial_generator_condition_3 : Prop := Bou_101 → intermediate_field_polynomial_condition_8
def parameter_interpolation_condition : Prop := Bou_101 → intermediate_field_polynomial_condition_8 → submodule_model_field_polynomial_condition
def polynomial_extension_condition_6 : Prop := Bou_101 → intermediate_field_polynomial_condition_8 → plane_relation_degree_and_genus_bounds
def intermediate_field_degree_condition_28 : Prop := Bou_101 → PredicateClosureAxioms → AnalyticGraphCriterion → BivariateEncodingLaws
def polynomial_relation_condition_14 : Prop := Bou_101 → intermediate_field_polynomial_condition_8 → plane_relation_degree_and_genus_bounds → BivariateEncodingLaws → SubmoduleLimitModel
def polynomial_abs_bound_of_valuation_chain : Prop := Bou_101 → intermediate_field_polynomial_condition_8 → BivariateEncodingLaws → polynomial_absolute_value_bound
def intermediate_polynomial_condition_56 : Prop := PredicateClosureAxioms → AnalyticGraphCriterion → intermediate_field_polynomial_condition_8 → plane_relation_degree_and_genus_bounds → BivariateEncodingLaws → SubmoduleLimitModel → LocalSectionElimination
def polynomial_adjoin_condition : Prop := Bou_101 → PredicateClosureAxioms → AnalyticGraphCriterion → intermediate_field_polynomial_condition_8 → submodule_model_field_polynomial_condition → plane_relation_degree_and_genus_bounds → polynomial_absolute_value_bound → LocalSectionElimination → TranscendentalParameterRules
def intermediate_field_polynomial_condition_43 : Prop := Bou_101 → PredicateClosureAxioms → AnalyticGraphCriterion → intermediate_field_polynomial_condition_8 → submodule_model_field_polynomial_condition → SubmoduleLimitModel → polynomial_absolute_value_bound → TranscendentalParameterRules → PlacePredicateRules
def parameter_polynomial_condition : Prop := Bou_101 → PredicateClosureAxioms → AnalyticGraphCriterion → intermediate_field_polynomial_condition_8 → submodule_model_field_polynomial_condition → plane_relation_degree_and_genus_bounds → TranscendentalParameterRules → PlacePredicateRules → TranscendentalSectionHypotheses
def polynomial_representation_condition_7 : Prop := PredicateClosureAxioms → AnalyticGraphCriterion → BivariateEncodingLaws → ComplexFieldSelection

end w_arith.EffectiveForm_1
