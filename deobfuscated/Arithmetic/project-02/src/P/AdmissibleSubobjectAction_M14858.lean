import P.ArithmeticAction_M35682

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2.WeightedIndependence

open Module Finset
open scoped NNReal Classical

set_option linter.unusedVariables false

def eigenspace_rank_and_decomposition_laws : Prop := ∀ (L V : Type) [Field L] [AddCommGroup V] [Module L V] (e : ℕ) (ζ : L) (T : End L V)
  (W : Submodule L V), PeriodicSubmodule e ζ T W → ∑ j ∈ range e, encard_ge_of_short_vector ζ T W j = finrank L W ∧
  ⨆ j ∈ range e, W ⊓ T.eigenspace (ζ ^ j) = W ∧
  ∀ (ι : Type) [Fintype ι] (v : ι → V) (k : ι → ℕ), LinearIndependent L v → (∀ i, v i ∈ W) →
    (∀ i, T (v i) = ζ ^ k i • v i) → ∑ i, ((k i % e : ℕ) : ℝ) / e ≤ submodule_spectral_weight e ζ T W ∧
      (Submodule.span L (Set.range v) = W → submodule_spectral_weight e ζ T W = ∑ i, ((k i % e : ℕ) : ℝ) / e ∧
        eventually_analytic_orbit_relation e ζ T W = (univ.filter fun i => k i % e ≠ 0).card)

def modular_independence_condition_3 : Prop := ∀ (L V V' : Type) [Field L] [AddCommGroup V] [Module L V] [AddCommGroup V'] [Module L V']
  (e : ℕ) (ζ : L) (T : End L V) (T' : End L V') (W : Submodule L V) (f : V →ₗ[L] V'), PeriodicSubmodule e ζ T W →
  (∀ v ∈ W, f (T v) = T' (f v)) → PeriodicSubmodule e ζ T (W ⊓ LinearMap.ker f) ∧ PeriodicSubmodule e ζ T' (W.map f) ∧
    ∀ j, encard_ge_of_short_vector ζ T W j = encard_ge_of_short_vector ζ T (W ⊓ LinearMap.ker f) j + encard_ge_of_short_vector ζ T' (W.map f) j

def modular_span_condition : Prop := ∀ (L V ι : Type) [Field L] [AddCommGroup V] [Module L V] [Fintype ι] (ζ : L) (T : End L V)
  (W : ι → Submodule L V), iSupIndep W → (∀ i, Module.Finite L (W i)) → (∀ i, ∀ v ∈ W i, T v ∈ W i) →
    ∀ j, encard_ge_of_short_vector ζ T (⨆ i, W i) j = ∑ i, encard_ge_of_short_vector ζ T (W i) j

def modular_rank_condition : Prop := ∀ (L V : Type) [Field L] [AddCommGroup V] [Module L V] (e : ℕ) (ζ : L) (T : End L V) (o : ℕ)
  (W : ZMod (o + 2) → Submodule L V), PeriodicSubmodule e ζ T (⨆ i, W i) → o + 2 ∣ e → iSupIndep W →
  (∀ i, ∀ v ∈ W i, T v ∈ W (i + 1)) → (finrank L ↥(⨆ i, W i) : ℝ) ≤ 4 * submodule_spectral_weight e ζ T (⨆ i, W i)

def ResidueMeasureFamily : Prop := ∀ (L V ι : Type) [Field L] [AddCommGroup V] [Module L V] [Fintype ι] (e : ℕ) (ζ : L)
  (T : End L V) (W : ι → Submodule L V) (σ : Equiv.Perm ι), PeriodicSubmodule e ζ T (⨆ i, W i) → σ ^ e = 1 → iSupIndep W →
  (∀ i, ∀ v ∈ W i, T v ∈ W (σ i)) → ∃ B : ℝ, submodule_spectral_weight e ζ T (⨆ i, W i) = ∑ i with σ i = i, submodule_spectral_weight e ζ T (W i) + B ∧
    eventually_analytic_orbit_relation e ζ T (⨆ i, W i) ≤ ∑ i with σ i = i, eventually_analytic_orbit_relation e ζ T (W i) + 4 * B ∧
    ∑ i with σ i ≠ i, (finrank L (W i) : ℝ) ≤ 4 * B

def WeightedSequenceRelations : Prop := ∀ (L α : Type) [Field L] (e : ℕ) (ζ : L) (E : Finset α) (nonproportional_of_distinct_unit_residues : α → α) (π : Equiv.Perm α),
  0 < e → IsPrimitiveRoot ζ e → π ^ e = 1 →
  (∀ β ∈ E, π β ∈ E ∧ nonproportional_of_distinct_unit_residues β ∈ E ∧ nonproportional_of_distinct_unit_residues β ≠ β ∧ nonproportional_of_distinct_unit_residues (nonproportional_of_distinct_unit_residues β) = β ∧ nonproportional_of_distinct_unit_residues (π β) = π (nonproportional_of_distinct_unit_residues β)) →
    eventually_analytic_orbit_relation e ζ (LinearMap.funLeft L L π.symm) (encard_bounded_polynomial_pairs_le L E nonproportional_of_distinct_unit_residues) ≤
      4 * submodule_spectral_weight e ζ (LinearMap.funLeft L L π.symm) (encard_bounded_polynomial_pairs_le L E nonproportional_of_distinct_unit_residues) ∧
    ((E.filter fun β => π β ≠ β ∧ π β ≠ nonproportional_of_distinct_unit_residues β).card : ℝ) ≤ 8 * submodule_spectral_weight e ζ (LinearMap.funLeft L L π.symm) (encard_bounded_polynomial_pairs_le L E nonproportional_of_distinct_unit_residues)

def IntegralZeroSetBounds : Prop := ∀ (n D : ℕ) (m : ℕ → ℕ), 2 ≤ n → n ≤ 16 * (D + 1) → ∑ i ∈ range n, m i = D →
  (∀ i, 3 * n * m i ≤ 3 * n + 4 * D) → n * ∑ i ∈ Ico 1 n, m i ≤ 2000 * ∑ i ∈ range n, m i * i ∧
    (4000 ≤ D → 2 * n ≤ ∑ i ∈ range n, m i * i)

def modular_basis_condition : Prop := ∀ (n r d g s : ℕ) (O : Finset ℕ), 0 < r → r < n → 0 < d → d + 2 = 2 * g + s →
  O.card + 1 = d + g → (∀ j ∈ O, 1 ≤ j ∧ j + s ≤ 2 * d + 1) → (∀ j, 1 ≤ j → j < d → j ∈ O) → (g = 1 → 2 ∈ O) →
  (n ≤ d ∨ (∃ o, o ∣ n ∧ n = d + o ∧ 2 ≤ s ∧ s - 1 ∣ n) ∨ (s = 1 ∧ (n ≤ 3 * d ∨ n ≤ 2 * d + 4))) →
    n ≤ r + ∑ j ∈ O, j * r % n ∨ (g = 1 ∧ d = 1 ∧ n ≤ 4 * r + ∑ j ∈ O, j * r % n) ∨
      (n = 3 ∧ s = 4 ∧ d = 2) ∨ (n = 2 ∧ s = 3 ∧ d = 1)

def FinitePrefixPermutation : Prop := ∀ (L K K' : Type) [Field L] [Field K] [Field K'] [Algebra L K] [Algebra L K'] [IsCurveFunctionField L K]
  [IsCurveFunctionField L K'] (X : Frame L K) (X' : Frame L K') (φ : K ≃ₐ[L] K'), X'.D (φ X.x) ≠ 0 ∧
  (∀ f, X'.D (φ f) = φ (X.D f) * X'.D (φ X.x)) ∧
  ∀ (P : Place_1 L K) (P' : Place_1 L K'), P' = P.eventually_siegel_family_estimate ⟨φ.toRingEquiv, .refl L, φ.commutes⟩ →
    (∀ q, q ≠ 0 → P'.valuation_pow_degree_le_of_total_degree_le (φ q * X'.D (φ X.x) ^ 2) + 2 * X'.K P' = P.valuation_pow_degree_le_of_total_degree_le q + 2 * X.K P) ∧
    ∀ q, P.finrank_le_sum_local_contributions (-(2 * X.K P + 2)) q →
      P'.val (φ q * X'.D (φ X.x) ^ 2 * (P'.exists_bounded_homogeneous_reduction / X'.D P'.exists_bounded_homogeneous_reduction) ^ 2) = P.val (q * (P.exists_bounded_homogeneous_reduction / X.D P.exists_bounded_homogeneous_reduction) ^ 2)

def AdmissibleSubobjectAction : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K] [IsCurveFunctionField L K] (X : Frame L K),
  (∀ P : Place_1 L K, arithmeticAction_1 1 P = P ∧ eventually_exists_algebraic_model 1 P = 1) ∧ pull X 1 = 1 ∧ ∀ φ ψ : K ≃ₐ[L] K,
    (∀ P, arithmeticAction_1 (φ * ψ) P = arithmeticAction_1 φ (arithmeticAction_1 ψ P)) ∧ pull X (φ * ψ) = pull X φ * pull X ψ ∧
    (∀ n : ℕ, arithmeticAction_1 (φ ^ n) = (arithmeticAction_1 φ)^[n] ∧ pull X (φ ^ n) = pull X φ ^ n) ∧ Function.Bijective (arithmeticAction_1 φ) ∧
    (∀ P f, (arithmeticAction_1 φ P).valuation_pow_degree_le_of_total_degree_le (φ f) = P.valuation_pow_degree_le_of_total_degree_le f ∧ (arithmeticAction_1 φ P).val (φ f) = P.val f) ∧
    (IsOfFinOrder φ → ∀ P, 0 < eve_101 φ P ∧ eve_101 φ P ∣ orderOf φ) ∧
    ∀ P, arithmeticAction_1 φ P = P → (∀ f, f ≠ 0 → P.valuation_pow_degree_le_of_total_degree_le (φ f / f) = 0 ∧ P.val (φ f / f) = eventually_exists_algebraic_model φ P ^ P.valuation_pow_degree_le_of_total_degree_le f) ∧
      (∀ q, q ≠ 0 → P.valuation_pow_degree_le_of_total_degree_le (pull X φ q / q) = 0 ∧ P.val (pull X φ q / q) = eventually_exists_algebraic_model φ P ^ (P.valuation_pow_degree_le_of_total_degree_le q + 2 * X.K P + 2)) ∧
      (arithmeticAction_1 ψ P = P → eventually_exists_algebraic_model (φ * ψ) P = eventually_exists_algebraic_model φ P * eventually_exists_algebraic_model ψ P)

def boundary_flag_condition : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K] [IsCurveFunctionField L K] (φ : K ≃ₐ[L] K)
  (P : Place_1 L K), IsOfFinOrder φ → arithmeticAction_1 φ P = P → IsPrimitiveRoot (eventually_exists_algebraic_model φ P) (orderOf φ)

def finite_order_automorphism_hurwitz_formula : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K] [IsCurveFunctionField L K] (φ : K ≃ₐ[L] K),
  IsOfFinOrder φ → ∃ (h : ℕ) (Z : Finset (Place_1 L K)), (∀ P, P ∈ Z ↔ eve_101 φ P ≠ orderOf φ) ∧
    2 * (prime_matrix_condition_of_siegel_geometry L K : ℤ) - 2 = orderOf φ * (2 * (h : ℤ) - 2) + ∑ P ∈ Z, (((orderOf φ / eve_101 φ P : ℕ) : ℤ) - 1)

def FunctionFieldFrameBounds : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K] [IsCurveFunctionField L K] (φ : K ≃ₐ[L] K),
  IsOfFinOrder φ → ∀ Q, eve_101 φ Q < orderOf φ → eve_101 φ Q ≤ 2 * prime_matrix_condition_of_siegel_geometry L K + 2 ∧
    ∀ P, arithmeticAction_1 φ P = P → P ≠ Q → eve_101 φ Q ≤ 2 * prime_matrix_condition_of_siegel_geometry L K + 1

def complex_matrix_condition_4 : Prop := divisor_frame_criterion fun L K _ _ _ _ E φ _ _ d s => ∃ (h : ℕ) (R : Finset (Place_1 L K)),
  (d : ℤ) = orderOf φ * (2 * (h : ℤ) - 2) + ∑ Q ∈ R, ((orderOf φ : ℤ) - (1 - E Q) * eve_101 φ Q) ∧
  (s : ℤ) = ∑ Q ∈ R, E Q * eve_101 φ Q ∧ (∀ Q ∈ R, E Q = 1 ∨ eve_101 φ Q < orderOf φ) ∧
  ∀ P, E P = 1 → arithmeticAction_1 φ P = P → P ∈ R

def divisor_frame_order_le_sixteen_mul_degree : Prop := divisor_frame_criterion fun _ _ _ _ _ _ _ φ _ _ d _ => orderOf φ ≤ 16 * d

def zmod_linear_independence_condition : Prop := divisor_frame_criterion fun _ _ _ _ _ _ E φ _ _ d s => ∀ P, E P = 1 → arithmeticAction_1 φ P = P → orderOf φ ≤ d ∨
  (∃ o, o ∣ orderOf φ ∧ orderOf φ = d + o ∧ ∃ Q, E Q = 1 ∧ s = eve_101 φ Q + 1) ∨
  (s = 1 ∧ (orderOf φ ≤ 3 * d ∨ orderOf φ ≤ 2 * d + 4))

def place_order_independence_and_dimension : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K] [IsCurveFunctionField L K] (P : Place_1 L K),
  (∀ (ι : Type) (v : ι → K), (∀ i, v i ≠ 0) → (Function.Injective fun i => P.valuation_pow_degree_le_of_total_degree_le (v i)) → LinearIndependent L v) ∧
  ∀ W : Submodule L K, Module.Finite L W →
    ∃ O : Finset ℤ, O.card = finrank L W ∧ ∀ j, j ∈ O ↔ ∃ q ∈ W, q ≠ 0 ∧ P.valuation_pow_degree_le_of_total_degree_le q = j

def periodic_pullback_rank_and_weights : Prop := divisor_frame_criterion fun L K _ _ _ X E φ e ζ d s => PeriodicSubmodule e ζ (pull X φ) (X.R 2 E) ∧
  finrank L (X.R 2 E) + 1 = d + prime_matrix_condition_of_siegel_geometry L K ∧ ((2 : ℤ) • X.K + E).finrank_adjoin_le_card_of_galois_labels + s = 2 * d ∧
  ∀ j, encard_ge_of_short_vector ζ (pull X φ) (X.R 2 E) j ≠ 0 → e ∣ j * orderOf φ

def divisor_frame_order_rank_bound : Prop := divisor_frame_criterion fun L _ _ _ _ X E φ _ ζ _ _ => ∀ j,
  3 * orderOf φ * encard_ge_of_short_vector ζ (pull X φ) (X.R 2 E) j ≤ 3 * orderOf φ + 4 * finrank L (X.R 2 E)

def CountingScaleBounds : Prop := divisor_frame_criterion fun _ _ _ _ _ X E φ e ζ d _ =>
  eventually_analytic_orbit_relation e ζ (pull X φ) (X.R 2 E) ≤ 2000 * submodule_spectral_weight e ζ (pull X φ) (X.R 2 E) ∧
    (φ ≠ 1 → 5000 ≤ d → 2 ≤ submodule_spectral_weight e ζ (pull X φ) (X.R 2 E))

def ideal_growth_bound : Prop := divisor_frame_criterion fun L K _ _ _ X E _ _ _ d s => ∀ P, E P = 1 → ∃ O : Finset ℕ,
  O.card + 1 = d + prime_matrix_condition_of_siegel_geometry L K ∧ (∀ j ∈ O, 1 ≤ j ∧ j + s ≤ 2 * d + 1) ∧ (∀ j, 1 ≤ j → j < d → j ∈ O) ∧
  (prime_matrix_condition_of_siegel_geometry L K = 1 → 2 ∈ O) ∧ ∀ j ∈ O, ∃ q ∈ X.R 2 E, q ≠ 0 ∧ P.valuation_pow_degree_le_of_total_degree_le q + 2 * X.K P + 2 = j

def NormalizedMomentBounds : Prop := divisor_frame_criterion fun _ _ _ _ _ X E φ e ζ _ _ => ∀ P k (O : Finset ℕ), arithmeticAction_1 φ P = P → eventually_exists_algebraic_model φ P = ζ ^ k →
  (∀ j ∈ O, ∃ q ∈ X.R 2 E, q ≠ 0 ∧ P.valuation_pow_degree_le_of_total_degree_le q + 2 * X.K P + 2 = j) →
    ∑ j ∈ O, ((j * k % e : ℕ) : ℝ) / e ≤ submodule_spectral_weight e ζ (pull X φ) (X.R 2 E)

def PolynomialIdentityWitness : Prop := divisor_frame_criterion fun L K _ _ _ X E φ e ζ d _ => φ ≠ 1 → ∀ P (k : ℕ), E P = 1 → arithmeticAction_1 φ P = P →
  eventually_exists_algebraic_model φ P = ζ ^ k → 1 ≤ (k : ℝ) / e + submodule_spectral_weight e ζ (pull X φ) (X.R 2 E) ∨
    (prime_matrix_condition_of_siegel_geometry L K = 1 ∧ d = 1 ∧ 1 ≤ 4 * ((k : ℝ) / e) + submodule_spectral_weight e ζ (pull X φ) (X.R 2 E)) ∨
    (1 / 4 ≤ (k : ℝ) / e ∧ ∃ Q, E Q = 1 ∧ eve_101 φ Q = 3) ∨
    (1 / 2 ≤ (k : ℝ) / e ∧ φ ^ 2 = 1 ∧ ∃ Q, E Q = 1 ∧ eve_101 φ Q = 2)

def SchemeSetting_1 : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K] [IsCurveFunctionField L K] (X : Frame L K)
  (P Q : Place_1 L K), prime_matrix_condition_of_siegel_geometry L K = 0 → P ≠ Q →
  (∀ φ : K ≃ₐ[L] K, (arithmeticAction_1 φ P = P → arithmeticAction_1 φ Q = Q → eventually_exists_algebraic_model φ P * eventually_exists_algebraic_model φ Q = 1) ∧ (arithmeticAction_1 φ P = Q → arithmeticAction_1 φ Q = P → φ ^ 2 = 1)) ∧
  ∃ y : K, X.R 2 (.single P 2 + .single Q 2) = L ∙ y ∧ P.val (y * (P.exists_bounded_homogeneous_reduction / X.D P.exists_bounded_homogeneous_reduction) ^ 2) = 1 ∧
    Q.val (y * (Q.exists_bounded_homogeneous_reduction / X.D Q.exists_bounded_homogeneous_reduction) ^ 2) = 1

def modular_reduction_condition_1 : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K] [IsCurveFunctionField L K] (X : Frame L K) (E : CartierDivisor L K),
  (∀ P, E P = 0 ∨ E P = 1) → 0 < (X.K + E).finrank_adjoin_le_card_of_galois_labels → ∀ P, E P = 1 →
    ∃ q ∈ X.R 2 (E + .single P 1), P.val (q * (P.exists_bounded_homogeneous_reduction / X.D P.exists_bounded_homogeneous_reduction) ^ 2) = 1

def modular_independence_condition : Prop := monodromy_multiplicity_criterion fun L _ S G e ζ _ => G.σ ^ e = 1 ∧ G.π ^ e = 1 ∧
  (∀ (k : ℕ) β, ((G.π ^ k) β).1 = (G.σ ^ k) β.1 ∧ (G.π ^ k) (S.adj_100 β) = S.adj_100 ((G.π ^ k) β)) ∧
  (∀ β, (G.π β ∈ S.filtration_data_of_injective_cast ↔ β ∈ S.filtration_data_of_injective_cast) ∧ (G.π β ∈ S.level_seven_fiber_relations ↔ β ∈ S.level_seven_fiber_relations)) ∧
  (∀ β ∈ S.level_seven_fiber_relations, S.nonproportional_of_distinct_unit_residues (G.π β) = G.π (S.nonproportional_of_distinct_unit_residues β)) ∧ (∀ (k : ℕ) i, (G.σ ^ k) i = i → ∃ φ, G.EtaleSolution k i φ) ∧
  (∀ k i φ, G.EtaleSolution k i φ → (∀ ψ, G.EtaleSolution k i ψ → ψ = φ) ∧ (∀ m, G.EtaleSolution (k * m) i (φ ^ m)) ∧
    (0 < S.d i → CyclicInvariantDivisor (S.X i) (S.component_divisor i) φ e ζ (S.d i).toNat (S.val i))) ∧ ((∀ i, G.bou_100 i) → G.Φ = 1)

def periodic_section_action_and_fiber_compatibility : Prop := monodromy_multiplicity_criterion fun L _ S G e ζ _ => PeriodicSubmodule e ζ G.T (S.FilteredRationalSection 2 0) ∧ G.T ^ e = 1 ∧
  (∀ i, ∀ q ∈ weighted_sum_on_count_fibre S i, G.T q ∈ weighted_sum_on_count_fibre S (G.σ i)) ∧
  (∀ i φ, G.EtaleSolution 1 i φ → ∀ y, G.T (Pi.single i y) = Pi.single i (pull (S.X i) φ y)) ∧
  ∀ q ∈ S.FilteredRationalSection 2 0, ∀ β ∈ S.filtration_data_of_injective_cast,
    (G.π β).2.val (G.T q (G.π β).1 * S.gen (G.π β) ^ (2 : ℤ)) = β.2.val (q β.1 * S.gen β ^ (2 : ℤ))

def GradedCoefficientSystem : Prop := ∀ (L : Type) [Field L] (S : FiniteFieldFamily L), S.valuative_submodule_condition → ∃ f : (∀ i, S.K i) →ₗ[L] (S.monodromy_comparison_condition → L),
  (∀ q ∈ S.FilteredRationalSection 2 0, ∀ β, f q β = if β ∈ S.level_seven_fiber_relations then β.2.val (q β.1 * S.gen β ^ (2 : ℤ)) else 0) ∧
  S.FilteredRationalSection 2 0 ⊓ LinearMap.ker f = ⨆ i, weighted_sum_on_count_fibre S i ∧ (S.FilteredRationalSection 2 0).map f = encard_bounded_polynomial_pairs_le L S.level_seven_fiber_relations S.nonproportional_of_distinct_unit_residues ∧
  ∀ i, S.d i = 0 → weighted_sum_on_count_fibre S i = ⊥

def ParameterFamilyControl : Prop := monodromy_multiplicity_criterion fun L _ S G e ζ _ => eventually_analytic_orbit_relation e ζ G.T (S.FilteredRationalSection 2 0) ≤ 2000 * G.A e ζ ∧
  (∀ i φ, G.EtaleSolution 1 i φ → 0 < S.d i → submodule_spectral_weight e ζ (pull (S.X i) φ) ((S.X i).R 2 (S.component_divisor i)) ≤ G.A e ζ) ∧
  (∀ i, ¬G.bou_100 i → 5000 ≤ S.d i → 2 ≤ G.A e ζ) ∧ (G.exists_full_root_presentation.card : ℝ) ≤ 8 * G.A e ζ

def paired_etale_solution_product_relations : Prop := monodromy_multiplicity_criterion fun _ _ S G _ ζ lam => ∀ β ∈ S.level_seven_fiber_relations,
  (∀ k φ φ', (G.π ^ k) β = β → G.EtaleSolution k β.1 φ → G.EtaleSolution k (S.nonproportional_of_distinct_unit_residues β).1 φ' →
    eventually_exists_algebraic_model φ β.2 * eventually_exists_algebraic_model φ' (S.nonproportional_of_distinct_unit_residues β).2 = ζ ^ (k * (lam β + lam (S.nonproportional_of_distinct_unit_residues β)))) ∧
  ∀ φ, G.π β = S.nonproportional_of_distinct_unit_residues β → G.EtaleSolution 2 β.1 φ → eventually_exists_algebraic_model φ β.2 = ζ ^ (lam β + lam (S.nonproportional_of_distinct_unit_residues β))

def bounded_embedding_set : Prop := monodromy_multiplicity_criterion fun _ _ S G e _ lam => ∀ β ∈ S.level_seven_fiber_relations,
  (G.bou_100 β.1 → G.bou_100 (S.nonproportional_of_distinct_unit_residues β).1 → 1 ≤ exists_monic_annihilator_of_commute S e lam β) ∧ (G.bou_100 (S.nonproportional_of_distinct_unit_residues β).1 → G.π β = β) ∧
  (β ∉ G.exists_full_root_presentation → (G.bou_100 β.1 ∨ S.d β.1 < 5000) → (G.bou_100 (S.nonproportional_of_distinct_unit_residues β).1 ∨ S.d (S.nonproportional_of_distinct_unit_residues β).1 < 5000) →
    1 / 10 ^ 11 ≤ exists_monic_annihilator_of_commute S e lam β)

def modular_lift_condition_1 : Prop := monodromy_multiplicity_criterion fun L _ S G e ζ lam => ∀ β ∈ S.level_seven_fiber_relations, ¬G.bou_100 β.1 → G.bou_100 (S.nonproportional_of_distinct_unit_residues β).1 →
  1 ≤ exists_monic_annihilator_of_commute S e lam β + G.A e ζ ∨ (prime_matrix_condition_of_siegel_geometry L (S.K β.1) = 1 ∧ S.d β.1 = 1 ∧ 1 ≤ 4 * exists_monic_annihilator_of_commute S e lam β + G.A e ζ) ∨
  (1 / 2 ≤ exists_monic_annihilator_of_commute S e lam β ∧ ∃ β' ∈ S.level_seven_fiber_relations, β'.1 = β.1 ∧ (S.nonproportional_of_distinct_unit_residues β').1 = β.1 ∧ 1 ≤ exists_monic_annihilator_of_commute S e lam β')

def specialization_criterion : Prop := ∀ (L : Type) [Field L] (S : FiniteFieldFamily L), S.valuative_submodule_condition → S.LocalSiegelChart →
  (∀ s : Set S.ι, (∃ i ∈ s, 0 < S.d i) → (∃ i ∉ s, 0 < S.d i) → ∃ β ∈ S.level_seven_fiber_relations, β.1 ∉ s ∧ (S.nonproportional_of_distinct_unit_residues β).1 ∈ s) ∧
  (S.filtration_data_of_injective_cast = ∅ → ∀ i, 0 < S.d i) ∧ (S.filtration_data_of_injective_cast ≠ ∅ → ∃ β ∈ S.level_seven_fiber_relations, (S.nonproportional_of_distinct_unit_residues β).1 ≠ β.1 ∨ S.d β.1 = ∑ i, S.d i) ∧
  ∀ c : ℤ, (∀ i, S.d i < c) → c ≤ ∑ i, S.d i → ∑ i, S.d i ≤ c * S.level_seven_fiber_relations.card

def modular_relation_condition : Prop := ∀ (L : Type) [Field L] (S : FiniteFieldFamily L) (l : S.monodromy_comparison_condition → ℝ) (p : ℝ), S.valuative_submodule_condition →
  (∀ β ∈ S.level_seven_fiber_relations, 0 ≤ l β ∧ l (S.nonproportional_of_distinct_unit_residues β) = l β) → (p ≤ 0 ∨ p ≤ (∑ β ∈ S.level_seven_fiber_relations, l β) / 4 ∨
    (∃ β ∈ S.level_seven_fiber_relations, ((S.nonproportional_of_distinct_unit_residues β).1 ≠ β.1 ∨ 2 ≤ S.d β.1) ∧ p ≤ l β) ∨
    ∃ β ∈ S.level_seven_fiber_relations, ∃ β' ∈ S.level_seven_fiber_relations, (S.nonproportional_of_distinct_unit_residues β).1 ≠ β.1 ∧ β'.1 = β.1 ∧ (S.nonproportional_of_distinct_unit_residues β').1 = β.1 ∧ p ≤ l β / 2 + 3 / 4 * l β') →
      weighted_dimension_bound_1 S l p

def PrincipalPartBasis : Prop := monodromy_multiplicity_criterion fun _ _ S G e ζ lam => 10 ^ 20 ≤ ∑ i, S.d i → (S.filtration_data_of_injective_cast ≠ ∅ ∨ G.Φ ≠ 1) →
  weighted_dimension_bound_1 S (exists_monic_annihilator_of_commute S e lam) (1 - G.A e ζ) ∧ (2 ≤ G.A e ζ ∨ ∃ β ∈ S.level_seven_fiber_relations, 1 / 10 ^ 11 ≤ exists_monic_annihilator_of_commute S e lam β)

def modular_dimension_condition_1 : Prop := uniform_local_section_property fun _ _ _ _ _ _ _ _ _ C b _ M => ∃ N', local_section_bound C b M N'

def automorphism_power_ratio_congruence : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), TrivialPolynomialReduction L t →
  ∀ (N N' : IterateUpperBound L t) (b : AbsoluteValueExtensionPoint L t), (∃ e u ζ γ, SublatticeShiftAndTailConditions N N' b e u ζ γ) ∧ ∀ e u ζ γ, SublatticeShiftAndTailConditions N N' b e u ζ γ →
    ∀ (k n : ℕ) (c : Ω), c ≠ 0 → eta_100 (b.1 c) = n * eta_100 (b.1 u) →
      b.1 ((γ ^ k) c / c - algebraMap L Ω (ζ ^ (k * n))) < 1

def integer_polynomial_pair_condition : Prop := uniform_local_section_property fun _ Ω _ _ _ _ _ _ _ C b S M => ∀ γ : Ω ≃ₐ[C.N.1] Ω, b.TranslatedFrame γ b →
  ∃ G : ProductFieldAutomorphism S, (∀ k, CompatibleValuationFamily M (symplectic_similitude_product_transport C (γ ^ k)) G k) ∧ ∀ β, M.sum_nat_abs_coeff_le (G.π β) = M.sum_nat_abs_coeff_le β

def modular_kernel_condition_1 : Prop := local_section_principle fun L Ω F _ _ _ _ _ _ _ b S M => ∀ (j : SemilinearFieldEquiv Ω F F) (G : ProductFieldAutomorphism S) (k : ℕ),
  CompatibleValuationFamily M j G k → ∀ β ∈ S.filtration_data_of_injective_cast, ∀ φ φ' (c : Ω) (η : L), (G.π ^ k) β = β → (G.π ^ k) (S.adj_100 β) = S.adj_100 β →
  G.EtaleSolution k β.1 φ → G.EtaleSolution k (S.adj_100 β).1 φ' → M.par β * M.par (S.adj_100 β) = algebraMap Ω F c →
  b (j.τ c / c - algebraMap L Ω η) < 1 → eventually_exists_algebraic_model φ β.2 * eventually_exists_algebraic_model φ' (S.adj_100 β).2 = η

def cusp_norm_reduction_linearity : Prop := local_section_principle fun L Ω F _ _ _ _ _ _ X b S M =>
  (∀ (j : SemilinearFieldEquiv Ω F F) (G : ProductFieldAutomorphism S), CompatibleValuationFamily M j G 1 → j.σ X.x = X.x → ∀ q, (∀ i, M.complex_differentiable_iff_antilinear_zero X 2 i q ≤ 1) →
    M.cusp_norm_bounds X 2 (j.σ q) = G.T (M.cusp_norm_bounds X 2 q)) ∧
  ∀ q (a : Ω) (η : L), (∀ i, M.complex_differentiable_iff_antilinear_zero X 2 i q ≤ 1) → b (a - algebraMap L Ω η) < 1 → M.cusp_norm_bounds X 2 (a • q) = η • M.cusp_norm_bounds X 2 q

def modular_residue_family_condition : Prop := local_section_principle fun L Ω F _ _ _ _ _ _ X b S M => S.valuative_submodule_condition → ∀ (r : ℕ) (q : Fin r → F),
  Submodule.span Ω (Set.range q) = X.R 2 0 → valued_family_condition b (frame_valuation X 2 b) q → (∀ j i, M.complex_differentiable_iff_antilinear_zero X 2 i (q j) ≤ 1) ∧
    LinearIndependent L (fun j => M.cusp_norm_bounds X 2 (q j)) ∧
    Submodule.span L (Set.range fun j => M.cusp_norm_bounds X 2 (q j)) = S.FilteredRationalSection 2 0

def modular_image_condition : Prop := uniform_local_section_property fun _ Ω F _ _ _ _ _ _ C b S M => ∀ N' e u ζ γ (G : ProductFieldAutomorphism S), local_section_bound C b M N' →
  SublatticeShiftAndTailConditions C.N N' b e u ζ γ → (∀ k, CompatibleValuationFamily M (symplectic_similitude_product_transport C (γ ^ k)) G k) → (∀ β, M.sum_nat_abs_coeff_le (G.π β) = M.sum_nat_abs_coeff_le β) →
  (∀ β ∈ S.filtration_data_of_injective_cast, ∃ c ∈ N'.1, M.par β * M.par (S.adj_100 β) = algebraMap Ω F c) →
    (∃ lam, Data_1 S G e ζ lam ∧ ∀ β ∈ S.level_seven_fiber_relations, M.value_direct_sum_ge_log_card β = exists_monic_annihilator_of_commute S e lam β * b.exists_adjoin_coeffs_of_valuation_cover C.N) ∧
      (S.filtration_data_of_injective_cast = ∅ → G.Φ = 1 → C.Num_100 b)

def modular_generator_condition : Prop := uniform_local_section_property fun _ Ω F _ _ _ _ _ _ C b S M => ∀ N' e u ζ γ (G : ProductFieldAutomorphism S) (r : ℕ) (q : Fin r → F)
  (c : Fin r → Ω), SublatticeShiftAndTailConditions C.N N' b e u ζ γ → CompatibleValuationFamily M (symplectic_similitude_product_transport C γ) G 1 → PeriodicSubmodule e ζ G.T (S.FilteredRationalSection 2 0) → InvariantSpanningFamily C b q c →
  (∀ j, c j ∈ N'.1) → G.A e ζ * b.exists_adjoin_coeffs_of_valuation_cover C.N = ∑ j, eta_100 (b.1 (c j)) ∧
    eventually_analytic_orbit_relation e ζ G.T (S.FilteredRationalSection 2 0) = (univ.filter fun j => eta_100 (b.1 (c j)) ≠ 0).card

def modular_matrix_condition_5 : Prop := universal_witt_condition fun L Ω F _ _ _ _ _ _ _ C => 10 ^ 20 ≤ prime_matrix_condition_of_siegel_geometry Ω F → ∀ b (r : ℕ) (q : Fin r → F)
  (c : Fin r → Ω), InvariantSpanningFamily C b q c → (∀ p ≤ 0, frame_valuation_bound_1 L C.X b.1 p) ∧ 0 ≤ delta L C.X b.1 ∧
    (univ.filter fun j => eta_100 (b.1 (c j)) ≠ 0).card * b.exists_adjoin_coeffs_of_valuation_cover C.N ≤ 2000 * ∑ j, eta_100 (b.1 (c j)) ∧
    (¬C.Num_100 b → (∀ p ≤ b.exists_adjoin_coeffs_of_valuation_cover C.N - ∑ j, eta_100 (b.1 (c j)), frame_valuation_bound_1 L C.X b.1 p) ∧
      2 * b.exists_adjoin_coeffs_of_valuation_cover C.N ≤ ∑ j, eta_100 (b.1 (c j)) + 10 ^ 12 * delta L C.X b.1)

def derivation_maps_subring_into_valuation_ring : Prop := universal_witt_condition fun _ Ω F _ _ _ _ _ _ _ C => ∀ b r, r + 3 = 3 * prime_matrix_condition_of_siegel_geometry Ω F →
  ∃ (q : Fin r → F) (c : Fin r → Ω), InvariantSpanningFamily C b q c

def field_extension_and_tuple_algebraicity : Prop := universal_witt_condition fun _ Ω F _ _ _ _ _ _ _ C => ∀ b (r : ℕ) (q : Fin r → F) (c : Fin r → Ω),
  InvariantSpanningFamily C b q c →
    drop (C.ν 2 b) (C.hat 2 b) (C.X.R 2 0) ≤ (univ.filter fun j => eta_100 (b.1 (c j)) ≠ 0).card * b.exists_adjoin_coeffs_of_valuation_cover C.N

def modular_coordinate_condition : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), TrivialPolynomialReduction L t → ∀ N : IterateUpperBound L t,
  Isn_100 (iff_exists_bounded_block_data N) ∧ mul_volume_ball_le_lintegral_of_circle_average (iff_exists_bounded_block_data N) = N.analytic_growth_of_local_bounds

def indexed_configuration : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), TrivialPolynomialReduction L t → ∀ N : IterateUpperBound L t,
  (∀ c, (∀ γ : Ω ≃ₐ[N.1] Ω, γ c = c) → c ∈ N.1) ∧ ∀ d : Derivation ℤ Ω Ω, (d t = 0 ∨ d t = 1) →
    (∀ c, ∃ c', d (algebraMap L Ω c) = algebraMap L Ω c') →
      (∀ c ∈ N.1, d c ∈ N.1) ∧ ∀ (γ : Ω ≃ₐ[N.1] Ω) c, d (γ c) = γ (d c)

def derivation_bound_at_distinguished_element : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), TrivialPolynomialReduction L t →
  ∀ (N : IterateUpperBound L t) (b : AbsoluteValueExtensionPoint L t) (d : Derivation ℤ Ω Ω), d t = 1 → (∀ c, d (algebraMap L Ω c) = 0) →
  ∀ w ∈ N.1, eta_100 (b.1 w) = b.exists_adjoin_coeffs_of_valuation_cover N → d w ≠ 0 ∧ eta_100 (b.1 (d w)) = -iff_exists_bounded_block_data N b ∧
    ∀ c ∈ N.1, b.1 c ≤ 1 → b.1 (d c) ≤ b.1 (d w)

def derivation_place_condition : Prop := uniform_derivation_property_1 fun L _ _ _ _ _ _ _ t C _ d₀ d a₀ a => ∀ b : AbsoluteValueExtensionPoint L t, ∀ w ∈ C.N.1,
  eta_100 (b.1 w) = b.exists_adjoin_coeffs_of_valuation_cover C.N → ∀ q ∈ C.X.R 2 0,
    b.1 ((if C.Num_100 b then 1 else w) / d₀ w * translated_coordinate_estimate C.X a₀ q) ≤ C.ν 2 b q ∧
    ∀ i, b.1 (translated_coordinate_estimate C.X (a i) q - d i w / d₀ w * translated_coordinate_estimate C.X a₀ q) ≤ C.ν 2 b q

def elimination_value : Prop := uniform_derivation_property_1 fun _ Ω F _ _ _ _ _ _ C r _ _ a₀ a => admissible_valuation_frame C.X ∧
  (∀ q ∈ C.X.R 2 0, (∀ γ, C.ρ γ q = q) → translated_coordinate_estimate C.X a₀ q ∈ C.N.1 ∧ ∀ i, translated_coordinate_estimate C.X (a i) q ∈ C.N.1) ∧
  (∃ f : F →ₗ[Ω] Ω, (∀ q ∈ C.X.R 2 0, f q = translated_coordinate_estimate C.X a₀ q) ∧ (C.X.R 2 0).map f = ⊤) ∧
  (∃ e : Fin (r + 1) → F, Submodule.span Ω (Set.range e) = C.X.R 2 0) ∧
  ∀ e : Fin (r + 1) → F, Submodule.span Ω (Set.range e) = C.X.R 2 0 → LinearIndependent Ω e ∧ exists_section_derivative_matrix C.X a₀ a e ≠ 0 ∧
    ∀ g : Matrix (Fin (r + 1)) (Fin (r + 1)) Ω, exists_section_derivative_matrix C.X a₀ a (fun i => ∑ j, g i j • e j) = g.det * exists_section_derivative_matrix C.X a₀ a e

def WeightlessPointMass : Prop := uniform_derivation_property_1 fun _ Ω F _ _ _ _ _ _ C r _ _ a₀ a => ∀ b (q e : Fin (r + 1) → F) (c : Fin (r + 1) → Ω),
  InvariantSpanningFamily C b q c → Submodule.span Ω (Set.range e) = C.X.R 2 0 →
    local_derivation_defect C a₀ a e b ≤ (if C.Num_100 b then 0 else b.exists_adjoin_coeffs_of_valuation_cover C.N) - ∑ j, eta_100 (b.1 (c j))

def local_derivation_defect_bounds : Prop := uniform_derivation_property_1 fun L Ω F _ _ _ _ _ _ C r _ _ a₀ a => 10 ^ 20 ≤ prime_matrix_condition_of_siegel_geometry Ω F →
  ∀ e : Fin (r + 1) → F, Submodule.span Ω (Set.range e) = C.X.R 2 0 → ∀ b, frame_valuation_bound_1 L C.X b.1 (local_derivation_defect C a₀ a e b) ∧
    drop (C.ν 2 b) (C.hat 2 b) (C.X.R 2 0) ≤ 2000 * (10 ^ 12 * delta L C.X b.1 - 2 * local_derivation_defect C a₀ a e b) ∧
    ∀ q ∈ C.X.R 2 0, (b.1 (translated_coordinate_estimate C.X a₀ q) : ℝ) ≤
      Real.exp (iff_exists_bounded_block_data C.N b + 10 ^ 12 * delta L C.X b.1 - local_derivation_defect C a₀ a e b) * C.ν 2 b q

def integral_field_extension_condition_2 : Prop := ∀ (L Ω V : Type) [Field L] [Field Ω] [Algebra L Ω] [AddCommGroup V] [Module Ω V] (t : Ω),
  TrivialPolynomialReduction L t → ∀ (ν : AbsoluteValueExtensionPoint L t → V → ℝ≥0) (W : Submodule Ω V) (f : V →ₗ[Ω] Ω) (ψ : AbsoluteValueExtensionPoint L t → ℝ), is_bounded_subspace ν W →
  W.map f = ⊤ → Isn_100 ψ → (∀ b, ∀ v ∈ W, (b.1 (f v) : ℝ) ≤ Real.exp (ψ b) * ν b v) →
    weighted_subspace_height ν W - mul_volume_ball_le_lintegral_of_circle_average ψ ≤ weighted_subspace_height ν (W ⊓ LinearMap.ker f)

def modular_independence_hypothesis_1 : Prop := eigenspace_rank_and_decomposition_laws
def modular_independence_transfer : Prop := eigenspace_rank_and_decomposition_laws → modular_independence_condition_3
def modular_span_hypothesis : Prop := modular_span_condition
def modular_rank_bound : Prop := eigenspace_rank_and_decomposition_laws → modular_rank_condition
def modular_dimension_condition : Prop := eigenspace_rank_and_decomposition_laws → modular_span_condition → modular_rank_condition → ResidueMeasureFamily
def modular_independence_reduction_2 : Prop := eigenspace_rank_and_decomposition_laws → ResidueMeasureFamily → WeightedSequenceRelations
def subobject_modular_independence_condition : Prop := IntegralZeroSetBounds
def modular_basis_hypothesis : Prop := modular_basis_condition
def modular_rank_bound_1 : Prop := Bou_101 → FinitePrefixPermutation
def modular_linear_independence_condition_1 : Prop := Bou_101 → FinitePrefixPermutation → AdmissibleSubobjectAction
def modular_generator_bound : Prop := Bou_101 → AdmissibleSubobjectAction → boundary_flag_condition
def modular_independence_of_admissible_action : Prop := Bou_101 → AdmissibleSubobjectAction → finite_order_automorphism_hurwitz_formula
def frame_bounds_of_action_and_independence : Prop := AdmissibleSubobjectAction → finite_order_automorphism_hurwitz_formula → FunctionFieldFrameBounds
def modular_dependence_criterion : Prop := AdmissibleSubobjectAction → finite_order_automorphism_hurwitz_formula → complex_matrix_condition_4
def modular_coefficient_bound : Prop := AdmissibleSubobjectAction → FunctionFieldFrameBounds → complex_matrix_condition_4 → divisor_frame_order_le_sixteen_mul_degree
def modular_kernel_condition : Prop := AdmissibleSubobjectAction → FunctionFieldFrameBounds → complex_matrix_condition_4 → zmod_linear_independence_condition
def modular_image_condition_1 : Prop := Bou_101 → place_order_independence_and_dimension
def modular_injectivity_criterion : Prop := Bou_101 → FinitePrefixPermutation → AdmissibleSubobjectAction → periodic_pullback_rank_and_weights
def modular_family_condition_2 : Prop := Bou_101 → FinitePrefixPermutation → AdmissibleSubobjectAction → finite_order_automorphism_hurwitz_formula → place_order_independence_and_dimension → periodic_pullback_rank_and_weights → divisor_frame_order_rank_bound
def counting_scale_bounds_of_card_bounds : Prop := eigenspace_rank_and_decomposition_laws → IntegralZeroSetBounds → divisor_frame_order_le_sixteen_mul_degree → periodic_pullback_rank_and_weights → divisor_frame_order_rank_bound → CountingScaleBounds
def residue_ring_linear_independence_condition : Prop := Bou_101 → place_order_independence_and_dimension → periodic_pullback_rank_and_weights → ideal_growth_bound
def normalized_moments_of_invariant_spans : Prop := Bou_101 → eigenspace_rank_and_decomposition_laws → AdmissibleSubobjectAction → place_order_independence_and_dimension → periodic_pullback_rank_and_weights → NormalizedMomentBounds
def modular_generator_bound_1 : Prop := modular_basis_condition → AdmissibleSubobjectAction → boundary_flag_condition → zmod_linear_independence_condition → ideal_growth_bound → NormalizedMomentBounds → PolynomialIdentityWitness
def scheme_setting_of_growth_and_differentials : Prop := Bou_101 → AdmissibleSubobjectAction → SchemeSetting_1
def modular_surjectivity_criterion : Prop := Bou_101 → modular_reduction_condition_1
def modular_family_bound : Prop := Bou_101 → directional_valuation_condition_2 → AdmissibleSubobjectAction → modular_independence_condition
def modular_subspace_condition : Prop := Bou_101 → directional_valuation_condition_2 → FinitePrefixPermutation → modular_independence_condition → periodic_section_action_and_fiber_compatibility
def modular_independence_condition_2 : Prop := Bou_101 → directional_valuation_condition_2 → SchemeSetting_1 → modular_reduction_condition_1 → GradedCoefficientSystem
def parameter_control_of_graded_coefficients : Prop := directional_valuation_condition_2 → eigenspace_rank_and_decomposition_laws → modular_independence_condition_3 → ResidueMeasureFamily → WeightedSequenceRelations → periodic_pullback_rank_and_weights → CountingScaleBounds → modular_independence_condition → periodic_section_action_and_fiber_compatibility →
  GradedCoefficientSystem → ParameterFamilyControl
def modular_quotient_condition : Prop := directional_valuation_condition_2 → AdmissibleSubobjectAction → SchemeSetting_1 → modular_independence_condition → paired_etale_solution_product_relations
def bounded_embedding_set_of_rank_conditions : Prop := directional_valuation_condition_2 → AdmissibleSubobjectAction → boundary_flag_condition → divisor_frame_order_le_sixteen_mul_degree → modular_independence_condition → paired_etale_solution_product_relations → bounded_embedding_set
def modular_linear_map_condition : Prop := directional_valuation_condition_2 → AdmissibleSubobjectAction → PolynomialIdentityWitness → modular_independence_condition → ParameterFamilyControl → paired_etale_solution_product_relations → bounded_embedding_set → modular_lift_condition_1
def modular_matrix_rank_condition : Prop := directional_valuation_condition_2 → specialization_criterion
def modular_determinant_criterion : Prop := directional_valuation_condition_2 → modular_relation_condition
def modular_basis_extension : Prop := directional_valuation_condition_2 → modular_independence_condition → ParameterFamilyControl → bounded_embedding_set → modular_lift_condition_1 → specialization_criterion → modular_relation_condition → PrincipalPartBasis
def modular_linear_independence_condition : Prop := Bou_101 → GaussSumFactorizationData → modular_dimension_condition_1
def modular_span_bound : Prop := ValuationNormMeanHypotheses → automorphism_power_ratio_congruence
def polynomial_pair_of_gauss_factorization : Prop := Bou_101 → GaussSumFactorizationData → integer_polynomial_pair_condition
def modular_kernel_of_gauss_factorization : Prop := Bou_101 → GaussSumFactorizationData → AdmissibleSubobjectAction → modular_kernel_condition_1
def modular_lift_condition : Prop := Bou_101 → GaussSumFactorizationData → DifferentialExactness → cusp_norm_reduction_linearity
def modular_basis_lifting_condition : Prop := ValuationNormMeanHypotheses → GaussSumFactorizationData → DifferentialExactness → cusp_norm_reduction_linearity → modular_residue_family_condition
def modular_cardinality_bound : Prop := GaussSumFactorizationData → presentation_parameter_condition → automorphism_power_ratio_congruence → modular_kernel_condition_1 → modular_image_condition
def modular_independent_subset_condition : Prop := eigenspace_rank_and_decomposition_laws → automorphism_power_ratio_congruence → cusp_norm_reduction_linearity → modular_residue_family_condition → modular_generator_condition
def modular_independence_criterion_2 : Prop := ValuationNormMeanHypotheses → GaussSumFactorizationData → exists_integral_projective_local_section → differential_exactness_valuation_condition_1 → periodic_section_action_and_fiber_compatibility → ParameterFamilyControl → PrincipalPartBasis → modular_dimension_condition_1 →
  automorphism_power_ratio_congruence → integer_polynomial_pair_condition → modular_image_condition → modular_generator_condition → modular_matrix_condition_5
def modular_linear_combination_bound : Prop := Bou_101 → ValuationNormMeanHypotheses → differential_exactness_valuation_condition → derivation_maps_subring_into_valuation_ring
def modular_independence_hypothesis : Prop := ValuationNormMeanHypotheses → differential_exactness_valuation_condition → field_extension_and_tuple_algebraicity
def modular_coordinate_condition_1 : Prop := Bou_101 → ValuationNormMeanHypotheses → modular_coordinate_condition
def indexed_configuration_of_discriminant_error : Prop := Bou_101 → indexed_configuration
def modular_nonvanishing_condition : Prop := Bou_101 → ValuationNormMeanHypotheses → indexed_configuration → derivation_bound_at_distinguished_element
def modular_basis_cardinality : Prop := ValuationNormMeanHypotheses → binary_polynomial_value_condition → boundary_flag_growth_condition → polynomial_pair_condition_1 → derivation_bound_at_distinguished_element → derivation_place_condition
def modular_independence_reduction_3 : Prop := Bou_101 → binary_polynomial_value_condition → indexed_configuration → elimination_value
def weightless_point_mass_of_valuation_norm_mean : Prop := ValuationNormMeanHypotheses → indexed_configuration → derivation_bound_at_distinguished_element → derivation_place_condition → elimination_value → WeightlessPointMass
def linear_independence_mod_condition : Prop := ValuationNormMeanHypotheses → modular_matrix_condition_5 → derivation_maps_subring_into_valuation_ring → field_extension_and_tuple_algebraicity → derivation_bound_at_distinguished_element → derivation_place_condition → WeightlessPointMass → local_derivation_defect_bounds
def integral_growth_transfer : Prop := ValuationNormMeanHypotheses → integral_field_extension_condition_2
def intermediate_field_integrality_27 : Prop := ValuationNormMeanHypotheses → differential_exactness_valuation_condition → differential_exactness_valuation_condition_1 → Positivity_1 → ApproximateInvariantBounds → modular_coordinate_condition → derivation_place_condition → elimination_value → local_derivation_defect_bounds →
  integral_field_extension_condition_2 → Count_1

end w_arith.IntermediateFieldIndependence_2.WeightedIndependence
