import P.ExistsIterateCloseToConstant_M09754
import P.WeightedFramePolynomials_M56032

noncomputable section

namespace w_arith.SearchHeights_1

open MvPolynomial NumberField Module Height AbcStatement_1 V.SchemeSetting_1 V.EffectiveForm_1

def complement_jacobian {K : Type} [Field K] [CharZero K] {n : ℕ} (δ : Fin n → Derivation ℚ K K) (z : Fin n → K) : K :=
  (Matrix.of fun i j => δ j (z i)).det

def projective_valuation_matrix_condition (K : Type) [Field K] [CharZero K] : Prop := ∀ (n : ℕ) (δ : Basis (Fin n) K (Derivation ℚ K K)), 0 < n →
  ∃ (m : ℕ) (f : Fin (n + 1) → K), (AlgebraicIndependent ℚ fun i : Fin n => f i.succ / f 0) ∧
    ∀ i (O : ValuationSubring K), (∀ q : ℚ, (q : K) ∈ O) →
      f i ∈ Submodule.span O {w | ∃ z : Fin m → Fin n → O, w = ∏ e, complement_jacobian δ fun a => z e a}

def embedding_subfield (N : ℕ) (x : ℕ → ℂ) : IntermediateField ℚ ℂ := .adjoin ℚ (x '' Set.Iio N)

def wit_100 (c : ℕ → ℕ) (N : ℕ) (x : ℕ → ℂ) : Prop := ∀ (F : Type) [Field F] [NumberField F] (i : F →+* ℂ) (y : Fin N → F),
  (∀ j, i (y j) = x j) → logHeight (Fin.cons 1 y : Fin (N + 1) → F) ≤ c (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def polynomial_degree_condition : Prop := ∃ c : ℕ → ℕ → ℕ, Computable₂ c ∧ ∃ P : (ℕ × List Sea_100) × ℕ → Prop, REPred P ∧ ∀ N E,
  (∀ s, P ((N, E), s) → ∀ x, siegel_scale_estimate E x → wit_100 (c s) N x) ∧
    ((∀ x, siegel_scale_estimate E x → projective_valuation_matrix_condition (embedding_subfield N x)) → ∃ s, P ((N, E), s))

def exceptional_or_specialization_height_bound_1 (G : ℕ → ℕ) : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m : ℕ) (f : Fin (P.n + 1) → P.K),
  P.M + P.r ≤ g → AlgebraicIndependent ℚ (P.x ∘ T) → (∀ b, Alg_102 g (P.x ∘ T) (P.x b)) → (∀ j, Bounded_1 g (P.g j)) →
  m + (P.n + 1) ≤ g → (∀ i, Quo_100 g P.x (f i / P.der_117 (P.x ∘ T) ^ m)) → (∃ j, P.g j = 1) →
  (∀ i, P.is_regular_differential m 0 (f i)) → (AlgebraicIndependent ℚ fun i : Fin P.n => f i.succ / f 0) →
    ∀ (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F), Specialises_1 P.x y → Exceptional_1 (G g) (y ∘ T) ∨
      logHeight y / finrank ℚ F ≤ G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

abbrev The_100 : Type := Sea_100 × List Sea_100 × List Sea_100 × ℕ × List (Sea_100 × Sea_100) × List Sea_100 ×
  List (List (ℕ × List (Sea_100 × List (List ℕ))))

def is_search_approximation (Q : Sea_100) (a : ℂ) (t : ℕ → ℂ) : Prop := Q.val (bound_of_adjoint_spectral_condition a t) = 0 ∧ (Q.derivation_complexity_bound 0).val (bound_of_adjoint_spectral_condition a t) ≠ 0

namespace The_100

variable (c : The_100) (N : ℕ) (T : List ℕ) (η : ℕ → ℂ)

def exists_geometric_bound_of_generators (j : ℕ) : ℂ := (c.2.1.getD j []).val (bound_of_adjoint_spectral_condition (1 / c.1.val (exists_independent_subfamily_span_eq T η)) (exists_independent_subfamily_span_eq (List.range N) η))

def finsum_over_fiber_eq_base_add_ite (l j : ℕ) : ℂ := 0 - ((c.2.2.1.getD j []).derivation_complexity_bound (l + 1)).val (bound_of_adjoint_spectral_condition (c.exists_geometric_bound_of_generators N T η j) (exists_independent_subfamily_span_eq T η)) /
  ((c.2.2.1.getD j []).derivation_complexity_bound 0).val (bound_of_adjoint_spectral_condition (c.exists_geometric_bound_of_generators N T η j) (exists_independent_subfamily_span_eq T η))

def gram_form_eq_quadratic_of_sum (i : ℕ) : ℂ :=
  (c.2.2.2.2.1.getD i ([], [])).1.val (c.exists_geometric_bound_of_generators N T η) / (c.2.2.2.2.1.getD i ([], [])).2.val (c.exists_geometric_bound_of_generators N T η)

def row_100 (b : ℕ) (I : List ℕ) : ℂ := (Matrix.of fun a l : Fin T.length =>
  (c.finsum_over_fiber_eq_base_add_ite N T η l (I.getD a 0) * c.exists_geometric_bound_of_generators N T η b - c.exists_geometric_bound_of_generators N T η (I.getD a 0) * c.finsum_over_fiber_eq_base_add_ite N T η l b) /
    c.exists_geometric_bound_of_generators N T η b ^ 2).det

def theta_value_entry_nonvanishing : Prop := c.1.val (exists_independent_subfamily_span_eq T η) ≠ 0 ∧ c.exists_geometric_bound_of_generators N T η 0 = 1 ∧ c.2.2.1.length = c.2.1.length ∧
  (∀ j < c.2.1.length, c.exists_geometric_bound_of_generators N T η j ≠ 0 ∧ is_search_approximation (c.2.2.1.getD j []) (c.exists_geometric_bound_of_generators N T η j) (exists_independent_subfamily_span_eq T η)) ∧
  (∀ i < N, η i = 0 ∨ ∃ j < c.2.1.length, η i = c.exists_geometric_bound_of_generators N T η j) ∧
  (∀ l < T.length, is_search_approximation (c.2.2.2.2.2.1.getD l []) (exists_independent_subfamily_span_eq T η l)
    (exists_independent_subfamily_span_eq (List.range T.length) fun i => c.gram_form_eq_quadratic_of_sum N T η (i + 1) / c.gram_form_eq_quadratic_of_sum N T η 0)) ∧
  ∀ i < T.length + 1, ∀ b < c.2.1.length, let e := (c.2.2.2.2.2.2.getD i []).getD b (0, [])
    (e.1 + 1) * c.gram_form_eq_quadratic_of_sum N T η i = (e.2.map fun u => u.1.val (fun j => c.exists_geometric_bound_of_generators N T η j / c.exists_geometric_bound_of_generators N T η b) *
      ((List.range c.2.2.2.1).map fun k => c.row_100 N T η b (u.2.getD k [])).prod).sum

end The_100

def rooted_direction_relation (N : ℕ) (η x : ℕ → ℂ) : Prop := Specialises_1 (fun i : Fin N => η i) fun i => x i

def ideal_pair_compatibility (s : ℕ) (T : List ℕ) (x : ℕ → ℂ) : Prop := Exceptional_1 s fun l : Fin T.length => x (T.get l)

def pol_104 (s N r : ℕ) (x : ℕ → ℂ) : Prop := ∀ T : List ℕ, T.length = r → (∀ i ∈ T, i < N) → ideal_pair_compatibility s T x

def OrderedRootData (N : ℕ) (T : List ℕ) (Q : List Sea_100) (x : ℕ → ℂ) : Prop :=
  ∀ i < N, i ∈ T ∨ is_search_approximation (Q.getD i []) (x i) (exists_independent_subfamily_span_eq T x)

def finite_place_uniformity_condition_1 : Prop := (sequence_relation_property fun (a : (ℕ × List ℕ) × The_100) η => a.2.theta_value_entry_nonvanishing a.1.1 a.1.2 η) ∧
  sequence_relation_property fun (a : (ℕ × List ℕ) × List Sea_100) η => OrderedRootData a.1.1 a.1.2 a.2 η

def number_field_valuation_condition_117 : Prop := ∃ σ : List ℕ × The_100 → ℕ, Computable σ ∧ ∀ G : ℕ → ℕ, exceptional_or_specialization_height_bound_1 G → ∀ N T c η x s,
  (∀ i ∈ T, i < N) → DifferentialCoordinateSystem T η → The_100.theta_value_entry_nonvanishing c N T η → rooted_direction_relation N η x → σ (T, c) ≤ s →
    ideal_pair_compatibility (G s + s) T x ∨ wit_100 (fun d => d * G (s + d)) N x

def framed_exponent_bounds_of_projective_ideal : Prop := ∀ (K : Type) [Field K] [CharZero K] (n N : ℕ) (δ : Basis (Fin n) K (Derivation ℚ K K))
  (η : Fin N → K), 0 < n → IntermediateField.adjoin ℚ (Set.range η) = ⊤ → projective_valuation_matrix_condition K →
    ∃ (M m : ℕ) (x : Fin (M + 1) → K) (f : Fin (n + 1) → K), x 0 = 1 ∧ (∀ b, x b ≠ 0) ∧ (∀ i, η i = 0 ∨ ∃ j, η i = x j) ∧
      (AlgebraicIndependent ℚ fun i : Fin n => f i.succ / f 0) ∧ ∀ i b,
        f i ∈ Submodule.span (Algebra.adjoin ℚ (Set.range fun j => x j / x b))
          (Set.range fun I : Fin m → Fin n → Fin (M + 1) => ∏ e, complement_jacobian δ fun a => x (I e a) / x b)

def adapted_derivation_basis : Prop := ∀ (K : Type) [Field K] [CharZero K] (n : ℕ) (t : Fin n → K), IsTranscendenceBasis ℚ t →
  (∃ δ : Basis (Fin n) K (Derivation ℚ K K), ∀ l a, δ l (t a) = if l = a then 1 else 0) ∧ ∀ a : K, ∃ Q : Sea_100,
    Q.val (bound_of_adjoint_spectral_condition a ((List.ofFn t).getD · 0)) = 0 ∧ (Q.derivation_complexity_bound 0).val (bound_of_adjoint_spectral_condition a ((List.ofFn t).getD · 0)) ≠ 0

def exists_normalized_gap_basis_1 : Prop := ∀ N T Q η, T ≠ [] → (∀ i ∈ T, i < N) → DifferentialCoordinateSystem T η → OrderedRootData N T Q η → projective_valuation_matrix_condition (embedding_subfield N η) →
  ∃ c : The_100, c.theta_value_entry_nonvanishing N T η

def exists_filtered_model_lift_1 : Prop := ∀ N T Q x, T.Nodup → (∀ i ∈ T, i < N) → OrderedRootData N T Q x →
  ∃ η, DifferentialCoordinateSystem T η ∧ OrderedRootData N T Q η ∧ rooted_direction_relation N η x

def polynomial_size_arithmetic_bound_1 : Prop := ∀ N T Q, (∀ i ∈ T, i < N) →
  (∃ Z : Finset (ℕ → ℂ), ∀ η, DifferentialCoordinateSystem T η → OrderedRootData N T Q η → ∃ ζ ∈ Z, rooted_direction_relation N η ζ ∧ rooted_direction_relation N ζ η) ∧
    ∀ η x, DifferentialCoordinateSystem T x → OrderedRootData N T Q η → rooted_direction_relation N η x → ∃ σ : ℂ →+* ℂ, ∀ i < N, σ (η i) = x i

def dedekind_height_condition_12 : Prop := ∃ l : (ℕ × ℕ) × ℕ → List (List Sea_100), Computable l ∧ ∀ s N T x, (∀ i ∈ T, i < N) →
  pol_104 s N (T.length + 1) x → ideal_pair_compatibility (s * s + s + 1) T x ∨ T.Nodup ∧ ∃ Q ∈ l ((N, T.length), s), OrderedRootData N T Q x

def polynomial_subspace_growth : Prop := ∀ s N x, pol_104 s N 1 x → wit_100 (fun d => d * (N * (s + 1))) N x

def FinitePadicDifferentialData : Prop := ∃ P : ((ℕ × List Sea_100) × List ℕ × List Sea_100) × ℕ → Prop, REPred P ∧ ∀ N E T Q, (∀ i ∈ T, i < N) →
  (∀ s, P (((N, E), T, Q), s) → ∀ G : ℕ → ℕ, exceptional_or_specialization_height_bound_1 G → T.Nodup → ∀ x, siegel_scale_estimate E x → OrderedRootData N T Q x →
    ideal_pair_compatibility (G s + s) T x ∨ wit_100 (fun d => d * G (s + d)) N x) ∧
  (T ≠ [] → (∀ x, siegel_scale_estimate E x → projective_valuation_matrix_condition (embedding_subfield N x)) → ∃ s₀, ∀ s, s₀ ≤ s → P (((N, E), T, Q), s))

def projective_valuation_iso_condition : Prop := (∀ (k K : Type) [Field k] [NumberField k] [Field K] [CharZero K] [Algebra k K] (n : ℕ),
    HasTrdeg_1 k K n → (0 < n → field_extension_degree_condition_1 k K n) → projective_valuation_matrix_condition K) ∧
  ∀ (K L : Type) [Field K] [CharZero K] [Field L] [CharZero L], K ≃+* L → projective_valuation_matrix_condition K → projective_valuation_matrix_condition L

def adjoin_condition_of_homogeneous_separation : Prop := ∀ (k : IntermediateField ℚ ℂ) [NumberField k] (N : ℕ) (S Δ : Set (Fin N → ℂ))
  (y : Fin N → ℂ) (b : Fin N) (e : ℕ) (h : MvPolynomial (Fin N) k), Hyperbolic_1.height_exceptional_set_condition S Δ → y b = 1 →
  (∀ x : Fin N → ℂ, x ≠ 0 → (∀ a (f : MvPolynomial (Fin N) k), f.IsHomogeneous a → aeval y f = 0 → aeval x f = 0) →
    x ∈ S) → h.IsHomogeneous e → (∀ x ∈ Δ, aeval x h = 0) → aeval y h ≠ 0 →
      projective_valuation_matrix_condition (IntermediateField.adjoin k (Set.range y))

def ramification_condition_3 : Prop := ComputablePredicateClosure → ComputablePredicateRules → ComputableRingExprRules → finite_place_uniformity_condition_1

def generator_valuation_comparison_condition : Prop := bombieri_lang_height_bound_2 → bombieri_lang_height_conjecture_1 → ComputablePredicateClosure → regular_differential_of_det_expansions → adapted_derivation_basis → number_field_valuation_condition_117

def polynomial_zero_condition_1 : Prop := bombieri_lang_conjecture_15 → regularity_on_projective_image_local_rings → framed_exponent_bounds_of_projective_ideal

def valuation_support_bound_1 : Prop := bombieri_lang_height_bound_2 → bombieri_lang_condition_4 → adapted_derivation_basis

def valuation_normalization : Prop := bombieri_lang_height_bound_2 → adapted_derivation_basis → framed_exponent_bounds_of_projective_ideal → exists_normalized_gap_basis_1

def local_valuation_condition_2 : Prop := bombieri_lang_height_bound_2 → exists_filtered_model_lift_1

def subfield_continuity_condition : Prop := bombieri_lang_height_bound_2 → polynomial_size_arithmetic_bound_1

def dedekind_height_of_bounded_interpolation : Prop := bombieri_lang_height_bound_2 → bombieri_lang_height_conjecture_1 → ComputablePredicateClosure → REPredClosure → dedekind_height_condition_12

def integral_valuation_implication : Prop := bombieri_lang_height_bound_2 → bombieri_lang_height_conjecture_1 → ComputablePredicateClosure → REPredClosure → ComputablePredicateRules → ComputableRingExprRules → chart_good_locus →
  polynomial_lifting_condition_4 → finite_place_uniformity_condition_1 → number_field_valuation_condition_117 → exists_normalized_gap_basis_1 → exists_filtered_model_lift_1 → polynomial_size_arithmetic_bound_1 → FinitePadicDifferentialData

def ordered_root_data_reduction : Prop := (∃ G, Computable G ∧ Monotone G ∧ exceptional_or_specialization_height_bound_1 G) → bombieri_lang_height_conjecture_1 → REPredClosure → dedekind_height_condition_12 →
  polynomial_subspace_growth → FinitePadicDifferentialData → polynomial_degree_condition

def field_equiv_invariance : Prop := bombieri_lang_conjecture_17 → bombieri_lang_condition_4 → bombieri_lang_conjecture_15 → projective_valuation_iso_condition

def number_field_valuation_implication : Prop := Hyperbolic_1.bombieri_lang_height_bound_1 → projective_valuation_iso_condition → adjoin_condition_of_homogeneous_separation

end w_arith.SearchHeights_1
