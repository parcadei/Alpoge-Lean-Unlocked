import P.WeightedIrreducibilityBounds_M71291

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.IntegralValuations
open Matrix MvPowerSeries finite_scale_index.valuation_polynomial_data_1 finite_scale_index.valuation_polynomial_data_1.CompatibleLevelOperators

variable {T : CompatibleLevelOperators} (m m' : T.PadicComplexRealization) (V : ValuationSubring ℂ) (p : ℕ) (s : ℂˣ) (g : T.G) (Φ : T.R ≃ₐ[Alg_100] T.R)
def reindex_sigma_of_admissible : ℕ := (m'.Γ.comap (MulAut.conj g).toMonoidHom).relIndex m.Γ
structure ValuationPullbackBounds : Prop where
  g_of_lefschetz_and_symmetric_operators : T.measure_compatibility ∧ PairedRepresentationBounds m V p ∧ PairedRepresentationBounds m' V p ∧ m.theta_family_condition V
  pb : Int_100 s g Φ ∧ s.1 ∈ Alg_100 ∧ V.valuation (s.1 * p ^ T.k) = 1
  le : reindex_sigma_of_admissible m' m g⁻¹ ≤ p + 1
def EvenHeightInequalities (x : T.X) : Prop := m.WittCoordinateLift V x ∧ m'.WittCoordinateLift V (s • g • x)
abbrev adjoint_conjugate_bracket_coordinates : Set T.R := .range fun j => Φ (m'.z j)
def graded_family_bound_of_height_growth : Prop := ∀ (T : CompatibleLevelOperators) (m m' : T.PadicComplexRealization) V p s g Φ, ValuationPullbackBounds m m' V p s g Φ → (∀ i, IsIntegral (m'.A V ⊤) (Φ.symm (m.z i))) ∧
  (∀ w, m'.ValuationIntegralityCriterion V (bilinear_operation_bound Φ w) → (∃ i, w.valuation (T.ι (m.z i)) = 1) → m.ValuationIntegralityCriterion V w ∧ RationalMatrixFamilyBounds V fun K π =>
    measure_regular_on (AffineLieMorphism T K (adjoint_conjugate_bracket_coordinates m' Φ)) (AffineLieMorphism T K (adjoint_conjugate_bracket_coordinates m' Φ ∪ .range m.z)) w p (common_zero_iff_of_span_eq T π) fun i => T.ι (m.z i)) ∧
  ∀ x, EvenHeightInequalities m m' V s g x → ∃ w, m'.ValuationIntegralityCriterion V (bilinear_operation_bound Φ w) ∧ ∃ i, w.valuation (T.ι (m.z i)) = 1
def tripotent_valuation_extension_condition : Prop := ∀ (T : CompatibleLevelOperators) (m m' : T.PadicComplexRealization) V p s g Φ x, ValuationPullbackBounds m m' V p s g Φ → EvenHeightInequalities m m' V s g x → ∀ N ∈ T.Op,
  (N.subgroupOf m'.Γ).Normal → (∀ γ ∈ N, γ ∈ m'.Γ → g⁻¹ * γ * g ∈ m.Γ) → p ∣ N.relIndex m'.Γ
variable {κ κ' : Type} [Field κ] [Field κ'] {m m' V}
def ReductionCompatible (r : m.A V ⊤ →+* κ) : Prop := (∀ a, r a = 0 ↔ a ∈ m.map_aeval_eq_zero_of_ker_le V ⊤) ∧ ∀ b, ∃ a a', b = r a / r a'
def projective_filtration_family (m : T.PadicComplexRealization) (V : ValuationSubring ℂ) (i : m.κ) : m.A V ⊤ := ⟨m.z i, Subring.subset_closure (.inr ⟨i, rfl⟩)⟩
variable (r : m.A V ⊤ →+* κ) (r' : m'.A V ⊤ →+* κ') (φ : κ' →+* κ)
def bidegree_component_1 (j : ℕ) (b : κ) : Prop := ∃ (d : ℕ) (a a' : m.A V ⊤), T.ideal_tuple_condition (d + j) a.1 ∧ T.ideal_tuple_condition d a'.1 ∧ r a' ≠ 0 ∧ b * r a' = r a
def separates_subsets (τ : T.R →ₐ[Alg_100] ZeroFreePolydisc T ℂ) : Prop := ∀ a', CompatibleRingLift V (τ (Φ a'.1)) ∧ ∀ a b, φ (r' a') * r b = r a → WeightedIrreducibilityBounds V (τ (Φ a'.1 * b.1 - a.1))
def ConvexEquivariantParametrization (N : ℕ) : Prop := (∀ j, bidegree_component_1 r 1 (φ (r' (projective_filtration_family m' V j)))) ∧ PolynomialGrowthFiltration φ.fieldRange ⊤ N ∧
  φ '' (r' '' {a | a.1 ∈ T.algebraic_relation_of_cofinite_specializations V ⊤}) = r '' {a | a.1 ∈ T.algebraic_relation_of_cofinite_specializations V ⊤}
structure InseparableResidueComparison : Prop where
  pb : Int_100 s g Φ
  height_data_reindex : ∃ w, m.ValuationIntegralityCriterion V w ∧ m'.ValuationIntegralityCriterion V (bilinear_operation_bound Φ w) ∧ ∀ a' a b, φ (r' a') * r b = r a ↔ w.valuation (T.ι (Φ a'.1 * b.1 - a.1)) < 1
  exists_congruent_lift_of_small_coordinates : ConvexEquivariantParametrization r r' φ p
  ins : (∀ y, y ^ p ∈ φ.range) ∧ ¬ Function.Surjective φ
  int : ∀ i, IsIntegral (m'.A V ⊤) (Φ.symm (m.z i))
  reg : ∀ γ ∈ m.Γ, ∀ γ' ∈ m'.Γ, ∀ Φ' x I τ, Int_100 s (γ' * g * γ) Φ' → valuation_relation_condition m V x I τ → m'.WittCoordinateLift V (s • (γ' * g * γ) • x) →
    separates_subsets Φ' r r' φ τ
def holds_in_bounded_towers (P : ∀ (T : CompatibleLevelOperators) (m m' : T.PadicComplexRealization) (V : ValuationSubring ℂ) (_ : ℕ) (κ κ' : Type) [Field κ] [Field κ'],
    (m.A V ⊤ →+* κ) → (m'.A V ⊤ →+* κ') → Prop) : Prop := ∀ T m m' V p (κ κ' : Type) [Field κ] [Field κ'] r r',
  PairedRepresentationBounds m V p → PairedRepresentationBounds m' V p → ReductionCompatible r → ReductionCompatible r' → P T m m' V p κ κ' r r'
def independent_multiples_small_span_bound : Prop := ∀ (T : CompatibleLevelOperators) (m m' : T.PadicComplexRealization) V p s g Φ, ValuationPullbackBounds m m' V p s g Φ → (∀ i, IsIntegral (m'.A V ⊤) (Φ.symm (m.z i))) →
  ∀ f, T.ι f ∈ AffineLieMorphism T ⊤ (.range m.z ∪ adjoint_conjugate_bracket_coordinates m' Φ) → (∀ w, m'.ValuationIntegralityCriterion V (bilinear_operation_bound Φ w) → (∃ i, w.valuation (T.ι (m.z i)) = 1) →
    m.ValuationIntegralityCriterion V w ∧ T.ι f ∈ w ∧ RationalMatrixFamilyBounds V fun K π => ∀ y ∈ AffineLieMorphism T K (.range m.z ∪ adjoint_conjugate_bracket_coordinates m' Φ), y ∈ w →
      ∃ a ∈ AffineLieMorphism T K (.range m.z), w.valuation (y - a) ≤ w.valuation (common_zero_iff_of_span_eq T π)) →
  ∀ x I τ, valuation_relation_condition m V x I τ → m'.WittCoordinateLift V (s • g • x) → CompatibleRingLift V (τ f)
def indexed_substitution_condition : Prop := holds_in_bounded_towers fun _ m m' V p _ _ _ _ r r' => ∀ s g Φ s' Φ' x x', ValuationPullbackBounds m m' V p s g Φ → ValuationPullbackBounds m' m V p s' g⁻¹ Φ' →
  EvenHeightInequalities m m' V s g x → EvenHeightInequalities m' m V s' g⁻¹ x' → ∃ φ, InseparableResidueComparison p s g Φ r r' φ
def general_type_finite_sup_condition : Prop := holds_in_bounded_towers fun T m m' V _ _ κ' _ _ r r' => ∀ (m'' : T.PadicComplexRealization) (h_arg_14523 : Type) [Field h_arg_14523] (r'' : m''.A V ⊤ →+* h_arg_14523)
  s g Φ φ x I τ Φ' (φ' : h_arg_14523 →+* κ') I' τ', Int_100 s g Φ → valuation_relation_condition m V x I τ → separates_subsets Φ r r' φ τ → valuation_relation_condition m' V (s • g • x) I' τ' →
    separates_subsets Φ' r' r'' φ' τ' → separates_subsets (Φ'.trans Φ) r r'' (φ.comp φ') τ
def intermediate_field_valuation_bound_7 : Prop := bounded_product_principle fun T m V _ => ∀ w, m.ValuationIntegralityCriterion V w → ∀ E : Finset T.R, (∀ f ∈ E, T.ι f ∈ w) → ∃ a : m.A V ⊤,
  a ∉ m.map_aeval_eq_zero_of_ker_le V ⊤ ∧ ∀ x, (∀ i, T.ev x (m.z i) ∈ V) → V.valuation (T.ev x a.1) = 1 → ∃ γ ∈ m.Γ, ∀ f ∈ E, T.ev (γ • x) f ∈ V ∧
    (V.valuation (T.ev (γ • x) f) < 1 ↔ w.valuation (T.ι f) < 1)

def deriv_eval_eq_sum_linear_coeff_mul_deriv {σ R : Type} [CommRing R] (i : σ) (F : MvPowerSeries σ R) : MvPowerSeries σ R :=
  fun μ => (μ i + 1) * coeff (μ + .single i 1) F
structure DualDerivationBasis (c : m.κ →₀ ℕ) (I : FiniteRelationWitnesses m) (D : Fin (T.n + 1) → Derivation ℤ κ κ) : Prop where
  dual : (of fun i b => D i (r (projective_filtration_family m V (I b)))) = 1
  span : ∀ (L : Type) [Field L] (χ : κ →+* L) (δ : κ →+ L), (∀ a b, δ (a * b) = χ a * δ b + χ b * δ a) →
    ∀ y, δ y = ∑ i, δ (r (projective_filtration_family m V (I i))) * χ (D i y)
  jac : ∀ (I' : FiniteRelationWitnesses m) (J J' : m.A V ⊤), J.1 = m.J I → J'.1 = m.J I' → r J' = r J * (of fun i b => D i (r (projective_filtration_family m V (I' b)))).det ^ T.k
  integral_fraction_of_adjoin : ∀ j y, bidegree_component_1 r j y → ∑ i, r (projective_filtration_family m V (I i)) * D i y = j * y
  ker : ∀ y, (∀ i, D i y = 0) ↔ ∃ y', y = y' ^ p
  reg : ∀ i (a h : m.A V ⊤), h.1 = transfer_derivation_bounds m c I → ∃ (N : ℕ) (b : m.A V ⊤), r h ^ N * D i (r a) = r b ∧ ∀ x τ, T.ev x h.1 ≠ 0 →
    relation_witness_compatible m x I τ → τ h.1 ^ N * deriv_eval_eq_sum_linear_coeff_mul_deriv i (τ a.1) = τ b.1
def frobenius_monomials_and_derivation_constants : Prop := ∀ (κ : Type) [Field κ] (p : ℕ) [Fact p.Prime] [CharP κ p] (r : ℕ) (y : Fin r → κ)
  (D : Fin r → Derivation ℤ κ κ), (of fun i b => D i (y b)) = 1 →
    LinearIndependent (frobenius κ p).fieldRange (fun a : Fin r → Fin p => ∏ i, y i ^ (a i).1) ∧
    ((∀ δ : Derivation ℤ κ κ, (∀ b, δ (y b) = 0) → δ = 0) → ∀ x, (∀ i, D i x = 0) → ∃ x', x = x' ^ p)
def exists_dual_derivation_basis_3 : Prop := holds_in_bounded_towers fun T m _ V p _ _ _ _ r _ => T.measure_compatibility → ∀ c ∈ m.χ, ∀ I (h : m.A V ⊤), h.1 = transfer_derivation_bounds m c I → r h ≠ 0 → ∃ D, DualDerivationBasis p r c I D
def matrix_descent_1 : Prop := holds_in_bounded_towers fun _ m _ V _ κ _ _ _ r _ => ∀ c ∈ m.χ, ∀ I (h : m.A V ⊤), h.1 = transfer_derivation_bounds m c I → ∀ b : κ,
  (∀ O : ValuationSubring κ, (∀ a, r a ∈ O) → O.valuation (r h) = 1 → (∀ y ∈ O, ∃ a a', O.valuation (r a') = 1 ∧ y * r a' = r a) →
    b ∈ O) → ∃ (N : ℕ) (a : m.A V ⊤), r h ^ (N + 1) * b = r a
def ratio_multiplier_intermediate_valuation_condition : Prop := holds_in_bounded_towers fun T m m' V _ κ κ' _ _ r r' => T.measure_compatibility → m.theta_family_condition V → m'.theta_family_condition V → ∀ χ : κ' →+* κ, ConvexEquivariantParametrization r r' χ 1 →
  ∃ θ, θ ≠ 0 ∧ bidegree_component_1 r 0 θ ∧ ∀ j, r.IsIntegralElem (θ * χ (r' (projective_filtration_family m' V j)))
def continuous_differential_condition : Prop := holds_in_bounded_towers fun T m m' V p κ κ' _ _ r r' => T.measure_compatibility → m.theta_family_condition V → m'.theta_family_condition V → ∀ φ : κ' →+* κ, ConvexEquivariantParametrization r r' φ (p ^ T.n) →
  (∀ j l, ∃ y, φ (r' (projective_filtration_family m' V j) / r' (projective_filtration_family m' V l)) = y ^ p) → ∃ χ : κ' →+* κ, ConvexEquivariantParametrization r r' χ 1 ∧ (∀ y, bidegree_component_1 r' 0 y → χ y ^ p = φ y) ∧
    (∀ j, r.IsIntegralElem (χ (r' (projective_filtration_family m' V j)))) ∧ ∀ i, (χ.comp r').IsIntegralElem (r (projective_filtration_family m V i))
def integral_valuation_descent_1 : Prop := ∀ (T : CompatibleLevelOperators) (m : T.PadicComplexRealization) K π s, m.matrix_abs_value K → ∃ (d : ℕ) (D : T.R), T.ideal_tuple_condition d D ∧ ∀ K' V p, K ≤ K' → m.matrix_abs_value K' →
  m.Num_100 V K' π s p → ∀ (κ : Type) [Field κ] (r : m.A V ⊤ →+* κ), ReductionCompatible r → ∃ D' : m.A V ⊤, D'.1 = D ∧ r D' ≠ 0 ∧
    ∀ j b, bidegree_component_1 r j b → r.IsIntegralElem b → ∃ a : m.A V ⊤, T.ideal_tuple_condition (d + j) a.1 ∧ r D' * b = r a
def mem_of_eval_valuation_lt_one (m : T.PadicComplexRealization) (V : ValuationSubring ℂ) (d : ℕ) (S : Set T.X) : Prop :=
  ∀ a : m.A V ⊤, T.ideal_tuple_condition d a.1 → (∀ x ∈ S, V.valuation (T.ev x a.1) < 1) → a ∈ m.map_aeval_eq_zero_of_ker_le V ⊤
def field_valuation_bound : Prop := ∀ (T : CompatibleLevelOperators) (m : T.PadicComplexRealization) (d : ℕ) (S : Set T.X), (∀ x ∈ S, m.cartier_image_condition Alg_100 x) →
  (∀ f ∈ T.exists_base_coordinates_of_galois_stable_line m.Γ, T.ideal_tuple_condition d f → (∀ x ∈ S, T.ev x f = 0) → f = 0) →
    ∃ S₀ ⊆ S, S₀.Finite ∧ eventual_valuation_property fun _ V => mem_of_eval_valuation_lt_one m V d S₀ ∧ ∀ x ∈ S₀, m.WittCoordinateLift V x
def FiniteComparisonData (m : T.PadicComplexRealization) (x : T.X) (v : Fin T.n → T.R →ₗ[Alg_100] ℂ) : Prop := (∀ i f f', v i (f * f') = T.ev x f * v i f' + T.ev x f' * v i f) ∧
  ∀ (c₀ : ℂ) (c : Fin T.n → ℂ), (∀ j, c₀ * T.ev x (m.z j) + ∑ i, c i * v i (m.z j) = 0) → c = 0
structure Inv_100 (r : m.A V ⊤ →+* κ) (x : T.X) (s : Fin T.n → ℂˣ) (δ : Fin T.n → T.G) (Φ : Fin T.n → T.R ≃ₐ[Alg_100] T.R)
    (φ : Fin T.n → κ →+* κ) : Prop where
  pf : ∀ j, InseparableResidueComparison p (s j) (δ j) (Φ j) r r (φ j)
  fix : m.WittCoordinateLift V x ∧ ∀ j, s j • δ j • x = x ∧ ∀ i, Commute (δ i) (δ j)
  tg : ∃ (v : _) (l : Fin T.n → Fin T.n → ℂ), FiniteComparisonData m x v ∧ ∀ j i, (∀ f, v i (Φ j f) = l j i * v i f) ∧
    V.valuation (l j i) = if i = j then V.valuation p else 1
def commuting_family_product_condition : Prop := holds_in_bounded_towers fun T m _ V p _ _ _ _ r _ => T.measure_compatibility → ∀ x s δ Φ φ, Inv_100 p r x s δ Φ φ → (∀ i j, Commute (φ i) (φ j)) ∧
  ConvexEquivariantParametrization r r (List.ofFn φ).prod (p ^ T.n) ∧ ∀ j l, ∃ y, (List.ofFn φ).prod (r (projective_filtration_family m V j) / r (projective_filtration_family m V l)) = y ^ p
def sized_presentation_condition : Prop := holds_in_bounded_towers fun T m _ V p _ _ _ _ r _ => T.measure_compatibility → m.theta_family_condition V → ∀ x s δ Φ φ, Inv_100 p r x s δ Φ φ → ∀ (d : ℕ) (D : m.A V ⊤) S,
  r D ≠ 0 → (∀ b, bidegree_component_1 r 1 b → r.IsIntegralElem b → ∃ a : m.A V ⊤, T.ideal_tuple_condition (d + 1) a.1 ∧ r D * b = r a) → mem_of_eval_valuation_lt_one m V (d + 2) S →
  (∀ y ∈ S, m.WittCoordinateLift V y ∧ (∀ i, V.valuation (T.ev y (m.z i) ^ p - T.ev y (m.z i)) < 1) ∧
    ∀ j, ∃ γ ∈ m.Γ, ∃ γ' ∈ m.Γ, s j • (γ' * δ j * γ) • y = y) →
  ∀ j l, (List.ofFn φ).prod (r (projective_filtration_family m V j) / r (projective_filtration_family m V l)) = (r (projective_filtration_family m V j) / r (projective_filtration_family m V l)) ^ p

end finite_scale_index.IntegralValuations
