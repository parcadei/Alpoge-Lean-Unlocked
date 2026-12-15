module
public import P.ExistsAlgClosedValuationExtension_M90671

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open MvPolynomial NumberField Height Module number_field_polynomial_2

section Data

variable {𝒞 : Cone} {L L' : Type} [Field L] [NumberField L] [Field L'] [NumberField L']
  [Algebra L L']

def Cone.cone_coordinates (𝒞 : Cone) (s : L) (t : 𝒞.θ → L) (y : 𝒞.η → L') : 𝒞.θ ⊕ 𝒞.η → L' :=
  Sum.elim (fun a => algebraMap L L' (s * t a)) fun j => algebraMap L L' s ^ 𝒞.wt j * y j

def integer_power_relation {K : Type} [Field K] {m : ℕ} (θ : K) (n : ℤ) (N : Fin m → ℤ) (α : K) : Prop :=
  α = ∑ k, ((N k : K) / n) * θ ^ (k : ℕ)

def rational_auxiliary_polynomial (m : ℕ) (n : ℤ) (N : Fin m → ℤ) : Polynomial ℚ :=
  Polynomial.X ^ m + ∑ k : Fin m, Polynomial.C ((N k : ℚ) / n) * Polynomial.X ^ (k : ℕ)

variable (𝒞 L L') in
structure WeightedCoefficientTable where
  extension_field : L'
  exists_rational_intertwiner_of_weight_vanishing : L
  s : L
  G : L'
  A : 𝒞.Φ → L'

namespace WeightedCoefficientTable

variable (D : WeightedCoefficientTable 𝒞 L L')

def exi_109 (t : 𝒞.θ → L) (y : 𝒞.η → L') : 𝒞.θ ⊕ 𝒞.η → L' := 𝒞.cone_coordinates D.s t y

def omega (t : 𝒞.θ → L) (y : 𝒞.η → L') (f : 𝒞.Φ) : L' := aeval (D.exi_109 t y) (𝒞.W f) / D.G

def parameter_pair_specialization_condition (g : ℕ) (t : 𝒞.θ → L) (y : 𝒞.η → L') : Prop :=
  IntermediateField.adjoin ℚ {D.extension_field} = ⊤ ∧ IntermediateField.adjoin ℚ {D.exists_rational_intertwiner_of_weight_vanishing} = ⊤ ∧ D.s ≠ 0 ∧
    D.G ≠ 0 ∧ ∑ f, D.A f * aeval (D.exi_109 t y) (𝒞.W f) ^ g = D.G ^ g

def coordinate_height_condition (C : ℝ) (t : 𝒞.θ → L) (y : 𝒞.η → L') : Prop :=
  (∀ φ : L' →+* ℂ, ‖φ D.extension_field‖ ≤ Real.exp C) ∧
  (∀ φ ψ : L' →+* ℂ, φ ≠ ψ → Real.exp (-C) ≤ ‖φ D.extension_field - ψ D.extension_field‖) ∧
  (∀ φ : L →+* ℂ, ‖φ D.exists_rational_intertwiner_of_weight_vanishing‖ ≤ Real.exp C) ∧
  (∀ φ ψ : L →+* ℂ, φ ≠ ψ → Real.exp (-C) ≤ ‖φ D.exists_rational_intertwiner_of_weight_vanishing - ψ D.exists_rational_intertwiner_of_weight_vanishing‖) ∧
  (∀ φ : L' →+* ℂ, (∃ a, Real.exp (-C) ≤ ‖φ (D.exi_109 t y (Sum.inl a))‖) ∧
    ∀ v, ‖φ (D.exi_109 t y v)‖ ≤ Real.exp C) ∧
  (∀ φ : L' →+* ℂ, (∃ f, Real.exp (-C) ≤ ‖φ (D.omega t y f)‖) ∧
    ∀ f, ‖φ (D.omega t y f)‖ ≤ Real.exp C) ∧
  ∀ (φ : L' →+* ℂ) f, ‖φ (D.A f)‖ ≤ Real.exp C

def dedekind_element_condition (q : ℕ) (α : L') : Prop :=
  ∀ w : IsDedekindDomain.HeightOneSpectrum (𝓞 L'), (q : 𝓞 L') ∈ w.asIdeal → w.valuation L' α ≤ 1

def vector_degree_condition {ι : Type} (q : ℕ) (v : ι → L') : Prop :=
  ∀ w : IsDedekindDomain.HeightOneSpectrum (𝓞 L'), (q : 𝓞 L') ∈ w.asIdeal →
    (∀ i, w.valuation L' (v i) ≤ 1) ∧ ∃ i, w.valuation L' (v i) = 1

def specialization_index_and_degree_conditions (S : Finset ℕ) (c₀ : ℕ) (t : 𝒞.θ → L) (y : 𝒞.η → L') : Prop :=
  (∃ θ : 𝓞 L, D.exists_rational_intertwiner_of_weight_vanishing = θ ∧ ∀ q ∈ S, padicValNat q
    (Algebra.adjoin ℤ {θ}).toSubmodule.toAddSubgroup.index ≤ padicValNat q c₀) ∧
  (∃ θ : 𝓞 L', D.extension_field = θ ∧ ∀ q ∈ S, padicValNat q
    (Algebra.adjoin ℤ {θ}).toSubmodule.toAddSubgroup.index ≤ padicValNat q c₀) ∧
  ∀ q ∈ S, vector_degree_condition q (fun a => D.exi_109 t y (Sum.inl a)) ∧
    (∀ j, dedekind_element_condition q (D.exi_109 t y (Sum.inr j))) ∧ (∀ f, dedekind_element_condition q (D.A f)) ∧
    vector_degree_condition q (D.omega t y)

def uniform_mordell_bound_1 (S : Finset ℕ) (n : ℤ) (t : 𝒞.θ → L) (y : 𝒞.η → L') : Prop :=
  (∀ q : ℕ, q.Prime → (q : ℤ) ∣ n → q ∈ S) ∧
  ∀ q : ℕ, q.Prime → q ∉ S →
    (∀ w : IsDedekindDomain.HeightOneSpectrum (𝓞 L'), (q : 𝓞 L') ∈ w.asIdeal →
      w.valuation L' (algebraMap L L' (Polynomial.aeval D.exists_rational_intertwiner_of_weight_vanishing (Polynomial.derivative (minpoly ℚ D.exists_rational_intertwiner_of_weight_vanishing)))) = 1 ∧
      w.valuation L' D.G = 1) ∧
    vector_degree_condition q (fun a => D.exi_109 t y (Sum.inl a)) ∧
    (∀ j, dedekind_element_condition q (D.exi_109 t y (Sum.inr j))) ∧
    vector_degree_condition q (fun f => aeval (D.exi_109 t y) (𝒞.W f))

variable (d₀ d' : ℕ)

def Isw_100 (c : Bool) (t : 𝒞.θ → L) (y : 𝒞.η → L') (ζ : number_field_polynomial_2 𝒞 d₀ d' → ℤ) : Prop :=
  0 < ζ (den c) ∧
  minpoly ℚ D.extension_field = rational_auxiliary_polynomial d' (ζ (den c)) (fun k => ζ (block_coordinate_poly c k)) ∧
  minpoly ℚ D.exists_rational_intertwiner_of_weight_vanishing = rational_auxiliary_polynomial d₀ (ζ (den c)) (fun k => ζ (rational_basis_coordinate c k)) ∧
  integer_power_relation D.extension_field (ζ (den c)) (fun k => ζ (indexed_field_polynomial c k)) (algebraMap L L' D.exists_rational_intertwiner_of_weight_vanishing) ∧
  (∀ a, integer_power_relation D.exists_rational_intertwiner_of_weight_vanishing (ζ (den c)) (fun k => ζ (number_field_coordinate c a k)) (D.s * t a)) ∧
  (∀ j, integer_power_relation D.extension_field (ζ (den c)) (fun k => ζ (paired_polynomial_variable c j k)) (D.exi_109 t y (Sum.inr j))) ∧
  integer_power_relation D.extension_field (ζ (den c)) (fun k => ζ (uniform_relation_term c k)) D.G ∧
  ∀ f, integer_power_relation D.extension_field (ζ (den c)) (fun k => ζ (branch_coordinate_polynomial_1 c f k)) (D.A f)

end WeightedCoefficientTable

variable (d₀ d' : ℕ)

def weighted_table_relation (D bounded_power_series_subring : WeightedCoefficientTable 𝒞 L L') (ζ : number_field_polynomial_2 𝒞 d₀ d' → ℤ) : Prop :=
  0 < ζ auxiliary_number_field_polynomial ∧ integer_power_relation D.extension_field (ζ auxiliary_number_field_polynomial) (fun k => ζ (indexed_coordinate_polynomial k)) bounded_power_series_subring.extension_field ∧
    integer_power_relation bounded_power_series_subring.extension_field (ζ auxiliary_number_field_polynomial) (fun k => ζ (indexed_relation_polynomial k)) D.extension_field ∧
    integer_power_relation D.exists_rational_intertwiner_of_weight_vanishing (ζ auxiliary_number_field_polynomial) (fun k => ζ (base_coordinate_polynomial k)) (bounded_power_series_subring.s / D.s)

def WeightedCoefficientTable.weighted_coefficient_entry (D : WeightedCoefficientTable 𝒞 L L') (g a : ℕ) : ℚ :=
  Algebra.norm ℚ (algebraMap L L' (Polynomial.aeval D.exists_rational_intertwiner_of_weight_vanishing (Polynomial.derivative (minpoly ℚ D.exists_rational_intertwiner_of_weight_vanishing))) * D.G) ^
    (g * a)

def weighted_coefficient_pairing (D bounded_power_series_subring : WeightedCoefficientTable 𝒞 L L') (n scale_cutoff_1 : ℤ) (g e a a' : ℕ) : ℚ :=
  (n : ℚ) ^ a' * D.weighted_coefficient_entry g a *
      Algebra.norm ℚ (algebraMap L L' (bounded_power_series_subring.s / D.s)) ^ (-(degree_index_weight (𝒞 := 𝒞) g e a)).toNat /
    ((scale_cutoff_1 : ℚ) ^ a' * bounded_power_series_subring.weighted_coefficient_entry g a *
      Algebra.norm ℚ (algebraMap L L' (bounded_power_series_subring.s / D.s)) ^ (degree_index_weight (𝒞 := 𝒞) g e a).toNat)

def arithmetic_support_bound (S : Finset ℕ) (A : ℤ) : ℕ := ∏ q ∈ S, q ^ padicValInt q A

def dedekind_coefficient_condition (X : ℚ) (S : Finset ℕ) (ζ : number_field_polynomial_2 𝒞 d₀ d' → ℤ) : Prop :=
  0 < ζ (exists_alg_closed_valuation_extension 1) ∧ IsCoprime (ζ (exists_alg_closed_valuation_extension 0)) (ζ (exists_alg_closed_valuation_extension 1)) ∧
    ((ζ (exists_alg_closed_valuation_extension 0) : ℚ) / ζ (exists_alg_closed_valuation_extension 1)) = X ∧ ζ (exists_alg_closed_valuation_extension 2) = arithmetic_support_bound S (ζ (exists_alg_closed_valuation_extension 0)) ∧
    ζ (exists_alg_closed_valuation_extension 0) = ζ (exists_alg_closed_valuation_extension 2) * ζ (exists_alg_closed_valuation_extension 3) ∧
    ζ (exists_alg_closed_valuation_extension 4) * ζ (exists_alg_closed_valuation_extension 1) + ζ (exists_alg_closed_valuation_extension 5) * ζ (exists_alg_closed_valuation_extension 2) = 1 ∧
    0 ≤ ζ (exists_alg_closed_valuation_extension 4) ∧ ζ (exists_alg_closed_valuation_extension 4) < ζ (exists_alg_closed_valuation_extension 2)

end Data

open WeightedCoefficientTable

def number_field_family_height {L ι : Type} [Field L] [NumberField L] [Finite ι] (t : ι → L) : ℝ :=
  logHeight t / finrank ℚ L

def Cone.cone_height_condition (𝒞 : Cone) (d : ℕ) (K : ℝ) (a₀ : 𝒞.θ) (α : 𝒞.A) {L L' : Type} [Field L]
    [NumberField L] [Field L'] [NumberField L'] [Algebra L L'] (t : 𝒞.θ → L) (y : 𝒞.η → L') :
    Prop :=
  finrank ℚ L' ≤ d ∧ IntermediateField.adjoin L (Set.range y) = ⊤ ∧
    (∀ G ∈ 𝒞.I, aeval (𝒞.extend_coordinates t y) G = 0) ∧ aeval (𝒞.extend_coordinates t y) (𝒞.Δ α) ≠ 0 ∧
    t a₀ ≠ 0 ∧ (∃ f, aeval (𝒞.extend_coordinates t y) (𝒞.W f) ≠ 0) ∧
    Real.log |(discr L : ℝ)| / finrank ℚ L ≤ K * (number_field_family_height t + 1)

def exists_weighted_table_with_height_bounds : Prop :=
  ∀ (𝒞 : Cone) (g d : ℕ) (K : ℝ) (a₀ : 𝒞.θ) (α : 𝒞.A), ∃ C : ℝ,
    ∀ (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
      (t : 𝒞.θ → L) (y : 𝒞.η → L'), 𝒞.cone_height_condition d K a₀ α t y →
      ∃ D : WeightedCoefficientTable 𝒞 L L', D.parameter_pair_specialization_condition g t y ∧ D.coordinate_height_condition C t y ∧
        logHeight ![(1 : L'), D.extension_field] / finrank ℚ L' ≤ C * (number_field_family_height t + 1) ∧
        logHeight ![(1 : L), D.exists_rational_intertwiner_of_weight_vanishing] / finrank ℚ L ≤ C * (number_field_family_height t + 1) ∧
        (∀ v, logHeight ![(1 : L'), D.exi_109 t y v] / finrank ℚ L' ≤ C * (number_field_family_height t + 1)) ∧
        logHeight ![(1 : L'), D.G] / finrank ℚ L' ≤ C * (number_field_family_height t + 1) ∧
        ∀ f, logHeight ![(1 : L'), D.A f] / finrank ℚ L' ≤ C * (number_field_family_height t + 1)

def exists_monomial_system_with_left_bounds : Prop :=
  ∀ (𝒞 : Cone) (g d : ℕ) (K C₀ : ℝ) (a₀ : 𝒞.θ) (α : 𝒞.A), ∃ C : ℝ,
    ∀ (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
      (t : 𝒞.θ → L) (y : 𝒞.η → L') (D : WeightedCoefficientTable 𝒞 L L'), 𝒞.cone_height_condition d K a₀ α t y →
      D.parameter_pair_specialization_condition g t y → D.coordinate_height_condition C₀ t y →
      logHeight ![(1 : L'), D.extension_field] / finrank ℚ L' ≤ C₀ * (number_field_family_height t + 1) →
      logHeight ![(1 : L), D.exists_rational_intertwiner_of_weight_vanishing] / finrank ℚ L ≤ C₀ * (number_field_family_height t + 1) →
      (∀ v, logHeight ![(1 : L'), D.exi_109 t y v] / finrank ℚ L' ≤ C₀ * (number_field_family_height t + 1)) →
      logHeight ![(1 : L'), D.G] / finrank ℚ L' ≤ C₀ * (number_field_family_height t + 1) →
      (∀ f, logHeight ![(1 : L'), D.A f] / finrank ℚ L' ≤ C₀ * (number_field_family_height t + 1)) →
      ∃ ζ : number_field_polynomial_2 𝒞 (finrank ℚ L) (finrank ℚ L') → ℤ, D.Isw_100 _ _ true t y ζ ∧
        Real.log (ζ (den true)) ≤ C * (number_field_family_height t + 1) ∧
        ∀ l, has_left_tag true l → |(ζ l : ℝ)| ≤ ζ (den true) * Real.exp C

def exists_prime_set_with_log_sum_bound : Prop :=
  ∀ (𝒞 : Cone) (g d : ℕ) (K C₀ : ℝ) (a₀ : 𝒞.θ) (α : 𝒞.A), ∃ C : ℝ,
    ∀ (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
      (t : 𝒞.θ → L) (y : 𝒞.η → L') (D : WeightedCoefficientTable 𝒞 L L') (n : ℤ), 𝒞.cone_height_condition d K a₀ α t y →
      D.parameter_pair_specialization_condition g t y → D.coordinate_height_condition C₀ t y →
      logHeight ![(1 : L'), D.extension_field] / finrank ℚ L' ≤ C₀ * (number_field_family_height t + 1) →
      logHeight ![(1 : L), D.exists_rational_intertwiner_of_weight_vanishing] / finrank ℚ L ≤ C₀ * (number_field_family_height t + 1) →
      (∀ v, logHeight ![(1 : L'), D.exi_109 t y v] / finrank ℚ L' ≤ C₀ * (number_field_family_height t + 1)) →
      logHeight ![(1 : L'), D.G] / finrank ℚ L' ≤ C₀ * (number_field_family_height t + 1) →
      0 < n → Real.log n ≤ C₀ * (number_field_family_height t + 1) →
      ∃ S : Finset ℕ, (∀ q ∈ S, q.Prime) ∧ D.uniform_mordell_bound_1 S n t y ∧
        ∑ q ∈ S, Real.log q ≤ C * (number_field_family_height t + 1)

def weighted_table_height_bounds_of_prime_control : Prop :=
  ∀ (𝒞 : Cone) (g d : ℕ) (K C₀ : ℝ) (a₀ : 𝒞.θ) (α : 𝒞.A), ∃ (c₀ : ℕ) (C : ℝ), 0 < c₀ ∧
    ∀ (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
      (t : 𝒞.θ → L) (y : 𝒞.η → L') (D : WeightedCoefficientTable 𝒞 L L') (n : ℤ) (S : Finset ℕ),
      𝒞.cone_height_condition d K a₀ α t y → D.parameter_pair_specialization_condition g t y → D.coordinate_height_condition C₀ t y →
      (∀ v, logHeight ![(1 : L'), D.exi_109 t y v] / finrank ℚ L' ≤ C₀ * (number_field_family_height t + 1)) →
      (∀ q ∈ S, q.Prime) → D.uniform_mordell_bound_1 S n t y → ∑ q ∈ S, Real.log q ≤ C₀ * (number_field_family_height t + 1) →
      ∃ bounded_power_series_subring : WeightedCoefficientTable 𝒞 L L', bounded_power_series_subring.parameter_pair_specialization_condition g t y ∧ bounded_power_series_subring.specialization_index_and_degree_conditions S c₀ t y ∧
        logHeight ![(1 : L'), bounded_power_series_subring.extension_field] / finrank ℚ L' ≤ C * (number_field_family_height t + 1) ∧
        logHeight ![(1 : L), bounded_power_series_subring.exists_rational_intertwiner_of_weight_vanishing] / finrank ℚ L ≤ C * (number_field_family_height t + 1) ∧
        logHeight ![(1 : L), bounded_power_series_subring.s / D.s] / finrank ℚ L ≤ C * (number_field_family_height t + 1) ∧
        (∀ v, logHeight ![(1 : L'), bounded_power_series_subring.exi_109 t y v] / finrank ℚ L' ≤ C * (number_field_family_height t + 1)) ∧
        logHeight ![(1 : L'), bounded_power_series_subring.G] / finrank ℚ L' ≤ C * (number_field_family_height t + 1) ∧
        ∀ f, logHeight ![(1 : L'), bounded_power_series_subring.A f] / finrank ℚ L' ≤ C * (number_field_family_height t + 1)

def exists_monomial_system_with_denom_valuations : Prop :=
  ∀ (𝒞 : Cone) (g d : ℕ) (K C₀ : ℝ) (c₀ : ℕ) (a₀ : 𝒞.θ) (α : 𝒞.A), ∃ C : ℝ,
    ∀ (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
      (t : 𝒞.θ → L) (y : 𝒞.η → L') (bounded_power_series_subring : WeightedCoefficientTable 𝒞 L L') (S : Finset ℕ),
      (∀ q ∈ S, q.Prime) →
      𝒞.cone_height_condition d K a₀ α t y → bounded_power_series_subring.parameter_pair_specialization_condition g t y → bounded_power_series_subring.specialization_index_and_degree_conditions S c₀ t y →
      logHeight ![(1 : L'), bounded_power_series_subring.extension_field] / finrank ℚ L' ≤ C₀ * (number_field_family_height t + 1) →
      logHeight ![(1 : L), bounded_power_series_subring.exists_rational_intertwiner_of_weight_vanishing] / finrank ℚ L ≤ C₀ * (number_field_family_height t + 1) →
      (∀ v, logHeight ![(1 : L'), bounded_power_series_subring.exi_109 t y v] / finrank ℚ L' ≤ C₀ * (number_field_family_height t + 1)) →
      logHeight ![(1 : L'), bounded_power_series_subring.G] / finrank ℚ L' ≤ C₀ * (number_field_family_height t + 1) →
      (∀ f, logHeight ![(1 : L'), bounded_power_series_subring.A f] / finrank ℚ L' ≤ C₀ * (number_field_family_height t + 1)) →
      ∃ ζ : number_field_polynomial_2 𝒞 (finrank ℚ L) (finrank ℚ L') → ℤ, bounded_power_series_subring.Isw_100 _ _ false t y ζ ∧
        (∀ q ∈ S, padicValInt q (ζ (den false)) ≤ padicValNat q c₀) ∧
        Real.log (ζ (den false)) ≤ C * (number_field_family_height t + 1) ∧
        ∀ l, has_left_tag false l → w_arith.derivation_finset_prod (ζ l) ≤ C * (number_field_family_height t + 1)

def exists_bounded_weighted_table_relation : Prop :=
  ∀ (𝒞 : Cone) (g d : ℕ) (K C₀ : ℝ) (a₀ : 𝒞.θ) (α : 𝒞.A), ∃ C : ℝ,
    ∀ (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
      (t : 𝒞.θ → L) (y : 𝒞.η → L') (D bounded_power_series_subring : WeightedCoefficientTable 𝒞 L L'), 𝒞.cone_height_condition d K a₀ α t y →
      D.parameter_pair_specialization_condition g t y → bounded_power_series_subring.parameter_pair_specialization_condition g t y →
      logHeight ![(1 : L'), D.extension_field] / finrank ℚ L' ≤ C₀ * (number_field_family_height t + 1) →
      logHeight ![(1 : L'), bounded_power_series_subring.extension_field] / finrank ℚ L' ≤ C₀ * (number_field_family_height t + 1) →
      logHeight ![(1 : L), D.exists_rational_intertwiner_of_weight_vanishing] / finrank ℚ L ≤ C₀ * (number_field_family_height t + 1) →
      logHeight ![(1 : L), bounded_power_series_subring.s / D.s] / finrank ℚ L ≤ C₀ * (number_field_family_height t + 1) →
      ∃ ζ : number_field_polynomial_2 𝒞 (finrank ℚ L) (finrank ℚ L') → ℤ, weighted_table_relation _ _ D bounded_power_series_subring ζ ∧
        ∀ l : number_field_extension_data_2 (finrank ℚ L) (finrank ℚ L'), w_arith.derivation_finset_prod (ζ (Sum.inr (Sum.inl l))) ≤
          C * (number_field_family_height t + 1)

def exists_height_bounded_integer_sextuple : Prop :=
  ∀ (𝒞 : Cone) (d₀ d' : ℕ) (X : ℚ) (S : Finset ℕ), X ≠ 0 → (∀ q ∈ S, q.Prime) →
    ∃ ζ : Fin 6 → ℤ, ∀ ζ' : number_field_polynomial_2 𝒞 d₀ d' → ℤ, (∀ i, ζ' (exists_alg_closed_valuation_extension i) = ζ i) →
      dedekind_coefficient_condition _ _ X S ζ' ∧ ∀ i, w_arith.derivation_finset_prod (ζ i) ≤ 2 * logHeight₁ X + 1

def weighted_pairing_log_support_lower_bound : Prop :=
  ∀ (𝒞 : Cone) (g e d : ℕ) (K C₀ : ℝ) (c₀ : ℕ) (a₀ : 𝒞.θ) (α : 𝒞.A), ∃ C : ℝ, ∀ a a' : ℕ,
    0 < a →
    ∀ (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
      (t : 𝒞.θ → L) (y : 𝒞.η → L') (D bounded_power_series_subring : WeightedCoefficientTable 𝒞 L L') (n scale_cutoff_1 : ℤ) (S : Finset ℕ),
      𝒞.cone_height_condition d K a₀ α t y → D.parameter_pair_specialization_condition g t y → D.coordinate_height_condition C₀ t y →
      (∀ q ∈ S, q.Prime) → D.uniform_mordell_bound_1 S n t y → 0 < n →
      bounded_power_series_subring.parameter_pair_specialization_condition g t y → bounded_power_series_subring.specialization_index_and_degree_conditions S c₀ t y → 0 < scale_cutoff_1 →
      (∀ q ∈ S, padicValInt q scale_cutoff_1 ≤ padicValNat q c₀) →
      (a' : ℝ) * Real.log n + a * finrank ℚ L' * (g * (logHeight
          (fun f => aeval (𝒞.extend_coordinates t y) (𝒞.W f)) / finrank ℚ L') - e * number_field_family_height t -
          g * (Real.log |(discr L : ℝ)| / finrank ℚ L)) - finrank ℚ L' * number_field_family_height t -
          C * (a + a' + 1) ≤
        Real.log (arithmetic_support_bound S (weighted_coefficient_pairing D bounded_power_series_subring n scale_cutoff_1 g e a a').num)

def cone_vanishing_and_theta_nonvanishing : Prop :=
  ∀ (𝒞 : Cone) (g e d a a' : ℕ) (K : ℝ) (a₀ : 𝒞.θ) (α : 𝒞.A) (L L' : Type) [Field L]
    [NumberField L] [Field L'] [NumberField L'] [Algebra L L'] (t : 𝒞.θ → L) (y : 𝒞.η → L')
    (D bounded_power_series_subring : WeightedCoefficientTable 𝒞 L L') (S : Finset ℕ) (ζ : number_field_polynomial_2 𝒞 (finrank ℚ L) (finrank ℚ L') → ℤ),
    𝒞.cone_height_condition d K a₀ α t y → D.parameter_pair_specialization_condition g t y → bounded_power_series_subring.parameter_pair_specialization_condition g t y →
    D.Isw_100 _ _ true t y ζ → bounded_power_series_subring.Isw_100 _ _ false t y ζ → weighted_table_relation _ _ D bounded_power_series_subring ζ →
    dedekind_coefficient_condition _ _ (weighted_coefficient_pairing D bounded_power_series_subring (ζ (den true)) (ζ (den false)) g e a a') S ζ →
    (∀ i, eval ζ (cone_variable_substitution (𝒞 := 𝒞) (d₀ := finrank ℚ L) (d' := finrank ℚ L') g e a a' i) = 0) ∧
      eval ζ (theta_parameter_polynomial (𝒞 := 𝒞) (d₀ := finrank ℚ L) (d' := finrank ℚ L') a₀ α) ≠ 0

def weighted_pairing_ne_zero_and_height_bound : Prop :=
  ∀ (𝒞 : Cone) (g e d : ℕ) (K C₀ : ℝ) (a₀ : 𝒞.θ) (α : 𝒞.A), ∃ C : ℝ, ∀ a a' : ℕ,
    ∀ (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
      (t : 𝒞.θ → L) (y : 𝒞.η → L') (D bounded_power_series_subring : WeightedCoefficientTable 𝒞 L L') (n scale_cutoff_1 : ℤ),
      𝒞.cone_height_condition d K a₀ α t y → D.parameter_pair_specialization_condition g t y → bounded_power_series_subring.parameter_pair_specialization_condition g t y →
      logHeight ![(1 : L), D.exists_rational_intertwiner_of_weight_vanishing] / finrank ℚ L ≤ C₀ * (number_field_family_height t + 1) →
      logHeight ![(1 : L), bounded_power_series_subring.exists_rational_intertwiner_of_weight_vanishing] / finrank ℚ L ≤ C₀ * (number_field_family_height t + 1) →
      logHeight ![(1 : L'), D.G] / finrank ℚ L' ≤ C₀ * (number_field_family_height t + 1) →
      logHeight ![(1 : L'), bounded_power_series_subring.G] / finrank ℚ L' ≤ C₀ * (number_field_family_height t + 1) →
      logHeight ![(1 : L), bounded_power_series_subring.s / D.s] / finrank ℚ L ≤ C₀ * (number_field_family_height t + 1) →
      0 < n → 0 < scale_cutoff_1 → Real.log n ≤ C₀ * (number_field_family_height t + 1) →
      Real.log scale_cutoff_1 ≤ C₀ * (number_field_family_height t + 1) →
      weighted_coefficient_pairing D bounded_power_series_subring n scale_cutoff_1 g e a a' ≠ 0 ∧
        logHeight₁ (weighted_coefficient_pairing D bounded_power_series_subring n scale_cutoff_1 g e a a') ≤ C * (a + a' + 1) * (number_field_family_height t + 1)

def dedekind_extension_condition_37 : Prop :=
  cone_evaluation_log_height_bound → exists_weighted_table_with_height_bounds → exists_monomial_system_with_left_bounds → exists_prime_set_with_log_sum_bound →
    weighted_table_height_bounds_of_prime_control → exists_monomial_system_with_denom_valuations → exists_bounded_weighted_table_relation → exists_height_bounded_integer_sextuple → weighted_pairing_ne_zero_and_height_bound → weighted_pairing_log_support_lower_bound →
    cone_vanishing_and_theta_nonvanishing → intermediate_field_degree_condition_1

def number_field_prime_ideal_condition : Prop :=
  number_ring_prime_condition → integral_scaling_with_embedding_bounds → embedding_and_height_bounds_with_parameter → dedekind_extension_condition_1 →
    relative_discriminant_condition_1 → exists_weighted_table_with_height_bounds

def dedekind_arithmetic_hypothesis_9 : Prop := number_field_ideal_condition_11 → log_height_coord_le_of_first_eq_one → exists_monomial_system_with_left_bounds

def number_field_ideal_condition_61 : Prop :=
  dedekind_arithmetic_condition_7 → number_ring_integrality_condition → height_bound_with_finite_prime_log_sum → dedekind_extension_condition_1 →
    relative_discriminant_condition_1 → weighted_table_height_bounds_of_prime_control

def dedekind_extension_condition_42 : Prop := number_field_ideal_condition_11 → log_height_coord_le_of_first_eq_one → exists_monomial_system_with_denom_valuations

def fraction_generator_condition : Prop := log_height_coord_le_of_first_eq_one → exists_bounded_weighted_table_relation


def dedekind_uniform_bound_3 : Prop := log_height_coord_le_of_first_eq_one → exists_prime_set_with_log_sum_bound

def dedekind_arithmetic_condition_79 : Prop := log_height_coord_le_of_first_eq_one → weighted_pairing_ne_zero_and_height_bound

end w_arith.AbelianHeights_1
