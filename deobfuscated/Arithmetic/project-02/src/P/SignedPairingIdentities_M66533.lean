import P.Value_M02877
import P.ComapTrivialOrDiscrete_M28064
import P.ValuationIntegralityCriterion_M56533

noncomputable section

open MvPolynomial NumberField IsLocalRing w_arith.V.EffectiveForm_1
open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.valuation_operator_compatibility
open Cone Genus_1

abbrev CyclicInvariantDivisor.PointTransferHypotheses {R : Type} [CommRing R] {g n : ℕ} (M : CyclicInvariantDivisor R g n) : Prop := M.pair_decomposition_condition fun _ : Unit => 1

def ArithmeticCoordinateBounds : Prop := ∀ (O K : Type) [CommRing O] [IsDomain O] [IsIntegrallyClosed O] [Field K] [Algebra O K]
  [IsFractionRing O K] (g a : ℕ) (D : FixedPairDecomposition O g) (p : ℕ → K) (y : O⸨X⸩), D.theta_value_entry_nonvanishing → DifferentialGenericPoint (D.map (algebraMap O K)) p →
  0 < a → y ∈ D.ring → laurent_series_condition a y → value_1 p (y.map (algebraMap O K)) ∈ (algebraMap O K).range →
    ∃ p₀, DifferentialGenericPoint D p₀ ∧ algebraMap O K ∘ p₀ = p

def polynomial_jet_compatibility : Prop := ∀ (R : Type) [CommRing R] (g : ℕ) (C : FixedPairDecomposition R g) (p : ℕ → R), 0 < g → C.theta_value_entry_nonvanishing →
  (DifferentialGenericPoint C p ↔ p 0 = 1 ∧ (∀ j ∈ C.card_mul_error_le, p j = 0) ∧ (∀ j > 4 * g + 1, p j = p (2 * g) * p (j - 2 * g) -
      ∑ l ∈ Finset.range j, (C.f (2 * g) * C.f (j - 2 * g)).coeff (-(l : ℤ)) * p l) ∧
    ∀ a ≤ 4 * g + 1, ∀ b ≤ 4 * g + 1, p a * p b = value_1 p (C.f a * C.f b)) ∧
  ∀ (C₀ : FixedPairDecomposition R g) μ Φ p', C₀.theta_value_entry_nonvanishing → C₀.OrderedFamilyIso C μ Φ → (∀ j ∈ C.card_mul_error_le, p j = 0 ∧ p' j = 0) →
    (∀ l ≤ 4 * g + 1, value_1 p (Φ (C₀.f l)) = value_1 p' (Φ (C₀.f l))) → ∀ j ≤ 4 * g + 1, p j = p' j

def pairing_absolute_value_hypothesis : Prop := ∀ (R : Type) [CommRing R] (g n : ℕ) (M : CyclicInvariantDivisor R g n), 0 < g → M.theta_value_entry_nonvanishing → M.OrderedFamilyIso M 1 AlgEquiv.refl ∧
  (∀ μ : Rˣ, ∃ M' Φ, M'.theta_value_entry_nonvanishing ∧ M.ScaleHierarchy μ M' ∧ M.OrderedFamilyIso M' μ Φ ∧ ∀ S, M.IsForm_1 S → M'.IsForm_1 S) ∧
  (∀ μ M' M'', M.ScaleHierarchy μ M' → M.ScaleHierarchy μ M'' → M' = M'') ∧
  (∀ D μ Φ, D.theta_value_entry_nonvanishing → M.OrderedFamilyIso D μ Φ → D.OrderedFamilyIso M μ⁻¹ Φ.symm ∧ (M.PointTransferHypotheses → D.PointTransferHypotheses) ∧ (M.CoprimeTripleSequence → D.CoprimeTripleSequence) ∧
    ∀ D' ν Ψ, D'.theta_value_entry_nonvanishing → D.OrderedFamilyIso D' ν Ψ → M.OrderedFamilyIso D' (μ * ν) (Φ.trans Ψ)) ∧
  (∀ μ M' D D' S b, M.ScaleHierarchy μ M' → D.ScaleHierarchy μ D' → M.pair_decomposition_compatible_1 S b D → ∃ b', M'.pair_decomposition_compatible_1 S b' D') ∧
  (IsUnit (small g : R) → ∀ S b C', M.toFixedPairDecomposition.pair_decomposition_compatible_1 S b C' → ∃! p, M.pair_decomposition_compatible_1 S b ⟨C', p⟩) ∧
  ∀ (R' : Type) [CommRing R'] (ρ : R →+* R'), (M.map ρ).theta_value_entry_nonvanishing ∧ (∀ S b D, M.pair_decomposition_compatible_1 S b D → (M.map ρ).pair_decomposition_compatible_1 S (ρ ∘ b) (D.map ρ)) ∧
    ∀ D μ Φ, D.theta_value_entry_nonvanishing → M.OrderedFamilyIso D μ Φ → ∃ Φ', (M.map ρ).OrderedFamilyIso (D.map ρ) (Units.map (ρ : R →* R') μ) Φ'

def exists_integral_gap_model_with_scale : Prop := ∀ (O K ι : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K]
  [Algebra O K] [IsFractionRing O K] (g n : ℕ) (M : CyclicInvariantDivisor K g n) (M' : ι → CyclicInvariantDivisor K g n) (D : CyclicInvariantDivisor O g n) (μ : Kˣ)
  (Φ : K⸨X⸩ ≃ₐ[K] K⸨X⸩), 0 < g → IsUnit (small g : O) → M.theta_value_entry_nonvanishing → M.pair_decomposition_compatibility M' → D.theta_value_entry_nonvanishing →
  M.OrderedFamilyIso (D.map (algebraMap O K)) μ Φ → ∃ (a : ι) (D' : CyclicInvariantDivisor O g n) (Ψ : O⸨X⸩ ≃ₐ[O] O⸨X⸩), D'.theta_value_entry_nonvanishing ∧
    (M' a).ScaleHierarchy μ (D'.map (algebraMap O K)) ∧ D.OrderedFamilyIso D' 1 Ψ

def differential_generic_point_equations : Prop := integral_index_family_condition fun g {N} S co => ∃ E : Fin (geometric_bound_le_ack g) → MvPolynomial (Fin N ⊕ Fin (4 * g + 2)) ℤ,
  (∀ i, Bounded_1 (geometric_bound_le_ack g) (E i)) ∧ ∀ (L : Type) [Field L] [CharZero L] (C : FixedPairDecomposition L g) (v : Fin (4 * g + 2) → L),
    C.IsForm_1 S → ((∀ i, aeval (Sum.elim (C.exists_embedding_tensor_retraction co) v) (E i) = 0) ↔ ∃ p, DifferentialGenericPoint C p ∧ ∀ j, p j.1 = v j)

def HeightTransfer_1 : Prop := integral_index_family_condition fun g {N} S co => ∃ (e : ℕ) (T : ℕ → ℕ → MvPolynomial (Fin N ⊕ Fin (2 * g)) ℤ),
  small g ^ e ≤ 2 ^ geometric_bound_le_ack g ∧ (∀ l j, Bounded_1 (geometric_bound_le_ack g) (T l j)) ∧ ∀ (L R : Type) [Field L] [CharZero L] [CommRing R]
    (ρ : L →+* R) (C : FixedPairDecomposition L g) (b : Fin (2 * g) → R) (Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩), C.IsForm_1 S → has_unit_multiplier 1 Φ →
    Φ ((C.map ρ).fif_100 b) = HahnSeries.single (-(2 * g : ℕ) : ℤ) 1 → ∀ l ≤ 4 * g + 1, ∀ j,
      aeval (Sum.elim (ρ ∘ C.exists_embedding_tensor_retraction co) b) (T l j) = small g ^ e * (Φ ((C.map ρ).f l)).coeff (-(j : ℤ))

def number_field_height_bound_1 (g n : ℕ) : ℕ := ex^[3] (geometric_bound_le_ack (g + n))

def differential_matrix_point_principle (P : ∀ (g n : ℕ) {N : ℕ}, Finset ℕ → (Fin N → sta_100 n) → Prop) : Prop :=
  ∀ (g n N : ℕ) (S : Finset ℕ) (co : Fin N → sta_100 n), 0 < g → bounded_triple g S → Function.Injective co →
    Set.range co = bounded_standard_monomials g n → P g n S co

def cyclic_divisor_coordinate_equations : Prop := differential_matrix_point_principle fun g n {N} S co => ∃ E : Fin (number_field_height_bound_1 g n) → MvPolynomial (Fin N) ℤ,
  (∀ i, Bounded_1 (number_field_height_bound_1 g n) (E i)) ∧ ∀ (L : Type) [Field L] [CharZero L] (x : Fin N → L),
    (∀ i, aeval x (E i) = 0) ↔ ∃ M : CyclicInvariantDivisor L g n, M.IsForm_1 S ∧ M.eval2_pderiv_sum_smul_map ∘ co = x

def polynomial_pair_decomposition_condition : Prop := differential_matrix_point_principle fun g n {N} S co => ∃ δ : Fin (number_field_height_bound_1 g n) → MvPolynomial (Fin N) ℤ,
  (∀ l, Bounded_1 (number_field_height_bound_1 g n) (δ l)) ∧ ∀ (R : Type) [CommRing R] (D : CyclicInvariantDivisor R g n), IsUnit (small g : R) → D.theta_value_entry_nonvanishing →
    D.RelatedMatrixImages → D.card_mul_error_le = S → D.pair_decomposition_condition fun l => aeval (D.eval2_pderiv_sum_smul_map ∘ co) (δ l)

def polynomial_system_unique_triple : Prop := differential_matrix_point_principle fun g n {N} S₀ co => ∀ S, bounded_triple g S →
  ∃ P : Fin (number_field_height_bound_1 g n) → MvPolynomial (Fin N ⊕ Fin N ⊕ Fin (2 * g + 3)) ℤ, (∀ i, Bounded_1 (number_field_height_bound_1 g n) (P i)) ∧
    ∀ (L R : Type) [Field L] [CharZero L] [CommRing R] (ρ : L →+* R) (M : CyclicInvariantDivisor L g n), M.IsForm_1 S₀ →
      ∀ (z : Fin N → R) (b : Fin (2 * g) → R),
        ((∃ D, (M.map ρ).pair_decomposition_compatible_1 S b D ∧ D.eval2_pderiv_sum_smul_map ∘ co = z) ↔
          ∃ u : Fin 3 → R, ∀ i, aeval (Sum.elim (ρ ∘ M.eval2_pderiv_sum_smul_map ∘ co) (Sum.elim z (Fin.append b u))) (P i) = 0) ∧
        {u : Fin 3 → R | ∀ i, aeval (Sum.elim (ρ ∘ M.eval2_pderiv_sum_smul_map ∘ co) (Sum.elim z (Fin.append b u))) (P i) = 0}.Subsingleton

def SignedPairingIdentities : Prop := ∀ g n S₀ Q co cell, 0 < g → Isw_100 g n S₀ Q co cell → ∀ (L : Type) [Field L] [CharZero L],
  (∀ M : CyclicInvariantDivisor L g n, M.IsForm_1 S₀ → (Q.DifferentialGenericPoint (M.eval2_pderiv_sum_smul_map ∘ co) ↔ M.PointTransferHypotheses) ∧
    (∀ S : Subring L, IsUnit (small g : S) → (∀ p, M.eval2_pderiv_sum_smul_map (co p) ∈ S) →
      ∃ M₀ : CyclicInvariantDivisor S g n, M₀.IsForm_1 S₀ ∧ M₀.map S.subtype = M) ∧
    (Q.finite_lattice_configuration (M.eval2_pderiv_sum_smul_map ∘ co) → ∃ (r : ℕ) (M' : Fin r → CyclicInvariantDivisor L g n), M.pair_decomposition_compatibility M')) ∧
  (∀ M M' : CyclicInvariantDivisor L g n, M.theta_value_entry_nonvanishing → M'.theta_value_entry_nonvanishing → M.RelatedMatrixImages → M'.RelatedMatrixImages → M.card_mul_error_le = M'.card_mul_error_le →
    M.eval2_pderiv_sum_smul_map ∘ co = M'.eval2_pderiv_sum_smul_map ∘ co → M = M') ∧
  ∀ (O : ValuationSubring L) (D : CyclicInvariantDivisor L g n) S, IsUnit (small g : O) → D.theta_value_entry_nonvanishing → D.RelatedMatrixImages → D.card_mul_error_le = cell S →
    (∀ p, D.eval2_pderiv_sum_smul_map (co p) ∈ O) → ∃ D₀ : CyclicInvariantDivisor O g n, D₀.theta_value_entry_nonvanishing ∧ D₀.map O.subtype = D ∧
      ((∃ l, O.valuation (aeval (D.eval2_pderiv_sum_smul_map ∘ co) (Q.δ S l)) = 1) ↔ D₀.PointTransferHypotheses)

def radial_contraction_system_principle : Prop := system_principle System.EquivariantRadialContraction

def cyclic_divisor_local_condition {F : Type} [Field F] [NumberField F] {g n : ℕ} (M : CyclicInvariantDivisor F g n) (w : FinitePlace F) : Prop :=
  ∃ (O : Subring F) (D : CyclicInvariantDivisor O g n) (μ : Fˣ) (Ψ : F⸨X⸩ ≃ₐ[F] F⸨X⸩), (∀ a, a ∈ O ↔ w a ≤ 1) ∧ D.theta_value_entry_nonvanishing ∧ D.PointTransferHypotheses ∧
    M.OrderedFamilyIso (D.map O.subtype) μ Ψ

def place_weight_condition_2 : Prop := ∀ g n S₀ Q co cell, 0 < g → Isw_100 g n S₀ Q co cell → ∀ (F : Type) [Field F] [NumberField F]
  (M : CyclicInvariantDivisor F g n) (S : Set (FinitePlace F)), M.IsForm_1 S₀ → (∀ w ∉ S, cyclic_divisor_local_condition M w) → Q.ThetaValueCompatibility (M.eval2_pderiv_sum_smul_map ∘ co) S

def height_transfer_condition : Prop := ∀ (F : Type) [Field F] [NumberField F] (g n : ℕ) (A : Subalgebra F F⸨X⸩) (χ : Fin n → A →ₐ[F] F),
  0 < g → laurent_genus_condition g A → Function.Injective χ → ∃ M : CyclicInvariantDivisor F g n, M.IsForm_1 M.card_mul_error_le ∧ M.PointTransferHypotheses ∧
    (∀ w : FinitePlace F, sharp_mordell_character_bound g χ w.1 → cyclic_divisor_local_condition M w) ∧
    ∀ (E : Type) [Field E] [Algebra F E] (D : CyclicInvariantDivisor E g n) Ψ (μ : E) (v : AbsoluteValue E ℝ), D.theta_value_entry_nonvanishing →
      (M.map (algebraMap F E)).OrderedFamilyIso D 1 Ψ → μ ≠ 0 → (∀ j ∈ Set.Icc (2 * g) (4 * g),
        (∀ w : ℕ, v (μ ^ w * D.c j w) ≤ 1) ∧ ∀ i, v (μ ^ j * D.val i j) ≤ 1) → ∃ ι : A →ₐ[F] E⸨X⸩, laurent_embedding_bound_1 g χ v ι μ

structure ArithmeticProductHypotheses : Prop where
  exists_bihomogeneous_coordinates : EquivariantRadialContraction
  differential_family_estimate_2 : meromorphic_continuity_condition_1
  sums_1 : DenseRationalPlaceSystem.number_field_absolute_value_condition_12
  cells : OppositeUnipotentFactorization.CoreHypotheses
  filtered_independent_frame : CompactDomainData
  norm : bounded_polynomial_denominator_clearing
  norm_sq_mul_pow_le_sum_of_squares : dedekind_domain_arithmetic_condition_2
  has_100 : exists_universal_normalized_gap_model
  root : integral_polynomial_family_condition_1
  point : integral_coefficient_condition_8
  discr : integral_relation_condition_2
  form : integral_polynomial_bound_14
  maximal : intermediate_field_valuation_principle
  scale : Genus_1.divisor_space_polynomial_system_condition
  aeval_unramified_of_derivations_eq_zero : torus_place_compatibility
  bounded : number_field_local_condition_17

def IntegralDerivationHypotheses : Prop := ResidueMetricCompatibility ∧ pairing_absolute_value_hypothesis ∧ exists_divisor_with_noncoprime_reduction ∧ SignedPairingIdentities ∧ polynomial_system_property ∧ radial_contraction_system_principle ∧ valuation_derivation_condition_2 ∧
  differential_valuation_condition_1 ∧ valuation_derivation_condition ∧ differential_valuation_bound_2

end w_arith.PolynomialLinearAlgebra_1.valuation_operator_compatibility
