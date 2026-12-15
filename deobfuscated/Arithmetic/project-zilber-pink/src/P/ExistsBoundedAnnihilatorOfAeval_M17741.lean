import P.EquivariantCoordinateAlgebra_M96394
import P.BinaryPolynomial_M45247
import P.NumberFieldCoordinateConditions_M00896
import P.InvariantSiegelFamily_M20259
import P.SignedLevelActionGrowthBounds_M80857
import P.EventuallyAndOfFieldExtensions_M17692
import P.EquivariantCoordinateAlgebra_M59757
set_option autoImplicit false
noncomputable section
namespace SiegelGeometry.weighted_degree_sequence_condition
open Matrix Complex
open SiegelGeometry.holds_for_admissible_forms (invariant_forms_submodule sym conjugate_point_condition EquivariantFiltrationFamily InvariantPrincipalOpenData)
open SiegelGeometry.scalar_extension_condition_1 (mem_valuation_subring_of_over divisor_section_space_1 matrix_submodule val eval_int_mv_polynomial ProjectiveImageCriterion FilteredValuationUnit IsSaturated_1)
open SiegelGeometry.finite_place_chordal_distance_properties (Equ_100 GeneratedFunctionAlgebra arithmetic_point_condition)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g M m : ℕ}

def PolynomialListBounds (a : IntegralLieBracketBasis g) (c : FiniteRelationWitnesses g M) : Prop := ∀ i, (2 * M : ℤ) ∣ 4 * ((c i : ℕ) : ℤ) - M * a i
def finite_witness_condition (T : Finset (FiniteRelationWitnesses g M)) : Prop := T.card = 4 ^ g ∧ ∀ a : IntegralLieBracketBasis g, ∃ c ∈ T, PolynomialListBounds a c
def graded_analytic_condition (g M : ℕ) : Prop := ∃ c : ℕ, ∀ (τ : WittCoordinateLift g) k η, GeneratedFunctionAlgebra M k τ → arithmetic_point_condition M k τ η →
  ∃ N, finite_place_chordal_distance_properties.BoundedCoefficientFamily τ N ∧ (N : ℝ) ≤ (Module.finrank ℚ k + η + 2) ^ c
def Ari_100 (g M : ℕ) : Prop :=
  16 ∣ M ∧ (∃ 𝒯, Sig_100 g M 𝒯 ∧ ∀ T, T ∈ 𝒯 ↔ finite_witness_condition T) ∧ level_action_with_cyclotomic_multiplier g M ∧ graded_analytic_condition g M
structure PairedCoordinateIndices (g M m : ℕ) where
  (z ζ χ χ' : Fin m)
  (u u' ρ ρ' : FiniteRelationWitnesses g M → Fin m)
abbrev SelfAdjointLieProjection (g M : ℕ) := (Finset (FiniteRelationWitnesses g M) × FiniteRelationWitnesses g M) ⊕ (Finset (FiniteRelationWitnesses g M) × (FiniteRelationWitnesses g M → ℕ) × FiniteRelationWitnesses g M)
def Is {F : Type} [CommRing F] (I : PairedCoordinateIndices g M m) (X : ℕ) (ξ : Fin m → F) : SelfAdjointLieProjection g M → Prop
  | .inl (T, c₁) => finite_witness_condition T ∧ ξ I.χ * ∏ c ∈ T, ξ (I.u c) = 1 ∧ ξ I.χ' * ∏ c ∈ T, ξ (I.u' c) = 1 ∧
      ξ I.z = ξ (I.u c₁) - ξ (I.u' c₁) ∧ ∀ c, ξ (I.u c) - ξ (I.u' c) = ξ I.z * ξ (I.ρ c)
  | .inr (Z, a, c₁) => c₁ ∉ Z ∧ 0 < a c₁ ∧ (∀ c, a c ≤ X) ∧ ξ I.z = ξ (I.u c₁) ∧ (∀ c, ξ (I.u' c) = ξ (I.u c)) ∧
      (∀ c ∈ Z, ξ (I.u c) = 0) ∧
      (∀ c ∉ Z, ξ (I.u c) ^ a c₁ = ξ I.z ^ a c * ξ (I.ρ c) ∧ ξ (I.ρ c) * ξ (I.ρ' c) = 1) ∧
      (∃ T, finite_witness_condition T ∧ Disjoint T Z) ∧ ∃ b : IntegralLieBracketBasis g, ∀ c, PolynomialListBounds b c → c ∈ Z ∨ 0 < a c
def EtaleSolution (I : PairedCoordinateIndices g M m) (c₀ : FiniteRelationWitnesses g M) (τ τ' : WittCoordinateLift g) (ξ : Fin m → ℂ) : Prop :=
  τ ∈ exi_130 g ∧ τ' ∈ exi_130 g ∧ number_field_evaluation_estimate M τ c₀ ≠ 0 ∧ number_field_evaluation_estimate M τ' c₀ ≠ 0 ∧ ξ I.ζ = ex (1 / (8 * M ^ 2)) ∧
    ∀ c, ξ (I.u c) = tangent_minor_cross_identity M c₀ τ c ∧ ξ (I.u' c) = tangent_minor_cross_identity M c₀ τ' c
def bounded_doubled_coordinates (l : ℕ) (c₀ : FiniteRelationWitnesses g M) (τ : WittCoordinateLift g) (a : IntegralLieBracketBasis g) : ℂ := theta_coefficient_1 (2 * l) τ a / number_field_evaluation_estimate M τ c₀
def theta_conjugation_relation (N : ℕ) (a : upper_half_plane_relation g ℤ) : Prop := congruent_at_prime N a 1 ∨ congruent_at_prime N a (-1)

section
variable {F : Type} [Field F] (l : ℕ) (v v' : HomogeneousDerivationPolynomial g ℤ) (ω z : F) (U U' : IntegralLieBracketBasis g → F) (O : ValuationSubring F)
def Bou_100 (a : upper_half_plane_relation g ℤ) : Prop := ∃ k : ℕ, ∀ x, O.valuation (U x - ω ^ k * U' (a *ᵥ x)) < 1
def uni_109 : Prop := ∃ γ : GermExpressionBound g, theta_conjugation_relation 32 γ.1 ∧ Bou_100 ω U U' O γ.1
def growth_ideal (N : upper_half_plane_relation g ℤ) : Prop := Isr_100 l (Nᵀ * J (Fin g) ℤ + J (Fin g) ℤ * N) ∧ Isr_100 l (is_term_add N * v - v * is_term_add N)
def EvenHeightInequalities (a η : IntegralLieBracketBasis g) (D k : ℕ) : Prop :=
  0 < D ∧ O.valuation (U ((4 : ℤ) • a + (2 * l : ℤ) • η)) ^ D = O.valuation z ^ k
def integral_transform_congruence (N : upper_half_plane_relation g ℤ) (s : ℤ) (a : IntegralLieBracketBasis g) (D k : ℕ) : Prop :=
  ∃ b t : ℤ, ¬ (l : ℤ) ∣ t ∧ t * (s * l ^ 2 * k - D * map_aeval_eq_zero_of_ker_le (N *ᵥ a) a) = D * l * b
def int_102 : SelfAdjointLieProjection g M → Prop
  | .inl _ => ∃ γ : GermExpressionBound g, theta_conjugation_relation 32 γ.1 ∧ Bou_100 ω U U' O γ.1 ∧ Isr_100 l (germ_derivation_polynomial γ * v - v' * germ_derivation_polynomial γ)
  | .inr _ => ∃ N s, ¬ (l : ℤ) ∣ s ∧ growth_ideal l v N ∧ ∀ a, ∃ η D k, EvenHeightInequalities l z U O a η D k ∧ integral_transform_congruence l N s a D k
def intertwining_condition : SelfAdjointLieProjection g M → Prop
  | .inl _ => ∀ γ : GermExpressionBound g, theta_conjugation_relation 32 γ.1 → Bou_100 ω U U' O γ.1 → Isr_100 l (germ_derivation_polynomial γ * v - v' * germ_derivation_polynomial γ)
  | .inr _ => ∃ N s, ¬ (l : ℤ) ∣ s ∧ growth_ideal l v N ∧ ∀ a η D k, EvenHeightInequalities l z U O a η D k → integral_transform_congruence l N s a D k
end
def preserves_tagged_data (O : ValuationSubring ℂ) (σ : ℂ ≃+* ℂ) : Prop :=
  ∀ a, IsAlgebraic ℚ a → a ∈ O → O.valuation (σ a - a) < 1

section
variable {n : ℕ} {L : Type} [Field L] [CharZero L]
structure GeneralPosition_1 (g : ℕ) (L : Type) [Field L] where
  ζ : ℤ → L
  (U U' : IntegralLieBracketBasis g → L)
  j : L →+* ℂ
  (τ τ' : WittCoordinateLift g)
structure GeneralPosition_1.AffineRelationSystem (G : GeneralPosition_1 g L) (I : PairedCoordinateIndices g M m) (c₀ : FiniteRelationWitnesses g M) (l : ℕ) (ξ : Fin m → L) : Prop where
  loc : EtaleSolution I c₀ G.τ G.τ' fun i => G.j (ξ i)
  root : ∀ k, G.j (G.ζ k) = not_mem_of_residue_relations (2 * l) k
  sys : ∀ a, G.j (G.U a) = bounded_doubled_coordinates l c₀ G.τ a ∧ G.j (G.U' a) = bounded_doubled_coordinates l c₀ G.τ' a
def GeneralPosition_1.witt_lift_compatibility_1 (G : GeneralPosition_1 g L) (c₀ : FiniteRelationWitnesses g M) (l : ℕ) (φ : L → ℂ) (τ τ' : WittCoordinateLift g) : Prop :=
  (∀ k, φ (G.ζ k) = not_mem_of_residue_relations (2 * l) k) ∧ ∀ a, φ (G.U a) = bounded_doubled_coordinates l c₀ τ a ∧ φ (G.U' a) = bounded_doubled_coordinates l c₀ τ' a
def GeneralPosition_1.K (G : GeneralPosition_1 g L) (T : Fin (n + 1) → L) (ξ : Fin m → L) : IntermediateField (matrix_submodule T) L :=
  IntermediateField.adjoin (matrix_submodule T) (Set.range ξ ∪ Set.range G.ζ ∪ Set.range G.U ∪ Set.range G.U')
def exists_residue_specialization {K : Type} [Field K] [Algebra K L] (E : IntermediateField K L) (σ : L ≃ₐ[K] L) : E →ₐ[K] L :=
  σ.toAlgHom.comp E.val
def exi_101 {K : Type} [Field K] [Algebra K L] (O : ValuationSubring L) (σ : L ≃ₐ[K] L) : ValuationSubring L :=
  O.comap (σ : L →+* L)
def eval_valuation_subring_compatibility (T : Fin (n + 1) → L) (E : IntermediateField (matrix_submodule T) L) (ev : divisor_section_space_1 T →+* ℂ) (w : ValuationSubring ℂ)
    (O : ValuationSubring L) : Prop :=
  ∀ a ∈ mem_valuation_subring_of_over T, a ∈ E → O.valuation a < 1 → w.valuation (val ev a) < 1
structure ModularDivisibilityData (I : PairedCoordinateIndices g M m) (c₀ : FiniteRelationWitnesses g M) (t : SelfAdjointLieProjection g M) (τ τ' : WittCoordinateLift g) (S : Fin m → ℂ) (X Z : ℕ)
    (T : Fin (n + 1) → L) (ξ : Fin m → L) (ev : divisor_section_space_1 T →+* ℂ) (N : ℕ) : Prop where
  two : 2 ≤ X
  mod : ProjectiveImageCriterion S X Z T ξ ev N
  div : ∃ Q : MvPolynomial (Fin m) ℤ, scalar_extension_condition_1.ClosedProjectiveEmbedding Q X (2 ^ X) ∧ T 0 = ξ I.z * MvPolynomial.aeval ξ Q
  loc : EtaleSolution I c₀ τ τ' S
  ty : Is I X ξ t
def bounded_weighted_family_estimate (w : Fin (n + 1) → ℂ) : Option (Fin n) → ℂ := fun o => w ((finSuccEquiv n).symm o)
def rename_option_variables (J : MvPolynomial (Fin (n + 1)) ℤ) : MvPolynomial (Option (Fin n)) ℤ :=
  MvPolynomial.rename (finSuccEquiv n) (MvPolynomial.X 0 * J)
abbrev cross_ratios_in_subfield (g n m : ℕ) := conjugate_point_condition (g + g) (Option (Fin n)) (Fin m)
def affine_height_le_of_pullback_vanishes (q : EquivariantFiltrationFamily (g + g) (Fin m)) : WittCoordinateLift g := sym (invariant_form_block false q.1)
def homogeneous_quotient_span_eq_iff (q : EquivariantFiltrationFamily (g + g) (Fin m)) : WittCoordinateLift g := sym (invariant_form_block true q.1)
structure AuxiliaryPolynomialBounds (I : PairedCoordinateIndices g M m) (c₀ : FiniteRelationWitnesses g M) (T : Fin (n + 1) → L) (ξ : Fin m → L) (Y : ℕ)
    (J : MvPolynomial (Fin (n + 1)) ℤ) (S : Set (cross_ratios_in_subfield g n m)) (Γ : Subgroup (GermExpressionBound (g + g)))
    (ρ : Bool → Γ →* GermExpressionBound g) : Prop where
  nd : ¬ MvPolynomial.X 0 ∣ J
  size : Pol_100 Y (rename_option_variables J)
  deg : J.totalDegree ≤ Y
  local_orbit_comparison : InvariantPrincipalOpenData (complexify_polynomial_1 (rename_option_variables J)) S Γ
  hs : ∀ p ∈ S, p.2.1 ∈ holds_for_admissible_forms.weight_submonoid (g + g)
  modular_action_equivariance : ∀ γ : Γ, ∀ p ∈ S, affine_height_le_of_pullback_vanishes (holds_for_admissible_forms.exists_rational_matrix_polynomials γ.1 p.2) = arithmeticAction_1 (ρ false γ).1 (affine_height_le_of_pullback_vanishes p.2) ∧
    homogeneous_quotient_span_eq_iff (holds_for_admissible_forms.exists_rational_matrix_polynomials γ.1 p.2) = arithmeticAction_1 (ρ true γ).1 (homogeneous_quotient_span_eq_iff p.2)
  conn : IsConnected S
  eval_sum_elim_eq_algebra_map_mul : FilteredNilpotentGenerators S Γ ρ
  four : ∀ γ ∈ Γ, congruent_at_prime 4 γ.1 1
  st : ∀ j γ, ρ j γ ∈ trace_span_of_paired_scalars g M ∧ congruent_at_prime 4 (ρ j γ).1 1
  finite_set_condition_6 : bounded_orbit_condition Y S Γ
  homogeneous_system_of_integral_extension : ∀ p ∈ S, EtaleSolution I c₀ (affine_height_le_of_pullback_vanishes p.2) (homogeneous_quotient_span_eq_iff p.2) p.2.2 ∧ ∃ φ : divisor_section_space_1 T →+* ℂ,
    p.1 = bounded_weighted_family_estimate (fun i => val φ (T i)) ∧ ∀ i, p.2.2 i = val φ (ξ i)
  sep : ∀ (σ : L ≃ₐ[matrix_submodule T] L) i, σ (ξ i) ≠ ξ i → ∃ b ∈ divisor_section_space_1 T, ∃ k : ℕ, (σ (ξ i) - ξ i) * b = (T 0 * eval_int_mv_polynomial T J) ^ k
end

def local_valuation_bound_1 : Prop := ∀ g, ThresholdIndexedPath fun M => ∃ 𝒯, Sig_100 g M 𝒯 ∧ ∀ T, T ∈ 𝒯 ↔ finite_witness_condition T
def even_theta_relations_valuation_condition : Prop := ∀ g, ThresholdIndexedPath fun M => ∃ A B : ℕ, ∀ (τ : WittCoordinateLift g) (k : Equ_100) [NumberField k] (c₀ : FiniteRelationWitnesses g M) (y : FiniteRelationWitnesses g M → k),
  GeneratedFunctionAlgebra M k τ → number_field_evaluation_estimate M τ c₀ ≠ 0 → (∀ c, (y c : ℂ) = tangent_minor_cross_identity M c₀ τ c) →
    Height.logHeight y ≤ A * (Module.finrank ℚ k : ℝ) ^ B * (1 + Real.log |(NumberField.discr k : ℝ)|)
def theta_bounded_subalgebra_condition : Prop := ∀ g M, Ari_100 g M → ∃ c : ℕ, ∀ (τ : WittCoordinateLift g) (k : Equ_100) [NumberField k] (c₀ : FiniteRelationWitnesses g M) (y : FiniteRelationWitnesses g M → k)
  (𝔥 : Lie g) (N A P : ℕ) (𝒬 : Finset ℕ), GeneratedFunctionAlgebra M k τ → number_field_evaluation_estimate M τ c₀ ≠ 0 → (∀ c, (y c : ℂ) = tangent_minor_cross_identity M c₀ τ c) →
  root_coordinate_condition 𝔥 τ → subalgebra_compatibility (𝔥 : Set (upper_half_plane_relation g ℚ)) N → 2 ≤ P → 0 < A → A ≤ P → Module.finrank ℚ k ≤ P → N ≤ 2 ^ P →
  (∀ p ∈ 𝒬, p.Prime ∧ ¬ p ∣ M ∧ ∃ O σ, O.valuation (p : ℂ) < 1 ∧ preserves_tagged_data O σ ∧ ∃ c, σ (y c) ≠ y c) →
  projective_point_field_condition τ (P ^ c) ∨ ∑ p ∈ 𝒬, Real.log p ≤ Height.logHeight y / A + P ^ c
def polynomial_method_condition : Prop := ∀ g M m, Ari_100 g M → ∃ c : ℕ, ∀ (I : PairedCoordinateIndices g M m) (c₀ : FiniteRelationWitnesses g M) (t : SelfAdjointLieProjection g M) (τ τ' : WittCoordinateLift g)
  (k : Equ_100) [NumberField k] (y : Fin m → k) (𝔥 : Lie g) (N P : ℕ) (v : HomogeneousDerivationPolynomial g ℤ) (v' : ℕ → HomogeneousDerivationPolynomial g ℤ) (𝒬 : Finset ℕ),
  EtaleSolution I c₀ τ τ' (fun i => y i) → Is I P y t → y I.z ≠ 0 → root_coordinate_condition 𝔥 τ → HomogeneousMetricData 𝔥 N v → 2 ≤ P →
  Module.finrank ℚ k ≤ P → N ≤ 2 ^ P →
  (∀ p ∈ 𝒬, p.Prime ∧ p ≠ 2 ∧ ∃ w : ValuationSubring k, w.valuation (p : k) < 1 ∧ (∀ i, y i ∈ w) ∧
    w.valuation (y I.z) < 1 ∧ ∀ O : ValuationSubring ℂ, O.comap (algebraMap k ℂ) = w → ∀ l : ℕ, l.Prime → P < l →
      l ≠ p → intertwining_condition l v (v' l) (y I.ζ : ℂ) (y I.z : ℂ) (bounded_doubled_coordinates l c₀ τ) (bounded_doubled_coordinates l c₀ τ') O t) →
  projective_point_field_condition τ (P ^ c) ∨ ∑ p ∈ 𝒬, Real.log p ≤ Height.logHeight (fun o : Option (Fin m) => o.elim 1 y) / P + P ^ c
def CanonicalHeights_1 : Prop := ∀ g M m n, Ari_100 g M → ∃ c : ℕ, ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L]
  (I : PairedCoordinateIndices g M m) c₀ t τ τ' S X Z (T : Fin (n + 1) → L) ξ ev N (𝔥 : Lie g) N₀ v (K : ℕ),
  ModularDivisibilityData I c₀ t τ τ' S X Z T ξ ev N → X ^ c ≤ Z → root_coordinate_condition 𝔥 τ → HomogeneousMetricData 𝔥 N₀ v → N₀ ≤ 2 ^ X →
  projective_point_field_condition τ (X ^ c) ∨ ∃ (J : MvPolynomial (Fin (n + 1)) ℤ) (ScaleDominates : ℕ), ¬ MvPolynomial.X 0 ∣ J ∧ J.totalDegree ≤ X ^ c ∧
    0 < ScaleDominates ∧ ScaleDominates ≤ 2 ^ (X + K) ^ c ∧ ∀ l : ℕ, l.Prime → ¬ l ∣ ScaleDominates → X ^ c < l →
    ∃ (G : GeneralPosition_1 g L) (eval_sum_eq_zero_map : divisor_section_space_1 T →+* ℂ) (O : ValuationSubring L), ModularDivisibilityData I c₀ t τ τ' S X Z T ξ eval_sum_eq_zero_map N ∧
      G.AffineRelationSystem I c₀ l ξ ∧ G.witt_lift_compatibility_1 c₀ l (val eval_sum_eq_zero_map) τ τ' ∧ FilteredValuationUnit T (G.K T ξ) (T 0 * MvPolynomial.aeval T J) ∧
      scalar_extension_condition_1.Over (eval_int_mv_polynomial T) (MvPolynomial.X 0) O ∧
      (t.isLeft → ∀ σ : L ≃ₐ[matrix_submodule T] L, O.valuation (σ (ξ I.z)) < 1 → uni_109 (ξ I.ζ) G.U G.U' (exi_101 O σ)) ∧
      ∀ v', ∃ B : Finset (G.K T ξ →ₐ[matrix_submodule T] L), B.card * K ≤ c * Module.finrank (matrix_submodule T) (G.K T ξ) ∧ IsSaturated_1 O B ∧
        ∀ σ : L ≃ₐ[matrix_submodule T] L, O.valuation (σ (ξ I.z)) < 1 →
          int_102 l v v' (ξ I.ζ) (ξ I.z) G.U G.U' (exi_101 O σ) t → exists_residue_specialization (G.K T ξ) σ ∈ B
end SiegelGeometry.weighted_degree_sequence_condition
