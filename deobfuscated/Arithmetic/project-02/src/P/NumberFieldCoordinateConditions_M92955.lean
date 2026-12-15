import P.SeparatingFormFamily_M76739

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.SaturatedSiegelFamilyData

open Module IntermediateFieldIndependence_2 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

def scalar_tower_condition (p : ∀ (L Ω K F : Type) [Field L] [Field Ω] [Field K] [Field F] [Algebra L Ω] [Algebra Ω K]
    [Algebra Ω F] [Algebra F K], Ω → Prop) : Prop :=
  field_tower_predicate_condition fun L Ω K _ _ _ _ _ t _ => ∀ (F : Type) [Field F] [Algebra Ω F] [Algebra F K] [IsScalarTower Ω F K]
    [IsCurveFunctionField Ω F], p L Ω K F t

def CommonFormallyEtaleHypersurfaceChart : Prop := bilinear_interpolation_principle fun L Ω K _ _ _ _ _ t x B => B (exi_113 K t) (exi_113 K t) = 0 ∧
  (∀ D, ∃ q : ℚ, B (exi_113 K t) D = q) ∧ B (exi_113 K t) (is_algebraic_of_mem_adjoin_1 K ({1, x} : Finset K)) = 1 ∧ EffectiveForm_1 L Ω (exi_113 K t) ∧
  ∀ D, EffectiveForm_1 L Ω D → 0 ≤ B (exi_113 K t) D

def four_term_growth_condition : Prop := scalar_tower_condition fun L Ω K F _ _ _ _ _ _ _ _ t => ∀ (P : Place_1 Ω F) (b : AbsoluteValueExtensionPoint L t),
  ∃ V : ValuationSubring K, siegel_scale_bounds b.1 V ∧ ∀ a : F, algebraMap F K a ∈ V ↔ P.finrank_le_sum_local_contributions 0 a ∧ b.1 (P.val a) ≤ 1

def Local_1 : Prop := tower_pairing_criterion fun L Ω K F _ _ _ _ _ _ _ _ t y B =>
  ∃ (E : is_metric_interpolant K → CartierDivisor Ω F) (l : is_metric_interpolant K → Place_1 Ω F → AbsoluteValueExtensionPoint L t → ℝ≥0), Loc y B E l

def IntegralMatrixHypotheses : Prop := ∀ (Ω F : Type) [Field Ω] [Field F] [Algebra Ω F] [IsCurveFunctionField Ω F] (E : CartierDivisor Ω F)
  (Z : Finset (Place_1 Ω F)), ∃ ev : F →ₗ[Ω] Z → Ω, (∀ a ∈ galois_double_theta_translate Ω E, ∀ P : Z, ev a P = P.1.val (a * P.1.exists_bounded_homogeneous_reduction ^ E P)) ∧
    galois_double_theta_translate Ω E ⊓ LinearMap.ker ev = galois_double_theta_translate Ω (E - ∑ P ∈ Z, Finsupp.single P 1) ∧
    (2 * (prime_matrix_condition_of_siegel_geometry Ω F : ℤ) + Z.card ≤ E.finrank_adjoin_le_card_of_galois_labels → (galois_double_theta_translate Ω E).map ev = ⊤) ∧
    (E - ∑ P ∈ Z, Finsupp.single P 1 : CartierDivisor Ω F).finrank_adjoin_le_card_of_galois_labels = E.finrank_adjoin_le_card_of_galois_labels - Z.card

def field_extension_parameter_condition : Prop := ∀ (Ω F : Type) [Field Ω] [Field F] [Algebra Ω F] [IsCurveFunctionField Ω F],
  (∀ S : Finset F, polynomial_family_relation S → (∀ s ∈ S, s ∈ galois_double_theta_translate Ω (exists_monic_division_degree_bound Ω S)) ∧ 0 ≤ (exists_monic_division_degree_bound Ω S).finrank_adjoin_le_card_of_galois_labels ∧ ∀ P : Place_1 Ω F,
    exists_monic_division_degree_bound Ω S P = -low (fun s : S => (s : F)) P ∧ ∃ s ∈ S, s ≠ 0 ∧ P.valuation_pow_degree_le_of_total_degree_le s = -exists_monic_division_degree_bound Ω S P) ∧
  (∀ (a : F) (E : CartierDivisor Ω F), a ≠ 0 → ∀ φ, a * φ ∈ galois_double_theta_translate Ω (E - hol_100 Ω a) ↔ φ ∈ galois_double_theta_translate Ω E) ∧
  ∀ u : F, four_term_relation Ω [u] → {c : Ω | ∃ P : Place_1 Ω F, 2 ≤ P.valuation_pow_degree_le_of_total_degree_le (u - algebraMap Ω F c)}.Finite ∧
    0 < (exists_monic_division_degree_bound Ω {1, u}).finrank_adjoin_le_card_of_galois_labels

def Num_100 : Prop := scalar_tower_condition fun L Ω _ F _ _ _ _ _ _ _ _ t => ∀ S : Finset F, polynomial_family_relation S → 0 < (exists_monic_division_degree_bound Ω S).finrank_adjoin_le_card_of_galois_labels →
  ∀ Q : Finset (S → L), 0 ∉ Q → ∃ (l : S → L) (a : F) (Z : Finset (Place_1 Ω F)), (∀ z ∈ Q, l ⬝ᵥ z ≠ 0) ∧
    a = ∑ s : S, algebraic_relation_of_cofinite_specializations Ω (l s) * (s : F) ∧ CutOutInWeight_1 L S a Z ∧ ∀ b : AbsoluteValueExtensionPoint L t, ∃ P : Place_1 Ω F,
      b.1 (P.val (a * P.exists_bounded_homogeneous_reduction ^ exists_monic_division_degree_bound Ω S P)) = exists_column_choice_for_det_product (fun s : S => (s : F)) P b.1

def EquivariantVectorCovectorFamily : Prop := tower_pairing_criterion fun L Ω K F _ _ _ _ _ _ _ _ t y B => ∀ E (l : is_metric_interpolant K → Place_1 Ω F → AbsoluteValueExtensionPoint L t → ℝ≥0),
  Loc y B E l → ∀ S : Finset F, polynomial_family_relation S → 0 < (exists_monic_division_degree_bound Ω S).finrank_adjoin_le_card_of_galois_labels → ∀ (J : Type) [Fintype J] (R : J → Finset F),
    (∀ j, polynomial_family_relation (R j)) → ∃ a Z, CutOutInWeight_1 L S a Z ∧ ∀ α : J →₀ ℕ, dot_singleton_coordinate Ω y B (mono (fun j => is_algebraic_of_mem_adjoin_1 K (R j)) α) (is_algebraic_of_mem_adjoin_1 K S) =
      -∑ P ∈ Z, mul_volume_ball_le_lintegral_of_circle_average fun b => eta_100 (l (is_algebraic_of_mem_adjoin_1 K (∏ j, R j ^ α j)) P b)

def intermediate_field_polynomial_condition_10 : Prop := tower_pairing_criterion fun L Ω K F _ _ _ _ _ _ _ _ t y B => ∀ E (l : is_metric_interpolant K → Place_1 Ω F → AbsoluteValueExtensionPoint L t → ℝ≥0),
  Loc y B E l → ∀ N (u : F), AlgebraicCoordinateData L t y B N → four_term_relation Ω [u] → {c : L | ¬∃ Z : Finset (Place_1 Ω F),
    CutOutInWeight_1 L {1, u} (u - algebraic_relation_of_cofinite_specializations Ω c) Z ∧ (∀ P ∈ Z, P.valuation_pow_degree_le_of_total_degree_le (u - algebraic_relation_of_cofinite_specializations Ω c) = 1 ∧ exists_monic_division_degree_bound Ω {1, u} P = 0 ∧
      ∀ b, l (is_algebraic_of_mem_adjoin_1 K {1, u}) P b = 1) ∧ -∑ P ∈ Z, mul_volume_ball_le_lintegral_of_circle_average (fun b => eta_100 (l N P b)) ≤ dot_singleton_coordinate Ω y B N (is_algebraic_of_mem_adjoin_1 K {1, u})}.Finite

def ring_prime_ideal_condition : Prop := tower_pairing_criterion fun L Ω K F _ _ _ _ _ _ _ _ t y B => ∀ E (l : is_metric_interpolant K → Place_1 Ω F → AbsoluteValueExtensionPoint L t → ℝ≥0),
  Loc y B E l → ∀ N, AlgebraicCoordinateData L t y B N → (finrank Ω (galois_double_theta_translate Ω (E N)) : ℝ) = commute_or_bounded_common_multiple t y B N ∧
    ∀ (ν : AbsoluteValueExtensionPoint L t → F → ℝ≥0) U, sub_100 (exists_branched_fibers_and_pullback F N) ν U → U ≤ galois_double_theta_translate Ω (E N) ∧
      ∀ b, ∀ a ∈ U, ∀ P : Place_1 Ω F, b.1 (P.val (a * P.exists_bounded_homogeneous_reduction ^ E N P)) ≤ l N P b * ν b a

def ApproximateInvariantBounds : Prop := tower_pairing_criterion fun L Ω K F _ _ _ _ _ _ _ _ t y B => ∀ N (u : F), AlgebraicCoordinateData L t y B N → four_term_relation Ω [u] → ∃ C : ℝ,
  ∀ (j : ℕ) (ν : AbsoluteValueExtensionPoint L t → F → ℝ≥0) U, sub_100 (exists_branched_fibers_and_pullback F (N + (j : ℚ) • is_algebraic_of_mem_adjoin_1 K {1, u})) ν U →
    (finrank Ω U : ℝ) = commute_or_bounded_common_multiple t y B (N + (j : ℚ) • is_algebraic_of_mem_adjoin_1 K {1, u}) → weighted_subspace_height ν U ≤ j * dot_singleton_coordinate Ω y B N (is_algebraic_of_mem_adjoin_1 K {1, u}) + C

def weighted_subspace_height_lower_bound : Prop := tower_pairing_criterion fun L Ω K F _ _ _ _ _ _ _ _ t y B => ∀ E (l : is_metric_interpolant K → Place_1 Ω F → AbsoluteValueExtensionPoint L t → ℝ≥0),
  Loc y B E l → ∀ (S₀ S : Finset F) a Z, AdmissibleScale Ω S₀ S → CutOutInWeight_1 L S a Z → ∃ C : ℝ, ∀ (R : Finset F) N N', polynomial_family_relation R →
    AlgebraicCoordinateData L t y B N → SamePowerClasses L Ω N' (N + is_algebraic_of_mem_adjoin_1 K S) → SamePowerClasses L Ω N' (is_algebraic_of_mem_adjoin_1 K S₀ + is_algebraic_of_mem_adjoin_1 K R) →
    ∀ (ν ν' : AbsoluteValueExtensionPoint L t → F → ℝ≥0) U U', sub_100 (exists_branched_fibers_and_pullback F N) ν U → (finrank Ω U : ℝ) = commute_or_bounded_common_multiple t y B N →
      sub_100 (exists_branched_fibers_and_pullback F N') ν' U' → (∀ φ ∈ U, a * φ ∈ U' ∧ ∀ b, ν' b (a * φ) ≤ ν b φ) →
      PolynomialTraceRealization ν' U' (S₀ * R : Finset F) → (finrank Ω U' : ℝ) = commute_or_bounded_common_multiple t y B N' ∧
        weighted_subspace_height ν U - ∑ P ∈ Z, mul_volume_ball_le_lintegral_of_circle_average (fun b => eta_100 (l (is_algebraic_of_mem_adjoin_1 K R) P b)) - C ≤ weighted_subspace_height ν' U'

def FixedDegree_1 : Prop := tower_pairing_criterion fun L Ω K F _ _ _ _ _ _ _ _ t y B => ∀ (J : Type) [Fintype J] (S₀ : Finset F) (S : J → Finset F),
  (∀ j, AdmissibleScale Ω S₀ (S j)) → ∃ C : ℝ, ∀ j, ∃ (l : S j → L) (a : F), a = ∑ s : S j, algebraic_relation_of_cofinite_specializations Ω (l s) * (s : F) ∧
    ∀ α β : J →₀ ℕ, β = α + Finsupp.single j 1 → ∀ (ν ν' : AbsoluteValueExtensionPoint L t → F → ℝ≥0) U U',
      sub_100 (exists_branched_fibers_and_pullback F (norm_kronecker_eq_mul K S₀ S α)) ν U → (finrank Ω U : ℝ) = commute_or_bounded_common_multiple t y B (norm_kronecker_eq_mul K S₀ S α) →
      sub_100 (exists_branched_fibers_and_pullback F (norm_kronecker_eq_mul K S₀ S β)) ν' U' → (∀ φ ∈ U, a * φ ∈ U' ∧ ∀ b, ν' b (a * φ) ≤ ν b φ) →
      PolynomialTraceRealization ν' U' (prods_1 S₀ S β) → (finrank Ω U' : ℝ) = commute_or_bounded_common_multiple t y B (norm_kronecker_eq_mul K S₀ S β) ∧
        weighted_subspace_height ν U - dot_singleton_coordinate Ω y B (norm_kronecker_eq_mul K S₀ S α) (norm_kronecker_eq_mul K S₀ S α) / 2 - C ≤
          weighted_subspace_height ν' U' - dot_singleton_coordinate Ω y B (norm_kronecker_eq_mul K S₀ S β) (norm_kronecker_eq_mul K S₀ S β) / 2

def valued_field_embedding_condition : Prop := tower_pairing_criterion fun L Ω K F _ _ _ _ _ _ _ _ t y B => ∀ (J : Type) [Fintype J] [Nonempty J] (S₀ : Finset F)
  (S : J → Finset F), (∀ j, AdmissibleScale Ω S₀ (S j)) → ∃ C : ℝ, ∀ (α : J →₀ ℕ) (ν : AbsoluteValueExtensionPoint L t → F → ℝ≥0) U,
    sub_100 (exists_branched_fibers_and_pullback F (norm_kronecker_eq_mul K S₀ S α)) ν U → PolynomialTraceRealization ν U (prods_1 S₀ S α) → (finrank Ω U : ℝ) = commute_or_bounded_common_multiple t y B (norm_kronecker_eq_mul K S₀ S α) ∧
      dot_singleton_coordinate Ω y B (norm_kronecker_eq_mul K S₀ S α) (norm_kronecker_eq_mul K S₀ S α) / 2 - C * (∑ j, (α j : ℝ) + 1) ≤ weighted_subspace_height ν U

def local_function_bound_1 : Prop := tower_pairing_criterion fun L Ω K F _ _ _ _ _ _ _ _ t y B => ∀ (Y ι : Type) [AddCommGroup Y] [Module Ω Y] [Fintype ι]
  [LinearOrder ι] (Λ : ValuationSubring K → Set Y) (p : ι → Y →ₗ[Ω] F) N (ν : AbsoluteValueExtensionPoint L t → Y → ℝ≥0) U,
  GradedWittAction L Λ p N → sub_100 Λ ν U → ∃ (ν' : ι → AbsoluteValueExtensionPoint L t → F → ℝ≥0) (U' : ι → Submodule Ω F),
    finrank Ω U = ∑ i, finrank Ω (U' i) ∧ weighted_subspace_height ν U = ∑ i, weighted_subspace_height (ν' i) (U' i) ∧
    (∀ i, sub_100 (exists_branched_fibers_and_pullback F (N i)) (ν' i) (U' i) ∧
      ∀ φ ∈ U, (∀ j, i < j → p j φ = 0) → p i φ ∈ U' i ∧ ∀ b, ν' i b (p i φ) ≤ ν b φ) ∧
    ((∀ i, AlgebraicCoordinateData L t y B (N i)) → (finrank Ω U : ℝ) ≤ ∑ i, commute_or_bounded_common_multiple t y B (N i) ∧
      ((finrank Ω U : ℝ) = ∑ i, commute_or_bounded_common_multiple t y B (N i) → ∀ i, (finrank Ω (U' i) : ℝ) = commute_or_bounded_common_multiple t y B (N i)))

def valuation_index_condition_2 (q : ℕ → Prop) : Prop := tower_pairing_criterion fun L Ω K F _ _ _ _ _ _ _ _ t y B => ∀ (Y ι : Type) [AddCommGroup Y]
  [Module Ω Y] [Module F Y] [IsScalarTower Ω F Y] [Fintype ι] (Λ : is_metric_interpolant K → ValuationSubring K → Set Y)
  (N : ι → is_metric_interpolant K), LocalDivisorSpaces L Ω F Λ N → ∀ (l : List F) D (a : ℝ), q l.length → four_term_relation Ω l →
    (∀ i, AlgebraicCoordinateData L t y B (N i + D)) → BaseChangeCompatibility L t y B (Λ (D + interpolant_of_list K l)) (fun i => N i + (D + interpolant_of_list K l)) a →
      BaseChangeCompatibility L t y B (Λ D) (fun i => N i + D) (a + l.length)

def padic_subfield_valuation_condition : Prop := valuation_index_condition_2 (· = 1)

def valuation_comparison_law : Prop := valuation_index_condition_2 fun _ => True

def valued_field_transfer_condition_1 : Prop := tower_pairing_criterion fun L Ω K F _ _ _ _ _ _ _ _ t y B => ∀ (J : Type) [Fintype J] [Nonempty J] (S₀ : Finset F)
  (S R : J → Finset F), (∀ j, AdmissibleScale Ω S₀ (S j) ∧ AdmissibleScale Ω S₀ (R j) ∧
    ∃ l : List F, four_term_relation Ω l ∧ SamePowerClasses L Ω (interpolant_of_list K l) (is_algebraic_of_mem_adjoin_1 K (S j) + is_algebraic_of_mem_adjoin_1 K (R j))) →
  ∃ C : ℝ, ∀ (α : J →₀ ℕ) (ν : AbsoluteValueExtensionPoint L t → F → ℝ≥0) U, sub_100 (exists_branched_fibers_and_pullback F (norm_kronecker_eq_mul K S₀ S α)) ν U →
    (finrank Ω U : ℝ) = commute_or_bounded_common_multiple t y B (norm_kronecker_eq_mul K S₀ S α) →
      weighted_subspace_height ν U ≤ dot_singleton_coordinate Ω y B (norm_kronecker_eq_mul K S₀ S α) (norm_kronecker_eq_mul K S₀ S α) / 2 + C * (∑ j, (α j : ℝ) + 1)

def valuation_normalization_law : Prop := ∀ (Ω F : Type) [Field Ω] [Field F] [Algebra Ω F] [IsCurveFunctionField Ω F] (J : Type) [Fintype J]
  (S : J → Finset F), (∀ j, polynomial_family_relation (S j) ∧ 0 < (exists_monic_division_degree_bound Ω (S j)).finrank_adjoin_le_card_of_galois_labels) → ∃ S₀, ∀ j, AdmissibleScale Ω S₀ (S j)

def valuation_extension_hypothesis_1 : Prop := scalar_tower_condition fun L Ω K F _ _ _ _ _ _ _ _ _ => basis_interpolation_principle L Ω K fun _ _ _ _ _ o G e M =>
  ∀ m I, LocalDivisorSpaces L Ω F (valuation_bound_of_derivation_stability F G e m I) (fun α : I => mono M α) ∧ ∀ D, Closed_1 Ω (valuation_bound_of_derivation_stability F G e m I D) ∧ letI := weighted_order_ideal_1 o I
    GradedWittAction L (valuation_bound_of_derivation_stability F G e m I D) (fun α : I => (lcoeff F α.1).restrictScalars Ω) fun α => mono M α + D

def polynomial_valuation_condition : Prop := scalar_tower_condition fun L Ω K F _ _ _ _ _ _ _ _ _ => basis_interpolation_principle L Ω K fun _ σ _ _ _ o G e M =>
  ∀ E (H : σ → Finset (σ →₀ F)), CompatibleResidueCoordinates L Ω o G e M E H → ∀ S₀ : Finset F, polynomial_family_relation S₀ → ∀ m I, valuation_coefficient_bound o m I → ∀ α ∈ I,
    ∀ s ∈ prods_1 S₀ (fun i => (H i).image (· i)) α, ∃ φ : MvPolynomial σ F,
      (∀ V, Over L Ω V → φ ∈ valuation_bound_of_derivation_stability F G e m I (is_algebraic_of_mem_adjoin_1 K S₀ + (m : ℚ) • E) V) ∧ (∀ β, α ≺[o] β → φ.coeff β = 0) ∧ φ.coeff α = s

def Top : Prop := tower_pairing_criterion fun L Ω K F _ _ _ _ _ _ _ _ t y B => basis_interpolation_principle L Ω K fun _ σ _ _ _ o G e M => Nonempty σ →
  ∀ E (H : σ → Finset (σ →₀ F)), CompatibleResidueCoordinates L Ω o G e M E H → ∀ S₀, (∀ i, AdmissibleScale Ω S₀ ((H i).image (· i))) → ∃ C : ℝ,
    ∀ m I, valuation_coefficient_bound o m I → BaseChangeCompatibility L t y B (valuation_bound_of_derivation_stability F G e m I (is_algebraic_of_mem_adjoin_1 K S₀ + (m : ℚ) • E))
      (fun α : I => mono M α + (is_algebraic_of_mem_adjoin_1 K S₀ + (m : ℚ) • E)) (C * (m + 1) * I.card)

def Lift : Prop := bilinear_interpolation_principle fun L Ω K _ _ _ _ _ t _ B => basis_interpolation_principle L Ω K fun _ σ _ _ _ o G e M => ∀ o' M',
  ProjectiveKobayashiChain L Ω o' G e M' → ∀ X, ∃ (l : List K) (H H' : σ → Finset (σ →₀ K)), four_term_relation Ω l ∧
    CompatibleResidueCoordinates L Ω o G e M (X + interpolant_of_list K l) H ∧ CompatibleResidueCoordinates L Ω o' G e M' (X + interpolant_of_list K l) H' ∧
    ∀ i, 0 < B (exi_113 K t) (M i + (X + interpolant_of_list K l)) ∧ 0 < B (exi_113 K t) (M' i + (X + interpolant_of_list K l))

def valuation_compatibility_law : Prop := bilinear_interpolation_principle fun L Ω K _ _ _ _ _ _ x _ => basis_interpolation_principle L Ω K fun _ σ _ _ _ o G e M => ∀ o' M',
  ProjectiveKobayashiChain L Ω o' G e M' → ∀ X, ∃ (F : Type) (_ : Field F) (_ : Algebra Ω F) (_ : Algebra F K) (_ : IsScalarTower Ω F K)
    (_ : IsCurveFunctionField Ω F) (y : F) (l : List F) (H H' : σ → Finset (σ →₀ F)), algebraMap F K y = x ∧
    four_term_relation Ω l ∧ CompatibleResidueCoordinates L Ω o G e M (X + interpolant_of_list K l) H ∧ CompatibleResidueCoordinates L Ω o' G e M' (X + interpolant_of_list K l) H' ∧
    ∀ i, 0 < (exists_monic_division_degree_bound Ω ((H i).image (· i))).finrank_adjoin_le_card_of_galois_labels ∧ 0 < (exists_monic_division_degree_bound Ω ((H' i).image (· i))).finrank_adjoin_le_card_of_galois_labels

def affine_chart_data : Prop := bilinear_interpolation_principle fun L Ω K _ _ _ _ _ t _ B => basis_interpolation_principle L Ω K fun _ σ _ _ _ o G e M => Nonempty σ →
  ∀ X, ∃ C : ℝ, ∀ m I, valuation_coefficient_bound o m I → (∀ α ∈ I, C ≤ B (exi_113 K t) (mono (fun i => M i + X) α)) →
    C * (m + 1) * I.card < ∑ α ∈ I, B (mono (fun i => M i + X) α) (mono (fun i => M i + X) α) →
      ∃ φ, φ ≠ 0 ∧ ∀ V, Over L Ω V → mem_valuation_relation_of_basis_power G e m ((m : ℚ) • X) V φ

def operator_matrix_transport_and_adjoint : Prop := bilinear_interpolation_principle fun L Ω K _ _ _ _ _ _ _ B => basis_interpolation_principle L Ω K fun _ σ _ _ _ _ G e M => Nonempty σ →
  ∀ o' M', ProjectiveKobayashiChain L Ω o' G e M' → ∃ (E D : is_metric_interpolant K) (C : ℝ), ∀ (m : ℕ) (I : Finset (σ →₀ ℕ)),
    (∀ α, α ∈ I ↔ ∑ i, α i = m) → ∑ α ∈ I, B (mono (fun i => M i + E) α + D) (mono (fun i => M i + E) α + D) ≤
      ∑ α ∈ I, B (mono (fun i => M' i + E) α + D) (mono (fun i => M' i + E) α + D) + C * (m + 1) * I.card

def monomial_parameter_condition : Prop := bilinear_interpolation_principle fun L Ω K _ _ _ _ _ _ _ B => basis_interpolation_principle L Ω K fun _ _ _ _ _ _ G e M => ∀ o' M',
  ProjectiveKobayashiChain L Ω o' G e M' → ∑ i, B (M i) (M i) ≤ ∑ i, B (M' i) (M' i)

def uniform_polynomial_growth : Prop := Base → SeparatingFormFamily → field_extension_parameter_condition → CommonFormallyEtaleHypersurfaceChart
def four_term_growth_of_base : Prop := Base → four_term_growth_condition
def logarithmic_sum_bound : Prop := Base → restriction_of_valuations_condition → field_extension_parameter_condition → four_term_growth_condition → Local_1
def valued_intermediate_field_reduction : Prop := Base → IntegralMatrixHypotheses
def comparison_condition : Prop := Base → field_extension_parameter_condition
def valuation_field_hypothesis_1 : Prop := Base → root_relation_place_condition → field_extension_parameter_condition → Num_100
def integral_descent_condition_4 : Prop := Base → field_extension_parameter_condition → four_term_growth_condition → Num_100 → EquivariantVectorCovectorFamily
def field_polynomial_system : Prop := Base → field_extension_parameter_condition → intermediate_field_polynomial_condition_10
def prime_ideal_condition_of_finite_submodule : Prop := Base → restriction_of_valuations_condition → ring_prime_ideal_condition
def submodule_group_condition_2 : Prop := Base → FinitePlaceAffineData → IntegralMatrixHypotheses → field_extension_parameter_condition → Local_1 → intermediate_field_polynomial_condition_10 → ring_prime_ideal_condition → ApproximateInvariantBounds
def valued_intermediate_field_specialization : Prop := Base → FinitePlaceAffineData → IntegralMatrixHypotheses → field_extension_parameter_condition → ring_prime_ideal_condition → weighted_subspace_height_lower_bound
def evaluation_height_bound_1 : Prop := Base → field_extension_parameter_condition → Local_1 → EquivariantVectorCovectorFamily → weighted_subspace_height_lower_bound → FixedDegree_1
def valued_intermediate_field_independence : Prop := Base → WeightedRingFiltration → field_extension_parameter_condition → Local_1 → ring_prime_ideal_condition → FixedDegree_1 → valued_field_embedding_condition
def intermediate_field_valuation_bound_24 : Prop := Base → restriction_of_valuations_condition → norm_preserving_triangular_lifts → Local_1 → ring_prime_ideal_condition → local_function_bound_1
def valuation_condition_of_normal_level_subgroup : Prop := CommonFormallyEtaleHypersurfaceChart → unit_ball_sum_decomposition → local_function_bound_1 → ApproximateInvariantBounds → padic_subfield_valuation_condition
def valued_intermediate_field_approximation : Prop := CommonFormallyEtaleHypersurfaceChart → padic_subfield_valuation_condition → valuation_comparison_law
def valued_intermediate_field_locality : Prop := Base → siegel_family_valued_extension_condition → field_extension_parameter_condition → Local_1 → FixedDegree_1 → valuation_comparison_law → ApproximateInvariantBounds → valued_field_transfer_condition_1
def valued_intermediate_field_finiteness : Prop := Base → field_extension_parameter_condition → valuation_normalization_law
def valued_intermediate_field_descent : Prop := monomial_coefficient_condition → valuation_extension_hypothesis_1
def valued_intermediate_field_existence : Prop := polynomial_valuation_condition
def analytic_differential_condition_38 : Prop := Base → WeightedRingFiltration → valuation_extension_hypothesis_1 → polynomial_valuation_condition → local_function_bound_1 → valued_field_embedding_condition → Top
def lift_of_valuation_and_nonresonance : Prop := CommonFormallyEtaleHypersurfaceChart → radical_certificate_analytic_growth → MatrixSplittingConditions → Sub → Lift
def valued_intermediate_field_uniqueness : Prop := Base → SeparatingFormFamily → Lift → valuation_compatibility_law
def polynomial_equation_condition : Prop := Base → common_nonzero_vector_of_positive_height → radical_certificate_analytic_growth → valuation_compatibility_law → valuation_normalization_law → valuation_extension_hypothesis_1 → Top → valuation_comparison_law → affine_chart_data
def admissibility_hypothesis : Prop :=
  Base → radical_certificate_analytic_growth → field_extension_parameter_condition → Local_1 → valuation_compatibility_law → valuation_normalization_law → valuation_extension_hypothesis_1 → Top → local_function_bound_1 → valued_field_transfer_condition_1 → operator_matrix_transport_and_adjoint
def valued_intermediate_field_bound_1 : Prop := WeightlessPointMass → valuation_extension_law → operator_matrix_transport_and_adjoint → monomial_parameter_condition

end w_arith.ValuedFieldExtensions_5.SaturatedSiegelFamilyData
