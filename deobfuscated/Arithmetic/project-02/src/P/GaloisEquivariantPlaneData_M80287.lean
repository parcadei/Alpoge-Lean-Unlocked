import P.DistLeOfRareResidueError_M58254

noncomputable section
namespace w_arith.UniformTestBounds
open has_bounded_polynomial_representation.V IsLocalRing Polynomial IntermediateField Module TensorProduct
open scoped Classical Polynomial.Bivariate

def field_extension_predicate_condition (P : ∀ (K L : Type) [Field K] [Field L] [Algebra K L], Prop) : Prop :=
  ∀ (K L : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field L] [Algebra K L] [Mie_100 K L], P K L

def valuation_subring_predicate_condition_1 (P : ∀ {K : Type} (L : Type) [Field K] [Field L] [Algebra K L], ValuationSubring K → Prop) : Prop :=
  field_extension_predicate_condition fun K L _ _ _ => ∀ W : ValuationSubring K, (∀ q : ℚ, (q : K) ∈ W) → P L W

def valuation_subring_predicate_condition_2 (P : ∀ {K L : Type} [Field K] [Field L] [Algebra K L], ValuationSubring K → L → Prop) : Prop :=
  valuation_subring_predicate_condition_1 fun {K} L _ _ _ W => ∀ f : L, Transcendental K f → P W f

def transcendental_place_principle_1 (P : ∀ {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K} {f : L} {m : ℕ}
    {Q : Fin m → PadicComplexValuation K L}, TranscendentalPlaceData W f Q → Prop) : Prop :=
  valuation_subring_predicate_condition_1 fun {K} L _ _ _ W => ∀ (f : L) (m : ℕ) (Q : Fin m → PadicComplexValuation K L) (ν : TranscendentalPlaceData W f Q), P ν

def GeneratedSubspace : Prop := valuation_subring_predicate_condition_1 fun {K} L _ _ _ W => IsAlgClosed (ResidueField W) ∧ CharZero (ResidueField W) ∧
  (∀ V : ValuationExtensionWithFrame L W, Mie_100 (ResidueField W) V.extended_coordinate_values ∧ (∀ x, ∃ a : K, V.V.valuation x = V.V.valuation (algebraMap K L a)) ∧
    (∀ x, TranslatedFrame K V.V x ↔ Transcendental (ResidueField W) (V.dist_le_of_rare_residue_error x)) ∧ ∀ x, TranslatedFrame K V.V x → Transcendental K x ∧
      ∀ p : K[X], aeval x p ∈ V.V ↔ ∀ n, p.coeff n ∈ W) ∧
  (∀ b : PolynomialIdentityWitness L W, UniformSectionFrameBounds W b.ring ∧ ∀ x, ¬ TranslatedFrame K b.ring x ∧ (x ∈ b.ring ↔ x ∈ b.1.V ∧ b.2.1 (b.1.dist_le_of_rare_residue_error x) ≤ 1) ∧
    (b.ring.valuation x < 1 ↔ x ∈ b.1.V ∧ b.2.1 (b.1.dist_le_of_rare_residue_error x) < 1)) ∧
  ∀ Q : PadicComplexValuation K L, UniformSectionFrameBounds W (exists_etale_factorization_1 W Q) ∧ ∀ x, ¬ TranslatedFrame K (exists_etale_factorization_1 W Q) x ∧ (x ∈ exists_etale_factorization_1 W Q ↔ Q.1 x ≤ 1 ∧ Q.ev x ∈ W) ∧
    ((exists_etale_factorization_1 W Q).valuation x < 1 ↔ Q.1 x ≤ 1 ∧ W.valuation (Q.ev x) < 1)

def field_extension_type : Prop := valuation_subring_predicate_condition_2 fun {K L} _ _ _ W f => (exists_bounded_irreducible_cover W f).Finite ∧ (exists_bounded_irreducible_cover W f).Nonempty ∧ exists_bounded_irreducible_cover W f⁻¹ = exists_bounded_irreducible_cover W f ∧
  (∀ x, x ∈ preserves_product_and_polynomial_of_approx (⊤ : Subring K) f ↔ ∀ Q : PadicComplexValuation K L, Q.1 f ≤ 1 → Q.1 x ≤ 1) ∧
  (∀ x, x ∈ preserves_product_and_polynomial_of_approx W.toSubring f ↔ x ∈ preserves_product_and_polynomial_of_approx (⊤ : Subring K) f ∧ ∀ V ∈ exists_bounded_irreducible_cover W f, x ∈ V.V) ∧
  (∀ x ∈ preserves_product_and_polynomial_of_approx W.toSubring f, ∃ p, polynomial_valuation_condition_at_pair f x p ∧ ∀ n, p.coeff n ∈ W) ∧
  (∀ x, (∀ V ∈ exists_bounded_irreducible_cover W f, x ∈ V.V) → ∃ p : K[X], (∀ V ∈ exists_bounded_irreducible_cover W f, V.V.valuation (aeval f p) = 1) ∧
    aeval f p * x ∈ preserves_product_and_polynomial_of_approx W.toSubring f) ∧
  (∀ V ∈ exists_bounded_irreducible_cover W f, ∀ x ∈ V.V, ∃ s ∈ preserves_product_and_polynomial_of_approx W.toSubring f, V.V.valuation s = 1 ∧ s * x ∈ preserves_product_and_polynomial_of_approx W.toSubring f) ∧
  ∀ y : ∀ V : ValuationExtensionWithFrame L W, V.extended_coordinate_values, ∃ x, ∀ V ∈ exists_bounded_irreducible_cover W f, x ∈ V.V ∧ V.dist_le_of_rare_residue_error x = y V

def Frame : Prop := valuation_subring_predicate_condition_2 fun {K L} _ _ _ W f =>
  ∑ᶠ V ∈ exists_bounded_irreducible_cover W f, finrank (ResidueField W)⟮V.dist_le_of_rare_residue_error f⟯ V.extended_coordinate_values = finrank K⟮f⟯ L ∧
  (∀ y ∈ preserves_product_and_polynomial_of_approx W.toSubring f, (∀ β ∈ preserves_product_and_polynomial_of_approx W.toSubring f, ∀ p n, polynomial_valuation_condition_at_pair f (y * β) p → W.valuation (p.coeff n) < 1) →
    ∀ V ∈ exists_bounded_irreducible_cover W f, V.V.valuation y < 1) ∧
  ∃ (β : Basis (Fin (finrank K⟮f⟯ L)) K⟮f⟯ L) (p : Matrix _ _ K[X]) (i : ℕ), (∀ a, β a ∈ preserves_product_and_polynomial_of_approx W.toSubring f) ∧
    (∀ a a', polynomial_valuation_condition_at_pair f (β a * β a') (p a a')) ∧ subring_element_condition W.toSubring (p.det.coeff i) ∧
      ∀ x, (∀ V ∈ exists_bounded_irreducible_cover W f, x ∈ V.V) → ∀ a, ∀ V ∈ exists_bounded_irreducible_cover W f, (β.repr x a : L) ∈ V.V

def submodule_fg_of_finite_dimensional_containment : Prop := valuation_subring_predicate_condition_2 fun {K L} _ _ _ W f => ∀ E : Submodule K L, FiniteDimensional K E →
  ∃ e : Fin (finrank K E) → L, LinearIndependent K e ∧ Submodule.span K (Set.range e) = E ∧
    LinearIndependent (ResidueField W) (fun i (V : exists_bounded_irreducible_cover W f) => V.1.dist_le_of_rare_residue_error (e i)) ∧
      ∀ x, bounded_adjoin_representation W.toSubring e x ↔ x ∈ E ∧ ∀ V ∈ exists_bounded_irreducible_cover W f, x ∈ V.V

def ideal_bound_condition_2 : Prop := valuation_subring_predicate_condition_1 fun {K} L _ _ _ W => ∀ d : Derivation K L L, d ≠ 0 → ∀ (V : ValuationExtensionWithFrame L W) x, TranslatedFrame K V.V x →
  d x ≠ 0 ∧ (∀ v, d v / v / d x ∈ V.V) ∧ ∃ δ : Derivation (ResidueField W) V.extended_coordinate_values V.extended_coordinate_values, δ (V.dist_le_of_rare_residue_error x) = 1 ∧
    ∀ y ∈ V.V, d y / d x ∈ V.V ∧ V.dist_le_of_rare_residue_error (d y / d x) = δ (V.dist_le_of_rare_residue_error y)

def valuation_approximation_condition : Prop := valuation_subring_predicate_condition_2 fun {K L} _ _ _ W f => ∀ U : ValuationSubring L, UniformSectionFrameBounds W U →
  (∀ φ ∈ ({f, f⁻¹} : Set L), φ ∈ U → ∀ x, x ∈ exists_column_choice_for_det_product W f U ↔ ∃ s ∈ preserves_product_and_polynomial_of_approx W.toSubring φ, U.valuation s = 1 ∧
    s * x ∈ preserves_product_and_polynomial_of_approx W.toSubring φ) ∧ exists_column_choice_for_det_product W f⁻¹ U = exists_column_choice_for_det_product W f U ∧ exists_column_choice_for_det_product W f U ≤ U.toSubring ∧
  (∀ x ∈ exists_column_choice_for_det_product W f U, U.valuation x = 1 → x⁻¹ ∈ exists_column_choice_for_det_product W f U) ∧ (∀ x, IsIntegral (exists_column_choice_for_det_product W f U) x → x ∈ exists_column_choice_for_det_product W f U) ∧
  (TranslatedFrame K U f → exists_column_choice_for_det_product W f U = U.toSubring) ∧
  (¬ TranslatedFrame K U f → ∀ x ∈ exists_column_choice_for_det_product W f U, ∃ a ∈ W, U.valuation (x - algebraMap K L a) < 1) ∧
  (∀ U', UniformSectionFrameBounds W U' → (exists_column_choice_for_det_product W f U = exists_column_choice_for_det_product W f U' ↔ ∀ x ∈ exists_column_choice_for_det_product W f U, x ∈ U' ∧ (U.valuation x < 1 → U'.valuation x < 1))) ∧
  ∀ f', Transcendental K f' → f' ∈ exists_column_choice_for_det_product W f U ∨ f'⁻¹ ∈ exists_column_choice_for_det_product W f U → exists_column_choice_for_det_product W f' U ≤ exists_column_choice_for_det_product W f U ∧
    ∀ U', UniformSectionFrameBounds W U' → exists_column_choice_for_det_product W f U = exists_column_choice_for_det_product W f U' → exists_column_choice_for_det_product W f' U = exists_column_choice_for_det_product W f' U'

def valued_field_condition_1 : Prop := valuation_subring_predicate_condition_2 fun {K L} _ _ _ W f => ∀ U : ValuationSubring L, UniformSectionFrameBounds W U → ¬ TranslatedFrame K U f →
  (∃ b : PolynomialIdentityWitness L W, b.1 ∈ exists_bounded_irreducible_cover W f ∧ b.exists_column_choice_for_det_product f = exists_column_choice_for_det_product W f U) ∧ (∃ Q, exists_column_choice_for_det_product W f (exists_etale_factorization_1 W Q) = exists_column_choice_for_det_product W f U) ∧
  (∀ V ∈ exists_bounded_irreducible_cover W f, exists_column_choice_for_det_product W f U ≤ V.V.toSubring → ∃ P, PolynomialIdentityWitness.exists_column_choice_for_det_product ⟨V, P⟩ f = exists_column_choice_for_det_product W f U) ∧
    ∀ Q : PadicComplexValuation K L, (∀ x ∈ exists_column_choice_for_det_product W f U, Q.1 x ≤ 1) → exists_column_choice_for_det_product W f (exists_etale_factorization_1 W Q) = exists_column_choice_for_det_product W f U

def valuation_product_condition_1 : Prop := valuation_subring_predicate_condition_2 fun {K L} _ _ _ W f => ∀ U : ValuationSubring L, UniformSectionFrameBounds W U → ¬ TranslatedFrame K U f → ∀ x,
  (∀ b : PolynomialIdentityWitness L W, b.1 ∈ exists_bounded_irreducible_cover W f → b.exists_column_choice_for_det_product f = exists_column_choice_for_det_product W f U → x ∈ b.1.V) →
  (∀ Q : PadicComplexValuation K L, exists_column_choice_for_det_product W f (exists_etale_factorization_1 W Q) = exists_column_choice_for_det_product W f U → Q.1 x ≤ 1) → x ∈ exists_column_choice_for_det_product W f U

def presentation_parameter_condition : Prop := valuation_subring_predicate_condition_2 fun {_ L} _ _ _ W f => ∀ S ⊆ exists_bounded_irreducible_cover W f, S.Nonempty →
  (∀ b b' : PolynomialIdentityWitness L W, b.1 ∈ S → b'.1 ∈ exists_bounded_irreducible_cover W f → b.exists_column_choice_for_det_product f = b'.exists_column_choice_for_det_product f → b'.1 ∈ S) → S = exists_bounded_irreducible_cover W f

def NormalizedMomentBounds : Prop := field_extension_predicate_condition fun K L _ _ _ => (∀ D : Isr_100 K L, 2 * (prime_matrix_condition_of_siegel_geometry K L : ℤ) - 1 ≤ D.degree →
  (lie_residual_commutes D : ℤ) + prime_matrix_condition_of_siegel_geometry K L = D.degree + 1) ∧ ∀ D E : Isr_100 K L, E ≤ D → 2 * (prime_matrix_condition_of_siegel_geometry K L : ℤ) - 1 ≤ E.degree →
    ∀ α ∈ period_map_absolute_value_bound D, ∃ x ∈ galois_double_theta_translate D, (α - fun _ => x) ∈ period_map_absolute_value_bound E

def affine_chart_data : Prop := valuation_subring_predicate_condition_2 fun {K _} _ _ _ W f => (∀ (c : ResidueDerivationData_1 W f), (∀ U, UniformSectionFrameBounds W U → ¬ TranslatedFrame K U f →
    c.t (exists_column_choice_for_det_product W f U) ≠ 0) ∧ ∀ x ∈ galois_double_theta_translate c.D, (∀ V ∈ exists_bounded_irreducible_cover W f, x ∈ V.V) →
  (∀ U, UniformSectionFrameBounds W U → ¬ TranslatedFrame K U f → x / c.t (exists_column_choice_for_det_product W f U) ∈ exists_column_choice_for_det_product W f U) ∧ c.extension_values_compatible fun V => V.dist_le_of_rare_residue_error x) ∧
  (∃ c : ResidueDerivationData_1 W f, (∀ O, c.t O = if f ∈ O then 1 else f) ∧ c.D = (exists_monic_division_degree_bound K f)⁻ ∧
    ∀ V ∈ exists_bounded_irreducible_cover W f, c.E V = (exists_monic_division_degree_bound (ResidueField W) (V.dist_le_of_rare_residue_error f))⁻) ∧
  ∀ (c c' : ResidueDerivationData_1 W f) (n : ℤ), ∃ c'' : ResidueDerivationData_1 W f, (∀ O, c''.t O = c.t O * c'.t O ^ n) ∧ c''.D = c.D + n • c'.D ∧
    ∀ V, c''.E V = c.E V + n • c'.E V

def number_ring_ideal_condition_1 : Prop := valuation_subring_predicate_condition_2 fun {K L} _ _ _ W f => ∀ (c : ResidueDerivationData_1 W f) (N : Finset (PolynomialIdentityWitness L W)),
  (∀ b ∈ N, b.1 ∈ exists_bounded_irreducible_cover W f) → c.D.degree + ∑ᶠ V ∈ exists_bounded_irreducible_cover W f, (V.g - 1) + N.card ≤
    ∑ᶠ V ∈ exists_bounded_irreducible_cover W f, (c.E V).degree + ((prime_matrix_condition_of_siegel_geometry K L : ℤ) - 1) + (N.image fun b => b.exists_column_choice_for_det_product f).card

def BlockNormalForm : Prop := transcendental_place_principle_1 fun {K L} _ _ _ {W f _ Q} ν => 2 * (prime_matrix_condition_of_siegel_geometry K L : ℤ) - 2 = ∑ᶠ V ∈ exists_bounded_irreducible_cover W f, (2 * V.g - 2) +
  ν.N.card ∧ (∀ b b' : PolynomialIdentityWitness L W, b.1 ∈ exists_bounded_irreducible_cover W f → b'.1 ∈ exists_bounded_irreducible_cover W f → b.exists_column_choice_for_det_product f = b'.exists_column_choice_for_det_product f → b ≠ b' → b ∈ ν.N ∧
    ∀ b'' : PolynomialIdentityWitness L W, b''.1 ∈ exists_bounded_irreducible_cover W f → b.exists_column_choice_for_det_product f = b''.exists_column_choice_for_det_product f → b'' = b ∨ b'' = b') ∧
  (∀ c : ResidueDerivationData_1 W f, c.D.degree = ∑ᶠ V ∈ exists_bounded_irreducible_cover W f, (c.E V).degree) ∧
  ∃ ν' : TranscendentalPlaceData W f⁻¹ Q, ν'.N = ν.N ∧ ν'.sum_abs_log_finite_places_le = ν.sum_abs_log_finite_places_le

def Lift : Prop := transcendental_place_principle_1 fun {_ L} _ _ _ {W f _ _} ν => ∀ (c : ResidueDerivationData_1 W f) (S : Set (ValuationExtensionWithFrame L W)),
  (∀ V ∈ S, V.g = 0 ∧ c.E V = 0) → (∀ b ∈ ν.N, ∀ b' ∈ ν.N, b.1 ∈ S → b'.1 ∈ S → b.exists_column_choice_for_det_product f = b'.exists_column_choice_for_det_product f → b = b') →
  (∀ V ∈ exists_bounded_irreducible_cover W f, V ∉ S → 2 * V.g - 1 + ν.filtration_data_of_injective_cast V ≤ (c.E V).degree) →
    ∀ y, c.extension_values_compatible y → ∃ x ∈ galois_double_theta_translate c.D, ∀ V ∈ exists_bounded_irreducible_cover W f, x ∈ V.V ∧ V.dist_le_of_rare_residue_error x = y V

def residue_specialization_compatible : Prop := valuation_subring_predicate_condition_2 fun {_ L} _ _ _ W f => ∃ s : Finset L, ↑s ⊆ (preserves_product_and_polynomial_of_approx W.toSubring f : Set L) ∧
  ∀ x ∈ preserves_product_and_polynomial_of_approx W.toSubring f, x ∈ Submodule.span (gen W.toSubring {f}) (s : Set L)

def matrix_row_condition : Prop := transcendental_place_principle_1 fun {K L} _ _ _ {W f _ _} ν => (∀ y : ∀ V : ValuationExtensionWithFrame L W, V.extended_coordinate_values,
  (∀ b : PolynomialIdentityWitness L W, b.1 ∈ exists_bounded_irreducible_cover W f → f ∈ b.ring → b.2.1 (y b.1) ≤ 1) → (∀ b ∈ ν.N, ∀ b' ∈ ν.N, f ∈ b.ring →
    b.exists_column_choice_for_det_product f = b'.exists_column_choice_for_det_product f → b.2.ev (y b.1) = b'.2.ev (y b'.1)) →
      ∃ x ∈ preserves_product_and_polynomial_of_approx W.toSubring f, ∀ V ∈ exists_bounded_irreducible_cover W f, V.dist_le_of_rare_residue_error x = y V) ∧
  ∀ b : PolynomialIdentityWitness L W, b.1 ∈ exists_bounded_irreducible_cover W f → b ∉ ν.N → ∀ Q : PadicComplexValuation K L, exists_column_choice_for_det_product W f (exists_etale_factorization_1 W Q) = b.exists_column_choice_for_det_product f →
    (∃ c : ResidueDerivationData_1 W f, c.D = field_range_le_of_ratios_generate Q ∧ c.E b.1 = field_range_le_of_ratios_generate b.2 ∧ ∀ V ≠ b.1, c.E V = 0) ∧
    ∀ u ∈ b.exists_column_choice_for_det_product f, b.2.valuation_pow_degree_le_of_total_degree_le (b.1.dist_le_of_rare_residue_error u) = 1 → Q.1 u < 1 → Q.valuation_pow_degree_le_of_total_degree_le u = 1 ∧
      ∀ Q' : PadicComplexValuation K L, exists_column_choice_for_det_product W f (exists_etale_factorization_1 W Q') = b.exists_column_choice_for_det_product f → Q'.1 u < 1 → Q' = Q

def siegel_family_valued_extension_condition : Prop := valuation_subring_predicate_condition_1 fun {K} L _ _ _ W => ∀ s : Finset L, s.Nonempty → (∀ x ∈ s, Transcendental K x) →
  ∃ f, Transcendental K f ∧ exists_bounded_irreducible_cover W f = ⋃ x ∈ s, exists_bounded_irreducible_cover W x ∧ ∀ U, UniformSectionFrameBounds W U → ∀ x ∈ s, x ∈ exists_column_choice_for_det_product W f U ∨ x⁻¹ ∈ exists_column_choice_for_det_product W f U

def analytic_regularity_condition_8 : Prop := field_extension_predicate_condition fun K L _ _ _ => ∀ x : L, Transcendental K x → ∃ T₀ : Finset K, ∀ (T : Finset K)
  (A : Finset (PadicComplexValuation K L)), (∀ P, P ∈ A ↔ 1 < P.1 x ∨ P.ev x ∈ T) →
    (finrank K⟮x⟯ L : ℤ) * (T.card - 1) ≤ 2 * (prime_matrix_condition_of_siegel_geometry K L : ℤ) - 2 + A.card ∧
      (T₀ ⊆ T → (finrank K⟮x⟯ L : ℤ) * (T.card - 1) = 2 * (prime_matrix_condition_of_siegel_geometry K L : ℤ) - 2 + A.card)

def intermediate_field_valuation_condition_39 : Prop := valuation_subring_predicate_condition_1 fun {K} L _ _ _ W => ∀ (m : ℕ) (Q : Fin m → PadicComplexValuation K L), Function.Injective Q →
  ∃ f, Nonempty (TranscendentalPlaceData W f Q)

def valued_extension_condition_2 : Prop := transcendental_place_principle_1 fun {K L} _ _ _ {W f m Q} ν => 2 < 2 * prime_matrix_condition_of_siegel_geometry K L + m → ¬ ν.ValuationPatchCover →
  ∃ f', Nonempty (TranscendentalPlaceData W f' Q) ∧ (exists_bounded_irreducible_cover W f').ncard < (exists_bounded_irreducible_cover W f).ncard

def BoundedCurveFrames : Prop := transcendental_place_principle_1 fun {_ L} _ _ _ {W f _ Q} ν => ∀ c : ResidueDerivationData_1 W f,
  (∀ V ∈ exists_bounded_irreducible_cover W f, 2 * V.g + 2 * ν.exi_118 V + 2 ≤ (c.E V).degree) → ∃ (η f' : L) (ν' : TranscendentalPlaceData W f' Q),
    exists_monic_division_degree_bound _ η + c.D = (exists_monic_division_degree_bound _ f')⁻ ∧ exists_bounded_irreducible_cover W f' = exists_bounded_irreducible_cover W f ∧ ν'.N = ν.N ∧ ν'.sum_abs_log_finite_places_le = ν.sum_abs_log_finite_places_le ∧ ν'.IsMeromorphicUnitAtCusp ∧
      ∀ V ∈ exists_bounded_irreducible_cover W f, V.V.valuation η = 1 ∧ (exists_monic_division_degree_bound (ResidueField W) (V.dist_le_of_rare_residue_error f'))⁻.degree = (c.E V).degree

def AnalyticLocalSection.point_coordinate_condition {K L : Type} [Field K] [Field L] [Algebra K L] {m : ℕ} (c : AnalyticLocalSection K L m) (W : ValuationSubring K)
    (U : ValuationSubring L) : Prop := c.z ∈ preserves_product_and_polynomial_of_approx W.toSubring c.φ ∧ preserves_product_and_polynomial_of_approx W.toSubring c.φ ≤ c.ring W.toSubring ∧
  c.ring W.toSubring ≤ U.toSubring

def GaloisEquivariantPlaneData : Prop := transcendental_place_principle_1 fun {K L} _ _ _ {W f m _} ν => ∀ b : PolynomialIdentityWitness L W, b.1 ∈ exists_bounded_irreducible_cover W f → f ∈ b.ring →
  (∀ b' ∈ ν.N, b'.exists_column_choice_for_det_product f = b.exists_column_choice_for_det_product f → ∃ a ∈ W, b'.2.valuation_pow_degree_le_of_total_degree_le (b'.1.dist_le_of_rare_residue_error (f - algebraMap K L a)) = 1) →
  ∃ c : AnalyticLocalSection K L m, c.φ = f ∧ c.point_coordinate_condition W b.ring ∧ c.G.Monic ∧ c.G.natDegree = finrank K⟮f⟯ L ∧ c.val c.G = 0 ∧
    K⟮f, c.z⟯ = ⊤ ∧ (∀ i j, (c.G.coeff i).coeff j ∈ W ∧ (c.h.coeff i).coeff j ∈ W) ∧ c.val c.h ≠ 0

def relative_derivation_pair_condition {K L : Type} [Field K] [Field L] [Algebra K L] (W : ValuationSubring K) (d : Derivation K L L) (k : ℕ)
    (D : Isr_100 K L) (φ η : L) : Prop := (∀ V ∈ exists_bounded_irreducible_cover W φ, V.V.valuation (η / d φ ^ k) = 1) ∧
  ∀ P : PadicComplexValuation K L, P.1 φ ≤ 1 → P.valuation_pow_degree_le_of_total_degree_le η = -(k • D) P

def AffineRatioCover : Prop := transcendental_place_principle_1 fun {K L} _ _ _ {W f m Q} ν => ν.IsMeromorphicUnitAtCusp → ∀ (d : Derivation K L L) C, d ≠ 0 → frame_valuation_condition_1 d C →
  (∃ ν' : TranscendentalPlaceData W f⁻¹ Q, ν'.N = ν.N ∧ ν'.sum_abs_log_finite_places_le = ν.sum_abs_log_finite_places_le ∧ ν'.IsMeromorphicUnitAtCusp) ∧ (∃ c : ResidueDerivationData_1 W f,
    c.D = C + ∑ j, field_range_le_of_ratios_generate (Q j) + exists_monic_division_degree_bound K (d f) ∧ ∀ V ∈ exists_bounded_irreducible_cover W f, (c.E V).degree = 2 * V.g - 2 + ν.exi_118 V) ∧
  ∀ k η, relative_derivation_pair_condition W d k (C + ∑ j, field_range_le_of_ratios_generate (Q j)) f η → ∀ U, UniformSectionFrameBounds W U → ¬ TranslatedFrame K U f → f ∈ U → ∃ c : AnalyticLocalSection K L m,
    c.φ = f ∧ c.point_coordinate_condition W U ∧ c.Num_100 W.toSubring Q ∧ subring_element_condition (c.ring W.toSubring) (η / c.log_abs_eq_neg_weight_mul_ord Q d ^ k)

def uniform_number_field_property_2 : Prop := transcendental_place_principle_1 fun {K L} _ _ _ {W f m Q} ν => ν.IsMeromorphicUnitAtCusp → ∀ (d : Derivation K L L) C, d ≠ 0 → frame_valuation_condition_1 d C →
  ∀ k η, relative_derivation_pair_condition W d k (C + ∑ j, field_range_le_of_ratios_generate (Q j)) f η → ∃ (c : AnalyticLocalSection K L m) (p : K[X]), c.φ = f ∧ p.Monic ∧
    c.h = Polynomial.C p ∧ c.point_coordinate_condition W ⊤ ∧ c.Num_100 W.toSubring Q ∧ subring_element_condition (c.ring W.toSubring) (η / c.log_abs_eq_neg_weight_mul_ord Q d ^ k)

def Generate_1 : Prop := transcendental_place_principle_1 fun {K _} _ _ _ {W f _ _} ν =>
  (∀ V ∈ exists_bounded_irreducible_cover W f, 2 * V.g - 1 + ν.filtration_data_of_injective_cast V ≤ (exists_monic_division_degree_bound (ResidueField W) (V.dist_le_of_rare_residue_error f))⁻.degree) →
    preserves_product_and_polynomial_of_approx W.toSubring f ≤ gen W.toSubring {x | x ∈ galois_double_theta_translate (2 • (exists_monic_division_degree_bound K f)⁻) ∧ ∀ V ∈ exists_bounded_irreducible_cover W f, x ∈ V.V}

def prime_cardinality_condition : Prop := valuation_subring_predicate_condition_1 fun {K} L _ _ _ W => ∀ (m : ℕ) (Q : Fin m → PadicComplexValuation K L) (d : Derivation K L L),
  Function.Injective Q → 2 < 2 * prime_matrix_condition_of_siegel_geometry K L + m → d ≠ 0 → ∃ Δ : ApproximateRootTranslations K L m, Δ.Num_100 W.toSubring Q d 16

def valuation_base_change_condition_1 : Prop := field_extension_predicate_condition fun K L _ _ _ => ∀ (m : ℕ) (Q : Fin m → PadicComplexValuation K L) (R : Subring K) (c : AnalyticLocalSection K L m),
  c.Num_100 R Q → (∀ p, c.val p = 0 ↔ c.G ∣ p) ∧ c.val (derivative c.G) ≠ 0 ∧
    (∀ y, y ∈ gen R {c.φ, c.z} ↔ ∃ p : K[X][Y], p.degree < c.G.degree ∧ (∀ i j, (p.coeff i).coeff j ∈ R) ∧ c.val p = y) ∧
    (∀ y, y ∈ c.ring R ↔ ∃ n : ℕ, c.val c.h ^ n * y ∈ gen R {c.φ, c.z}) ∧ ∀ R', R ≤ R' →
      ∀ [Algebra R R'], (∀ a : R, (algebraMap R R' a : K) = a) → ∃ e : R' ⊗[R] c.ring R ≃+* c.ring R',
        ∀ a y, (e (a ⊗ₜ y) : L) = algebraMap K L a * y

def subring_valuation_condition {K : Type} [Field K] (P : Subring K → Prop) : Prop :=
  ∀ R, P R → ∃ s : Finset K, ↑s ⊆ (R : Set K) ∧ ∀ R' : Subring K, ↑s ⊆ (R' : Set K) → P R'

def IntegralZeroSetBounds : Prop := field_extension_predicate_condition fun K L _ _ _ => (∀ (s : Set L) y, subring_valuation_condition fun R : Subring K => y ∈ gen R s) ∧ ∀ (m : ℕ)
  (Q : Fin m → PadicComplexValuation K L) d k (Δ : ApproximateRootTranslations K L m), (subring_valuation_condition fun R => Δ.Num_100 R Q d k) ∧ ∀ R R', Δ.Num_100 R Q d k → R ≤ R' →
    ∀ [Algebra R R'], (∀ a : R, (algebraMap R R' a : K) = a) → ∀ s ∈ ({Set.range fun i => Δ.e i / Δ.u false,
      Set.range fun i => Δ.e i / Δ.u true, Set.range fun x : _ × _ => Δ.e x.1 / Δ.u x.2} : Set (Set L)),
        ∃ e : R' ⊗[R] gen R s ≃+* gen R' s, ∀ a y, (e (a ⊗ₜ y) : L) = algebraMap K L a * y

def exponential_integrability_flag_lifting : Prop := valuation_subring_predicate_condition_1 fun {K} L _ _ _ W => ∀ (m : ℕ) (Q : Fin m → PadicComplexValuation K L) d k (Δ : ApproximateRootTranslations K L m), d ≠ 0 →
  Δ.Num_100 W.toSubring Q d k → (∀ b, Δ.ring W.toSubring b = preserves_product_and_polynomial_of_approx W.toSubring (Δ.φ b)) ∧ ∀ y, bounded_adjoin_representation W.toSubring Δ.e y ↔
    y ∈ Submodule.span K (Set.range Δ.e) ∧ ∀ (V : ValuationExtensionWithFrame L W) x, TranslatedFrame K V.V x → y / d x ^ k ∈ V.V

def valuation_subring_finite_subcover : Prop := ∀ (K : Type) [Field K], (∀ (R : Subring K) (Ω : Type) [Field Ω] [IsAlgClosed Ω] (ψ : R →+* Ω),
  ∃ (W : ValuationSubring K) (h : R ≤ W.toSubring) (ψ' : W →+* Ω), (∀ a : R, ψ' ⟨a, h a.2⟩ = ψ a) ∧
    ∀ a : W, ψ' a = 0 ↔ W.valuation (a : K) < 1) ∧ ∀ (A : Set K) (s : ValuationSubring K → Finset K),
  (∀ W : ValuationSubring K, A ⊆ W → ↑(s W) ⊆ (W : Set K)) → ∃ T : Finset (ValuationSubring K),
    (∀ W ∈ T, A ⊆ W) ∧ ∀ W' : ValuationSubring K, A ⊆ W' → ∃ W ∈ T, ↑(s W) ⊆ (W' : Set K)

def valuation_specialization_condition_22 : Prop := field_extension_predicate_condition fun K L _ _ _ => ∀ (m : ℕ) (Q : Fin m → PadicComplexValuation K L) d k (Δ : ApproximateRootTranslations K L m) (R : Subring K),
  d ≠ 0 → (∀ q : ℚ, (q : K) ∈ R) → Δ.Num_100 R Q d k → ∀ (Ω : Type) [Field Ω] [Algebra R Ω]
    (h : ∀ b, Δ.ring R b ≤ gen R (Set.range fun x : _ × _ => Δ.e x.1 / Δ.u x.2)), Nontrivial (Ω ⊗[R] Δ.ring R false) ∧
    ∀ ε : ∀ b, Ω ⊗[R] Δ.ring R b, (∀ b, IsIdempotentElem (ε b)) →
      Algebra.TensorProduct.map (AlgHom.id R Ω) (generated_measure_inclusion (h false)) (ε false) =
        Algebra.TensorProduct.map (AlgHom.id R Ω) (generated_measure_inclusion (h true)) (ε true) → (∀ b, ε b = 0) ∨ ∀ b, ε b = 1

def valued_extension_condition_12 : Prop := ∀ (K L ι : Type) [Field K] [CharZero K] [Field L] [Algebra K L] [Fintype ι] (s : ι → Finset K)
  (n : ι → ℕ) (e : ∀ i, Fin (n i) → L), (∀ i, LinearIndependent K (e i)) →
  (∀ W : ValuationSubring K, (∀ q : ℚ, (q : K) ∈ W) → (∃ i, ↑(s i) ⊆ (W : Set K)) ∧ ∀ i i', ↑(s i) ⊆ (W : Set K) →
    ↑(s i') ⊆ (W : Set K) → ∀ a, bounded_adjoin_representation W.toSubring (e i) (e i' a)) → ∃ (N : ℕ) (ρ r : Fin N → K) (J : Finset (Fin N))
    (τ : Fin N → ι), (∀ i, ∃ j ∈ J, τ j = i) ∧ (∀ j ∈ J, ρ j ≠ 0 ∧ r j ≠ 0 ∧ ↑(s (τ j)) ⊆ (hypersurface_of_finite_trdeg ρ j : Set K)) ∧
    (∀ W : ValuationSubring K, (∀ q : ℚ, (q : K) ∈ W) → ∃ j ∈ J, hypersurface_of_finite_trdeg ρ j ≤ W.toSubring) ∧ ∀ j ∈ J, ∀ j' ∈ J,
      r j' / r j ∈ hypersurface_of_finite_trdeg ρ j ∧ ∀ a, bounded_adjoin_representation (hypersurface_of_finite_trdeg ρ j) (e (τ j)) ((r j' / r j) • e (τ j') a)

def number_field_valuation_hypothesis_5 : Prop := field_extension_predicate_condition fun K L _ _ _ => ∀ (m : ℕ) (Q : Fin m → PadicComplexValuation K L) (d : Derivation K L L) (Δ : ApproximateRootTranslations K L m)
  (s : Finset K), Function.Injective Q → 2 < 2 * prime_matrix_condition_of_siegel_geometry K L + m → d ≠ 0 → Δ.Num_100 ⊤ Q d 16 →
    ∃ A : PolynomialReconstructionConditions Q d 16, ∃ j ∈ A.J, A.Δ j = Δ ∧ ↑s ⊆ (hypersurface_of_finite_trdeg A.ρ j : Set K)

end w_arith.UniformTestBounds
