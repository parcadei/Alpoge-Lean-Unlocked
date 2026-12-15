import P.EffectiveForm_M86554

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.SaturatedSiegelFamilyData

open Module IntermediateFieldIndependence_2 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

variable (L Ω : Type) {K F : Type} [Field L] [Field Ω] [Field K] [Field F] [Algebra L Ω] [Algebra Ω K]

def hom_100 (D : is_metric_interpolant K) (V : ValuationSubring K) : V.ValueGroup := V.valuation (Classical.epsilon (GeneralPosition_1 D V))

def SamePowerClasses (D D' : is_metric_interpolant K) : Prop := ∀ V, Over L Ω V → hom_100 D V = hom_100 D' V

def ParameterIdentities (D D' : is_metric_interpolant K) : Prop := ∃ s : K, s ≠ 0 ∧ ∀ V, Over L Ω V → hom_100 D V = V.valuation s * hom_100 D' V

def polynomial_family_relation (S : Finset F) : Prop := ∃ s ∈ S, s ≠ 0

abbrev valuation_index_type (σ : Type) := MonomialOrder.{0, 0} σ

section Lattice

variable {W σ : Type} [AddCommGroup W] [Module K W]

def pow_mul_mem_of_span_mul_le (V : ValuationSubring K) (γ : V.ValueGroup) (G : Set W) : AddSubgroup W :=
  .closure {w | ∃ c : K, ∃ g ∈ G, V.valuation c ≤ γ ∧ w = c • g}

def SiegelGeneratorStep (G : Finset W) (A : Submodule K W) (w : W) (M : is_metric_interpolant K) : Prop := w ∉ A ∧ ∀ V, Over L Ω V → ∀ a : K,
  (∃ z ∈ A, a • w + z ∈ pow_mul_mem_of_span_mul_le V 1 (G : Set W)) ↔ V.valuation a ≤ hom_100 M V

def index_precedes (o : valuation_index_type σ) (i j : σ) : Prop := Finsupp.single i 1 ≺[o] Finsupp.single j 1

def ProjectiveKobayashiChain (o : valuation_index_type σ) (G : Finset W) (e : Basis σ K W) (M : σ → is_metric_interpolant K) : Prop :=
  ∀ i, SiegelGeneratorStep L Ω G (.span K (e '' {j | index_precedes o j i})) (e i) (M i)

structure SubspaceDivisorData (B : is_metric_interpolant K →ₗ[ℚ] is_metric_interpolant K →ₗ[ℚ] ℝ) (G : Finset W) (D : is_metric_interpolant K) (c : Submodule K W → is_metric_interpolant K)
    (ch : Submodule K W → ℝ) : Prop where
  span : Submodule.span K (G : Set W) = ⊤
  bot : c ⊥ = 0 ∧ ch ⊥ = 0
  step : ∀ A w M, SiegelGeneratorStep L Ω G A w M →
    ParameterIdentities L Ω (c (A ⊔ K ∙ w) - c A) (M - D) ∧ ch (A ⊔ K ∙ w) - ch A = B (M - D) (M - D)

def polynomial_expression_bound_map_of_monomials (e : Basis σ K W) : W →ₗ[K] MvPolynomial σ K := e.constr K X

def mem_valuation_relation_of_basis_power (G : Finset W) (e : Basis σ K W) (m : ℕ) (D : is_metric_interpolant K) (V : ValuationSubring K) (φ : MvPolynomial σ K) : Prop :=
  φ ∈ pow_mul_mem_of_span_mul_le V (hom_100 D V) ((polynomial_expression_bound_map_of_monomials e '' (G : Set W)) ^ m)

def mono [Fintype σ] (M : σ → is_metric_interpolant K) (α : σ →₀ ℕ) : is_metric_interpolant K := ∑ i, (α i : ℚ) • M i

def valuation_coefficient_bound [Fintype σ] (o : valuation_index_type σ) (m : ℕ) (I : Finset (σ →₀ ℕ)) : Prop :=
  ∀ α ∈ I, ∑ i, α i = m ∧ ∀ β : σ →₀ ℕ, ∑ i, β i = m → β ≺[o] α → β ∈ I

end Lattice

variable (K) in
def is_algebraic_of_mem_adjoin_1 [Algebra F K] (S : Finset F) : is_metric_interpolant K := exists_multiple_of_eigenvalue_mem (algebraMap F K ∘ fun s : S => (s : F))

variable (K) in
def interpolant_of_list [Algebra F K] (l : List F) : is_metric_interpolant K := (l.map fun u => is_algebraic_of_mem_adjoin_1 K {1, u}).sum

def four_term_relation [Algebra Ω F] (l : List F) : Prop := ∀ u ∈ l, ∀ c : Ω, u ≠ algebraMap Ω F c

def CompatibleResidueCoordinates {W σ : Type} [AddCommGroup W] [Module K W] [Algebra F K] (o : valuation_index_type σ) (G : Finset W)
    (e : Basis σ K W) (M : σ → is_metric_interpolant K) (E : is_metric_interpolant K) (H : σ → Finset (σ →₀ F)) : Prop := ∀ i,
  (∀ h ∈ H i, (∀ j, index_precedes o i j → h j = 0) ∧ ∀ V, Over L Ω V →
    h.sum (fun j a => algebraMap F K a • e j) ∈ pow_mul_mem_of_span_mul_le V (hom_100 E V) (G : Set W)) ∧
  polynomial_family_relation ((H i).image (· i)) ∧ SamePowerClasses L Ω (is_algebraic_of_mem_adjoin_1 K ((H i).image (· i))) (M i + E)

variable (F) in
def matrix_abs_value [Algebra F K] (N : is_metric_interpolant K) : Prop := ∃ S T : Finset F, polynomial_family_relation S ∧ polynomial_family_relation T ∧ SamePowerClasses L Ω N (is_algebraic_of_mem_adjoin_1 K S - is_algebraic_of_mem_adjoin_1 K T)

variable (F) in
def exists_branched_fibers_and_pullback [Algebra F K] (N : is_metric_interpolant K) (V : ValuationSubring K) : Set F := {a | V.valuation (algebraMap F K a) ≤ hom_100 N V}

variable {L Ω}

def siegel_scale_bounds (b : Valuation Ω ℝ≥0) (V : ValuationSubring K) : Prop := ∀ a, b a ≤ 1 → algebraMap Ω K a ∈ V

variable {t : Ω} {Y : Type} [AddCommGroup Y] [Module Ω Y]

def sub_100 (Λ : ValuationSubring K → Set Y) (ν : AbsoluteValueExtensionPoint L t → Y → ℝ≥0) (U : Submodule Ω Y) : Prop :=
  is_bounded_subspace ν U ∧ ∀ (b : AbsoluteValueExtensionPoint L t) V, siegel_scale_bounds b.1 V → ∀ φ ∈ U, ν b φ ≤ 1 → φ ∈ Λ V

def PolynomialTraceRealization (ν : AbsoluteValueExtensionPoint L t → Y → ℝ≥0) (U : Submodule Ω Y) (S : Set Y) : Prop := ∀ s ∈ S, s ∈ U ∧ ∀ b, ν b s ≤ 1

variable (Ω) in
def Closed_1 (Λ : ValuationSubring K → Set Y) : Prop := ∀ V, 0 ∈ Λ V ∧ (∀ φ ∈ Λ V, ∀ ψ ∈ Λ V, φ + ψ ∈ Λ V) ∧
  ∀ c : Ω, algebraMap Ω K c ∈ V → ∀ φ ∈ Λ V, c • φ ∈ Λ V

def exists_rational_shift_diagonal {J : Type} [Fintype J] (l : J → AbsoluteValueExtensionPoint L t → ℝ≥0) (b : AbsoluteValueExtensionPoint L t) (z : J → Ω) : ℝ≥0 :=
  Finset.univ.sup fun j => b.1 (z j) / l j b

def Pol_100 (l : AbsoluteValueExtensionPoint L t → ℝ≥0) : Prop := (∀ b, ∃ c : Ω, c ≠ 0 ∧ b.1 c = l b) ∧ Isn_100 fun b => eta_100 (l b)

variable [Algebra Ω F] [Algebra F K]

variable (L) in
def GradedWittAction {ι : Type} [LinearOrder ι] (Λ : ValuationSubring K → Set Y) (p : ι → Y →ₗ[Ω] F) (N : ι → is_metric_interpolant K) : Prop :=
  ∀ V, Over L Ω V → ∀ φ ∈ Λ V, ((∀ i, p i φ = 0) → φ = 0) ∧ ∀ i, (∀ j, i < j → p j φ = 0) → p i φ ∈ exists_branched_fibers_and_pullback F (N i) V

variable (L Ω F) in
structure LocalDivisorSpaces [Module F Y] {ι : Type} (Λ : is_metric_interpolant K → ValuationSubring K → Set Y) (N : ι → is_metric_interpolant K) : Prop where
  sta_101 : ∀ D D', SamePowerClasses L Ω D D' → ∀ V, Over L Ω V → Λ D V = Λ D' V
  down : ∀ D (u : F) V φ, φ ∈ Λ (D + is_algebraic_of_mem_adjoin_1 K {1, u}) V → u • φ ∈ Λ (D + is_algebraic_of_mem_adjoin_1 K {1, u}) V → φ ∈ Λ D V
  up : ∀ D (u : F) V, ∀ φ ∈ Λ D V, ∀ ψ ∈ Λ D V, φ + u • ψ ∈ Λ (D + is_algebraic_of_mem_adjoin_1 K {1, u}) V
  eventually_filtration_succ_eq : ∃ (_ : LinearOrder ι) (p : ι → Y →ₗ[Ω] F), ∀ D, GradedWittAction L (Λ D) p fun i => N i + D

variable (F) in
def valuation_bound_of_derivation_stability {W σ : Type} [AddCommGroup W] [Module K W] (G : Finset W) (e : Basis σ K W) (m : ℕ) (I : Finset (σ →₀ ℕ))
    (D : is_metric_interpolant K) (V : ValuationSubring K) : Set (MvPolynomial σ F) :=
  {φ | φ.support ⊆ I ∧ mem_valuation_relation_of_basis_power G e m D V (map (algebraMap F K) φ)}

@[reducible] def weighted_order_ideal_1 {σ : Type} (o : valuation_index_type σ) (I : Finset (σ →₀ ℕ)) : LinearOrder I :=
  LinearOrder.lift' (fun α => o.toSyn α.1) fun _ _ h => Subtype.ext (o.toSyn.injective h)

variable (K) in
def norm_kronecker_eq_mul {J : Type} [Fintype J] (S₀ : Finset F) (S : J → Finset F) (α : J →₀ ℕ) : is_metric_interpolant K :=
  is_algebraic_of_mem_adjoin_1 K S₀ + mono (fun j => is_algebraic_of_mem_adjoin_1 K (S j)) α

def prods_1 {J : Type} [Fintype J] (S₀ : Finset F) (S : J → Finset F) (α : J →₀ ℕ) : Finset F := S₀ * ∏ j, S j ^ α j

variable (Ω) in
def exists_monic_division_degree_bound (S : Finset F) : CartierDivisor Ω F := exists_linear_derivation_matrix Ω fun s : S => (s : F)

variable (L) in
def CutOutInWeight_1 (S : Finset F) (a : F) (Z : Finset (Place_1 Ω F)) : Prop := a ≠ 0 ∧
  (∃ l : S → L, a = ∑ s : S, algebraic_relation_of_cofinite_specializations Ω (l s) * (s : F)) ∧ hol_100 Ω a + exists_monic_division_degree_bound Ω S = ∑ P ∈ Z, Finsupp.single P 1

variable (Ω) in
def AdmissibleScale (S₀ S : Finset F) : Prop := polynomial_family_relation S₀ ∧ polynomial_family_relation S ∧ Submodule.span Ω (S₀ : Set F) = galois_double_theta_translate Ω (exists_monic_division_degree_bound Ω S₀) ∧
  0 < (exists_monic_division_degree_bound Ω S).finrank_adjoin_le_card_of_galois_labels ∧ 2 * (prime_matrix_condition_of_siegel_geometry Ω F : ℤ) + (exists_monic_division_degree_bound Ω S).finrank_adjoin_le_card_of_galois_labels ≤ (exists_monic_division_degree_bound Ω S₀).finrank_adjoin_le_card_of_galois_labels

variable (t) (y : F) (B : is_metric_interpolant K →ₗ[ℚ] is_metric_interpolant K →ₗ[ℚ] ℝ)

variable (Ω) in
def dot_singleton_coordinate (N N' : is_metric_interpolant K) : ℝ := finrank Ω⟮y⟯ F * B N N'

def commute_or_bounded_common_multiple (N : is_metric_interpolant K) : ℝ := dot_singleton_coordinate Ω y B (exi_113 K t) N + 1 - prime_matrix_condition_of_siegel_geometry Ω F

variable (L)

def AlgebraicCoordinateData (N : is_metric_interpolant K) : Prop := matrix_abs_value L Ω F N ∧ 2 * (prime_matrix_condition_of_siegel_geometry Ω F : ℝ) ≤ dot_singleton_coordinate Ω y B (exi_113 K t) N

def BaseChangeCompatibility {ι : Type} [Fintype ι] (Λ : ValuationSubring K → Set Y) (N : ι → is_metric_interpolant K) (a : ℝ) : Prop :=
  ∃ (ν : AbsoluteValueExtensionPoint L t → Y → ℝ≥0) (U : Submodule Ω Y), sub_100 Λ ν U ∧ (finrank Ω U : ℝ) = ∑ i, commute_or_bounded_common_multiple t y B (N i) ∧
    ∑ i, dot_singleton_coordinate Ω y B (N i) (N i) / 2 - a ≤ weighted_subspace_height ν U

variable {L t}

structure Loc (E : is_metric_interpolant K → CartierDivisor Ω F) (l : is_metric_interpolant K → Place_1 Ω F → AbsoluteValueExtensionPoint L t → ℝ≥0) : Prop where
  add : ∀ N N' N'', matrix_abs_value L Ω F N → matrix_abs_value L Ω F N' → SamePowerClasses L Ω N'' (N + N') → E N'' = E N + E N' ∧ l N'' = l N * l N'
  cl : ∀ S, polynomial_family_relation S → E (is_algebraic_of_mem_adjoin_1 K S) = exists_monic_division_degree_bound Ω S ∧ ∀ P b, l (is_algebraic_of_mem_adjoin_1 K S) P b = exists_column_choice_for_det_product (fun s : S => (s : F)) P b.1
  size : ∀ N, matrix_abs_value L Ω F N → ∀ P, Pol_100 (l N P)
  deg : ∀ N, matrix_abs_value L Ω F N → dot_singleton_coordinate Ω y B (exi_113 K t) N = (E N).finrank_adjoin_le_card_of_galois_labels
  val : ∀ N, matrix_abs_value L Ω F N → ∀ (b : AbsoluteValueExtensionPoint L t) a, (∀ V, siegel_scale_bounds b.1 V → a ∈ exists_branched_fibers_and_pullback F N V) →
    a ∈ galois_double_theta_translate Ω (E N) ∧ ∀ P, b.1 (P.val (a * P.exists_bounded_homogeneous_reduction ^ E N P)) ≤ l N P b

def Base : Prop := Bou_101 ∧ ValuationNormMeanHypotheses

def field_extension_element_predicate_principle (p : ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω], Ω → Prop) : Prop :=
  ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), TrivialPolynomialReduction L t → p L Ω t

def bilinear_interpolation_principle (p : ∀ (L Ω K : Type) [Field L] [Field Ω] [Field K] [Algebra L Ω] [Algebra Ω K], Ω → K →
    (is_metric_interpolant K →ₗ[ℚ] is_metric_interpolant K →ₗ[ℚ] ℝ) → Prop) : Prop :=
  field_tower_predicate_condition fun L Ω K _ _ _ _ _ t x => ∀ B, SymmetricIntersectionLaws L t x B → p L Ω K t x B

def tower_pairing_criterion (p : ∀ (L Ω K F : Type) [Field L] [Field Ω] [Field K] [Field F] [Algebra L Ω] [Algebra Ω K]
    [Algebra Ω F] [Algebra F K], Ω → F → (is_metric_interpolant K →ₗ[ℚ] is_metric_interpolant K →ₗ[ℚ] ℝ) → Prop) : Prop :=
  bilinear_interpolation_principle fun L Ω K _ _ _ _ _ t x B => ∀ (F : Type) [Field F] [Algebra Ω F] [Algebra F K] [IsScalarTower Ω F K]
    [IsCurveFunctionField Ω F] (y : F), algebraMap F K y = x → p L Ω K F t y B

end w_arith.ValuedFieldExtensions_5.SaturatedSiegelFamilyData
