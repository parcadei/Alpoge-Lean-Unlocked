import P.BoundedFieldList_M18848
import P.LinearIndependentOfLocalMatrix_M68135

namespace NumberFieldEmbeddings_1

open ComplexArithmetic.K Matrix Eff_100 NumberField MvPolynomial

def relation_witness_matrix_condition (ζ : Alg_100) {g N M s : ℕ} (w : FiniteRelationWitnesses (Fin g) s → FiniteRelationWitnesses (Fin g) N → Alg_100) : Prop := ∃ (e : Alg_100 →+* ℂ) (Ω : _) (κ : ℂ),
  e ζ = ex (1 / M ^ 2) ∧ Adj_101 Ω ∧ κ ≠ 0 ∧ ∀ l b, exi_109 N Ω (torsion_card_le_degree_pow M (AdjointGeneratingTriple.up l)) b = κ * e (w l b)

abbrev coordinate_index_type_1 (g k : ℕ) : Type := FiniteRelationWitnesses (Fin g) (16 * k * extension_degree_bound g k)

def number_field_degree_bound_2 (g q d : ℕ) : ℕ := polynomial_level_bound g (16 * q) * d + 8 * d + d * d + 1

namespace The_100
variable {g k m m' : ℕ} (c : The_100 g k m) (c' : The_100 g k m')

structure InvariantPairApproximation (ζ : Alg_100) (q R : ℕ) : Prop where
  dvd : q * q * R.factorial ∣ k
  exponent : ∀ a, (∃ t, AdjointGeneratingTriple.up a = q • t) → a ∈ c.classes
  table : relation_witness_matrix_condition ζ (M := extension_degree_bound g k) c.table

def graded_pair_condition (q d : ℕ) (S : Set (coordinate_index_type_1 g k × coordinate_index_type_1 g k)) : Prop :=
  (∀ l, (∃ t, AdjointGeneratingTriple.up l = q • t) → ∃ l', (l, l') ∈ S) ∧ ∃ G : Fin m' → (Fin d → Fin m) → Alg_100,
    (∃ i, ∑ μ, G i μ * ∏ t, c.origin (μ t) ≠ 0) ∧ ∀ p ∈ S, ∀ i j,
      (∑ μ, G i μ * ∏ t, c.value (μ t) p.1) * c'.value j p.2 = (∑ μ, G j μ * ∏ t, c.value (μ t) p.1) * c'.value i p.2

def PrescribedLocalFactors (s : RingAut Alg_100) (l l' : coordinate_index_type_1 g k) : Prop :=
  ∀ i j, s (c.value i l) * c.value j l' = s (c.value j l) * c.value i l'

structure DoublingStablePairs (K : Equ_100) (q d : ℕ) (S : Set (coordinate_index_type_1 g k × coordinate_index_type_1 g k)) : Prop where
  zero : ∃ p ∈ S, AdjointGeneratingTriple.up p.1 = 0 ∧ AdjointGeneratingTriple.up p.2 = 0
  double : ∀ p ∈ S, ∃ p' ∈ S, (∃ t, AdjointGeneratingTriple.up p'.1 = 2 • (AdjointGeneratingTriple.up p.1 + (8 * k * extension_degree_bound g k) • t)) ∧
    ∃ t, AdjointGeneratingTriple.up p'.2 = 2 • (AdjointGeneratingTriple.up p.2 + (8 * k * extension_degree_bound g k) • t)
  der_100 : ∀ s : compatible_group_actions K, ∀ p ∈ S, ∃ p' ∈ S, c.PrescribedLocalFactors s.1 p.1 p'.1 ∧ c'.PrescribedLocalFactors s.1 p.2 p'.2
  forward : c.graded_pair_condition c' q d S
  backward : c'.graded_pair_condition c q d (Prod.swap ⁻¹' S)

def ValuationExtensionAxioms (K : Equ_100) (q d : ℕ) : Prop := ∃ S, c.DoublingStablePairs c' K q d S

end The_100

def isomorphic_of_invariant_pair_approximation : Prop := ∀ (K : Equ_100) [NumberField K] n n' g k m m' q d ζ (c : The_100 g k m)
  (c' : The_100 g k m') (A B : Abe_100 K), c.theta_value_entry_nonvanishing K n → c'.theta_value_entry_nonvanishing K n' → c.InvariantPairApproximation ζ q (number_field_degree_bound_2 g q d) →
    c'.InvariantPairApproximation ζ q (number_field_degree_bound_2 g q d) → c.Isw_100 A → c'.Isw_100 B → c.ValuationExtensionAxioms c' K q d → Isomorphic_1 A B

variable (β : ℕ → ℕ)

def number_field_degree_bound_condition_1 (H : ℕ → ℕ → ℕ) : Prop := ∀ n k, uniformization_principle (β n) n fun {K A e g} F =>
  ∀ (B : Abe_100 K) (F' : Com_100 B e g) χ E E', equivariant_character_condition χ → IsPolarizationOfExponent F.complex E k.factorial →
    IsPolarizationOfExponent F'.complex E' k.factorial → (∀ s, integral_matrix_pair_condition (F.law s) (χ s) E E) →
    (∀ s, integral_matrix_pair_condition (F'.law s) (χ s) E' E') → Isomorphic_1 A B → ∃ a : Matrix (polynomial_map_family_condition g) (polynomial_map_family_condition g) ℤ, IsUnit a ∧
      matrix_correspondence F.complex F'.complex a ∧ (∀ s, mat_104 (F.law s) (F'.law s) a a) ∧
        (F.complexᵀ * (H n k • E - aᵀ * E' * a).map ((↑) : ℤ → ℝ)).PosSemidef ∧
          (F.complexᵀ * (H n k • (aᵀ * E' * a) - E).map ((↑) : ℤ → ℝ)).PosSemidef

def theta_pair_valuation_extension_bound (D : ℕ → ℕ → ℕ) : Prop := ∀ (K : Equ_100) [NumberField K] n r r' g k m m' q R ζ (c : The_100 g k m)
  (c' : The_100 g k m') (A B : Abe_100 K), Module.finrank ℚ K ≤ min (β n) n → (discr K).natAbs ≤ n → g ≤ β n →
    abelian_variety_bound (β n) n A → c.theta_value_entry_nonvanishing K r → c'.theta_value_entry_nonvanishing K r' → c.InvariantPairApproximation ζ q R → c'.InvariantPairApproximation ζ q R → c.Isw_100 A → c'.Isw_100 B →
      Isomorphic_1 A B → c.ValuationExtensionAxioms c' K q (D n q)

def uniform_polynomial_height_condition (q : ℕ → ℕ) (H : ℕ → ℕ → ℕ) : Prop := ∀ (K : Equ_100) [NumberField K] n (A : Abe_100 K) k R ζ, 2 ≤ n →
  Module.finrank ℚ K ≤ min (β n) n → (discr K).natAbs ≤ n → abelian_variety_bound (β n) n A → k ≠ 0 →
    q n * q n * R.factorial ∣ k → IsPrimitiveRoot ζ (2 * extension_degree_bound (dim A) k ^ 2) →
      ∃ m, ∃ c : The_100 (dim A) k m, c.theta_value_entry_nonvanishing K n ∧ c.projective_point_field_condition (H n k) ∧ c.Isw_100 A ∧ c.InvariantPairApproximation ζ (q n) R

structure EquivariantAnalyticCover (g q m : ℕ) (C : Type) [AddCommGroup C] (Γ : Subgroup (RingAut ℂ)) where
  cover : SeparatingFormFamily g q C ⊥
  ψ : Fin m → V (Fin g) → ℂ
  action : Γ →* Module.End ℤ C
  invariant_spanning_family_criterion : cover.TranslationInvariantForms ψ
  conjugate : ∀ σ a a', action σ (cover.map a) = cover.map a' →
    ∃ c : ℂ, ∀ i, σ.1 (ψ i (16 • a)) = c * ψ i (16 • a')

namespace EquivariantAnalyticCover
variable {g q k m m' : ℕ} {C C' : Type} [AddCommGroup C] [AddCommGroup C'] {Γ : Subgroup (RingAut ℂ)}
  (Y : EquivariantAnalyticCover g q m C Γ) (Y' : EquivariantAnalyticCover g q m' C' Γ)

def exists_derivation_test_family (a : V (Fin g)) (i : Fin m) : ℂ := Y.ψ i (16 • a)

def theta_table_compatible (e : Alg_100 →+* ℂ) (c : The_100 g k m) : Prop :=
  ∀ i l, Y.ψ i (torsion_card_le_degree_pow (extension_degree_bound g k) (AdjointGeneratingTriple.up l)) = e (c.value i l)

structure ComplexPeriodMap (U : V (Fin g) →ₗ[ℝ] V (Fin g)) : Prop where
  linear : ∃ T : Matrix (Fin g) (Fin g) ℂ, ∀ a, eve_101 Y'.cover.Ω (U a) = T *ᵥ eve_101 Y.cover.Ω a
  kernel : ∀ a, Y.cover.map a = 0 → Y'.cover.map (U a) = 0
  action : ∀ σ (n : ℕ) a a', n ≠ 0 → Y.cover.map (n • a) = 0 → Y.action σ (Y.cover.map a) = Y.cover.map a' →
    Y'.action σ (Y'.cover.map (U a)) = Y'.cover.map (U a')

def paired_label_condition (d : ℕ) (S : Set (C × C')) (G : Fin m' → MvPolynomial (Fin m) ℂ) : Prop :=
  (∀ i, (G i).IsHomogeneous d) ∧ (∃ i, eval (Y.exists_derivation_test_family 0) (G i) ≠ 0) ∧
    ∀ a a', (Y.cover.map a, Y'.cover.map a') ∈ S → ∃ c : ℂ, ∀ i, eval (Y.exists_derivation_test_family a) (G i) = c * Y'.exists_derivation_test_family a' i

def IsDense (R : ℕ) (S : Set C) : Prop := ∀ r ≤ R, ∀ Q : MvPolynomial (Fin m) ℂ, Q.IsHomogeneous r →
  (∀ a, Y.cover.map a ∈ S → eval (Y.exists_derivation_test_family a) Q = 0) → ∀ a, eval (Y.exists_derivation_test_family a) Q = 0

structure AnalyticSolutionChart (d : ℕ) (S : Set (C × C')) : Prop where
  zero : 0 ∈ S
  double : ∀ p ∈ S, 2 • p ∈ S
  der_100 : ∀ σ, ∀ p ∈ S, (Y.action σ p.1, Y'.action σ p.2) ∈ S
  dense : Y.IsDense (number_field_degree_bound_2 g q d) (Prod.fst '' S)
  geometric_compatibility : ∃ G, Y.paired_label_condition Y' d S G

def lattice_product_comparison (U : V (Fin g) →ₗ[ℝ] V (Fin g)) : Set (C × C') := Set.range fun a => (Y.cover.map a, Y'.cover.map (U a))

end EquivariantAnalyticCover

variable {K : Equ_100} {A : Abe_100 K} {e : Alg_100 →+* ℂ} {g q m : ℕ} (F : Com_100 A e g)

def Com_100.TranslationInvariantForms (Y : EquivariantAnalyticCover g q m (WittCoordinateLift A (e.comp (algebraMap K Alg_100))) (bou_100 (e '' K))) : Prop :=
  (∃ N : Matrix (Fin g) (Fin g) ℂ, N.det ≠ 0 ∧ ∀ a, Y.cover.map a = F.exp (N *ᵥ eve_101 Y.cover.Ω a)) ∧
    ∀ σ P, (Y.action σ P).derivation_compatibility_of_realizations = CategoryTheory.CategoryStruct.comp (specMap_1 (σ.1 : ℂ →+* ℂ)) P.derivation_compatibility_of_realizations

structure Com_100.IsForm_1 (Ω N : Matrix (Fin g) (Fin g) ℂ) (T : (polynomial_map_family_condition g → ℝ) ≃ₗ[ℝ] V (Fin g))
    (E : Matrix (polynomial_map_family_condition g) (polynomial_map_family_condition g) ℤ) : Prop where
  linear : ∀ x, N *ᵥ eve_101 Ω (T x) = F.period *ᵥ fun i => (x i : ℂ)
  integral : ∀ x : polynomial_map_family_condition g → ℤ, ∃ l, T (fun i => x i) = exists_kernel_vector_or_bounded_multiplier l
  form : ∀ x y, sym (T x) (T y) = x ⬝ᵥ E.map (↑) *ᵥ y

end NumberFieldEmbeddings_1
