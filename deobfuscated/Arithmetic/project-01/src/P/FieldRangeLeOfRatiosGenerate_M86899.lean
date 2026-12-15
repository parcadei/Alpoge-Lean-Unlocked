import P.EtaleSolutionProductRatio_M43977
import P.ArithmeticGrowthOfAuxiliaryBounds_M40018
import P.SeparatingFormFamily_M36030

set_option autoImplicit false
noncomputable section
namespace UniformPoints_1
open MvPolynomial IntermediateField Set GT
open Filter hiding map
open UniformBounds_1 (OrthogonalTripotentDecomposition PairedRepresentationBounds TorusCoordinateRealization lie_valuation_induction uniform_local_cover_condition uniform_hypersurface_condition PrimeFamilyCompatibility)
open SmoothHypersurfaces_1.EffectiveForm_1 (Val bounded_family_relation NaturalScalarFamilyCondition IndependentTriple LocalPeriodChart AuxiliaryPolynomialBounds exists_section_derivative_matrix exi_138 val_166)
open ValuedFieldExtensions_6 (eval_eq_zero_of_mapped_theta_vanishing)
open ValuedFieldExtensions_3.DifferentialGeneratingSystem.J (eval_complexity_bound)
open estimate_le_of_index_le.ConvexCoordinateChart
section differential_membership_iff
variable {k K L ι σ : Type} [Field k] [Field K] [Field L] [Algebra k K] [Algebra k L] [Fintype ι] {N r s C p c : ℕ}
def CompatibleTorsionAction (E b m : ℕ) (τ : Fin p → L) (u : Fin c → Fin p → L) (f : L) : Prop := 0 < p ∧ p ≤ b ∧ c ≤ b ∧ m ≤ b ∧ IndependentTriple E τ ∧ f ≠ 0 ∧ (∀ a, τ a ≠ 0) ∧ ∃ v : Fin c → Fin p → Fin p → L,
  (∀ j, exists_section_derivative_matrix (u j) (v j) ≠ 0 ∧ ∀ i, LocalPeriodChart b τ (u j i) fun a => v j a i) ∧ AuxiliaryPolynomialBounds b (fun _ : Unit => (0 : L)) (fun j => exi_138 (exists_section_derivative_matrix (u j) (v j) ^ m / f) τ (u j) 1) fun _ _ => 0
variable (L) in
def Lang_1 (E : ℕ → ℕ) : Prop := ∀ b m p c (τ : Fin p → L) (u : Fin c → Fin p → L) f, ¬ CompatibleTorsionAction (E b) b m τ u f
def BranchedFiberData (E b n : ℕ) (y : ι → L) : Prop := ∃ m p c, ∃ (τ : Fin p → L) (u : Fin c → Fin p → L) (f : L), CompatibleTorsionAction E b m τ u f ∧ bounded_family_relation n y f ∧ ∀ i, bounded_family_relation n y (τ i) ∧ ∀ j, bounded_family_relation n y (u j i)
def pre (e : ℕ → L) (n : ℕ) (i : Fin n) : L := e i
def field_range_le_of_ratios_generate (N : ℕ) (κ : Fin C → L) (e : ℕ → L) (i : ℕ) (j : Fin N) : L := ∑ l, κ l * e ((i.pair j).pair l)
variable (k) in
def idempotent_transform_condition [Fintype σ] [DecidableEq σ] (u : σ → K) (m : ℕ) (f : K) : Prop := ∃ (η : Option σ → K) (q : Option σ → k) (χ A B : MvPolynomial (Option σ) k) (i : σ) (D : σ → Derivation k K K),
  adjoin k (range η) = ⊤ ∧ OrthogonalTripotentDecomposition (η ∘ some) D ∧ Irreducible χ ∧ aeval η χ = 0 ∧ eval q χ = 0 ∧ eval q (pderiv none χ) ≠ 0 ∧ eval q B ≠ 0 ∧ q (some i) = 0 ∧
    aeval η B = η (some i) * aeval η A * f * eval_complexity_bound D u ^ m
def ChainMatrixConditions [Fintype σ] (n : ℕ) (y : ι → ℂ) (P : MvPolynomial σ ℂ) : Prop := ∃ a : (Fin n → Option σ) → ℂ, (∀ w, NaturalScalarFamilyCondition n y (a w)) ∧ P = coefficient_ratio_formula a
def Int_100 (n : ℕ) (y : ι → ℂ) (η : Fin s ⊕ Fin r → ℂ) (m : ℕ) (f : ℂ) : Prop := ∃ (a : Fin n → ℂ) (η' q : Option (Fin r) → ℂ) (χ A B : MvPolynomial (Option (Fin r)) ℂ) (i : Fin r) (v : Fin r → Fin r → ℂ),
  (∀ l, NaturalScalarFamilyCondition n y (a l)) ∧ (∀ o, NaturalScalarFamilyCondition n y (q o) ∧ bounded_family_relation n (Sum.elim a η) (η' o)) ∧ (∀ o, bounded_family_relation n (Sum.elim a η') (η o)) ∧ ChainMatrixConditions n y χ ∧ ChainMatrixConditions n y A ∧ ChainMatrixConditions n y B ∧ Irreducible χ ∧ eval η' χ = 0 ∧ eval q χ = 0 ∧
    eval q (pderiv none χ) ≠ 0 ∧ eval q B ≠ 0 ∧ q (some i) = 0 ∧ (∀ j, ∃ v', LocalPeriodChart n (Sum.elim a (η' ∘ some)) (η (.inr j)) (Sum.elim v' (v · j))) ∧
    eval η' B = η' (some i) * eval η' A * f * (Matrix.of v).det ^ m
def IrreducibleChartCriterion (m : ℕ) (κ : Fin C → L) (ξ : Fin N → L) (η : Fin s ⊕ Fin r → L) (f : Option (Fin r) → L) : Prop := 0 < r ∧ 0 < m ∧ f none ≠ 0 ∧
  (∀ o, NaturalScalarFamilyCondition C (Sum.elim κ (η ∘ .inr)) (η o) ∧ bounded_family_relation C (Sum.elim κ ξ) (η o)) ∧ ∀ o, bounded_family_relation C (Sum.elim κ η) (f o)
def LatticeSpanningWitness (R : ℕ → ℕ → ℕ) (n m : ℕ) (κ : Fin C → ℂ) (e : ℕ → ℂ) (ξ : Fin N → ℂ) (η : Fin s ⊕ Fin r → ℂ) (f : Option (Fin r) → ℂ) : Prop := let y := Sum.elim κ (pre e n)
  (∃ A ≠ 0, ChainMatrixConditions n y A ∧ eval (fun i => f (some i) / f none) A = 0) ∨ (∃ o, Int_100 n y η m (f o)) ∨
  (∃ P, ChainMatrixConditions n y P ∧ ((eval ξ P = 0 ∧ ∃ i ≤ n, eval (field_range_le_of_ratios_generate N κ e i) P ≠ 0) ∨ eval ξ P ≠ 0 ∧ ∀ i < (N + 2) ^ (n + 1), eval (field_range_le_of_ratios_generate N κ e i) P = 0)) ∨ ∃ b ≤ n, R n b ≠ 0 ∧ BranchedFiberData (R n b - 1) b n (pre e n)
def weighted_integrality_condition (E : ℕ → ℕ) (R : ℕ → ℕ → ℕ) : Prop := Primrec₂ R ∧ ∀ b, (∀ n, R n b = 0 ∨ R n b = E b + 1) ∧ ∀ᶠ n in atTop, R n b = E b + 1
variable (k) in
def Bou_100 (C : ℕ) (w : ι → K) : Prop := ∀ s ≤ Fintype.card ι + 1, ∀ l : Fin s → K, (∀ i, l i ∈ Submodule.span k (range w)) → ¬ AlgebraicIndependent k l →
  ∃ A ≠ (0 : MvPolynomial (Fin s) k), A.totalDegree ≤ C ∧ aeval l A = 0
def bounded_transcendence_basis_and_generators (m : ℕ) (κ : Fin C → k) (ξ : Fin N → L) (j : K →ₐ[k] L) (η : Fin s ⊕ Fin r → K) (f : Option (Fin r) → K) : Prop := adjoin k (range η) = ⊤ ∧ IsTranscendenceBasis k (η ∘ .inr) ∧
  (AlgebraicIndependent k fun i => f (some i) / f none) ∧ IrreducibleChartCriterion m (algebraMap k L ∘ κ) ξ (j ∘ η) (j ∘ f) ∧ ∀ o, ¬ idempotent_transform_condition k (η ∘ .inr) m (f o)
end differential_membership_iff
def place_family_principle (P : ∀ (L : Type) [Field L] [CharZero L], Prop) : Prop := ∀ (L : Type) [Field L] [CharZero L], P L

def weighted_integrality_of_computability : Prop := ∀ E, Computable E → ∃ R, weighted_integrality_condition E R
def eventual_polynomial_data_of_algebraicity : Prop := place_family_principle fun L _ _ => ∀ (ι : Type) [Fintype ι] (y : ι → L) t, (∀ (μ : Type) [Fintype μ] (z : μ → L) (s : ι ↪ μ) b, ∀ b' ≥ b, z ∘ s = y → (Val b y t → Val b' z t) ∧ (bounded_family_relation b y t → bounded_family_relation b' z t) ∧
    (NaturalScalarFamilyCondition b y t → NaturalScalarFamilyCondition b' z t) ∧ ∀ v, LocalPeriodChart b y t v → ∃ v', v' ∘ s = v ∧ LocalPeriodChart b' z t v') ∧ ∀ e : ℕ → L, (t ∈ adjoin ℚ (range e) → ∀ᶠ n in atTop, bounded_family_relation n (pre e n) t) ∧
    (IsAlgebraic (adjoin ℚ (range y ∪ range e)) t → ∀ᶠ n in atTop, NaturalScalarFamilyCondition n (Sum.elim y (pre e n)) t)
def valuative_field_condition_2 : Prop := ∀ E, place_family_principle fun K _ _ => place_family_principle fun Ω _ _ => (∀ S : Finset K, Nonempty (Algebra.adjoin ℚ (S : Set K) →ₐ[ℚ] Ω)) → Lang_1 Ω E → Lang_1 K E
def differential_entries : Prop := ∃ E, Computable E ∧ Lang_1 ℚ E
def complex_span_of_rational_vectors : Prop := ∀ E, place_family_principle fun W _ _ => GeneralType_1 ℚ W → Lang_1 W E → Algebra.IsAlgebraic ℚ W
def branched_fibers_and_lang_failure : Prop := ∀ E, place_family_principle fun Ω _ _ => place_family_principle fun L _ _ => ∀ (φ : Ω →+* L) (e : ℕ → Ω), (∀ b n, BranchedFiberData (E b) b n (pre (φ ∘ e) n) → ¬ Lang_1 Ω E) ∧
  (adjoin ℚ (range e) = ⊤ → ¬ Lang_1 Ω E → ∃ b, ∀ᶠ n in atTop, BranchedFiberData (E b) b n (pre (φ ∘ e) n))
def general_type_eq_bot_of_lang_specialization : Prop := ∀ E, PrimeFamilyCompatibility fun Ω F L _ _ _ _ _ _ => IsAlgClosed F → Lang_1 Ω E → ∀ U : Submodule Ω F, U.FG → ∀ (ν : Type) [Fintype ν] (ξ : ν → L),
  adjoin F (range ξ) = ⊤ → (∀ P ∉ eval_eq_zero_of_mapped_theta_vanishing F ξ, ∃ x : ν → F, (∀ i, x i ∈ U) ∧ eval_eq_zero_of_mapped_theta_vanishing F ξ ≤ eval_eq_zero_of_mapped_theta_vanishing F x ∧ P ∉ eval_eq_zero_of_mapped_theta_vanishing F x) → ∀ W : IntermediateField F L, GeneralType_1 F W → W = ⊥

def subfield_generation_condition : Prop := lie_valuation_induction fun k K _ _ _ => ∀ (σ : Type) [Fintype σ], (IsAlgClosed k → ∀ P : MvPolynomial σ k, Irreducible (map (algebraMap k K) P) ↔ Irreducible P) ∧
  ∀ η : Option σ → K, AlgebraicIndependent k (η ∘ some) → (∀ χ ∈ eval_eq_zero_of_mapped_theta_vanishing k η, Irreducible χ → eval_eq_zero_of_mapped_theta_vanishing k η = Ideal.span {χ}) ∧ (eval_eq_zero_of_mapped_theta_vanishing k η ≠ ⊥ → ∃ χ ∈ eval_eq_zero_of_mapped_theta_vanishing k η, Irreducible χ)
def field_polynomial_hypothesis : Prop := uniform_local_cover_condition fun k _ _ _ _ _ _ _ u D => ∀ m f, idempotent_transform_condition k u m f → ¬ PairedRepresentationBounds D m (fun _ => 1) f
def valuation_conditions_comap_iff : Prop := uniform_local_cover_condition fun k _ _ _ _ _ _ _ u D => IsAlgClosed k → ∀ m > 0, ∀ f, ¬ PairedRepresentationBounds D m (fun _ => 1) f → idempotent_transform_condition k u m f
def SubobjectUltraproduct : Prop := UniformBounds_1.valuative_chart_principle fun k F L K _ _ _ _ _ _ _ _ j => IsAlgClosed k → UniformBounds_1.IndependentTriple F j → ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (u : σ → K) m f, idempotent_transform_condition k u m f → idempotent_transform_condition F (j ∘ u) m (j f)
def derivation_bound_principle (P : ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K], (K →+* ℂ) → ∀ (ι : Type) [Fintype ι], (ι → k) → Prop) : Prop :=
  ∀ (k K : Type) [Field k] [CharZero k] [IsAlgClosed k] [Field K] [Algebra k K] φ (ι : Type) [Fintype ι] y, P k K φ ι y
def eventual_chain_matrix_conditions_after_map : Prop := derivation_bound_principle fun k K _ _ _ _ φ _ _ y => let ψ := φ.comp (algebraMap k K); (∀ n t, NaturalScalarFamilyCondition n (ψ ∘ y) t → t ∈ ψ.range) ∧ ∀ (σ : Type) [Fintype σ],
  (∀ n (P : MvPolynomial σ ℂ), ChainMatrixConditions n (ψ ∘ y) P → ∃ Q : MvPolynomial σ k, Q.totalDegree ≤ n ∧ P = map ψ Q) ∧
  ∀ e : ℕ → k, Algebra.IsAlgebraic (adjoin ℚ (range y ∪ range e)) k → ∀ Q : MvPolynomial σ k, ∀ᶠ n in atTop, ChainMatrixConditions n (Sum.elim (ψ ∘ y) (pre (ψ ∘ e) n)) (map ψ Q)
def idempotent_transform_of_lie_realization : Prop := derivation_bound_principle fun k K _ _ _ _ φ _ _ y => ∀ s r (η : Fin s ⊕ Fin r → K) n m f, adjoin k (range η) = ⊤ → IsTranscendenceBasis k (η ∘ .inr) →
  Int_100 n (φ ∘ algebraMap k K ∘ y) (φ ∘ η) m (φ f) → idempotent_transform_condition k (η ∘ .inr) m f
def intermediate_field_polynomial_condition_3 : Prop := derivation_bound_principle fun k K _ _ _ _ φ _ _ y => ∀ s r (η : Fin s ⊕ Fin r → K) m f (e : ℕ → k), adjoin k (range η) = ⊤ → Algebra.IsAlgebraic (adjoin ℚ (range y ∪ range e)) k →
  idempotent_transform_condition k (η ∘ .inr) m f → ∀ᶠ n in atTop, Int_100 n (Sum.elim (φ ∘ algebraMap k K ∘ y) (pre (φ ∘ algebraMap k K ∘ e) n)) (φ ∘ η) m (φ f)

def siegel_family_number_field_valuation_condition : Prop := val_166 fun σ C => uniform_hypersurface_condition fun k _ => ∀ N ≤ σ, ∀ (X : Set (Fin N → k)) (L : Type) [Field L] [Algebra k L] (ξ : Fin N → L) (a : Fin σ → MvPolynomial (Fin N) k) (b : MvPolynomial (Fin N) k),
  UniformBounds_1.GeneralPosition_1.CutOutInWeight_1 σ X → (∀ P, aeval ξ P = 0 ↔ ∀ x ∈ X, eval x P = 0) → (∀ i, (a i).totalDegree ≤ σ) → b.totalDegree ≤ σ → Bou_100 k C fun i => aeval ξ (a i) / aeval ξ b
def number_field_polynomial_bound_16 : Prop := val_166 fun σ c => ∀ N ≤ σ, ∀ m ≤ σ, uniform_local_cover_condition fun k K κ _ _ _ _ _ y D => ∀ ξ : Fin N → K, range y ⊆ range ξ → adjoin k (range ξ) = ⊤ →
  (∀ θ ∈ UniformBounds_1.map_aeval_eq_zero_of_ker_le k ξ, ∃ P ≠ (0 : MvPolynomial (Option κ) k), P.totalDegree ≤ σ ∧ aeval (Option.elim · θ y) P = 0) →
    ∃ d ≠ 0, ∀ g, PairedRepresentationBounds D m (fun O => UniformBounds_1.ht ξ O ^ (2 * N * m)) g → d * g ∈ Submodule.span k (insert 1 (range ξ)) ^ c
def bounded_rational_parameter_existence : Prop := val_166 fun σ C => σ ≤ C ∧ uniform_hypersurface_condition fun k _ => ∀ N ≤ σ, ∀ (X : Set (Fin N → k)) (α : Fin σ → k), UniformBounds_1.GeneralPosition_1.CutOutInWeight_1 σ X → Dominates_1 σ X →
  ∃ (K L : Type) (_ : Field K) (_ : Field L) (_ : Algebra k K) (_ : Algebra k L) (j : K →ₐ[k] L) (ξ : Fin N → L) (κ : Fin C → k), ∃ r ≤ σ, ∃ m ≤ σ, ∃ (η : Fin σ ⊕ Fin r → K) (f : _),
    bounded_transcendence_basis_and_generators m κ ξ j η f ∧ range α ⊆ range κ ∧ ∀ P, aeval ξ P = 0 ↔ ∀ x ∈ X, eval x P = 0

def lang_of_even_theta_and_invariance : Prop := derivation_tower_condition_1 fun Γ ι _ _ => ∀ E b n (y : ∀ a, ι a → ℂ), GeometricallyPrimeLinearPresentation Γ E → GeometricallyPrimeLinearPresentation Γ b → GeometricallyPrimeLinearPresentation Γ n → complex_coordinate_condition Γ y → DefinableFormula Γ fun a => BranchedFiberData (E a) (b a) (n a) (y a)
def polynomial_subfield_condition_1 : Prop := derivation_tower_condition_1 fun Γ ι _ _ => ∀ n m s r (y : ∀ a, ι a → ℂ) (η : ∀ a, Fin (s a) ⊕ Fin (r a) → ℂ) f, GeometricallyPrimeLinearPresentation Γ n → GeometricallyPrimeLinearPresentation Γ m → GeometricallyPrimeLinearPresentation Γ s → GeometricallyPrimeLinearPresentation Γ r → complex_coordinate_condition Γ y → complex_coordinate_condition Γ η → IsTerm Γ f →
  DefinableFormula Γ fun a => Int_100 (n a) (y a) (η a) (m a) (f a)
def lattice_spanning_of_definable_chart : Prop := ∀ (Γ : BoundedCoefficientFamily) R n m C N s r (κ : ∀ a, Fin (C a) → ℂ) (e : Γ.α → ℕ → ℂ) (ξ : ∀ a, Fin (N a) → ℂ) (η : ∀ a, Fin (s a) ⊕ Fin (r a) → ℂ) f, Primrec₂ R → GeometricallyPrimeLinearPresentation Γ n → GeometricallyPrimeLinearPresentation Γ m → GeometricallyPrimeLinearPresentation Γ C → GeometricallyPrimeLinearPresentation Γ N → GeometricallyPrimeLinearPresentation Γ s → GeometricallyPrimeLinearPresentation Γ r →
  complex_coordinate_condition Γ κ → complex_coordinate_condition Γ e → complex_coordinate_condition Γ ξ → complex_coordinate_condition Γ η → complex_coordinate_condition Γ f → DefinableFormula Γ fun a => IrreducibleChartCriterion (m a) (κ a) (ξ a) (η a) (f a) → LatticeSpanningWitness R (n a) (m a) (κ a) (e a) (ξ a) (η a) (f a)
def uniform_recursive_condition (P : ℕ → ((ℕ → ℕ → ℕ) → ℕ → Prop) → Prop) : Prop := ∀ m C N s r (κ : Fin C → ℂ) e (ξ : Fin N → ℂ) (η : Fin s ⊕ Fin r → ℂ) f, IrreducibleChartCriterion m κ ξ η f → P (m + C + N + s + r) fun R n => LatticeSpanningWitness R n m κ e ξ η f
def exists_recursive_index_condition : Prop := ∀ E R, weighted_integrality_condition E R → uniform_recursive_condition fun _ O => ∃ n, O R n
def uniform_recursive_witness_bound : Prop := ∀ E R, weighted_integrality_condition E R → val_166 fun σ c => uniform_recursive_condition fun s O => s ≤ σ → ∃ n ≤ c, O R n
def field_generator_of_intermediate_field_condition : Prop := exists_recursive_index_condition → uniform_recursive_witness_bound

def Core (h : ∀ (L : Type) [Field L], Prop) : Prop := val_166 fun σ c => uniform_hypersurface_condition fun k _ => ∀ (K L : Type) [Field K] [Field L] [Algebra k K] [Algebra k L] (j : K →ₐ[k] L) m C N s r (κ : Fin C → k) (ξ : Fin N → L)
  (η : Fin s ⊕ Fin r → K) f, h L → m + C + N + s + r ≤ σ → bounded_transcendence_basis_and_generators m κ ξ j η f → place_family_principle fun Ω _ _ => ∀ (ρ : Ω →+* k) (e : ℕ → Ω), TorusCoordinateRealization ℚ Ω → (∀ i, eval_eq_zero_of_mapped_theta_vanishing k ξ ≤ eval_eq_zero_of_mapped_theta_vanishing k (field_range_le_of_ratios_generate N κ (ρ ∘ e) i)) →
    ∃ n ≤ c, ∃ P ∉ eval_eq_zero_of_mapped_theta_vanishing k ξ, P.totalDegree ≤ n ∧ ∀ i < (N + 2) ^ (n + 1), eval (field_range_le_of_ratios_generate N κ (ρ ∘ e) i) P = 0
def lattice_pair_integral_polynomial_condition_1 : Prop := uniform_recursive_witness_bound → Core fun L _ => Nonempty (L →+* ℂ)
def field_polynomial_extension_property : Prop := (Core fun L _ => Nonempty (L →+* ℂ)) → Core fun _ _ => True
def polynomial_filtration_condition_2 : Prop := bounded_rational_parameter_existence → (Core fun _ _ => True) → Uniform_1
def dominance_of_smooth_homogeneous_hypersurfaces : Prop := uniform_hypersurface_condition fun k _ => ∀ N σ δ (F : MvPolynomial (Fin N) k), 3 ≤ N → N ≤ σ → N < δ → F.IsHomogeneous δ → (∀ x, (∀ i, eval x (pderiv i F) = 0) → x = 0) → Dominates_1 σ {x | eval x F = 0}
def general_type_finite_sup_condition : Prop := val_166 fun σ B => uniform_hypersurface_condition fun k _ => ∀ N ≤ σ, ∀ X : Set (Fin N → k), UniformBounds_1.GeneralPosition_1.CutOutInWeight_1 σ X → ∃ 𝒵 : Set (Set _), 𝒵.encard ≤ B ∧ ⋃₀ 𝒵 = X ∧ ∀ Z ∈ 𝒵, DynamicalSetting_1.Irred_1 X Z ∧ UniformBounds_1.GeneralPosition_1.CutOutInWeight_1 B Z
def matrix_growth_condition_1 : Prop := general_type_finite_sup_condition → Uniform_1 → SeparatingFormFamily ∧ Count_1
theorem prime_specialization_of_uniformizer (exists_limit_polynomial_system : bounded_rational_parameter_existence) (qc : exists_recursive_index_condition) (qs : field_generator_of_intermediate_field_condition) (snd : lattice_pair_integral_polynomial_condition_1) (polynomial_bound_of_absolute_estimates : field_polynomial_extension_property) (top : polynomial_filtration_condition_2) (uniform_points_of_torsion_orbit_sum : dominance_of_smooth_homogeneous_hypersurfaces) (cmp : general_type_finite_sup_condition) (local_orbit_comparison : matrix_growth_condition_1) : Quantitative_1 :=
  have u := top exists_limit_polynomial_system (polynomial_bound_of_absolute_estimates (snd (qs qc)))
  ⟨u, u.imp fun _ h => ⟨h.1, fun k _ _ _ σ N l t a K b X c F δ n d o s e => h.2 k σ N l t a K b X c (e ▸ uniform_points_of_torsion_orbit_sum k N σ δ F n l d o s)⟩, local_orbit_comparison cmp u⟩
end UniformPoints_1
