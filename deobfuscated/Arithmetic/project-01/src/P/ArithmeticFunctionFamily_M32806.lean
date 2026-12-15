import P.CompatibilityOfLocalConditions_M57935
import P.Bounded_M73333
import P.PrimeDvdOfDerivEqZeroOfResidueEqZero_M19154

set_option autoImplicit false
noncomputable section
namespace UniformBounds_1
open IntermediateField GT ValuedFieldExtensions_6 ValuedFieldExtensions_3.DifferentialGeneratingSystem.J Submodule Set Filter Module MvPowerSeries
section differential_membership_iff
variable {k F K σ : Type} [Field k] [Field F] [Field K] [Algebra k F] [Algebra F K] [Algebra k K] [Fintype σ] [DecidableEq σ]
structure DifferentialTaylorMap (t : σ → F) (D : σ → Derivation k F F) (τ : F →ₐ[k] MvPowerSeries σ F) : Prop extends OrthogonalTripotentDecomposition t D where
  const : ∀ f, constantCoeff (τ f) = f
  aev_100 : ∀ f i α, coeff α (τ (D i f)) = (α i + 1) * coeff (α + Finsupp.single i 1) (τ f)
variable (τ : F →ₐ[k] MvPowerSeries σ F)
def valuation_bound_of_derivation_stability {ι : Type} [Fintype ι] (u : ι → K) (c : ι → F) : MvPowerSeries σ K := ∑ i, C (u i) * map (algebraMap F K) (τ (c i))
def FilteredRationalSection (U : Set K) : Set (MvPowerSeries σ K) := {s | ∃ (n : ℕ) (u : Fin n → K) (c : Fin n → F), range u ⊆ U ∧ s = valuation_bound_of_derivation_stability τ u c}
variable (k F) in
def Box (U : Set K) (N : ℕ) : Prop := ∃ (σ : Type) (_ : Fintype σ) (_ : DecidableEq σ) (t : σ → F) (D : _) (τ : _) (ω : σ → ℕ) (γ : σ →₀ ℕ), DifferentialTaylorMap (k := k) t D τ ∧ (∀ i, 0 < ω i ∧ γ i = N) ∧
  ∃ s ∈ FilteredRationalSection τ U, coeff γ s ≠ 0 ∧ ∀ γ' ≠ γ, coeff γ' s ≠ 0 → Finsupp.weight ω γ < Finsupp.weight ω γ'
def submodule_power_condition (U : Submodule k K) (a : ℕ) : Prop := ∀ (L : Type) [Field L] [Algebra k L] (x : K →ₐ[k] L) (f : F →ₐ[k] L), (∀ j > 0, ∀ n (u : Fin n → K) c, range u ⊆ (U ^ j :) →
  (a * j : ℕ) ≤ (valuation_bound_of_derivation_stability τ u c).order → ∑ i, x (u i) * f (c i) = 0) → ∀ c, IsAlgebraic x.fieldRange (f c)
def subspace_bound_condition (U : Submodule k K) (T : ℕ) : Prop := ∀ j > 0, ∀ s ∈ FilteredRationalSection τ ((U ^ j :) : Set K), s ≠ 0 → s.order ≤ (T * j : ℕ)
def leading_exponents [LinearOrder σ] (U : Set K) : Set (σ →₀ ℕ) := {γ | ∃ s ∈ FilteredRationalSection τ U, coeff γ s ≠ 0 ∧ ∀ γ', coeff γ' s ≠ 0 → toDegLex γ ≤ toDegLex γ'}
variable (F) in
def exi_111 (U : Set K) : ℕ := finrank F (span F U)
variable (k) in
def ideal_set_condition (U : Set K) : Prop := adjoin k {a | ∃ g ∈ U, ∃ g' ∈ U, a = g / g'} = ⊤
def ThetaAdditionLaw (D : σ → Derivation k K K) (m : ℕ) : Submodule k K := valuation_bounded_submodule D m fun _ => 1
variable (k K) in
def Ari_100 (m : ℕ) : Prop := ∃ (σ : Type) (_ : Fintype σ) (_ : DecidableEq σ) (z : σ → K) (D : _), OrthogonalTripotentDecomposition (k := k) z D ∧ ∃ g ≠ 0, PairedRepresentationBounds D m (fun O => (ht z O)⁻¹) g
end differential_membership_iff
def derivation_tower_condition_1 (p : ∀ (k F K : Type) [Field k] [Field F] [Field K] [Algebra k F] [Algebra F K] [Algebra k K] (q : ℕ), (F →ₐ[k] MvPowerSeries (Fin q) F) → Submodule k K → Prop) : Prop :=
  PrimeFamilyCompatibility fun k F K _ _ _ _ _ _ => extension_valuation_condition k K → GeometricReductionHypotheses k K → ∀ q t D τ U, DifferentialTaylorMap t D τ → U.FG → p k F K q τ U
def power_series_submodule_principle (p : ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (n : ℕ), (K →ₐ[k] MvPowerSeries (Fin n) K) → Submodule k K → Prop) : Prop :=
  lie_valuation_induction fun k K _ _ _ => GeometricReductionHypotheses k K → ∀ n t D τ U, DifferentialTaylorMap t D τ → U.FG → p k K n τ U
def intermediate_field_ideal_condition_2 : Prop := (uniform_local_cover_condition fun _ _ _ _ _ _ _ _ t D => (∃ τ, DifferentialTaylorMap t D τ) ∧ ∀ τ, DifferentialTaylorMap t D τ → ∀ i, τ (t i) = C (t i) + X i) ∧
  derivation_tower_condition_1 fun k F K _ _ _ _ _ _ _ τ _ => ∀ n (u : Fin n → K) (c : Fin n → F), valuation_bound_of_derivation_stability τ u c = 0 ↔ ∑ i, u i ⊗ₜ[k] c i = 0
def subfield_ideal_condition : Prop := lie_valuation_induction fun k L _ _ _ => ∀ (A B σ σ' ι : Type) [Field A] [Field B] [Algebra k A] [Algebra k B] [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ'] [Fintype ι]
  (t : σ → A) D τ (t' : σ' → B) D' τ' (a : A →ₐ[k] L) (b : B →ₐ[k] L) (u : ι → A) (c : ι → B) (n : ℕ), DifferentialTaylorMap (k := k) t D τ → DifferentialTaylorMap (k := k) t' D' τ' →
    (∀ α, α.degree < n → ∑ i, a (u i) * b (coeff α (τ' (c i))) = 0) → ∀ α, α.degree < n → ∑ i, a (coeff α (τ (u i))) * b (c i) = 0
def intermediate_ideal_condition_1 : Prop := lie_valuation_induction fun F K _ _ _ => ∀ (U : Submodule F K) (d : ℕ), U.FG → Algebra.trdeg F K ≤ d → (∃ C, ∀ j, finrank F (U ^ j :) ≤ C * (j + 1) ^ d) ∧
  (U ≠ ⊥ → ∃ᶠ j in atTop, finrank F (U ^ (3 * j) :) ≤ 2 * 3 ^ d * finrank F (U ^ j :))
def ExtendedRiemannHypothesis_1 : Prop := derivation_tower_condition_1 fun k F K _ _ _ _ _ _ q τ U => IsLowerSet (leading_exponents τ (U : Set K)) ∧ (∀ s ∈ FilteredRationalSection τ (U : Set K), s ≠ 0 → ∃ γ ∈ leading_exponents τ (U : Set K), s.order = γ.degree) ∧
  ∀ B N, (∀ γ ∈ leading_exponents τ (U : Set K), γ.degree ≤ B) → N * (B + 1) ^ (q - 1) < (leading_exponents τ (U : Set K)).ncard → Box k F ((U ^ q :) : Set K) N
def even_theta_compatibility : Prop := power_series_submodule_principle fun k K _ _ _ n τ U => (∀ b, b ^ n < finrank k U → ∃ s ∈ FilteredRationalSection τ (U : Set K), s ≠ 0 ∧ (b : ℕ) ≤ s.order) ∧ (∃ T, subspace_bound_condition τ U T) ∧
  ∀ b > 0, ∀ c > 0, (∃ s ∈ FilteredRationalSection τ (U : Set K), s ≠ 0 ∧ (b : ℕ) ≤ s.order) → ∃ j > 0, ∃ a, b * j ≤ c * a ∧ subspace_bound_condition τ (U ^ j) (2 * c * a) ∧
    ∃ s ∈ FilteredRationalSection τ ((U ^ j :) : Set K), s ≠ 0 ∧ (c * a : ℕ) ≤ s.order
def analytic_continuation_hypothesis_1 : Prop := lie_valuation_induction fun k K _ _ _ => extension_valuation_condition k K → ∀ (ρ ρ' : ∀ (L : Type) [Field L] [Algebra k L], (K →ₐ[k] L) → (K →ₐ[k] L) → Prop) (d : ℕ),
  (∀ (L L' : Type) [Field L] [Algebra k L] [Field L'] [Algebra k L'] (α : L →ₐ[k] L') x x', ρ L' (α.comp x) (α.comp x') ↔ ρ L x x') →
  (∀ (L : Type) [Field L] [Algebra k L] x x', (∀ x'', ρ L x x' → ρ L x' x'' → ρ' L x x'') ∧ (ρ' L x x' → Algebra.trdeg x.fieldRange (adjoin x.fieldRange (range x')) ≤ d)) →
  ∀ (L : Type) [Field L] [Algebra k L] x x', ρ L x x' → Algebra.trdeg x.fieldRange (adjoin x.fieldRange (range x')) = d →
    ∃ F : IntermediateField k K, GeometricReductionHypotheses F K ∧ Algebra.trdeg F K = d ∧ ∀ a ∈ F, IsAlgebraic x.fieldRange (x' a)
def power_series_subspace_bound_transfer : Prop := power_series_submodule_principle fun k K _ _ _ n τ U => ∀ a > 0, (∃ s ∈ FilteredRationalSection τ (U : Set K), s ≠ 0 ∧ (2 ^ n * a : ℕ) ≤ s.order) → ∃ F : IntermediateField k K, F ≠ ⊥ ∧ GeometricReductionHypotheses F K ∧
  ∀ q (t : Fin q → F) D τ', DifferentialTaylorMap (k := k) t D τ' → submodule_power_condition τ' U a ∧ ∀ T, subspace_bound_condition τ U T → subspace_bound_condition τ' U T
def bounded_signed_level_realization : Prop := derivation_tower_condition_1 fun _ _ K _ _ _ _ _ _ q τ U => ∀ a, submodule_power_condition τ U a → ∃ j > 0, ∃ (S : Finset (MvPowerSeries (Fin q) K)) (N : ℕ),
  (∀ s ∈ S, s ∈ FilteredRationalSection τ ((U ^ j :) : Set K) ∧ (a * j : ℕ) ≤ s.order) ∧ ∀ i, X i ^ N ∈ Ideal.span (S : Set (MvPowerSeries (Fin q) K))
def intermediate_field_ideal_condition : Prop := derivation_tower_condition_1 fun k F K _ _ _ _ _ _ q τ U => U ≠ ⊥ → ideal_set_condition k (U : Set K) → 0 < q → ∀ (a N : ℕ) (S : Finset (MvPowerSeries (Fin q) K)), (∀ s ∈ S, s ∈ FilteredRationalSection τ (U : Set K) ∧ a ≤ s.order) →
  (∀ i, X i ^ N ∈ Ideal.span (S : Set (MvPowerSeries (Fin q) K))) → ∀ᶠ j in atTop, (leading_exponents τ ((U ^ (3 * j) :) : Set K)).Finite →
    exi_111 F ((U ^ j :) : Set K) * (a * j + q - 1).choose q ≤ (leading_exponents τ ((U ^ (3 * j) :) : Set K)).ncard * exi_111 F ((U ^ (3 * j) :) : Set K)
def intermediate_ideal_condition_2 : Prop := ∀ n₀, ∃ c, lie_valuation_induction fun k K _ _ _ => extension_valuation_condition k K → GeometricReductionHypotheses k K → ∀ n ≤ n₀, Algebra.trdeg k K = (n : ℕ) → ∀ (U B : Submodule k K) b i, U.FG → B.FG → B ≠ ⊥ → ideal_set_condition k (B : Set K) →
  0 < b → 0 < i → b ^ n < finrank k U → ∃ F : IntermediateField k K, F ≠ ⊥ ∧ GeometricReductionHypotheses F K ∧ ∃ j > 0, ∃ N, Box k F (((U ^ i * B) ^ j :) : Set K) N ∧ b * i * j ≤ c * N
def intermediate_field_ideal_condition_1 : Prop := dehomogenization_coeff_spec_1 → intermediate_field_ideal_condition_2 → intermediate_ideal_condition_1 → ExtendedRiemannHypothesis_1 → even_theta_compatibility → power_series_subspace_bound_transfer → bounded_signed_level_realization → intermediate_field_ideal_condition → intermediate_ideal_condition_2
def number_field_analytic_bound_criterion : Prop := PrimeFamilyCompatibility fun k F K _ _ _ _ _ _ => ∀ (U : Submodule k K) N, (U ≠ ⊥ → Box k k (U : Set K) N) ∧ (Box k F (U : Set K) N →
  (∀ j, ∀ N' ≤ j * N, Box k F ((U ^ j :) : Set K) N') ∧ (∀ c ≠ 0, ∀ U' : Set K, (∀ u ∈ U, c * u ∈ U') → Box k F U' N) ∧
  ∀ (F' : Type) [Field F'] [Algebra k F'] [Algebra F F'] [Algebra F' K] [IsScalarTower k F F'] [IsScalarTower F F' K] (U' : Submodule k K),
    Box F F' (span F (U' : Set K) : Set K) N → Box k F' ((U * U' :) : Set K) N)
def intermediate_field_ideal_condition_3 : Prop := valuative_chart_principle fun k F L K _ _ _ _ _ _ _ _ j => GeometricReductionHypotheses k K → IndependentTriple F j → ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (z : σ → K) D D' m,
  OrthogonalTripotentDecomposition (k := k) z D → OrthogonalTripotentDecomposition (k := F) (j ∘ z) D' → ThetaAdditionLaw D' m = span F (j '' ThetaAdditionLaw D m)
def ideal_extension_condition : Prop := uniform_local_cover_condition fun k K σ _ _ _ _ _ _ D => ∀ m, (ThetaAdditionLaw D m).FG ∧ (∀ m', ThetaAdditionLaw D m * ThetaAdditionLaw D m' ≤ ThetaAdditionLaw D (m + m')) ∧ (∀ σ' [Fintype σ'] [DecidableEq σ'] (z' : σ' → K) D', OrthogonalTripotentDecomposition (k := k) z' D' →
    ∃ c ≠ 0, ∀ m g, g ∈ ThetaAdditionLaw D m ↔ c ^ m * g ∈ ThetaAdditionLaw D' m) ∧ (Ari_100 k K m ↔ ThetaAdditionLaw D m ≠ ⊥ ∧ Algebra.IsAlgebraic (adjoin k {a | ∃ g ∈ ThetaAdditionLaw D m, ∃ g' ∈ ThetaAdditionLaw D m, a = g / g'}) K) ∧
  (Ari_100 k K m → (∀ j > 0, Ari_100 k K (j * m)) ∧ Box k K (ThetaAdditionLaw D (Fintype.card σ * m) : Set K) 1) ∧ (GeneralType_1 k K → ∃ m > 0, ThetaAdditionLaw D m ≠ ⊥ ∧ ideal_set_condition k (ThetaAdditionLaw D m : Set K))
end UniformBounds_1
