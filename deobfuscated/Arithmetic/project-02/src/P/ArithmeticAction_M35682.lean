import P.ExistsIntegralCommutatorExpansion_M79455
import P.BoundedHeightInterpolation_M57357

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2.WeightedIndependence

open Module Finset
open scoped NNReal Classical

section ParameterIdentities
variable {L V : Type} [Field L] [AddCommGroup V] [Module L V]

def encard_ge_of_short_vector (ζ : L) (T : End L V) (W : Submodule L V) (j : ℕ) : ℕ := finrank L ↥(W ⊓ T.eigenspace (ζ ^ j))

def submodule_spectral_weight (e : ℕ) (ζ : L) (T : End L V) (W : Submodule L V) : ℝ := ∑ j ∈ range e, encard_ge_of_short_vector ζ T W j * ((j : ℝ) / e)

def eventually_analytic_orbit_relation (e : ℕ) (ζ : L) (T : End L V) (W : Submodule L V) : ℝ := ∑ j ∈ Ico 1 e, (encard_ge_of_short_vector ζ T W j : ℝ)

structure PeriodicSubmodule (e : ℕ) (ζ : L) (T : End L V) (W : Submodule L V) : Prop where
  pos : 0 < e
  prim : IsPrimitiveRoot ζ e
  fin : Module.Finite L W
  map : ∀ v ∈ W, T v ∈ W
  pow : ∀ v ∈ W, (T ^ e) v = v

variable (L) in
def encard_bounded_polynomial_pairs_le {α : Type} (E : Finset α) (nonproportional_of_distinct_unit_residues : α → α) : Submodule L (α → L) :=
  .span L {h | ∃ β ∈ E, h = Pi.single β 1 + Pi.single (nonproportional_of_distinct_unit_residues β) 1}

end ParameterIdentities

section FixedPairDecomposition
variable {L K : Type} [Field L] [Field K] [Algebra L K]

def arithmeticAction_1 (φ : K ≃ₐ[L] K) (P : Place_1 L K) : Place_1 L K := P.eventually_siegel_family_estimate ⟨φ.toRingEquiv, .refl L, φ.commutes⟩

def eve_101 (φ : K ≃ₐ[L] K) (P : Place_1 L K) : ℕ := Function.minimalPeriod (arithmeticAction_1 φ) P

def eventually_exists_algebraic_model (φ : K ≃ₐ[L] K) (P : Place_1 L K) : L := P.val (φ P.exists_bounded_homogeneous_reduction / P.exists_bounded_homogeneous_reduction)

def pull (X : Frame L K) (φ : K ≃ₐ[L] K) : End L K := LinearMap.mulRight L (X.D (φ X.x) ^ 2) ∘ₗ φ.toLinearMap

structure CyclicInvariantDivisor (X : Frame L K) (E : CartierDivisor L K) (φ : K ≃ₐ[L] K) (e : ℕ) (ζ : L) (d s : ℕ) : Prop where
  pos : 0 < e
  prim : IsPrimitiveRoot ζ e
  pow : φ ^ e = 1
  red : ∀ P, E P = 0 ∨ E P = 1
  inv : ∀ P, E (arithmeticAction_1 φ P) = E P
  card : E.finrank_adjoin_le_card_of_galois_labels = s
  deg : d + 2 = 2 * prime_matrix_condition_of_siegel_geometry L K + s
  der_100 : 0 < d

end FixedPairDecomposition

def divisor_frame_criterion (p : ∀ (L K : Type) [Field L] [Field K] [Algebra L K] (_ : Frame L K) (_ : CartierDivisor L K)
    (_ : K ≃ₐ[L] K) (_ : ℕ) (_ : L) (_ _ : ℕ), Prop) : Prop :=
  ∀ (L K : Type) [Field L] [Field K] [Algebra L K] [IsCurveFunctionField L K] (X : Frame L K) (E : CartierDivisor L K) (φ : K ≃ₐ[L] K)
    (e : ℕ) (ζ : L) (d s : ℕ), CyclicInvariantDivisor X E φ e ζ d s → p L K X E φ e ζ d s

section FiniteFieldFamily
variable {L : Type} [Field L]

structure ProductFieldAutomorphism (S : FiniteFieldFamily L) where
  I : S.OrderedFamilyIso S
  Φ : (∀ i, S.K i) ≃ₐ[L] (∀ i, S.K i)
  π : Equiv.Perm S.monodromy_comparison_condition
  map : ∀ f i, Φ f (I.π i) = I.φ i (f i)
  exists_integral_commutator_expansion : ∀ β, π β = I.exists_integral_commutator_expansion β
  adj_100 : ∀ β, π (S.adj_100 β) = S.adj_100 (π β)

namespace ProductFieldAutomorphism
variable {S : FiniteFieldFamily L} (G : ProductFieldAutomorphism S)

def σ : Equiv.Perm S.ι := G.I.π

def T : End L (∀ i, S.K i) :=
  LinearMap.mulRight L ((fun i => (S.X i).D (G.Φ (fun j => (S.X j).x) i)) ^ 2) ∘ₗ G.Φ.toLinearMap

def EtaleSolution (k : ℕ) (i : S.ι) (φ : S.K i ≃ₐ[L] S.K i) : Prop :=
  (G.σ ^ k) i = i ∧ (∀ f, (G.Φ ^ k) f i = φ (f i)) ∧ ∀ P, (G.π ^ k) ⟨i, P⟩ = ⟨i, arithmeticAction_1 φ P⟩

def bou_100 (i : S.ι) : Prop := G.EtaleSolution 1 i 1

def exists_full_root_presentation : Finset S.monodromy_comparison_condition := S.level_seven_fiber_relations.filter fun β => G.π β ≠ β ∧ G.π β ≠ S.nonproportional_of_distinct_unit_residues β

def A (e : ℕ) (ζ : L) : ℝ := submodule_spectral_weight e ζ G.T (S.FilteredRationalSection 2 0)

end ProductFieldAutomorphism

def weighted_sum_on_count_fibre (S : FiniteFieldFamily L) (i : S.ι) : Submodule L (∀ i, S.K i) :=
  ((S.X i).R 2 (S.component_divisor i)).map (LinearMap.single L S.K i)

def exists_monic_annihilator_of_commute (S : FiniteFieldFamily L) (e : ℕ) (lam : S.monodromy_comparison_condition → ℕ) (β : S.monodromy_comparison_condition) : ℝ := ((lam β + lam (S.nonproportional_of_distinct_unit_residues β) : ℕ) : ℝ) / e

structure Data_1 (S : FiniteFieldFamily L) (G : ProductFieldAutomorphism S) (e : ℕ) (ζ : L) (lam : S.monodromy_comparison_condition → ℕ) : Prop where
  pos : 0 < e
  prim : IsPrimitiveRoot ζ e
  submodule_valuation_law : S.valuative_submodule_condition
  conn : S.LocalSiegelChart
  pow : G.Φ ^ e = 1
  len : ∀ β ∈ S.filtration_data_of_injective_cast, 0 < lam β ∧ lam (G.π β) = lam β
  edge : ∀ β ∈ S.filtration_data_of_injective_cast, ∀ k φ φ', (G.π ^ k) β = β → G.EtaleSolution k β.1 φ → G.EtaleSolution k (S.adj_100 β).1 φ' →
    eventually_exists_algebraic_model φ β.2 * eventually_exists_algebraic_model φ' (S.adj_100 β).2 = ζ ^ (k * lam β)

def weighted_dimension_bound_1 (S : FiniteFieldFamily L) (l : S.monodromy_comparison_condition → ℝ) (p : ℝ) : Prop :=
  (∃ τ : S.monodromy_comparison_condition → ℝ, (∀ β, 0 ≤ τ β ∧ τ β ≤ 1) ∧ (∀ i, ∑ β ∈ S.level_seven_fiber_relations with β.1 = i, τ β ≤ S.d i) ∧
    p ≤ ∑ β ∈ S.level_seven_fiber_relations, (2 * τ β - τ β ^ 2) * l β / 2) ∨
  ∃ β ∈ S.level_seven_fiber_relations, prime_matrix_condition_of_siegel_geometry L (S.K β.1) = 1 ∧ S.d β.1 = 1 ∧ p ≤ 4 * l β

end FiniteFieldFamily

def monodromy_multiplicity_criterion (p : ∀ (L : Type) [Field L] (S : FiniteFieldFamily L) (_ : ProductFieldAutomorphism S) (_ : ℕ) (_ : L) (_ : S.monodromy_comparison_condition → ℕ), Prop) : Prop :=
  ∀ (L : Type) [Field L] (S : FiniteFieldFamily L) (G : ProductFieldAutomorphism S) (e : ℕ) (ζ : L) (lam : S.monodromy_comparison_condition → ℕ), Data_1 S G e ζ lam → p L S G e ζ lam

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {t : Ω}

def symplectic_similitude_product_transport (C : witt_homogeneous_certificate L F t) (γ : Ω ≃ₐ[C.N.1] Ω) : SemilinearFieldEquiv Ω F F := ⟨C.ρ γ, γ.toRingEquiv, C.map_aeval_eq_aeval_map_of_compatible γ⟩

structure CompatibleValuationFamily {S : FiniteFieldFamily L} (M : AnalyticLocalSection Ω F S) (j : SemilinearFieldEquiv Ω F F) (G : ProductFieldAutomorphism S) (k : ℕ) : Prop where
  v : ∀ i f, M.v ((G.σ ^ k) i) (j.σ f) = M.v i f
  red : ∀ i i' f (y : ∀ i, S.K i), (G.σ ^ k) i = i' → M.v i f ≤ 1 → y i = M.red i f →
    (G.Φ ^ k) y i' = M.red i' (j.σ f)
  cls : ∀ β x, M.Over (x.eventually_siegel_family_estimate j) ((G.π ^ k) β) ↔ M.Over x β

def local_section_bound (C : witt_homogeneous_certificate L F t) (b : AbsoluteValueExtensionPoint L t) {S : FiniteFieldFamily L} (M : AnalyticLocalSection Ω F S) (N' : IterateUpperBound L t) : Prop :=
  ∀ γ : Ω ≃ₐ[C.N.1] Ω, b.TranslatedFrame γ b → (∀ a ∈ N'.1, γ a = a) →
    ∀ i f, M.v i (C.ρ γ f) = M.v i f ∧ (M.v i f ≤ 1 → M.v i (C.ρ γ f - f) < 1)

structure SublatticeShiftAndTailConditions (N N' : IterateUpperBound L t) (b : AbsoluteValueExtensionPoint L t) (e : ℕ) (u : Ω) (ζ : L) (γ : Ω ≃ₐ[N.1] Ω) : Prop where
  pos : 0 < e
  prim : IsPrimitiveRoot ζ e
  size : 0 < eta_100 (b.1 u) ∧ e * eta_100 (b.1 u) = b.exists_adjoin_coeffs_of_valuation_cover N
  mat_109 : b.TranslatedFrame γ b
  primitive_root_mul_conjugate : γ u = algebraMap L Ω ζ * u
  pow : ∀ a ∈ N'.1, (γ ^ e) a = a
  int : ∀ a ∈ N'.1, ∃ n : ℤ, eta_100 (b.1 a) = n * eta_100 (b.1 u)
  gen : ∀ γ' : Ω ≃ₐ[N.1] Ω, b.TranslatedFrame γ' b → ∃ j : ℕ, ∀ a ∈ N'.1, γ' a = (γ ^ j) a

structure InvariantSpanningFamily (C : witt_homogeneous_certificate L F t) (b : AbsoluteValueExtensionPoint L t) {r : ℕ} (q : Fin r → F) (c : Fin r → Ω) : Prop where
  span : Submodule.span Ω (Set.range q) = C.X.R 2 0
  inv : ∀ γ j, C.ρ γ (q j) = q j
  on : valued_family_condition b.1 (C.ν 2 b) fun j => c j • q j
  size : ∀ j, 0 ≤ eta_100 (b.1 (c j)) ∧ eta_100 (b.1 (c j)) < b.exists_adjoin_coeffs_of_valuation_cover C.N

def iff_exists_bounded_block_data (N : IterateUpperBound L t) (b : AbsoluteValueExtensionPoint L t) : ℝ := 1 - b.exists_adjoin_coeffs_of_valuation_cover N + 2 * min 0 (eta_100 (b.1 t))

def exists_section_derivative_matrix (X : Frame Ω F) {r : ℕ} (a₀ : Derivation ℤ F F) (a : Fin r → Derivation ℤ F F) (e : Fin (r + 1) → F) : Ω :=
  (Matrix.of fun i j => translated_coordinate_estimate X (Matrix.vecCons a₀ a i) (e j)).det

def local_derivation_defect (C : witt_homogeneous_certificate L F t) {r : ℕ} (a₀ : Derivation ℤ F F) (a : Fin r → Derivation ℤ F F) (e : Fin (r + 1) → F)
    (b : AbsoluteValueExtensionPoint L t) : ℝ := eta_100 (compact_chart_density_gluing Ω (C.ν 2 b) e) - eta_100 (b.1 (exists_section_derivative_matrix C.X a₀ a e)) - iff_exists_bounded_block_data C.N b

def uniform_local_section_property (p : ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] (t : Ω)
    (_ : witt_homogeneous_certificate L F t) (_ : AbsoluteValueExtensionPoint L t) (S : FiniteFieldFamily L), AnalyticLocalSection Ω F S → Prop) : Prop :=
  universal_witt_condition fun L Ω F _ _ _ _ _ _ t C => ∀ (b : AbsoluteValueExtensionPoint L t) (S : FiniteFieldFamily L) (M : AnalyticLocalSection Ω F S), IntegralProjectiveFamily C.X b.1 M →
    S.valuative_submodule_condition → C.weighted_witt_matrix_condition b M → p L Ω F t C b S M

def uniform_derivation_property_1 (p : ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] (t : Ω)
    (_ : witt_homogeneous_certificate L F t) (r : ℕ) (_ : Derivation ℤ Ω Ω) (_ : Fin r → Derivation ℤ Ω Ω) (_ : Derivation ℤ F F),
    (Fin r → Derivation ℤ F F) → Prop) : Prop :=
  universal_witt_condition fun L Ω F _ _ _ _ _ _ t C => ∀ (r : ℕ) d₀ (d : Fin r → _) a₀ a, WittDerivationComparison C d₀ d a₀ a →
    p L Ω F t C r d₀ d a₀ a

end w_arith.IntermediateFieldIndependence_2.WeightedIndependence
