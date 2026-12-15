import P.NumberFieldCoordinateConditions_M85346

noncomputable section
namespace w_arith.BaseValGeom
open w_arith.PolyValuations

section
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
  {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} (A : PolynomialReconstructionConditions l D)
local notation "K" => PadicAlgCl p
local notation "ι" => algebraMap (PadicAlgCl p) F

def PolynomialReconstructionConditions.InvariantPairApproximation : Prop := ∀ i, ∃ η Φ, IsIntegralPlanePresentation (A.z i) (A.c i) η Φ ∧ (A.H i).toFermionicVacuumRelations.AuxiliarySizeBounds η ∧ respects_degree_bound (A.z i) (A.c i) η
def PolynomialReconstructionConditions.InvariantOrthogonalityConditions (s : A.I × K) (w : Valuation F Γ) : Prop := (GeneratedFunctionAlgebra (A.c s.1) s.2 ∨ s.2 = 0) ∧
  Odd (sum_109 (w (A.z s.1 - ι s.2))) ∧
  ∀ g h, (∀ ρ, SmallRangeSequence (A.c s.1) s.2 ρ → (A.H s.1).v s.2 ρ g ≤ (A.H s.1).v s.2 ρ h) → w g ≤ w h
def PolynomialReconstructionConditions.drop (s : A.I × K) (w : Valuation F Γ) : ℤ := sum_109 (w (A.z s.1 - ι s.2)) - sum_109 (w (D (A.z s.1)))
def PolynomialReconstructionConditions.valuation_condition_at_pair (base : Set F) (s : A.I × K) (w : Valuation F Γ) : Prop := ∃ P : Set K,
  (∀ b ∈ P, GeneratedFunctionAlgebra (A.c s.1) b ∧ ∀ g ∈ base, sum_109 ((A.H s.1).u b g) = 0) ∧
  ∀ g, (∀ b ∈ P, (A.H s.1).u b g ≤ 1) → 0 ≤ sum_109 (w g)
def PolynomialReconstructionConditions.directional_valuation_condition_1 (T : Set F) (s : A.I × K) (w : Valuation F Γ) : Prop := GeneratedFunctionAlgebra (A.c s.1) s.2 ∧ ∀ g ∈ T,
  sum_109 (w g) = sum_109 ((A.H s.1).u s.2 g) ∧ (w g ≤ 1 → (A.H s.1).u s.2 g ≤ 1) ∧
  ∀ t : K, t ≠ 0 → (A.H s.1).u s.2 (g - ι t) < 1 → w g = w (ι t)

structure RootedDirectionSystem (base : Set F) (T : A.I × K → Set F) where
  V : Type
  finite : Finite V
  root : V
  S : V → DirectionalValuationData p K F D
  src : (Σ x, (S x).Dir) → A.I × K
  difference_eq_sum_self_pairings : ∀ e, A.InvariantOrthogonalityConditions (src e) ((S e.1).w e.2) ∧ (S e.1).δ e.2 = (A.H (src e).1).δ (src e).2 ∧
    A.drop (src e) ((S e.1).w e.2) ≤ 1
  Edge : (Σ x, (S x).Dir) → (Σ x, (S x).Dir) → Prop
  symm : ∀ e e', Edge e e' → Edge e' e
  kinds : ∀ e, (∃ e', Edge e e') ∨ A.valuation_condition_at_pair base (src e) ((S e.1).w e.2) ∨
    A.directional_valuation_condition_1 (T (src e)) (src e) ((S e.1).w e.2)
  edge : ∀ e e', Edge e e' → src e = src e' ∧ ∃ len : ℝ, 0 < len ∧
    ∀ g ∈ T (src e), sum_109 ((S e'.1).w e'.2 g) = -sum_109 ((S e.1).w e.2 g) ∧
      eta_100 ((S e'.1).w e'.2 g) = eta_100 ((S e.1).w e.2 g) - len * sum_109 ((S e.1).w e.2 g) ∧
      ((S e.1).w e.2 g ≤ 1 ↔ (S e'.1).w e'.2 g ≤ 1)
  conn : ∀ x, Relation.ReflTransGen (fun y z => ∃ d d', Edge ⟨y, d⟩ ⟨z, d'⟩) root x
  core : V → Prop
  up : ∀ x, (S x).Dir
  mul_eq_map_inv_of_inv_eq : ∀ x, Bool → (S x).Dir
  height : V → ℕ
  side : ∀ e e', Edge e e' → (¬ core e'.1 ∧ e'.2 = up e'.1 ∧ height e'.1 < height e.1) ∨
    (¬ core e.1 ∧ e.2 = up e.1) ∨ (core e.1 ∧ core e'.1 ∧ BasedComparisonFamily (S e.1) e.2 ∧
      A.drop (src e) ((S e.1).w e.2) ≤ 0 ∧ ∃ b, e.2 = mul_eq_map_inv_of_inv_eq e.1 b)
  finite_step_measure : ∀ x, ¬ core x → A.drop (src ⟨x, up x⟩) ((S x).w (up x)) ≤ 0
  full : ∀ g ∈ base, ∀ h ∈ base, D (g / h) ≠ 0 → ∃ x d, (S x).w d g < (S x).w d h
  marks : ∀ i a, GeneratedFunctionAlgebra (A.c i) a → (∃ g ∈ base, sum_109 ((A.H i).u a g) ≠ 0) →
    ∃ e, src e = (i, a) ∧ A.directional_valuation_condition_1 (T (i, a)) (i, a) ((S e.1).w e.2)
end

def rooted_direction_system_existence : Prop := Over fun _ _ _ _ _ D => ∀ l (A : PolynomialReconstructionConditions l D), RegularDerivation D → ∀ base T, base.Finite →
  (∀ s, (T s).Finite) → Nonempty (RootedDirectionSystem A base T)
def invariant_pair_prime_valuation_condition : Prop := Over fun p _ _ _ _ D => ∀ l α x y, valuation_extension_condition_12 p l → TateNormalFormCoordinates D α x y → ‖α‖ ≤ 1 →
  ‖α ^ 3 - 27‖ = 1 → ∃ A : PolynomialReconstructionConditions l D, A.InvariantPairApproximation
def prime_valuation_bound_1 : Prop := Over fun p _ _ _ _ D => ∀ l α x y, valuation_extension_condition_12 p l → TateNormalFormCoordinates D α x y → 1 < ‖α‖ →
  ∃ A : PolynomialReconstructionConditions l D, A.InvariantPairApproximation
def prime_valuation_bound_of_cover_and_local_sections : Prop := AffineRatioCover → LocalSectionAxioms → weighted_fiber_derivation_approximation → valuation_hypothesis_1 → invariant_pair_prime_valuation_condition
def prime_valuation_condition_16 : Prop := AffineRatioCover → LocalSectionAxioms → weighted_fiber_derivation_approximation → valuation_hypothesis_1 → prime_valuation_bound_1
def bounded_embedding_agreement_condition : Prop := rooted_direction_system_existence → bounded_embedding_agreement

theorem intermediate_field_of_prime_valuation (h : prime_valuation_bound_of_cover_and_local_sections) : valuation_field_hypothesis_1 := fun h1 h2 h3 h4 p _ F _ _ D l α x y a b c d =>
  (h h1 h2 h3 h4 p F D l α x y a b c d).nonempty

theorem linear_independence_of_prime_valuation (h : prime_valuation_condition_16) : modular_family_condition_2 := fun h1 h2 h3 h4 p _ F _ _ D l α x y a b c =>
  (h h1 h2 h3 h4 p F D l α x y a b c).nonempty

end w_arith.BaseValGeom
