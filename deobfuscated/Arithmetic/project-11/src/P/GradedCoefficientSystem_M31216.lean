import P.LocalLogBounds_M67108
import P.NormKroneckerEqMul_M17319
import P.ArithmeticFunctionFamilyOfIntertwining_M16955
import P.FiniteRelationWitnesses_M29448
import P.AffineRelationSystem_M56484
import P.ExistsBoundedIntEvalNeZero_M71008
import P.MatrixListProdBound_M52671
import P.DisjointAverageNormDistBounds_M58801

open Filter MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w_arith.PrimeSumEstimates
open Ari_102 Ari_102.Fin_101 Ari_102.int_102
open Ari_102.Pri_101 (BoundedLatticePairs)
open Ari_102.Pri_101.prime_power_bound_condition (preserves_product_and_polynomial Ari_100 exists_bounded_eliminant_of_invariant_family MonodromySubspaceConditions SubobjectIntervalQuotient PeriodicTranslationRepresentation TranslatedThresholdFamily HomogeneousEliminationData complex_coordinate_components transform_germ_unique exists_field_extension_of_integral)
open Ari_102.Pri_101.PolynomialElimination_2 (Mat_100 RelationTerm Pol_101 integer_witt_lift weighted_span_value PolynomialQuotientPresentation weight_filtration weight_filtration_submodule coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero)

section Blocks
variable (p : ℕ) [Fact p.Prime] {B : Type} [Fintype B] [DecidableEq B]
structure CompatibleThresholdExtension (Ω : Fin_101.{0} (preserves_product_and_polynomial p)) (j : B → ℕ) (κ : ℝ) extends TranslatedThresholdFamily p Ω j κ where
  Ξ : B → ℝ → Ω.Sub Unit
  the_104 : ∀ β c, C.filtration_pair_compatible_1 (Ξ β c)
  inf_le : ∀ β a a', C.cell {ω | a ≤ (ω β).1} ⊓ Y (Pi.single β (p ^ j β)) (Pi.single β 1) 0 a' ≤ Ξ β (a + a')
  tail : ∀ β (E : Set (Ari_100 B)) (c s : ℝ), MeasurableSet E → 0 ≤ s →
    (∀ ω ∈ E, (ω β).1 + (j β * (ω β).1 + (ω β).2) / (j β + 1) + s ≤ c) →
    eta_100 (C.cell E ⊓ Ξ β c) ≤ Real.exp (-s ^ 2 / (4 * κ)) * C.ν.real E

variable {p} {j : B → ℕ} {Ω : Fin_101.{0} (preserves_product_and_polynomial p)} {κ : ℝ}
structure PolynomialMeasureLift {M : Fin_101.{0} (preserves_product_and_polynomial p)} {c : ℕ} (w : SubobjectIntervalQuotient M j c) (s : ℕ) (η : ℝ) where
  N : Fin_101.{0} (preserves_product_and_polynomial p)
  a : PeriodicTranslationRepresentation N j
  lift : M.Sub Unit → N.Sub Unit
  lift_inf : ∀ S S', lift (S ⊓ S') = lift S ⊓ lift S'
  lift_top : lift ⊤ = ⊤
  length : ∀ S, eta_100 S ≤ eta_100 (lift S) ∧ eta_100 (lift S) ≤ (1 + η) * eta_100 S
  eventually_filtration_succ_eq : ∀ S, w.G.GradedWittAction S → a.G.GradedWittAction (lift S)
  le_lift : ∀ d, a.G.fg_adjoin_and_is_transcendence_basis {d} ≤ lift (w.G.fg_adjoin_and_is_transcendence_basis {h | ∀ β, h β * p ^ j β ≤ d β + s ∧ d β ≤ h β * p ^ j β + s})
  lift_le : ∀ H, lift (w.G.fg_adjoin_and_is_transcendence_basis H) ≤ a.G.fg_adjoin_and_is_transcendence_basis {d | ∃ h ∈ H, ∀ β, h β * p ^ j β ≤ d β + s ∧ d β ≤ h β * p ^ j β + s}
  move : ∀ ε d, (a.G.fg_adjoin_and_is_transcendence_basis {d}).transform_submodule (complex_coordinate_components a.T ε) ≤ lift ((w.G.fg_adjoin_and_is_transcendence_basis {h | ∀ β, h β * p ^ j β ≤ d β + s}).transform_submodule (w.U ε).1)

structure ThresholdSubspaceLift (X : TranslatedThresholdFamily p Ω j κ) (P : HomogeneousEliminationData) (η : ℝ) {N : Fin_101.{0} (preserves_product_and_polynomial p)} (G : MonodromySubspaceConditions N (B → ℕ))
    (τ : (B → ℕ) → B → ℝ) (r : ℝ) where
  lift : Ω.Sub Unit → N.Sub Unit
  mono : Monotone lift
  lift_inf : ∀ S S', X.matrix_submodule P ≤ S' → lift (S ⊓ S') = lift S ⊓ lift S'
  lift_inf_sup : ∀ S, lift (S ⊓ X.M P ⊔ X.matrix_submodule P) = lift S
  length : ∀ S, eta_100 (lift S) - (eta_100 (S ⊓ X.M P) - eta_100 (S ⊓ X.matrix_submodule P)) ∈ Set.Icc 0 η
  eventually_filtration_succ_eq : ∀ S, X.C.filtration_pair_compatible_1 S → G.GradedWittAction (lift S)
  top : ∀ d, G.π d ≠ 0 → ∀ β, τ d β ≤ P.R + P.Δ + r
  le_lift : ∀ d, G.fg_adjoin_and_is_transcendence_basis {d} ≤ lift (X.C.cell (P.BoundedProductRing ∩ {ω | ∀ β, |P.y ω β - τ d β| ≤ r}))
  lift_le : ∀ E, MeasurableSet E → lift (X.C.cell E) ≤ G.fg_adjoin_and_is_transcendence_basis {d | ∃ ω ∈ E ∩ P.BoundedProductRing, ∀ β, |P.y ω β - τ d β| ≤ r}

structure ThresholdMeasureWitness (X : TranslatedThresholdFamily p Ω j κ) (P : HomogeneousEliminationData) (D : ℕ) (η : ℝ) where
  N : Fin_101.{0} (preserves_product_and_polynomial p)
  a : PeriodicTranslationRepresentation N j
  L : ThresholdSubspaceLift X P η a.G (Pri_101.prime_power_bound_condition.bounded_complexity_of_uniform_implication p j D) 2
  move : ∀ (z : B → ℤ) (T : Finset B) d (c : ℝ), c ≤ ∑ β ∈ T, (P.A + P.Δ - 3 - Pri_101.prime_power_bound_condition.bounded_complexity_of_uniform_implication p j D d β) →
    (a.G.fg_adjoin_and_is_transcendence_basis {d}).transform_submodule (complex_coordinate_components a.T (integer_witt_lift p (preserves_product_and_polynomial p) z)) ≤ L.lift (X.Y z (exists_bounded_eliminant_of_invariant_family T) 0 c)
end Blocks

section PrimeFamilyCompatibility
variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
def relation_multiplicity_div_pow (p : ℕ) (t : RelationTerm dep → ℕ) (β : RelationTerm dep) : ℝ := t β / (p : ℝ) ^ β.1.2
def relation_term_multiplicity_weight (p : ℕ) (ω : ι → ℝ) (t : RelationTerm dep → ℕ) : ℝ := ∑ β, ω β.1.1 * relation_multiplicity_div_pow p t β

structure PolynomialMonodromyData (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) where
  N : Fin_101.{0} (preserves_product_and_polynomial p)
  G : MonodromySubspaceConditions N (RelationTerm dep → ℕ)
  ϱ : Pol_101 (preserves_product_and_polynomial p) dep →ₐ[preserves_product_and_polynomial p] N.toint_102.admissible_endomorphisms
  ν : RelationTerm dep → N.toint_102.admissible_endomorphisms
  r : RelationTerm dep → Mat_100 dep →₀ N.toint_102.admissible_endomorphisms
  generator : ∀ β, ϱ (MvPolynomial.X β) = ν β + (r β).sum fun _ f => f
  mat_109 : ∀ β t, ν β * G.π t = G.π (t + Pi.single β 1) * ν β
  translation_intertwines : ∀ β s t, r β s * G.π t = G.π (t + s) * r β s
  support_condition_1 : ∀ β, ∀ s ∈ (r β).support,
    (∀ β' ∈ s.support, β'.1.1 = β.1.1 ∧ β.1.2 < β'.1.2) ∧ weighted_span_value p 1 s = 1 / (p : ℝ) ^ β.1.2
  commute : ∀ β β' s s', Commute (ν β) (ν β') ∧ Commute (ν β) (r β' s') ∧ Commute (r β s) (r β' s')

namespace PolynomialMonodromyData
variable (Z : PolynomialMonodromyData p dep)
def box (a a' : ℝ) : Z.N.Sub Unit := Z.G.fg_adjoin_and_is_transcendence_basis {t | ∀ β, a ≤ relation_multiplicity_div_pow p t β ∧ relation_multiplicity_div_pow p t β < a'}
def kernel (h : ℕ) : Z.N.Sub Unit :=
  Sub.transform_submodule_2 ((Finset.univ : Finset (RelationTerm dep)).toList.map fun β => Z.ν β ^ (p ^ β.1.2 * h)).prod ⊥
structure GradedCoefficientSystem (h : ℕ) where
  π : Mat_100 dep →₀ Z.N.toint_102.admissible_endomorphisms
  degree : ∀ a t, π a * Z.G.π t ≠ 0 → ∀ l, weighted_span_value p (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {l}) a = ∑ β ∈ exists_field_extension_of_integral dep {l}, relation_multiplicity_div_pow p t β
  linear : ∀ β a, weighted_span_value p 1 a ≤ h →
    π a * Z.ϱ (MvPolynomial.X β) = if a β = 0 then 0 else π (a - Finsupp.single β 1)
  short : ∀ (H : Set (RelationTerm dep → ℕ)) (S : Z.N.Sub Unit), (∀ t ∈ H, ∀ β, relation_multiplicity_div_pow p t β ≤ h) → S ≤ Z.G.fg_adjoin_and_is_transcendence_basis H →
    (∀ t ∈ H, S.transform_submodule (π (Finsupp.equivFunOnFinite.symm t)) = ⊥) → eta_100 S ≤ eta_100 (Z.G.fg_adjoin_and_is_transcendence_basis H ⊓ Z.kernel h)
end PolynomialMonodromyData

variable {Ω : Fin_101.{0} (preserves_product_and_polynomial p)} {κ : ℝ}
structure ThresholdEliminationBounds (X : TranslatedThresholdFamily p Ω (transform_germ_unique dep) κ) (P : HomogeneousEliminationData) (η : ℝ) (e : (ι → ℤ) → Pol_101 (preserves_product_and_polynomial p) dep)
    extends PolynomialMonodromyData p dep where
  L : ThresholdSubspaceLift X P η G (relation_multiplicity_div_pow p) 3
  point : ∀ (z : ι → ℤ) (T : Finset (RelationTerm dep)) t (c : ℝ), c ≤ ∑ β ∈ T, (P.A + P.Δ - 6 - relation_multiplicity_div_pow p t β) →
    (G.fg_adjoin_and_is_transcendence_basis {t}).transform_submodule (ϱ (e z)) ≤ L.lift (X.Y (fun β => z β.1.1) (exists_bounded_eliminant_of_invariant_family T) 0 c)
  last : ∀ β, ∃ f : Polynomial (preserves_product_and_polynomial p), f.coeff 0 = 1 ∧ ∀ t (c : ℝ), c ≤ P.A + P.Δ - 6 - relation_multiplicity_div_pow p t β →
    (G.fg_adjoin_and_is_transcendence_basis {t}).transform_submodule (Polynomial.aeval (ν β ^ p ^ β.1.2) f) ≤ L.lift (X.Y (Pi.single β (p ^ β.1.2)) (Pi.single β 1) 0 c)

def thr_101 (X : TranslatedThresholdFamily p Ω (transform_germ_unique dep) κ) (P : HomogeneousEliminationData) : SevenIndexConstraint ι (ι → ℤ) → Ω.Sub Unit
  | .t z T θ => X.M P ⊓ X.Y (fun β => z β.1.1) (exists_bounded_eliminant_of_invariant_family (exists_field_extension_of_integral dep T)) 0 ((exists_field_extension_of_integral dep T).card * P.A - θ * P.N) ⊔ X.Pol_101 P
  | .c ω γ => X.M P ⊓ X.Y 0 0 (fun β => ω β.1.1) (γ * P.N) ⊔ X.Pol_101 P
def ThresholdEliminationBounds.lifted_constraint_subspace {X : TranslatedThresholdFamily p Ω (transform_germ_unique dep) κ} {P : HomogeneousEliminationData} {η : ℝ} {e : (ι → ℤ) → Pol_101 (preserves_product_and_polynomial p) dep}
    (Z : ThresholdEliminationBounds X P η e) : SevenIndexConstraint ι (ι → ℤ) → Z.N.Sub Unit
  | .t z T θ => (Z.G.fg_adjoin_and_is_transcendence_basis {t | ∑ β ∈ exists_field_extension_of_integral dep T, (relation_multiplicity_div_pow p t β - P.Δ + 6) ≤ θ * P.N}).transform_submodule (Z.ϱ (e z)) ⊔
      Z.L.lift (X.Pol_101 P)
  | .c ω γ => Z.L.lift (thr_101 X P (.c ω γ))
def BoundedAdjointLattice : SevenIndexConstraint ι (ι → ℤ) → Prop
  | .t _ T _ => T.Nonempty
  | .c ω _ => ∀ l, ω l ≤ 1
def indexed_presentation_estimate (e : ℝ) : SevenIndexConstraint ι (ι → ℤ) → SevenIndexConstraint ι (ι → ℤ)
  | .t z T θ => .t z T (θ + e)
  | .c ω γ => .c ω (γ - e)
def weighted_lattice_constraint (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) (N N' : ℝ) :
    BoundedLatticePairs (SevenIndexConstraint ι (ι → ℤ)) → Submodule (preserves_product_and_polynomial p) (Pol_101 (preserves_product_and_polynomial p) dep)
  | .atom (.t z T θ) => weight_filtration_submodule dep (preserves_product_and_polynomial p) (integer_witt_lift p (preserves_product_and_polynomial p) z) (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero T) (θ * N) ⊓ weight_filtration p dep (preserves_product_and_polynomial p) 1 N'
  | .atom (.c ω γ) => weight_filtration p dep (preserves_product_and_polynomial p) (fun l => (ω l : ℝ)) (γ * N) ⊓ weight_filtration p dep (preserves_product_and_polynomial p) 1 N'
  | .sup x y => weighted_lattice_constraint p dep N N' x ⊓ weighted_lattice_constraint p dep N N' y
  | .inf x y => weighted_lattice_constraint p dep N N' x ⊔ weighted_lattice_constraint p dep N N' y
end PrimeFamilyCompatibility

def idempotent_glue_mul (b n : ℕ) (a e σ : ℝ) : HomogeneousEliminationData :=
  ⟨n * a * σ, e / (2 * b) / (n * a) * σ, e / (2 * b) * (e / (2 * b) / (n * a) * σ), σ ^ 2, e / (2 * b), 1, (a - 1) * σ⟩
def weighted_depth_bound {ι : Type} [Fintype ι] (dep : ι → ℕ) (n : ℕ) (a e : ℝ) : ℝ :=
  (∏ β : RelationTerm dep, Real.exp (-(n * a) ^ 2 / (2 * (β.1.2 + 1))) *
    ((e / (2 * Fintype.card (RelationTerm dep))) ^ 2 / (n * a)) ^ 2 / (8 * (β.1.2 + 1))) / 2

structure CommonModulusApproximation_1 (b n : ℕ) (a e σ : ℝ) : Prop where
  blocks : 1 ≤ b
  order : 1 ≤ n
  field_tower_derivation_property_of_uniformity : 0 < e ∧ e ≤ 1 / 4
  tail : 3 ≤ a ∧ 6 * (b : ℝ) ≤ Real.exp ((a - 1) ^ 2 / 4)
  fil_101 : 320 * (b : ℝ) ^ 3 * n * a / e ^ 2 ≤ σ

structure PrimeDepthApproximation (p : ℕ) [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (n : ℕ)
    (a e σ : ℝ) where
  depth : ∀ l, 0 < dep l ∧ dep l ≤ n
  sizes : CommonModulusApproximation_1 (Fintype.card (RelationTerm dep)) n a e σ
  prime : σ ^ 3 ≤ p
  Ω : Fin_101.{0} (preserves_product_and_polynomial p)
  X : CompatibleThresholdExtension p Ω (transform_germ_unique dep) (σ ^ 2)
  E : (ι → ℤ) → Pol_101 (preserves_product_and_polynomial p) dep
  dist : ∃ π, PolynomialQuotientPresentation p dep (preserves_product_and_polynomial p) π E
  Z : ThresholdEliminationBounds X.toTranslatedThresholdFamily (idempotent_glue_mul (Fintype.card (RelationTerm dep)) n a e σ) (1 / (4 * σ)) E

def prime_depth_elimination_condition (Q : ∀ (p : ℕ) [Fact p.Prime] (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (n : ℕ)
    (a e σ : ℝ), PrimeDepthApproximation p dep n a e σ → ℝ → HomogeneousEliminationData → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (n : ℕ) (a e σ : ℝ)
    (S : PrimeDepthApproximation p dep n a e σ), Q p ι dep n a e σ S (Fintype.card (RelationTerm dep)) (idempotent_glue_mul (Fintype.card (RelationTerm dep)) n a e σ)

end w_arith.PrimeSumEstimates
