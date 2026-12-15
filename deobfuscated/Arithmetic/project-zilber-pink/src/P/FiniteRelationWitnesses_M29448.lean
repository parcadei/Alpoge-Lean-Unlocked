module

public import P.PolynomialAtlasHypotheses_M31764
public import P.LocalSqErrorCutoffEstimate_M62496
import P.AevalMapSubring_M19582

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.Pri_101.prime_power_bound_condition
open Fin_101 int_102

variable {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)

abbrev transform_germ_unique : PolynomialElimination_2.RelationTerm dep → ℕ := fun β => β.1.2
variable {dep}
def exists_field_extension_of_integral (dep : ι → ℕ) (T : Finset ι) : Finset (PolynomialElimination_2.RelationTerm dep) :=
  Finset.univ.filter fun β => β.1.1 ∈ T
def FiniteRelationWitnesses (p : ℕ) (dep : ι → ℕ) (N : ℝ) : Type :=
  {a : PolynomialElimination_2.Mat_100 dep // PolynomialElimination_2.weighted_span_value p 1 a < N}
theorem finite_relation_witnesses (p : ℕ) [Fact p.Prime] (N : ℝ) : Finite (FiniteRelationWitnesses p dep N) :=
  Set.Finite.to_subtype (s := {a | PolynomialElimination_2.weighted_span_value p 1 a < N})
    ((PolynomialElimination_2.finite_weight_le
      (w := fun β : PolynomialElimination_2.RelationTerm dep => 1 / (p : ℝ) ^ β.1.2)
      (fun _ => one_div_pos.2 (pow_pos (Nat.cast_pos.2 (Nat.Prime.pos Fact.out)) _)) N).subset
      (Set.setOf_subset_setOf.2 fun _ => le_of_lt))
instance (p : ℕ) [Fact p.Prime] (N : ℝ) : Fintype (FiniteRelationWitnesses p dep N) :=
  @Fintype.ofFinite _ (finite_relation_witnesses p N)

structure PolynomialProjectionFamily (p : ℕ) [Fact p.Prime] {A : Type} [Ring A] [Algebra (preserves_product_and_polynomial p) A]
    (T : PolynomialElimination_2.Mat_100 (PolynomialElimination_2.relation_term_degree dep) →₀ A) (D : ℕ)
    (N : ℝ) where
  π : ∀ N : ℝ, PolynomialElimination_2.Pol_101 (preserves_product_and_polynomial p) dep →ₗ[preserves_product_and_polynomial p] PolynomialElimination_2.height_parameter_space p dep (preserves_product_and_polynomial p) N
  e : (ι → ℤ) → PolynomialElimination_2.Pol_101 (preserves_product_and_polynomial p) dep
  ϱ : PolynomialElimination_2.Pol_101 (preserves_product_and_polynomial p) dep →ₐ[preserves_product_and_polynomial p] A
  μ : PolynomialElimination_2.Pol_101 (preserves_product_and_polynomial p) dep →ₐ[preserves_product_and_polynomial p] A
  dist : PolynomialElimination_2.PolynomialQuotientPresentation p dep (preserves_product_and_polynomial p) π e
  lift : PolynomialElimination_2.Lift p (preserves_product_and_polynomial p) D T e ϱ fun β => μ (MvPolynomial.X β)
  bas : Module.Basis (FiniteRelationWitnesses p dep N) (preserves_product_and_polynomial p) (PolynomialElimination_2.height_parameter_space p dep (preserves_product_and_polynomial p) N)
  eq_of_ad_eq_on_basis : ∀ a, bas a = π N (MvPolynomial.monomial a.1 1)

structure LocalMatrixApproximation (dep : ι → ℕ) where
  p : ℕ
  [hp : Fact p.Prime]
  Ω : Fin_101.{0} (preserves_product_and_polynomial p)
  κ : ℝ
  X : TranslatedThresholdFamily p Ω (transform_germ_unique dep) κ
  P : HomogeneousEliminationData
  ok : P.AffineRelationSystem (transform_germ_unique dep) κ
  exists_continuous_polynomial_divided_difference : ℕ
  m : dist_le_of_observable_family_close X P exists_continuous_polynomial_divided_difference
  cut : P.R + P.Δ + 3 ≤ p
  h : PolynomialProjectionFamily p (dep := dep) m.a.T exists_continuous_polynomial_divided_difference P.N
attribute [instance] LocalMatrixApproximation.hp

namespace LocalMatrixApproximation
variable (S : LocalMatrixApproximation dep)
def polynomial_measure_constant_2 : ℝ := ∏ β : PolynomialElimination_2.RelationTerm dep, (S.p : ℝ) ^ β.1.2
def bounded_range_condition : ℕ := ⌈S.P.N⌉₊
def exists_uniform_bound_of_small_sq_integral (t : PolynomialElimination_2.RelationTerm dep → ℕ) : Set (PolynomialElimination_2.RelationTerm dep → ℕ) :=
  {d | ∀ β, d β / S.p ^ S.exists_continuous_polynomial_divided_difference = t β}
def one_le_valuation_of_integral_ratios (t : PolynomialElimination_2.RelationTerm dep → ℕ) : S.m.N.Sub Unit := S.m.a.G.fg_adjoin_and_is_transcendence_basis (S.exists_uniform_bound_of_small_sq_integral t)
def TranslatedFrame (s : PolynomialElimination_2.RelationTerm dep → ℕ) (f : S.m.N.toint_102.admissible_endomorphisms) : Prop :=
  ∀ d, f * S.m.a.G.π d = S.m.a.G.π (d + S.p ^ S.exists_continuous_polynomial_divided_difference • s) * f
def ScaleDominates (β : PolynomialElimination_2.RelationTerm dep) : S.m.N.toint_102.admissible_endomorphisms := S.h.μ (MvPolynomial.X β) ^ S.p ^ β.1.2
def local_bound_matrix_image : S.m.N.Sub Unit := Sub.transform_submodule_2 (S.h.μ (∏ β, MvPolynomial.X β ^ (S.p ^ β.1.2 * S.bounded_range_condition))) ⊥
structure GeneralPosition_1 (t : PolynomialElimination_2.RelationTerm dep → ℕ) (C : ℝ) : Prop where
  low : ∀ β, 2 * S.P.Δ ≤ t β / (S.p : ℝ) ^ β.1.2
  high : ∀ β, t β / (S.p : ℝ) ^ β.1.2 < 3 * S.P.Δ
  mass : |S.polynomial_measure_constant_2 * eta_100 (S.one_le_valuation_of_integral_ratios t) - S.P.r| ≤ C * S.P.ε * S.P.r
  ker : S.polynomial_measure_constant_2 * eta_100 (S.one_le_valuation_of_integral_ratios t ⊓ S.local_bound_matrix_image) ≤ C * S.P.ε * S.P.r
def relation_witness_row : Matrix Unit (FiniteRelationWitnesses S.p dep S.P.N) S.m.N.toint_102.admissible_endomorphisms :=
  fun _ a => S.h.ϱ (MvPolynomial.monomial a.1 1)
def exists_compact_nonvanishing_control_1 (t : PolynomialElimination_2.RelationTerm dep → ℕ) (Z : S.Ω.Sub Unit) : S.m.N.Sub (FiniteRelationWitnesses S.p dep S.P.N) :=
  (S.one_le_valuation_of_integral_ratios t).pow _ ⊓ Sub.transform_submodule_1 S.relation_witness_row (S.m.lift Z)
def subobject_of_weighted_submodule (t : PolynomialElimination_2.RelationTerm dep → ℕ)
    (b : Submodule (preserves_product_and_polynomial S.p) (PolynomialElimination_2.height_parameter_space S.p dep (preserves_product_and_polynomial S.p) S.P.N)) :
    S.m.N.Sub (FiniteRelationWitnesses S.p dep S.P.N) :=
  sum_bilinear_columns_mul_transpose (b.map S.h.bas.equivFun.toLinearMap) (S.one_le_valuation_of_integral_ratios t)
def weighted_threshold_event (z : ι → ℤ) (T : Finset ι) (θ : ℝ) : S.Ω.Sub Unit :=
  S.X.M S.P ⊓ S.X.Y (fun β => z β.1.1) (exists_bounded_eliminant_of_invariant_family (exists_field_extension_of_integral dep T)) 0 ((exists_field_extension_of_integral dep T).card * S.P.A - θ) ⊔
    S.X.Pol_101 S.P
def weighted_elimination_submodule (z : ι → ℤ) (T : Finset ι) (θ : ℝ) :
    Submodule (preserves_product_and_polynomial S.p) (PolynomialElimination_2.height_parameter_space S.p dep (preserves_product_and_polynomial S.p) S.P.N) :=
  PolynomialElimination_2.exists_bounded_integral_polynomial S.p dep (preserves_product_and_polynomial S.p) S.P.N
    (PolynomialElimination_2.weight_filtration_submodule dep (preserves_product_and_polynomial S.p) (PolynomialElimination_2.integer_witt_lift S.p (preserves_product_and_polynomial S.p) z)
      (PolynomialElimination_2.coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero T) θ)
def weighted_threshold_subspace (ω : ι → ℝ≥0) (γ : ℝ) : S.Ω.Sub Unit :=
  S.X.M S.P ⊓ S.X.Y 0 0 (fun β => ω β.1.1) γ ⊔ S.X.Pol_101 S.P
def weighted_height_submodule (ω : ι → ℝ≥0) (γ : ℝ) :
    Submodule (preserves_product_and_polynomial S.p) (PolynomialElimination_2.height_parameter_space S.p dep (preserves_product_and_polynomial S.p) S.P.N) :=
  PolynomialElimination_2.exists_bounded_integral_polynomial S.p dep (preserves_product_and_polynomial S.p) S.P.N
    (PolynomialElimination_2.weight_filtration S.p dep (preserves_product_and_polynomial S.p) (fun l => ω l) γ)
end LocalMatrixApproximation

def AbelianUniformization (dep : ι → ℕ) (Q : LocalMatrixApproximation dep → ℝ → Prop) : Prop :=
  ∃ C ε₀ : ℝ, 0 ≤ C ∧ 0 < ε₀ ∧ ∀ S : LocalMatrixApproximation dep, S.P.ε ≤ ε₀ → Q S C

end Ari_102.Pri_101.prime_power_bound_condition
