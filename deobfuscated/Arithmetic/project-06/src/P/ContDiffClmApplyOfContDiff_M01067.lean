module

public import P.FgAdjoinAndIsTranscendenceBasis_M36623
public import P.RecursiveWeightBoundZero_M39982

@[expose] public section

open Filter Finsupp
noncomputable section
namespace Ari_102.Pri_101
open MetricCone Ari_102.PrimeLocalAnalysis
variable {p m : ℕ}

def binary_relation_term_1 (G : WeightedIrreducibilityBounds p m) : WeightedIrreducibilityBounds p m :=
  G.map (exists_polynomial_lift_with_support p m (2 * · + 1) - exists_polynomial_lift_with_support p m (2 * ·)) ⊔ G.map ((p : ZMod (p ^ (m + 1))) • exists_polynomial_lift_with_support p m (2 * ·))

theorem binary_relation_bot : binary_relation_term_1 (⊥ : WeightedIrreducibilityBounds p m) = ⊥ := by simp [binary_relation_term_1]

theorem binary_relation_term_sup (G G' : WeightedIrreducibilityBounds p m) : binary_relation_term_1 (G ⊔ G') = binary_relation_term_1 G ⊔ binary_relation_term_1 G' := by
  simp only [binary_relation_term_1, Submodule.map_sup]
  exact sup_sup_sup_comm _ _ _ _

def weighted_linear_operator (y : weighted_polynomial_submodule_of_lattice_pairs p m) : weighted_polynomial_submodule_of_lattice_pairs p m →ₗ[ZMod (p ^ (m + 1))] weighted_polynomial_submodule_of_lattice_pairs p m :=
  (Finsupp.lapply 0).smulRight (exists_polynomial_lift_with_support p m (2 * · + 1) y) + (Finsupp.lapply 1).smulRight (exists_polynomial_lift_with_support p m (2 * ·) y)

theorem polynomial_lift_even_odd (y v : weighted_polynomial_submodule_of_lattice_pairs p m) : weighted_linear_operator y v = v 0 • exists_polynomial_lift_with_support p m (2 * · + 1) y + v 1 • exists_polynomial_lift_with_support p m (2 * ·) y := rfl

theorem weighted_operator_relation_eq (y : weighted_polynomial_submodule_of_lattice_pairs p m) : (normalized_coordinate_ratio 0 0 1 (-1)).map (weighted_linear_operator y) = binary_relation_term_1 (map_aeval_eq_zero_of_ker_le y) := by
  simp only [normalized_coordinate_ratio, binary_relation_term_1, Submodule.map_sup, Submodule.map_span, Set.image_singleton]
  congr 3
  · simp [polynomial_lift_even_odd, sub_eq_add_neg]
  · simp [polynomial_lift_even_odd, Nat.cast_smul_eq_nsmul]

theorem weighted_operator_parity_expression (y : weighted_polynomial_submodule_of_lattice_pairs p m) : MonodromySubspaceConditions (weighted_linear_operator y) (Finsupp.single (0 : ℕ) (1 : ℤ)) fun l => (l % 2 : ℕ) := by
  intro l
  rcases l with _ | _ | l
  · simpa [polynomial_lift_even_odd] using
      map_le_weighted_bounds (le_weighted_bounds_univ ⊤) (fun l _ => show ((2 * l + 1 : ℕ) : ℤ) % 2 = 1 by omega) ⟨y, trivial, rfl⟩
  · simpa [polynomial_lift_even_odd] using
      map_le_weighted_bounds (le_weighted_bounds_univ ⊤) (fun l _ => show (2 : ℤ) ∣ (2 * l : ℕ) by omega) ⟨y, trivial, rfl⟩
  · simp [polynomial_lift_even_odd]

variable [Fact p.Prime] {Ω : Fin_101.{0} (padic_matrix_set_transform p)} {κ : ℝ} {X : EquivariantPrimeFamily m Ω κ}

namespace EquivariantPrimeFamily.SubmoduleExpr

theorem binary_relation_expr_of_fg {G : WeightedIrreducibilityBounds p m} (hG : G.FG) : X.SubmoduleExpr (fun l => (l % 2 : ℕ)) (binary_relation_term_1 G) := by
  have base : X.SubmoduleExpr (Finsupp.single (0 : ℕ) (1 : ℤ)) (normalized_coordinate_ratio 0 0 1 (-1)) :=
    submodule_expr_of_weighted_support ((Submodule.fg_span_singleton _).sup (Submodule.fg_span_singleton _))
      (X.normalized_ratio_weighted_support (Nat.zero_le m) zero_ne_one isUnit_one.neg)
  obtain ⟨s, rfl⟩ := hG
  induction s using Finset.induction_on with
  | empty => simpa [binary_relation_bot] using box_parametrization_bot
  | insert y s _ ih =>
    rw [Finset.coe_insert, Submodule.span_insert, binary_relation_term_sup]
    exact (weighted_operator_relation_eq y ▸ base.map (weighted_operator_parity_expression y)).ana_100 ih

theorem binary_relation_expr_half_index {w : ℕ → ℤ} {G : WeightedIrreducibilityBounds p m} (h : X.SubmoduleExpr w G) : X.SubmoduleExpr (fun l => w (l / 2)) (binary_relation_term_1 G) := by
  have g₀ : MonodromySubspaceConditions (exists_polynomial_lift_with_support p m (2 * ·)) w fun l => w (l / 2) := monodromy_subspace_of_lift fun l => congrArg w (by omega)
  have g₁ : MonodromySubspaceConditions (exists_polynomial_lift_with_support p m (2 * · + 1)) w fun l => w (l / 2) := monodromy_subspace_of_lift fun l => congrArg w (by omega)
  exact (h.map (g₁.fg_adjoin_and_is_transcendence_basis g₀)).ana_100 (h.map (g₀.smul _))

theorem con_101 {G : WeightedIrreducibilityBounds p m} (h : X.SubmoduleExpr Nat.cast G) :
    X.SubmoduleExpr Nat.cast (G.map (exists_polynomial_lift_with_support p m (· + 1) - LinearMap.id) ⊔ G.map ((p : ZMod (p ^ (m + 1))) • LinearMap.id)) := by
  have key := (h.binary_relation_expr_half_index.add (binary_relation_expr_of_fg h.1)).map (w' := Nat.cast)
    (monodromy_subspace_of_lift (r := fun l => l / 2 + l % 2) fun l => by simp)
  have e₀ : exists_polynomial_lift_with_support p m (fun l => l / 2 + l % 2) ∘ₗ exists_polynomial_lift_with_support p m (2 * ·) = LinearMap.id := polynomial_lift_comp_inverse fun l => by omega
  have e₁ : exists_polynomial_lift_with_support p m (fun l => l / 2 + l % 2) ∘ₗ exists_polynomial_lift_with_support p m (2 * · + 1) = exists_polynomial_lift_with_support p m (· + 1) := by
    rw [polynomial_lift_comp]
    exact congrArg _ (funext fun l => show (2 * l + 1) / 2 + (2 * l + 1) % 2 = l + 1 by omega)
  rwa [binary_relation_term_1, Submodule.map_sup, ← Submodule.map_comp, ← Submodule.map_comp, LinearMap.comp_sub,
    LinearMap.comp_smul, e₀, e₁] at key
end EquivariantPrimeFamily.SubmoduleExpr
end Ari_102.Pri_101
