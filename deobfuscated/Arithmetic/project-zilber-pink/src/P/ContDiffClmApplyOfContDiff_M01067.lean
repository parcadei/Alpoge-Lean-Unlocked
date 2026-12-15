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

theorem binary_relation_term_sup (G G' : WeightedIrreducibilityBounds p m) : binary_relation_term_1 (G ⊔ G') = binary_relation_term_1 G ⊔ binary_relation_term_1 G' := by
  simp only [binary_relation_term_1, Submodule.map_sup, sup_sup_sup_comm]

private theorem polynomial_lift_mem_weighted_bounds {r : ℕ → ℕ} {S : Set ℕ} (h : ∀ l, r l ∈ S) (y : weighted_polynomial_submodule_of_lattice_pairs p m) :
    exists_polynomial_lift_with_support p m r y ∈ weighted_bounds_of_set p m S :=
  mem_supported_iff.2 fun _ hl => Finsupp.mapDomain_of_notMem_range _ _ fun ⟨k, hk⟩ => hl (hk ▸ h k)

def weighted_linear_operator (y : weighted_polynomial_submodule_of_lattice_pairs p m) : weighted_polynomial_submodule_of_lattice_pairs p m →ₗ[ZMod (p ^ (m + 1))] weighted_polynomial_submodule_of_lattice_pairs p m :=
  (Finsupp.lapply 0).smulRight (exists_polynomial_lift_with_support p m (2 * · + 1) y) +
    (Finsupp.lapply 1).smulRight (exists_polynomial_lift_with_support p m (2 * ·) y)

theorem polynomial_lift_even_odd (y v : weighted_polynomial_submodule_of_lattice_pairs p m) :
    weighted_linear_operator y v = v 0 • exists_polynomial_lift_with_support p m (2 * · + 1) y + v 1 • exists_polynomial_lift_with_support p m (2 * ·) y := rfl

theorem weighted_operator_relation_eq (y : weighted_polynomial_submodule_of_lattice_pairs p m) : (normalized_coordinate_ratio 0 0 1 (-1)).map (weighted_linear_operator y) = binary_relation_term_1 (map_aeval_eq_zero_of_ker_le y) := by
  simp only [normalized_coordinate_ratio, binary_relation_term_1, Submodule.map_sup, Submodule.map_span, Set.image_singleton]
  congr 3 <;> simp [polynomial_lift_even_odd, Finsupp.single_apply, sub_eq_add_neg]

theorem weighted_operator_parity_expression (y : weighted_polynomial_submodule_of_lattice_pairs p m) :
    MonodromySubspaceConditions (weighted_linear_operator y) (Finsupp.single (0 : ℕ) (1 : ℤ)) fun l => (l % 2 : ℕ) := by
  rintro (_ | _ | l) <;> simp [polynomial_lift_even_odd, Finsupp.single_apply] <;>
    exact polynomial_lift_mem_weighted_bounds (fun _ => by simp <;> omega) _

variable [Fact p.Prime] {Ω : Fin_101.{0} (padic_matrix_set_transform p)} {κ : ℝ} {X : EquivariantPrimeFamily m Ω κ}

namespace EquivariantPrimeFamily.SubmoduleExpr

theorem binary_relation_expr_of_fg {G : WeightedIrreducibilityBounds p m} (hG : G.FG) : X.SubmoduleExpr (fun l => (l % 2 : ℕ)) (binary_relation_term_1 G) := by
  induction G, hG using Submodule.fg_induction with
  | singleton y =>
    have := (SubmoduleExpr.submodule_expr_of_weighted_support (B := normalized_coordinate_ratio 0 0 1 (-1))
      ((Submodule.fg_span_singleton _).sup (Submodule.fg_span_singleton _))
      (X.normalized_ratio_weighted_support (Nat.zero_le m) zero_ne_one isUnit_one.neg)).map (weighted_operator_parity_expression y)
    rwa [weighted_operator_relation_eq] at this
  | sup _ _ _ _ h h' => rw [binary_relation_term_sup]; exact h.ana_100 h'

theorem binary_relation_expr_half_index {w : ℕ → ℤ} {G : WeightedIrreducibilityBounds p m} (h : X.SubmoduleExpr w G) :
    X.SubmoduleExpr (fun l => w (l / 2)) (binary_relation_term_1 G) := by
  unfold binary_relation_term_1
  have g : ∀ r : ℕ → ℕ, (∀ l, r l / 2 = l) → MonodromySubspaceConditions (exists_polynomial_lift_with_support p m r) w fun l => w (l / 2) :=
    fun r hr => monodromy_subspace_of_lift fun l => congrArg w (hr l)
  exact (h.map ((g _ fun _ => by omega).fg_adjoin_and_is_transcendence_basis (g _ fun _ => by omega))).ana_100
    (h.map ((g _ fun _ => by omega).smul _))

theorem con_101 {G : WeightedIrreducibilityBounds p m} (h : X.SubmoduleExpr Nat.cast G) :
    X.SubmoduleExpr Nat.cast
      (G.map (exists_polynomial_lift_with_support p m (· + 1) - LinearMap.id) ⊔
        G.map ((p : ZMod (p ^ (m + 1))) • LinearMap.id)) := by
  have := ((binary_relation_expr_of_fg (X := X) h.1).add (binary_relation_expr_half_index h)).map
    (monodromy_subspace_of_lift (w' := Nat.cast) (r := fun l => l / 2 + l % 2) fun _ => by
      simp only [Pi.add_apply]; omega)
  have e : exists_polynomial_lift_with_support p m (fun l => l / 2 + l % 2) ∘ₗ exists_polynomial_lift_with_support p m (2 * ·) = LinearMap.id :=
    polynomial_lift_comp_inverse fun l => by omega
  have e' : exists_polynomial_lift_with_support p m (fun l => l / 2 + l % 2) ∘ₗ exists_polynomial_lift_with_support p m (2 * · + 1) = exists_polynomial_lift_with_support p m (· + 1) := by
    rw [polynomial_lift_comp]; congr 1; funext l; simp only [Function.comp_apply]; omega
  rwa [binary_relation_term_1, Submodule.map_sup, ← Submodule.map_comp, ← Submodule.map_comp, LinearMap.comp_sub,
    LinearMap.comp_smul, e, e'] at this
end EquivariantPrimeFamily.SubmoduleExpr
end Ari_102.Pri_101
