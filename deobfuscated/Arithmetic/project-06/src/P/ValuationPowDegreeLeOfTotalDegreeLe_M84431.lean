module
public import Mathlib

@[expose] public section

open Module IntermediateField
open scoped WithZero NNReal
noncomputable section
namespace has_bounded_polynomial_representation.V

section
variable (k F : Type) [Field k] [Field F] [Algebra k F]

class Mie_100 : Prop where
  ex : ∃ t : F, Transcendental k t ∧ FiniteDimensional k⟮t⟯ F

def PadicComplexValuation := {v : Valuation F ℤᵐ⁰ //
  Function.Surjective v ∧ ∀ a : k, a ≠ 0 → v (algebraMap k F a) = 1}

abbrev Isr_100 := PadicComplexValuation k F →₀ ℤ

variable {k F}

def PadicComplexValuation.valuation_pow_degree_le_of_total_degree_le (P : PadicComplexValuation k F) (f : F) : ℤ := -WithZero.log (P.1 f)

abbrev field_range_le_of_ratios_generate (P : PadicComplexValuation k F) : Isr_100 k F := Finsupp.single P 1

open Classical in
def PadicComplexValuation.ev (P : PadicComplexValuation k F) (f : F) : k :=
  if h : ∃ a : k, P.1 (f - algebraMap k F a) < 1 then h.choose else 0

def PadicComplexValuation.u (P : PadicComplexValuation k F) : F := (P.2.1 (WithZero.exp (-1))).choose

variable (k) in
open Classical in
def exists_monic_division_degree_bound (f : F) : Isr_100 k F :=
  if h : (Function.support fun P : PadicComplexValuation k F => P.valuation_pow_degree_le_of_total_degree_le f).Finite then
    Finsupp.ofSupportFinite _ h else 0

variable (k F) in
def relative_derivation_submodule : Submodule ℤ (Isr_100 k F) := .span ℤ (Set.range (exists_monic_division_degree_bound k : F → Isr_100 k F))

def period_map_absolute_value_bound (D : Isr_100 k F) : Submodule k (PadicComplexValuation k F → F) where
  carrier := {α | ∀ P, P.1 (α P) ≤ WithZero.exp (D P)}
  add_mem' ha hb P := Valuation.map_add_le _ (ha P) (hb P)
  zero_mem' P := by simp
  smul_mem' c α ha P := by
    rcases eq_or_ne c 0 with rfl | hc
    · simp
    · simpa [Algebra.smul_def, P.2.2 c hc] using ha P

def galois_double_theta_translate (D : Isr_100 k F) : Submodule k F := (period_map_absolute_value_bound D).comap (LinearMap.pi fun _ => LinearMap.id)

def lie_residual_commutes (D : Isr_100 k F) : ℕ := finrank k (galois_double_theta_translate D)

variable (k F) in
def Genus_1 (g : ℕ) : Prop := ∃ N : ℤ, ∀ D : Isr_100 k F, N ≤ D.degree → (lie_residual_commutes D : ℤ) + g = D.degree + 1

variable (k F) in
open Classical in
def prime_matrix_condition_of_siegel_geometry : ℕ := if h : ∃ g, Genus_1 k F g then h.choose else 0

structure DerivationAnnihilator (ω : (PadicComplexValuation k F → F) →ₗ[k] k) (W : Isr_100 k F) : Prop where
  const : ∀ f : F, ω (fun _ => f) = 0
  kill : ∀ D : Isr_100 k F, (∀ α ∈ period_map_absolute_value_bound D, ω α = 0) ↔ D ≤ W

def LevelIndexedCoordinateFamily (W : Isr_100 k F) : Prop :=
  ∀ D : Isr_100 k F, (lie_residual_commutes D : ℤ) + prime_matrix_condition_of_siegel_geometry k F = D.degree + 1 + lie_residual_commutes (W - D)

def frame_valuation_condition_1 (d : Derivation k F F) (W : Isr_100 k F) : Prop := ∀ P : PadicComplexValuation k F, W P = -P.valuation_pow_degree_le_of_total_degree_le (d P.u)

end

@[ext] structure DifferentialLieComparison (k F k' E : Type) [Field k] [Field F] [Algebra k F] [Field k'] [Field E]
    [Algebra k' E] where
  φ : F →+* E
  σ : k ≃+* k'
  comm : ∀ a, φ (algebraMap k F a) = algebraMap k' E (σ a)

section
variable {k F k' E k'' G : Type} [Field k] [Field F] [Algebra k F] [Field k'] [Field E] [Algebra k' E]
  [Field k''] [Field G] [Algebra k'' G]

def DifferentialLieComparison.comp (n : DifferentialLieComparison k' E k'' G) (m : DifferentialLieComparison k F k' E) : DifferentialLieComparison k F k'' G :=
  ⟨n.φ.comp m.φ, m.σ.trans n.σ, fun a => by simp [m.comm, n.comm]⟩

instance : Monoid (DifferentialLieComparison k F k F) where
  mul := DifferentialLieComparison.comp
  one := ⟨RingHom.id F, RingEquiv.refl k, fun _ => rfl⟩
  mul_assoc _ _ _ := rfl
  one_mul _ := rfl
  mul_one _ := rfl

def DifferentialLieComparison.polynomial_expression_bound_map_of_monomials {E : Type} [Field E] [Algebra k E] (φ : F →ₐ[k] E) : DifferentialLieComparison k F k E :=
  ⟨φ, RingEquiv.refl k, φ.commutes⟩

def DifferentialLieComparison.finrank_adjoin_le_card_of_galois_labels (m : DifferentialLieComparison k F k' E) : ℕ := finrank m.φ.fieldRange E

def DifferentialLieComparison.Over (m : DifferentialLieComparison k F k' E) (Q : PadicComplexValuation k' E) (P : PadicComplexValuation k F) : Prop :=
  ∀ f, Q.1 (m.φ f) ≤ 1 ↔ P.1 f ≤ 1

def DifferentialLieComparison.exists_residue_specialization [Nonempty (PadicComplexValuation k F)] (m : DifferentialLieComparison k F k' E) (Q : PadicComplexValuation k' E) : PadicComplexValuation k F :=
  Classical.epsilon (m.Over Q)

def DifferentialLieComparison.e [Nonempty (PadicComplexValuation k F)] (m : DifferentialLieComparison k F k' E) (Q : PadicComplexValuation k' E) : ℤ := Q.valuation_pow_degree_le_of_total_degree_le (m.φ (m.exists_residue_specialization Q).u)

def DifferentialLieComparison.IsIntegralPlanePresentation [Nonempty (PadicComplexValuation k F)] (m : DifferentialLieComparison k F k' E) : Prop := ∀ Q, m.e Q = 1

def DifferentialLieComparison.push [Nonempty (PadicComplexValuation k F)] (m : DifferentialLieComparison k F k' E) : Isr_100 k' E →ₗ[ℤ] Isr_100 k F :=
  Finsupp.lmapDomain ℤ ℤ m.exists_residue_specialization

def DifferentialLieComparison.pull [Nonempty (PadicComplexValuation k F)] (m : DifferentialLieComparison k F k' E) : Isr_100 k F →ₗ[ℤ] Isr_100 k' E :=
  Finsupp.linearCombination ℤ fun P => ∑ᶠ (Q) (_ : m.exists_residue_specialization Q = P), m.e Q • field_range_le_of_ratios_generate Q

def DifferentialLieComparison.sum_sq_norm_inner_matrix_mul_vec_eq (m : DifferentialLieComparison k F k' E) (f : E) : F :=
  letI := m.φ.toAlgebra
  Algebra.norm F f

end

end has_bounded_polynomial_representation.V

end
