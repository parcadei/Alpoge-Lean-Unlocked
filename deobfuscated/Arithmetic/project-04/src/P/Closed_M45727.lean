import Mathlib

set_option autoImplicit false
noncomputable section
namespace DynamicalSetting_1
open MvPolynomial Filter Topology

section differential_membership_iff
variable {k : Type} [Field k] {ι : Type}

def Closed_1 (U Z : Set (ι → k)) : Prop := ∃ T : Set (MvPolynomial ι k), Z = {x ∈ U | ∀ A ∈ T, eval x A = 0}
def Irred_1 (U Z : Set (ι → k)) : Prop :=
  Closed_1 U Z ∧ Z.Nonempty ∧ ∀ A B : MvPolynomial ι k, (∀ x ∈ Z, eval x (A * B) = 0) →
    (∀ x ∈ Z, eval x A = 0) ∨ ∀ x ∈ Z, eval x B = 0
def point_set_relation (P Z : Set (ι → k)) : Prop :=
  ∀ A : MvPolynomial ι k, (∀ x ∈ P ∩ Z, eval x A = 0) → ∀ x ∈ Z, eval x A = 0
def dim (Z : Set (ι → k)) : ℕ :=
  sSup {n | ∃ c : Fin n → ι, ∀ A : MvPolynomial (Fin n) k, (∀ x ∈ Z, eval (x ∘ c) A = 0) → A = 0}
end differential_membership_iff

structure ProjectiveEndomorphismData (k : Type) [Field k] (N d : ℕ) where
  F : Fin (N + 1) → MvPolynomial (Fin (N + 1)) k
  homogeneous : ∀ i, (F i).IsHomogeneous d
  common_zero_eq_zero : ∀ y : Fin (N + 1) → k, (∀ i, eval y (F i) = 0) → y = 0

section dyn
variable {k : Type} [Field k] {N M d e : ℕ}

def ProjectiveEndomorphismData.cont_diff_at_complex_linear_apply (f : ProjectiveEndomorphismData k N d) (x : Fin (N + 1) → k) : Fin (N + 1) → k := fun i => eval x (f.F i)
def ProperIntegralVariety (Y : Set (Fin (N + 1) → k)) : Prop := Irred_1 {x | x ≠ 0} Y ∧ ∀ x ∈ Y, ∀ c : k, c ≠ 0 → c • x ∈ Y
def ProjectiveEndomorphismData.card_le_degree_pow (f : ProjectiveEndomorphismData k N d) : Set (Fin (N + 1) → k) :=
  {x | ∃ a b : ℕ, a < b ∧ ∃ c : k, f.cont_diff_at_complex_linear_apply^[b] x = c • f.cont_diff_at_complex_linear_apply^[a] x}
def encard_bounded_polynomial_pairs_le (k : Type) [Field k] (N M : ℕ) : Set (Fin (N + 1) ⊕ Fin (M + 1) → k) :=
  {p | p ∘ Sum.inl ≠ 0 ∧ p ∘ Sum.inr ≠ 0}
def irreducible_bicone_condition (Γ : Set (Fin (N + 1) ⊕ Fin (M + 1) → k)) : Prop :=
  Irred_1 (encard_bounded_polynomial_pairs_le k N M) Γ ∧ ∀ p ∈ Γ, ∀ a b : k, a ≠ 0 → b ≠ 0 → Sum.elim (a • (p ∘ Sum.inl)) (b • (p ∘ Sum.inr)) ∈ Γ
end dyn

structure Homogeneous_1 {M D : ℕ} (θ : ProjectiveEndomorphismData ℂ M D) (B : Set (Fin (M + 1) → ℂ)) where
  g : ℕ
  t : ℕ
  basis : Module.Basis (Fin (2 * g)) ℝ (Fin g → ℂ)
  ϑ : Fin (M + 1) → (Fin g → ℂ) → ℂ
  χ : Fin (M + 1) → Fin t → ℤ
  φ : (Fin g → ℂ) →ₗ[ℂ] (Fin g → ℂ)
  Φ : (Fin g → ℂ) × (Fin t → ℂ) → Fin (M + 1) → ℂ
  exists_polynomial_of_growth : ∀ i, Differentiable ℂ (ϑ i)
  shape : ∀ z u i, Φ (z, u) i = ϑ i z * Complex.exp (∑ j, (χ i j : ℂ) * u j)
  period : ∀ l, ∃ (a : (Fin g → ℂ) →ᵃ[ℂ] (Fin t → ℂ)) (b : (Fin g → ℂ) →ᵃ[ℂ] ℂ),
    ∀ z u, Φ (z + basis l, u + a z) = Complex.exp (b z) • Φ (z, u)
  map_basis_mem_span : ∀ l, φ (basis l) ∈ Submodule.span ℤ (Set.range basis)
  lift : ∀ z u, ∃ c : ℂ, θ.cont_diff_at_complex_linear_apply (Φ (z, u)) = c • Φ (φ z, (D : ℂ) • u)
  matrix_bound_of_analytic_bound : ProperIntegralVariety B
  mem : ∀ p, Φ p ∈ B
  dense : point_set_relation {x | ∃ p, ∃ c : ℂ, x = c • Φ p} B
  dim_eq : dim B = g + t + 1

def Homogeneous_1.Torsion_1 {M D : ℕ} {θ : ProjectiveEndomorphismData ℂ M D} {B : Set (Fin (M + 1) → ℂ)} (H : Homogeneous_1 θ B)
    (S : Set (Fin (M + 1) → ℂ)) : Prop :=
  ∃ (p₀ : (Fin H.g → ℂ) × (Fin H.t → ℂ)) (L : Submodule ℂ ((Fin H.g → ℂ) × (Fin H.t → ℂ))),
    H.Φ p₀ ∈ θ.card_le_degree_pow ∧ ProperIntegralVariety S ∧ (∀ v ∈ L, H.Φ (p₀ + v) ∈ S) ∧
    point_set_relation {x | ∃ v ∈ L, ∃ c : ℂ, x = c • H.Φ (p₀ + v)} S ∧ dim S = Module.finrank ℂ L + 1

def projective_invariance {N d : ℕ} (f : ProjectiveEndomorphismData ℂ N d) (Y : Set (Fin (N + 1) → ℂ)) : Prop :=
  ∃ (n j M : ℕ) (θ : ProjectiveEndomorphismData ℂ M (d ^ j)) (B S : Set (Fin (M + 1) → ℂ)) (H : Homogeneous_1 θ B)
    (Γ Z : Set (Fin (N + 1) ⊕ Fin (M + 1) → ℂ)),
    1 ≤ j ∧ H.Torsion_1 S ∧ irreducible_bicone_condition Γ ∧
    (∀ p ∈ Γ, Sum.elim (f.cont_diff_at_complex_linear_apply^[j] (p ∘ Sum.inl)) (θ.cont_diff_at_complex_linear_apply (p ∘ Sum.inr)) ∈ Γ) ∧
    (· ∘ Sum.inr) '' Γ = B ∧ dim Γ = dim ((· ∘ Sum.inl) '' Γ) + 1 ∧
    Maximal (fun Z' => irreducible_bicone_condition Z' ∧ Z' ⊆ Γ ∧ ∀ p ∈ Z', p ∘ Sum.inr ∈ S) Z ∧
    (· ∘ Sum.inr) '' Z = S ∧ (· ∘ Sum.inl) '' Z = f.cont_diff_at_complex_linear_apply^[n] '' Y ∧ dim Z = dim Y + 1

def binary_relation_condition (C : ℕ → ℕ → Prop) : Prop :=
  ∀ (N d : ℕ) (f : ProjectiveEndomorphismData ℂ N d), 2 ≤ d → ∀ Y, ProperIntegralVariety Y → C N (dim Y) → (point_set_relation f.card_le_degree_pow Y ↔ projective_invariance f Y)

abbrev base_field : Type := AlgebraicClosure ℚ

def coordinate_field_2 {ι : Type} (x : ι → base_field) : IntermediateField ℚ base_field := IntermediateField.adjoin ℚ (Set.range x)
instance {ι : Type} [Finite ι] (x : ι → base_field) : FiniteDimensional ℚ (coordinate_field_2 x) :=
  IntermediateField.finiteDimensional_adjoin fun y _ => ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic y).isIntegral
instance {ι : Type} [Finite ι] (x : ι → base_field) : NumberField (coordinate_field_2 x) := ⟨⟩
def height_1 {ι : Type} [Finite ι] (x : ι → base_field) : ℝ :=
  Height.logHeight (fun i => (⟨x i, IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩⟩ : coordinate_field_2 x)) /
    (Module.finrank ℚ (coordinate_field_2 x) : ℝ)
def ProjectiveEndomorphismData.small {N d : ℕ} (f : ProjectiveEndomorphismData base_field N d) (ε : ℝ) : Set (Fin (N + 1) → base_field) :=
  {x | ∃ h < ε, Tendsto (fun n : ℕ => height_1 (f.cont_diff_at_complex_linear_apply^[n] x) / (d : ℝ) ^ n) atTop (𝓝 h)}

def binary_relation_bound (C : ℕ → ℕ → Prop) : Prop :=
  ∀ (N d : ℕ) (f : ProjectiveEndomorphismData base_field N d), 2 ≤ d → ∀ Y, ProperIntegralVariety Y → C N (dim Y) →
    ((∀ ε > 0, point_set_relation (f.small ε) Y) ↔ point_set_relation f.card_le_degree_pow Y)

def weierstrass_relation_1 : Prop := binary_relation_condition fun _ _ => True
def uniform_bombieri_lang : Prop := binary_relation_bound fun _ _ => True
def uniform_bombieri_lang_condition_1 : Prop := binary_relation_condition (fun N m => m = N) ∧ binary_relation_bound fun N m => m = N

end DynamicalSetting_1
