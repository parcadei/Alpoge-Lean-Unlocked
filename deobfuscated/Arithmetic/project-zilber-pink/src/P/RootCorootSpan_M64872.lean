import P.FiniteComparisonData_M80093

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.RankedValueSpace
open Matrix IsHypersurfacePresentation

def le_iterate_succ_of_le_cube {n : ℕ} (F : Type) [Field F] [CharZero F] (a : complex_coordinate_condition n ℚ) : complex_coordinate_condition n F := fun i => (a i : F)
def root_coroot_span {n : ℕ} (F : Type) [Field F] [CharZero F] (U : RootCorootAxioms n) : Submodule F (complex_coordinate_condition n F) :=
  Submodule.span F ((fun x i => (x i : F)) '' (U : Set (complex_coordinate_condition n ℚ)))
def fixed_space_and_image_decomposition : Prop := ∀ (D : IsHypersurfacePresentation), ∀ y ∈ D.X, ∀ d δ (F : Type) [Field F] [CharZero F], integral_matrix_polynomial_bound.WeightedPullbackData D D d δ → integral_matrix_polynomial_bound.trdeg_of_independent_coordinate_polynomials δ y = y →
  rational_transform_condition D.L (δ.map (Rat.cast : ℚ → F)) → (∀ m : ℕ, 0 < m → ∀ a b, δ ^ m *ᵥ a = a → δ ^ m *ᵥ b = b → ad D.L ℚ a *ᵥ b = 0) →
  ∃ 𝔱, root_coordinate_condition_2 D 𝔱 y ∧ ∀ m : ℕ, 0 < m → (∀ a, δ ^ m *ᵥ a = a ↔ a ∈ 𝔱) ∧ ∀ x, ∃ a ∈ 𝔱, ∃ z, x = a + (δ ^ m - 1) *ᵥ z
def prime_matrix_level_condition : Prop := ∀ n l (H : multivariate_polynomial_analytic_hypothesis.WeightedLieBasis n l), growth_subalgebra.Std H → ∀ (F : Type) [Field F] [CharZero F], ∀ t ∈ growth_subalgebra.T H (⊤ : Subring F),
  (∀ i, H.wt i ≠ 0 → ∀ m : ℕ, 0 < m → t i i ^ m ≠ 1) → ∀ g ∈ growth_subalgebra.G H ⊤ (⊤ : Subring F), g * t = t * g → g ∈ growth_subalgebra.T H ⊤
def exists_period_pairing_of_finite_orbit : Prop := ∀ (D : IsHypersurfacePresentation) 𝔱 x, root_coordinate_condition_2 D 𝔱 x → ∃ t ∈ 𝔱, ∀ (F : Type) [Field F] [CharZero F] (g : transform_compatible D.n F), Lie.ProductFieldAutomorphism D.L g →
  (∀ a ∈ 𝔱, g *ᵥ le_iterate_succ_of_le_cube F a = le_iterate_succ_of_le_cube F a) → g ∈ Algebra.adjoin F {ad D.L F (le_iterate_succ_of_le_cube F t)}
def inverse_mul_vec_mem_root_coroot_span : Prop := ∀ (D : IsHypersurfacePresentation) U y 𝔱 x ρ, D.SmallRangeSequence U y → (∃ a ∈ U, ∀ b, ad D.L ℚ a *ᵥ b = 0 → b ∈ U) → root_coordinate_condition_2 D 𝔱 x → root_datum_compatible D 𝔱 ρ →
  (∀ m : ℕ, 0 < m → ∀ a, ρ ^ m *ᵥ a = a → a ∈ 𝔱) → ∀ (F : Type) [Field F] [CharZero F] (a g : transform_compatible D.n F), Lie.ProductFieldAutomorphism D.L a →
  ρ.map Rat.cast * a = a * g → (∀ z ∈ U, g *ᵥ le_iterate_succ_of_le_cube F z ∈ root_coroot_span F U) → ∀ z ∈ 𝔱, a⁻¹ *ᵥ le_iterate_succ_of_le_cube F z ∈ root_coroot_span F U
def prime_matrix_bound_condition_1 : Prop := ∀ (D : IsHypersurfacePresentation) (F : Type) [Field F] [CharZero F] (g A : transform_compatible D.n F) (h : complex_coordinate_condition D.n F), rational_transform_condition D.L g → rel_101 (ad D.L F h) →
  (∀ b b', ad D.L F h *ᵥ b = 0 → ad D.L F h *ᵥ b' = 0 → ad D.L F b *ᵥ b' = 0) → ad D.L F h * A = 0 →
  (∀ v, (g - 1) ^ D.n *ᵥ v = 0 → A *ᵥ v = 0 → v = 0) → ∀ a b, g *ᵥ a = a → g *ᵥ b = b → ad D.L F a *ᵥ b = 0
def ad_kernel_eq_padic_fixed_space : Prop := ∀ (D : IsHypersurfacePresentation) (l : ℕ) [Fact l.Prime] (g : transform_compatible D.n ℚ_[l]), 2 < l → Lie.ProductFieldAutomorphism D.L g →
  (∀ i j, ‖(g - 1) i j‖ ≤ ‖(l : ℚ_[l])‖ ∧ ‖g⁻¹ i j‖ ≤ 1) → ∃ a, ad D.L _ a ∈ Algebra.adjoin ℚ_[l] {g} ∧
    ∀ z, ad D.L _ a *ᵥ z = 0 ↔ g *ᵥ z = z
def prime_matrix_condition : Prop := ∀ (D : IsHypersurfacePresentation) (C : D.LevelIndexedCoordinateFamily) σ y u U, C.GaloisLevelCompatibility σ y y u → D.SmallRangeSequence U y → FinitePrefixPermutation u U U

end finite_scale_index.RankedValueSpace
