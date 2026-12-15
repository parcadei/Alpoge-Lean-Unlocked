module
public import P.FieldValuedPoint_M66442

@[expose] public section

namespace w_arith.V.SchemeSetting_1

open AlgebraicGeometry NumberField Module MvPolynomial

def integral_parameter_coordinate {k F : Type} [Field k] [NumberField k] [Field F] [Algebra k F] (M : ℕ) (θ : 𝓞 k)
    (y : Fin (M + 1) → F) (j : Fin (2 * M + 1 + 1)) : F :=
  y ⟨j / 2, by have := j.isLt; omega⟩ * algebraMap k F (θ : k) ^ (j.val % 2)

def derivation_basis_compatibility {k K : Type} [Field k] [Field K] [Algebra k K] [CharZero K] {n : ℕ}
    (aev_100 : Basis (Fin n) K (Derivation ℚ K K)) (E : ⋀[K]^n Ω[K⁄k] →ₗ[K] K) : Prop :=
  ∀ v : Fin n → K, E (exteriorPower.ιMulti K n fun i => KaehlerDifferential.D k K (v i)) =
    (Matrix.of fun i j => aev_100 j (v i)).det

namespace ProperIntegralSchemeData

variable {k : Type} [Field k] [NumberField k] (V : ProperIntegralSchemeData k)

instance witt_vector_char_zero : CharZero V.K := charZero_of_injective_algebraMap (algebraMap k V.K).injective

noncomputable def exists_homogeneous_tensor_poly (θ : 𝓞 k) : Fin (2 * V.M + 1 + 1) → V.K :=
  integral_parameter_coordinate V.M θ fun i => V.coord i / V.coord 0

theorem tensor_polynomial_zero (θ : 𝓞 k) : V.exists_homogeneous_tensor_poly θ 0 = 1 := by
  simp [exists_homogeneous_tensor_poly, integral_parameter_coordinate, div_self (V.diagonal_generator_ne_zero_1 0)]

theorem homogeneous_tensor_poly_ne_zero (θ : 𝓞 k) (hθ : θ ≠ 0) (j : Fin (2 * V.M + 1 + 1)) :
    V.exists_homogeneous_tensor_poly θ j ≠ 0 := by
  have h : (θ : k) ≠ 0 := by exact_mod_cast hθ
  exact mul_ne_zero (div_ne_zero (V.diagonal_generator_ne_zero_1 _) (V.diagonal_generator_ne_zero_1 0))
    (pow_ne_zero _ ((map_ne_zero (algebraMap k V.K)).2 h))

def ideal_sheaf_polynomial_condition (θ : 𝓞 k) (D : V.X.IdealSheafData)
    (g : MvPolynomial (Fin (2 * V.M + 1 + 1)) ℤ) : Prop :=
  ∀ x ∈ D.support, ∀ j : Fin (2 * V.M + 1 + 1),
    x ∈ (V.exists_chart_for_parameter_fiber ⟨j / 2, by have := j.isLt; omega⟩).1 →
    ∃ c ∈ IsLocalRing.maximalIdeal (V.X.presheaf.stalk x),
      algebraMap _ V.K c = aeval (fun i => V.exists_homogeneous_tensor_poly θ i / V.exists_homogeneous_tensor_poly θ j) g

def local_ideal_sheaf_membership (D : V.X.IdealSheafData) (x : V.X) (u : V.K) : Prop :=
  u ≠ 0 ∧ formal_series_relation x u ∧ ∀ f : V.K, formal_series_relation x f →
    (∀ z : V.X, z ⤳ x → z ∈ D.support →
      ∃ c ∈ IsLocalRing.maximalIdeal (V.X.presheaf.stalk z), algebraMap _ V.K c = f) →
    formal_series_relation x (f * u⁻¹)

structure PrimitiveElementDerivationData (D : V.X.IdealSheafData) where
  θ : 𝓞 k
  theta_ne_zero : θ ≠ 0
  adjoin_theta_eq_top : IntermediateField.adjoin ℚ {(θ : k)} = ⊤
  adjoin_range_eq_top : IntermediateField.adjoin ℚ (Set.range (V.exists_homogeneous_tensor_poly θ)) = ⊤
  aev_100 : Basis (Fin V.dim) V.K (Derivation ℚ V.K V.K)
  r : ℕ
  g : Fin r → MvPolynomial (Fin (2 * V.M + 1 + 1)) ℤ
  deg : Fin r → ℕ
  homogeneous : ∀ j, (g j).IsHomogeneous (deg j)
  vanishes_iff_valuation_lt_one : ∀ j, V.ideal_sheaf_polynomial_condition θ D (g j)
  span : ∀ G e, G.IsHomogeneous e → V.ideal_sheaf_polynomial_condition θ D G → G ∈ Ideal.span (Set.range g)
  proper : ∃ j, aeval (V.exists_homogeneous_tensor_poly θ) (g j) ≠ 0

variable {V}

noncomputable def PrimitiveElementDerivationData.unit_torsion_decomposition {D : V.X.IdealSheafData} (d : V.PrimitiveElementDerivationData D) : AbcStatement_1.Pair where
  K := V.K
  M := 2 * V.M + 1
  x := V.exists_homogeneous_tensor_poly d.θ
  x_zero := V.tensor_polynomial_zero d.θ
  x_ne := V.homogeneous_tensor_poly_ne_zero d.θ d.theta_ne_zero
  integral_comparison_eq := d.adjoin_range_eq_top
  n := V.dim
  aev_100 := d.aev_100
  r := d.r
  g := d.g
  deg := d.deg
  homogeneous := d.homogeneous
  proper := d.proper

end ProperIntegralSchemeData

end w_arith.V.SchemeSetting_1
