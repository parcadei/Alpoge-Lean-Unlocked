module
public import P.WittTransformOfLinearIndependent_M60335

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1.PolynomialAlgebra_1

open MvPolynomial w_arith.number_field_valuation_condition_1 TensorProduct valuation_level_condition

def minor_update_and_determinant_identities : Prop :=
  ∀ (B K ι ν : Type) [CommRing B] [Field K] [Algebra B K] (g : ℕ) (y : ι → K)
    (P : GeneratingPointData B ν g y), Function.Injective (algebraMap B K) →
    (∀ E E' j f, algebraMap B K (P.minor E) * P.field E' j f =
      ∑ i, algebraMap B K (P.minor (Function.update E' j (E i))) * P.field E i f) ∧
    (∀ E E' j e, P.minor E * P.minor (Function.update E' j e) =
      ∑ i, P.minor (Function.update E' j (E i)) * P.minor (Function.update E i e)) ∧
    (∀ E i j, P.minor (Function.update E j (E i)) = if i = j then P.minor E else 0) ∧
    ∀ E E', (Matrix.of fun b i => P.minor (Function.update E' b (E i))).det * P.minor E' =
      P.minor E' ^ g * P.minor E

def polynomial_method_condition_2 : Prop :=
  ∀ (B K ι : Type) [CommRing B] [Field K] [Algebra B K] (y : ι → K) (hy : ∀ a, y a ≠ 0) (o : ι),
    (∀ c (v : witt_transform_of_linear_independent B y), v ∈ coordinate_subalgebra B (coordinate_ratio_unit B hy o) c ↔ (v : K) ∈ exists_chart_for_parameter_fiber B y c) ∧
    Algebra.adjoin B (Set.range (fun a => (coordinate_ratio_unit B hy o a : witt_transform_of_linear_independent B y)) ∪
      Set.range fun a => (((coordinate_ratio_unit B hy o a)⁻¹ : (witt_transform_of_linear_independent B y)ˣ) : witt_transform_of_linear_independent B y)) = ⊤ ∧
    ∀ c, Algebra.Smooth B (exists_chart_for_parameter_fiber B y c) →
      Algebra.FormallySmooth B (coordinate_subalgebra B (coordinate_ratio_unit B hy o) c)

def generating_point_condition_1 {B K ι ν : Type} [CommRing B] [Field K] [Algebra B K] {g : ℕ} {y : ι → K}
    (P : GeneratingPointData B ν g y) : Prop :=
  ∀ (m : ℕ) (u v : Fin m → witt_transform_of_linear_independent B y), (∀ j, ∑ i, (u i : K) * P.deriv j (v i) = 0) →
    ∑ i, u i • KaehlerDifferential.D B (witt_transform_of_linear_independent B y) (v i) = 0

def nested_polynomial_condition_1 : Prop :=
  ∀ (B K ι ν : Type) [CommRing B] [Field K] [Algebra B K] (g : ℕ) (y : ι → K)
    (P : GeneratingPointData B ν g y) (c : ι), (∀ a, y a ≠ 0) → P.is_admissible_coordinate c → generating_point_condition_1 P

def coefficient_degree_condition_1 : Prop :=
  ∀ (B K ι ν : Type) [CommRing B] [Field K] [Algebra B K] [Nonempty ι] (g : ℕ) (y : ι → K)
    (P : GeneratingPointData B ν g y) (E : Fin g → ν), (∀ a, y a ≠ 0) → IsUnit (P.minor E) →
    generating_point_condition_1 P → ∃ e : Module.Basis (Fin g) (witt_transform_of_linear_independent B y) Ω[witt_transform_of_linear_independent B y⁄B],
      (∀ (v : witt_transform_of_linear_independent B y) i, algebraMap B K (coordinate_factor_2 (P.minor E) i) *
        (e.repr (KaehlerDifferential.D B (witt_transform_of_linear_independent B y) v) i : K) = P.field E i v) ∧
      ∀ c a, ∃ (m : ℕ) (u v : Fin m → witt_transform_of_linear_independent B y),
        (∀ i, (u i : K) ∈ exists_chart_for_parameter_fiber B y c ∧ (v i : K) ∈ exists_chart_for_parameter_fiber B y c) ∧
          e a = ∑ i, u i • KaehlerDifferential.D B (witt_transform_of_linear_independent B y) (v i)

def LocalDivisorSpaces : Prop :=
  ∀ (A K : Type) [CommRing A] [Field K] [CharZero K] (i : A →+* K) (σ : K →+* K),
    Function.Injective i →
    AddSubgroup.closure (⋃ d : ℤ, {v : A | σ (i v) = 2 ^ d * i v}) = ⊤ →
    ∀ (V : Type) [CommRing V] (ξ : A →+* V) (τ : Vˣ), ∃ coordinate_values : A →+* V,
      ∀ (d : ℤ) (v : A), σ (i v) = 2 ^ d * i v → coordinate_values v = (τ ^ d : Vˣ) * ξ v

def graded_scaling_extends_to_fraction_field : Prop :=
  ∀ (k A L : Type) [Field k] [CommRing A] [IsDomain A] [Algebra k A] [Field L] [Algebra A L]
    [IsFractionRing A L] (𝒜 : ℕ → Submodule k A) [GradedAlgebra 𝒜] (t : kˣ),
    ∃ (s : A →ₐ[k] A) (σ : L →+* L), (∀ d, ∀ a ∈ 𝒜 d, s a = (t : k) ^ d • a) ∧
      ∀ a, σ (algebraMap A L a) = algebraMap A L (s a)

def polynomial_elimination_condition_5 : Prop :=
  ∀ (B T S V : Type) [CommRing B] [CommRing T] [CommRing S] [CommRing V] [Algebra B T]
    [Algebra B S] (α : T →+* V) (γ : S →+* V),
    (∀ b, α (algebraMap B T b) = γ (algebraMap B S b)) →
      ∃ ψ : T ⊗[B] S →+* V, ∀ t s, ψ (t ⊗ₜ s) = α t * γ s

theorem ring_algebra_criterion_2 : polynomial_elimination_condition_5 := fun B T S V _ _ _ _ _ _ α γ h => by
  let := (α.comp (algebraMap B T)).toAlgebra
  exact ⟨(Algebra.TensorProduct.lift (R := B) (S := B) ⟨α, fun _ => rfl⟩ ⟨γ, fun b => (h b).symm⟩
    fun _ _ => .all _ _).toRingHom, fun _ _ => rfl⟩

end w_arith.AbelianHeights_1.PolynomialAlgebra_1
