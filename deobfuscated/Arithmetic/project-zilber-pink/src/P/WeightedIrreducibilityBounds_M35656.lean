import P.ExistsIntegralCommutatorExpansion_M21339

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.BinaryPolynomial_1
open Matrix
open Lie (exists_integral_commutator_expansion Sub)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def uniform_paired_coordinate_condition (P : ∀ (F : Type) [Field F] (𝔤 : Type) [LieRing 𝔤] [LieAlgebra F 𝔤], Prop) : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (𝔤 : Type) [LieRing 𝔤] [LieAlgebra F 𝔤] [FiniteDimensional F 𝔤], P F 𝔤
def polynomial_valuation_condition_2 : Prop := uniform_paired_coordinate_condition fun F _ 𝔤 _ _ => LieAlgebra.IsKilling F 𝔤 → ∀ (V : Type) [AddCommGroup V] [Module F V]
  [LieRingModule 𝔤 V] [LieModule F 𝔤 V] [FiniteDimensional F V], ComplementedLattice (LieSubmodule F 𝔤 V)
def polynomial_valuation_condition_51 : Prop := uniform_paired_coordinate_condition fun F _ 𝔤 _ _ => ∀ m (ρ : 𝔤 →ₗ⁅F⁆ transform_compatible m F),
  (∀ x ∈ Submodule.span F {z | ∃ a r : 𝔤, (∀ b, (ρ r * ρ b).trace = 0) ∧ z = ⁅a, r⁆}, IsNilpotent (ρ x)) ∧
  ((∀ r, (∀ b, (ρ r * ρ b).trace = 0) → r = 0) → LieAlgebra.IsKilling F (LieAlgebra.derivedSeries F 𝔤 1) ∧
    IsCompl (LieAlgebra.derivedSeries F 𝔤 1) (LieAlgebra.center F 𝔤))
def polynomial_arithmetic_valuation_condition : Prop := ∀ (𝔤 : Type) [LieRing 𝔤] [LieAlgebra ℂ 𝔤] [FiniteDimensional ℂ 𝔤] [LieAlgebra.IsKilling ℂ 𝔤]
  (H : LieSubalgebra ℂ 𝔤) [H.IsCartanSubalgebra] (x : 𝔤), (LieAlgebra.ad ℂ 𝔤 x).IsSemisimple → ∃ w : List 𝔤,
    (∀ e ∈ w, IsNilpotent (LieAlgebra.ad ℂ 𝔤 e)) ∧ (w.map fun e => ∑ j ∈ Finset.range (Module.finrank ℂ 𝔤),
      (j.factorial : ℂ)⁻¹ • LieAlgebra.ad ℂ 𝔤 e ^ j).prod x ∈ H
def polynomial_derivative_condition_5 : Prop := uniform_paired_coordinate_condition fun F _ 𝔤 _ _ => LieAlgebra.IsKilling F 𝔤 → ∀ m (ρ : 𝔤 →ₗ⁅F⁆ transform_compatible m F), Function.Injective ρ →
  ∃ (s : Module.End F 𝔤) (q : ℚ), 0 < q ∧ LinearMap.det s = q ∧ ∀ x y, (ρ x * ρ y).trace = killingForm F 𝔤 (s x) y
section
variable {𝔲 : Type} [LieRing 𝔲] [LieAlgebra ℂ 𝔲] (𝔥 : LieSubalgebra ℂ 𝔲) (𝓜 : Set 𝔲)
def WeightFiltrationSplitting {m : ℕ} (ρ : 𝔲 →ₗ⁅ℂ⁆ transform_compatible m ℂ) : Prop := ∀ μ ∈ 𝓜, ∀ x, ⁅μ, x⁆ = x ∨ ⁅μ, x⁆ = -x → ρ x ^ 2 = 0
structure LieGeneratingWeights : Prop where
  mem : 𝓜 ⊆ 𝔥
  gen : LieSubmodule.lieSpan ℂ 𝔲 𝓜 = ⊤
  norm_bound_operator_action : ∃ (m : ℕ) (ρ : 𝔲 →ₗ⁅ℂ⁆ transform_compatible m ℂ), WeightFiltrationSplitting 𝓜 ρ ∧ Function.Injective ρ
  alg : ∀ m (ρ : 𝔲 →ₗ⁅ℂ⁆ transform_compatible m ℂ), WeightFiltrationSplitting 𝓜 ρ → ∀ x, ρ x ∈ Algebra.adjoin ℂ (ρ '' 𝔥)
end
def differential_locus_condition : Prop := ∀ (𝔤 𝔲 : Type) [LieRing 𝔤] [LieAlgebra ℂ 𝔤] [FiniteDimensional ℂ 𝔤] [LieAlgebra.IsKilling ℂ 𝔤] [LieRing 𝔲]
  [LieAlgebra ℂ 𝔲] [FiniteDimensional ℂ 𝔲] [LieAlgebra.IsKilling ℂ 𝔲] (f : 𝔲 →ₗ⁅ℂ⁆ 𝔤) 𝔥 𝓜, LieGeneratingWeights 𝔥 𝓜 →
  (∀ μ ∈ 𝓜, LieAlgebra.ad ℂ 𝔤 (f μ) ^ 3 = LieAlgebra.ad ℂ 𝔤 (f μ)) → ∀ a : 𝔤, (∀ x ∈ 𝔥, ⁅f x, a⁆ = 0) → ∀ x, ⁅f x, a⁆ = 0
def IntegralMatrixRealization {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F] (c : ℕ) (A : Matrix ι ι F) : Prop :=
  Polynomial.aeval A (∏ i ∈ Finset.Icc (-c : ℤ) c, (Polynomial.X - Polynomial.C i : Polynomial ℤ)) = 0
def lie_algebra_eq_and_is_killing : Prop := ∀ (F ι : Type) [Field F] [CharZero F] [IsAlgClosed F] [Fintype ι] [DecidableEq ι]
  (𝔱 𝔥 𝔫 𝔲 : LieSubalgebra F (Matrix ι ι F)) (Γ : Subgroup (GL ι F)), LieAlgebra.IsKilling F 𝔲 → 𝔱 ≤ 𝔥 → 𝔥 ≤ 𝔫 → 𝔫 ≤ 𝔲 →
  𝔱.toSubmodule ≤ Submodule.span F {x ∈ 𝔱 | ∃ c, IntegralMatrixRealization c x} → (∀ x ∈ 𝔫, x ∈ 𝔱 ↔ ∀ t ∈ 𝔱, ⁅t, x⁆ = 0) →
  (∀ t ∈ 𝔱, (∀ x ∈ 𝔫, ⁅t, x⁆ = 0) → t = 0) →
  (∀ γ ∈ Γ, (∀ x ∈ 𝔥, γ.1 * x * γ⁻¹.1 ∈ 𝔥) ∧ ∀ x ∈ 𝔫, γ.1 * x * γ⁻¹.1 ∈ 𝔫) →
  (∀ W : Submodule F (ι → F), ((fun γ : GL ι F => W.map γ.1.mulVecLin) '' Γ).encard ≤ Fintype.card ι →
    ∀ x ∈ 𝔲, W.map x.mulVecLin ≤ W) → 𝔥 = 𝔫 ∧ LieAlgebra.IsKilling F 𝔫

section
variable {n : ℕ} (L : IntegralLieBracket n) {K : Type} [Field K] (O : ValuationSubring K)
abbrev WeightedIrreducibilityBounds (n : ℕ) (K : Type) [Field K] := Submodule K (complex_coordinate_condition n K)
def GeneratedFunctionAlgebra (a : complex_coordinate_condition n K) : Prop := ∀ i, a i ∈ O
def complex_matrix_condition_9 {ι : Type} (A : Matrix ι ι K) : Prop := ∀ i j, A i j ∈ O
def com_120 (a : complex_coordinate_condition n K) (V : WeightedIrreducibilityBounds n K) : Prop := ∀ b ∈ V, exists_integral_commutator_expansion L K a b = 0
def satisfies_spectral_condition (V : WeightedIrreducibilityBounds n K) : Prop := Sub L V ∧ ∀ I ≤ V, (∀ a ∈ V, ∀ b ∈ I, exists_integral_commutator_expansion L K a b ∈ I) → (∀ a ∈ I, com_120 L a I) → I = ⊥
def EquivariantThetaMap (β : K) (V : WeightedIrreducibilityBounds n K) : Prop := ∀ x ∈ V, (∀ a ∈ V, GeneratedFunctionAlgebra O a → x ⬝ᵥ scaled_mul_mem_filtration L K *ᵥ a ∈ O) → GeneratedFunctionAlgebra O (β • x)
def Gal_100 (β : K) (Z 𝔰 : WeightedIrreducibilityBounds n K) (e : Fin n → transform_compatible n K) : Prop := CompleteOrthogonalIdempotents e ∧ (∀ χ, complex_matrix_condition_9 O (β • e χ)) ∧
  ∃ 𝔱 ≤ 𝔰, (∀ x ∈ 𝔰, com_120 L x 𝔱 → x ∈ 𝔱) ∧ ∀ s ∈ 𝔱 ⊔ Z, ad L K s ∈ Submodule.span K (Set.range e)
structure IntegralSubspaceConditions (c : ℕ) (Z 𝔢 U 𝔰 : WeightedIrreducibilityBounds n K) : Prop where
  is_semisimple_ad_of_commuting : satisfies_spectral_condition L 𝔢 ∧ satisfies_spectral_condition L U ∧ satisfies_spectral_condition L 𝔰 ∧ 𝔰 ≤ 𝔢 ⊔ U
  adjoint_commutator_estimate : (∀ a ∈ Z, com_120 L a (Z ⊔ 𝔢 ⊔ U)) ∧ ∀ a ∈ 𝔢, com_120 L a U
  int : Z ≤ Submodule.span K {z ∈ Z | IntegralMatrixRealization c (ad L K z)}
  fx : ∀ a, com_120 L a (Z ⊔ 𝔢 ⊔ 𝔰) → com_120 L a U
end
def universal_valuation_property (P : ∀ (K : Type) [Field K], ValuationSubring K → Prop) : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (O : ValuationSubring K), P K O
def analytic_number_field_condition_1 : Prop := ∀ n (L : IntegralLieBracket n), (homogeneous_system_of_integral_extension L).Nonempty → universal_valuation_property fun K _ O => (∀ q : ℚ, (q : K) ∈ O) → ∀ Z U 𝔰 : WeightedIrreducibilityBounds n K,
  satisfies_spectral_condition L 𝔰 → EquivariantThetaMap L O 1 𝔰 → satisfies_spectral_condition L U → 𝔰 ≤ U → (∀ a ∈ Z, com_120 L a (Z ⊔ U)) →
  Z ≤ Submodule.span K {z ∈ Z | GeneratedFunctionAlgebra O z ∧ ∃ c, IntegralMatrixRealization c (ad L K z)} → (∀ a, com_120 L a (Z ⊔ 𝔰) → com_120 L a U) → EquivariantThetaMap L O 1 U
def signed_level_compact_cover_criterion : Prop := ∀ n (L : IntegralLieBracket n) (ι : Type) [Fintype ι] [DecidableEq ι] (c₀ : ℕ), (homogeneous_system_of_integral_extension L).Nonempty → ∃ c : ℕ,
  universal_valuation_property fun K _ O => ∀ β ∈ O, ∀ (Z 𝔢 U 𝔰 : WeightedIrreducibilityBounds n K) e (ρ : complex_coordinate_condition n K →ₗ[K] Matrix ι ι K) (Γ : Subgroup (GL (Fin n) K × GL ι K)),
  IntegralSubspaceConditions L c₀ Z 𝔢 U 𝔰 → Gal_100 L O β Z 𝔰 e → EquivariantThetaMap L O β 𝔢 → Set.InjOn ρ U →
  (∀ x ∈ U, (∀ x' ∈ U, ρ (exists_integral_commutator_expansion L K x x') = ⁅ρ x, ρ x'⁆) ∧ (GeneratedFunctionAlgebra O x → complex_matrix_condition_9 O (β • ρ x)) ∧
    ((∀ a ∈ U, complex_matrix_condition_9 O (ρ a) → (ρ x * ρ a).trace ∈ O) → complex_matrix_condition_9 O (β • ρ x))) →
  (∀ γ ∈ Γ, complex_matrix_condition_9 O γ.1.1 ∧ complex_matrix_condition_9 O γ.2.1 ∧ ∀ x ∈ U, γ.1.1 *ᵥ x ∈ U ∧ (x ∈ 𝔰 ⊔ 𝔢 → γ.1.1 *ᵥ x ∈ 𝔰 ⊔ 𝔢) ∧
    γ.2.1 * ρ x = ρ (γ.1.1 *ᵥ x) * γ.2.1) →
  (∀ Γ' ≤ Γ, Γ'.relIndex Γ ≠ 0 → Γ'.relIndex Γ ≤ Fintype.card ι →
    (∃ π : K, π ≠ 0 ∧ ∀ γ ∈ Γ, complex_matrix_condition_9 O (π⁻¹ • (γ.2.1 - 1)) → γ ∈ Γ') →
    ∀ x ∈ U, complex_matrix_condition_9 O (ρ x) → β • ρ x ∈ Submodule.span O ((·.2.1) '' (Γ' : Set (GL (Fin n) K × GL ι K)))) →
  EquivariantThetaMap L O ((c.factorial * β) ^ c) U

section
variable {l : ℕ} [Fact l.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
def RationalMatrixFamilyBounds (g A : Matrix ι ι ℚ_[l]) : Prop := (∀ i j, ‖(g - 1) i j‖ ≤ ((l : ℝ) ^ 2)⁻¹) ∧
  HasSum (fun k : ℕ => ((-1) ^ k / (k + 1) : ℚ_[l]) • (g - 1) ^ (k + 1)) A
def eval_ne_zero_iff_eventually (A : Matrix ι ι ℂ) : ℕ := (spectrum ℂ A).ncard
end
def polynomial_relation_condition_18 : Prop := ∀ (l : ℕ) [Fact l.Prime] (ι : Type) [Fintype ι] [DecidableEq ι] (j : ℚ_[l] →+* ℂ),
  (∀ g : Matrix ι ι ℚ_[l], (∀ i k, ‖(g - 1) i k‖ ≤ ((l : ℝ) ^ 2)⁻¹) → ∃ A, RationalMatrixFamilyBounds g A) ∧
  (∀ g A : Matrix ι ι ℚ_[l], RationalMatrixFamilyBounds g A → Algebra.adjoin ℚ_[l] {g} = Algebra.adjoin ℚ_[l] {A} ∧ (∀ m : ℕ, RationalMatrixFamilyBounds (g ^ m) (m • A)) ∧
    Filter.Tendsto (fun k : ℕ => ((l : ℚ_[l]) ^ k)⁻¹ • (g ^ l ^ k - 1)) Filter.atTop (nhds A)) ∧
  ∀ (G : Submonoid (Matrix ι ι ℚ_[l])) (m : ℕ), (∀ g ∈ G, eval_ne_zero_iff_eventually (g.map j) ≤ m) →
    ∀ A ∈ Submodule.span ℂ {B | ∃ g ∈ G, ∃ A, RationalMatrixFamilyBounds g A ∧ B = A.map j}, eval_ne_zero_iff_eventually A ≤ m

end finite_scale_index.BinaryPolynomial_1
