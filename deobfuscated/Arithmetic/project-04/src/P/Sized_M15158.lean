module
public import P.PoleBoundData_M68380

@[expose] public section

noncomputable section
namespace w_arith.NumberFieldProjectiveHeights.bombieri_lang_height_condition_4
open AbcStatement_1 NumberField MvPolynomial w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.EffectiveHeightBounds w_arith.V.weighted_order_bound

def indexed_field_of_independent_coordinates (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (h : AlgebraicIndependent ℚ (P.x ∘ T)) :
    FinitelyIndexedField where
  K := P.K
  τ := Fin P.n
  y := P.x ∘ T
  indep := h

structure Sized_1 (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (g₁ m k : ℕ) {t N : ℕ} (u : Fin t → P.K)
    (f : Fin N → P.K) : Prop where
  card : P.n + P.M + 2 * t + t ^ P.n + 2 ≤ g₁
  coord : ∀ b, Alg_102 g₁ (P.x ∘ T) (P.x b) ∧ Alg_102 g₁ (P.x ∘ T) (P.x b)⁻¹
  ratio : ∀ i b, Alg_102 g₁ (P.x ∘ T) (P.x i / P.x b)
  unit : ∀ l, Alg_102 g₁ (P.x ∘ T) (u l) ∧ Alg_102 g₁ (P.x ∘ T) (u l)⁻¹
  jac : ∀ I I' : Fin P.n → Fin t, Alg_102 g₁ (P.x ∘ T) (P.der_117 (u ∘ I)) ∧
    Alg_102 g₁ (P.x ∘ T) (P.der_117 (u ∘ I))⁻¹ ∧
    Alg_102 g₁ (P.x ∘ T) (P.der_117 (u ∘ I') / P.der_117 (u ∘ I))
  form : ∀ j b, Alg_102 g₁ (P.x ∘ T) (aeval (fun i => P.x i / P.x b) (P.g j)) ∧
    Alg_102 g₁ (P.x ∘ T) (aeval (fun i => P.x i / P.x b) (P.g j))⁻¹
  sec : ∀ i, Alg_102 g₁ (P.x ∘ T) (f i) ∧ Alg_102 g₁ (P.x ∘ T) (f i)⁻¹
  quot : ∀ (I : Fin P.n → Fin t) b i,
    Alg_102 g₁ (P.x ∘ T) (P.x b ^ k * P.der_117 (u ∘ I) ^ m / f i)

end w_arith.NumberFieldProjectiveHeights.bombieri_lang_height_condition_4
