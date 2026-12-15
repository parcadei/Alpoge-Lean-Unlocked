import P.PairedIntegralsEqDiagonal_M14733

noncomputable section

open MvPolynomial w_arith.V.EffectiveForm_1
open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.Genus_1
open HahnSeries (single)

variable {R : Type} [CommRing R] {g : ℕ}

def ex (s : ℕ) : ℕ := (s + 2) ^ (s + 2)

def has_normalized_inverse_data (ν : RingSeminorm R) (s : ℕ) (y : R⸨X⸩) : Prop :=
  (∀ n < -(s : ℤ), y.coeff n = 0) ∧ ∀ w : ℕ, ν (y.coeff ((w : ℤ) - s)) ≤ 2 ^ (s * (w + 1))

def bidegree_condition_1 (a b : ℕ) (F : MvPolynomial (Fin 2) R) : Prop := ∀ m ∈ (F - X 1 ^ a + X 0 ^ b).support, m 0 * a + m 1 * b < a * b

def laurent_polynomial_relation (a b : ℕ) (y z : R⸨X⸩) (F : MvPolynomial (Fin 2) R) : Prop := bidegree_condition_1 a b F ∧
  ∀ i j : ℕ, (aeval ![y, z] F).coeff (-(i * a + j * b : ℕ) : ℤ) = 0

structure FixedPairDecomposition.LaurentChainConditions (C : FixedPairDecomposition R g) : Prop where
  base : C.f 0 = 1 ∧ (∀ j ∈ C.card_mul_error_le, C.f j = 0) ∧ C.f (2 * g) = single (-(2 * g : ℕ) : ℤ) 1
  chain : ∀ j ∈ Set.Icc (2 * g) (4 * g), laurent_series_condition (j + 1) (C.f (j + 1)) ∧ ∃ F, matrix_local_bound j (j + 1) (C.f j) (C.f (j + 1)) F
  low : ∀ h < 2 * g, laurent_series_condition (2 * g + 1) (C.f (2 * g + 1) + C.f h) ∧
    ∃ F, matrix_local_bound (2 * g) (2 * g + 1) (C.f (2 * g)) (C.f (2 * g + 1) + C.f h) F
  high : ∀ j > 4 * g + 1, C.f j = C.f (2 * g) * C.f (j - 2 * g) -
    ∑ l ∈ Finset.range j, (C.f (2 * g) * C.f (j - 2 * g)).coeff (-(l : ℤ)) • C.f l

def FixedPairDecomposition.com_108 (C : FixedPairDecomposition R g) (i j : ℕ) : R⸨X⸩ :=
  C.f i * C.f j - ∑ l ∈ Finset.range (8 * g + 3), (C.f i * C.f j).coeff (-(l : ℤ)) • C.f l

def FixedPairDecomposition.integral_decomposition_condition (C : FixedPairDecomposition R g) (t : R) (b : Fin (4 * g + 2) → ℕ) (b' : Fin (4 * g + 3) → ℕ) (d : R) : Prop :=
  ∃ (F₁ F₂ F₃ : MvPolynomial (Fin 2) R) (y : R⸨X⸩), laurent_polynomial_relation (2 * g) (2 * g + 1) (C.f (2 * g)) (C.f (2 * g + 1)) F₁ ∧
    laurent_polynomial_relation (4 * g + 2) (4 * g + 3) (C.fif_100 fun h => b h) (C.fif_100 fun h => b' h) F₂ ∧
    y = t • aeval ![C.f (2 * g), C.f (2 * g + 1)] (pderiv 1 F₁) ∧ laurent_polynomial_relation (4 * g ^ 2 - 1) (13 * (4 * g ^ 2 - 1) + 1) y
      (aeval ![C.fif_100 fun h => b h, C.fif_100 fun h => b' h] (pderiv 1 F₂) + y * C.f (12 * (4 * g ^ 2 - 1) + 1)) F₃ ∧
    d = F₃.coeff 0

def bounded_polynomial_denominator_clearing : Prop := (∀ (R σ : Type) [CommRing R] (γ : σ → R), Function.Surjective (aeval γ : MvPolynomial σ ℤ → R) →
    ∃ ν : RingSeminorm R, ν 1 ≤ 1 ∧ (∀ i, ν (γ i) ≤ 2) ∧
      ∀ (a : R) (s : ℕ), ν a ≤ 2 ^ s → ∃ P, Bounded_1 (s + 1) P ∧ aeval γ P = a) ∧
  ∀ (σ : Type) (N s : ℕ) (P : MvPolynomial (Option σ) ℤ), Bounded_1 s P → ∃ P₀ : MvPolynomial σ ℤ, Bounded_1 (s * (N + 1)) P₀ ∧
    ∀ (R : Type) [CommRing R] (x : σ → R) (t : R), N * t = 1 → aeval x P₀ = N ^ s * aeval (fun o => o.elim t x) P

def dedekind_domain_arithmetic_condition_2 : Prop := ∀ (R : Type) [CommRing R] (ν : RingSeminorm R), ν 1 ≤ 1 →
  (∀ (s : ℕ) (n : ℤ) (a : R), -(s : ℤ) ≤ n → ν a ≤ 2 ^ s → has_normalized_inverse_data ν s (single n a)) ∧
  (∀ s y, has_normalized_inverse_data ν s y → (∀ s' ≥ s, has_normalized_inverse_data ν s' y) ∧ has_normalized_inverse_data ν s (-y) ∧ has_normalized_inverse_data ν (2 * s + 1) (LaurentSeries.derivative R y) ∧
    (∀ a : R, ν a ≤ 2 ^ s → has_normalized_inverse_data ν (2 * s) (a • y)) ∧ (∀ z, has_normalized_inverse_data ν s z → has_normalized_inverse_data ν (2 * s + 1) (y * z)) ∧
    ∀ n ≤ (s : ℤ), ν (y.coeff n) ≤ 2 ^ ex s) ∧
  (∀ (ι : Type) (A : Finset ι) (y : ι → R⸨X⸩) (s : ℕ), A.card ≤ 2 ^ s → (∀ i ∈ A, has_normalized_inverse_data ν s (y i)) →
    has_normalized_inverse_data ν (2 * s) (∑ i ∈ A, y i)) ∧
  (∀ (s : ℕ) y z (F : MvPolynomial (Fin 2) R), has_normalized_inverse_data ν s y → has_normalized_inverse_data ν s z → F.totalDegree ≤ s → (∀ m, ν (F.coeff m) ≤ 2 ^ s) →
    has_normalized_inverse_data ν (ex (ex s)) (aeval ![y, z] F)) ∧
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (M : Matrix ι ι R) (s : ℕ), Fintype.card ι ≤ s → (∀ i j, ν (M i j) ≤ 2 ^ s) →
    ν M.det ≤ 2 ^ ex s ∧ ∀ i j, ν (M.adjugate i j) ≤ 2 ^ ex s

def finite_polynomial_family : Prop := ∀ (R : Type) [CommRing R] (a b : ℕ) (y z : R⸨X⸩), 0 < a → 0 < b → a.Coprime b → laurent_series_condition a y →
  laurent_series_condition b z → (∃! F, laurent_polynomial_relation a b y z F) ∧ ∀ F, laurent_polynomial_relation a b y z F →
    (∀ (R' : Type) [CommRing R'] (ρ : R →+* R') (y' z' : R'⸨X⸩), laurent_series_condition a y' → laurent_series_condition b z' → (∀ w ≤ a * b,
      y'.coeff ((w : ℤ) - a) = ρ (y.coeff ((w : ℤ) - a)) ∧ z'.coeff ((w : ℤ) - b) = ρ (z.coeff ((w : ℤ) - b))) →
        laurent_polynomial_relation a b y' z' (map ρ F)) ∧
    (∀ t : R, a * t = 1 → laurent_series_condition ((a - 1) * b) (t • aeval ![y, z] (pderiv 1 F))) ∧
    ∀ (ν : RingSeminorm R) (s : ℕ), ν 1 ≤ 1 → has_normalized_inverse_data ν s y → has_normalized_inverse_data ν s z → a * b ≤ s → ∀ m, ν (F.coeff m) ≤ 2 ^ ex^[3] s

def integral_polynomial_condition_2 : Prop := ∀ (R : Type) [CommRing R] (a b : ℕ) (t : R) (y : R⸨X⸩) (F : MvPolynomial (Fin 2) R), 0 < a →
  0 < b → a * t = 1 → laurent_series_condition a y → bidegree_condition_1 a b F → (∃! z, laurent_series_condition b z ∧ matrix_local_bound a b y z F) ∧
    ∀ z (ν : RingSeminorm R) (s : ℕ), laurent_series_condition b z → matrix_local_bound a b y z F → ν 1 ≤ 1 → ν t ≤ 2 ^ s → has_normalized_inverse_data ν s y → a * b ≤ s →
      (∀ m, ν (F.coeff m) ≤ 2 ^ s) → has_normalized_inverse_data ν (ex^[3] s) z

def fixed_parameter_coeff_bound : Prop := ∀ (R : Type) [CommRing R] (g : ℕ) (S : Finset ℕ) (t : R) (x : ℕ × ℤ → R), 0 < g → bounded_triple g S →
  small g * t = 1 → ∃ C : FixedPairDecomposition R g, C.card_mul_error_le = S ∧ (∀ (R' : Type) [CommRing R'] (ρ : R →+* R'), (C.map ρ).LaurentChainConditions ∧
      ∀ C' : FixedPairDecomposition R' g, IsDomain R' → C'.theta_value_entry_nonvanishing → C'.RelatedMatrixImages → C'.card_mul_error_le = S → (∀ p ∈ bounded_standard_monomials g, C'.c p.1 p.2 = ρ (x p)) →
        C.map ρ = C') ∧
    ∀ ν : RingSeminorm R, ν 1 ≤ 1 → ν t ≤ 2 → (∀ p, ν (x p) ≤ 2) → ∀ j, has_normalized_inverse_data ν (ex^[20 * (g + j + 1)] g) (C.f j)

def is_admissible_height_set : Prop := ∀ (L ι : Type) [Field L] [Fintype ι] (m : ι → L⸨X⸩) (w : ι → ℕ) (h : L⸨X⸩) (e : ℕ)
  (A : Matrix ι ι L⸨X⸩), (∃ i, m i ≠ 0) → (∀ i, h * m i = ∑ j, A i j * m j) →
  (∀ i j n, (A i j).coeff n ≠ 0 → (w j : ℤ) - w i - e ≤ n ∧ n ≤ 0) → h.order ≤ Fintype.card ι * e

def finite_set_log_bound : Prop := ∀ (L : Type) [Field L] (g : ℕ) (C : FixedPairDecomposition L g), 0 < g → C.LaurentChainConditions →
  ∀ i ≤ 4 * g + 1, ∀ j ≤ 4 * g + 1, (C.com_108 i j).order ≤ ex (ex (4 * g))

def mv_polynomial_integrality_condition : Prop := ∀ (R : Type) [CommRing R] (g : ℕ) (C : FixedPairDecomposition R g), 0 < g → bounded_triple g C.card_mul_error_le → C.LaurentChainConditions →
  (∀ j ≤ 4 * g + 1, ∀ i ≤ 4 * g + 1, j ∉ C.card_mul_error_le → i ∉ C.card_mul_error_le → (C.f j).coeff (-(i : ℤ)) = if i = j then 1 else 0) →
  (∀ i ≤ 4 * g + 1, ∀ j ≤ 4 * g + 1, C.com_108 i j = 0) → C.theta_value_entry_nonvanishing

def exists_universal_normalized_gap_model : Prop := ∀ (g N : ℕ) (S : Finset ℕ) (co : Fin N → ℕ × ℤ), 0 < g → bounded_triple g S →
  Set.range co = bounded_standard_monomials g → ∃ (R : Type) (_ : CommRing R) (t : R) (C : FixedPairDecomposition R g), small g * t = 1 ∧ C.theta_value_entry_nonvanishing ∧ C.card_mul_error_le = S ∧
    Function.Surjective (aeval (fun o : Option (Fin N) => o.elim t (C.exists_embedding_tensor_retraction co)) : MvPolynomial _ ℤ → R) ∧
    (∀ (L : Type) [Field L] (D : FixedPairDecomposition L g), (small g : L) ≠ 0 → D.theta_value_entry_nonvanishing → D.RelatedMatrixImages → D.card_mul_error_le = S → ∃ ρ, C.map ρ = D) ∧
    ∀ (R' : Type) [CommRing R'] (ρ : R →+* R') (ν : RingSeminorm R'), ν 1 ≤ 1 → ν (ρ t) ≤ 2 →
      (∀ p, ν (ρ (C.exists_embedding_tensor_retraction co p)) ≤ 2) → ∀ j, has_normalized_inverse_data ν (ex^[20 * (g + j + 1)] g) ((C.map ρ).f j)

def integral_polynomial_family_condition_1 : Prop := ∀ (R : Type) [CommRing R] (ν : RingSeminorm R) (a s : ℕ) (t : R) (y z : R⸨X⸩)
  (Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩), 0 < a → a ≤ s → a * t = 1 → ν 1 ≤ 1 → ν t ≤ 2 ^ s → has_unit_multiplier 1 Φ → Φ y = single (-(a : ℤ)) 1 →
    has_normalized_inverse_data ν s y → has_normalized_inverse_data ν s z → has_normalized_inverse_data ν (ex^[6] s) (Φ z)

def integral_polynomial_condition_67 : Prop := ∀ (R : Type) [CommRing R] (ν : RingSeminorm R) (g s : ℕ) (t : R) (C C' : FixedPairDecomposition R g)
  (Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩), ν 1 ≤ 1 → 4 * g + 2 ≤ s → C.theta_value_entry_nonvanishing → C'.theta_value_entry_nonvanishing → C.OrderedFamilyIso C' 1 Φ → C.laurent_finite_functional Φ C'.card_mul_error_le * t = 1 →
  ν t ≤ 2 ^ s → (∀ j ≤ 4 * g + 1, has_normalized_inverse_data ν s (Φ (C.f j))) →
    (∀ j ≤ 4 * g + 1, has_normalized_inverse_data ν (ex^[9 * (g + 1)] s) (C'.f j)) ∧ ν C'.exists_section_derivative_matrix ≤ 2 ^ ex^[9 * (g + 2)] s

def integrally_closed_iff_bounded_decomposition : Prop := ∀ (L : Type) [Field L] [IsAlgClosed L] (g : ℕ) (C : FixedPairDecomposition L g) (t : L), 0 < g →
  (small g : L) ≠ 0 → (2 * g : ℕ) * t = 1 → C.theta_value_entry_nonvanishing → (IsIntegrallyClosed C.ring ↔ ∃ b b' d,
    (∀ h, b h ≤ (4 * g + 2) ^ 4) ∧ (∀ h, b' h ≤ (4 * g + 2) ^ 4) ∧ C.integral_decomposition_condition t b b' d ∧ d ≠ 0)

def geometric_bound_le_ack (g : ℕ) : ℕ := ex^[ex^[9] g] g

def integral_index_family_condition (P : ∀ (g : ℕ) {N : ℕ}, Finset ℕ → (Fin N → ℕ × ℤ) → Prop) : Prop :=
  ∀ (g N : ℕ) (S : Finset ℕ) (co : Fin N → ℕ × ℤ), 0 < g → bounded_triple g S → Function.Injective co →
    Set.range co = bounded_standard_monomials g → P g S co

def integral_coefficient_condition_8 : Prop := integral_index_family_condition fun g {N} S co => ∃ E : Fin (geometric_bound_le_ack g) → MvPolynomial (Fin N) ℤ,
  (∀ i, Bounded_1 (geometric_bound_le_ack g) (E i)) ∧ ∀ (L : Type) [Field L] [CharZero L] (x : Fin N → L),
    (∀ i, aeval x (E i) = 0) ↔ ∃ C : FixedPairDecomposition L g, C.IsForm_1 S ∧ C.exists_embedding_tensor_retraction co = x

def integral_relation_condition_2 : Prop := integral_index_family_condition fun g {N} S co => ∃ δ : Fin (geometric_bound_le_ack g) → MvPolynomial (Fin N) ℤ,
  (∀ l, Bounded_1 (geometric_bound_le_ack g) (δ l)) ∧ ∀ (R : Type) [CommRing R] (D : FixedPairDecomposition R g), IsUnit (small g : R) → D.theta_value_entry_nonvanishing → D.RelatedMatrixImages →
    D.card_mul_error_le = S → D.pair_decomposition_condition fun l => aeval (D.exists_embedding_tensor_retraction co) (δ l)

def integral_polynomial_bound_14 : Prop := integral_index_family_condition fun g {N} S₀ co => ∀ S, bounded_triple g S →
  ∃ P : Fin (geometric_bound_le_ack g) → MvPolynomial (Fin N ⊕ Fin N ⊕ Fin (2 * g + 3)) ℤ, (∀ i, Bounded_1 (geometric_bound_le_ack g) (P i)) ∧
    ∀ (L R : Type) [Field L] [CharZero L] [CommRing R] (ρ : L →+* R) (C : FixedPairDecomposition L g), C.IsForm_1 S₀ →
      ∀ (z : Fin N → R) (b : Fin (2 * g) → R),
        ((∃ D, (C.map ρ).pair_decomposition_compatible_1 S b D ∧ D.exists_embedding_tensor_retraction co = z) ↔
          ∃ u : Fin 3 → R, ∀ i, aeval (Sum.elim (ρ ∘ C.exists_embedding_tensor_retraction co) (Sum.elim z (Fin.append b u))) (P i) = 0) ∧
        {u : Fin 3 → R | ∀ i, aeval (Sum.elim (ρ ∘ C.exists_embedding_tensor_retraction co) (Sum.elim z (Fin.append b u))) (P i) = 0}.Subsingleton

end w_arith.PolynomialLinearAlgebra_1.Genus_1
