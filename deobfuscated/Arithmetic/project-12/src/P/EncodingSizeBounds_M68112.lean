import P.FieldValuedPoint_M60413

noncomputable section
namespace w_arith.LevelSeven_1
open Classical w_arith.PolyValuations w_arith.BaseValGeom Polynomial IntermediateField

section SmoothCenterResolutionWithNormalizedGap
def naturalRadical_1 (m : ℕ) : ℕ := ∏ p ∈ m.primeFactors, p
def primitive_zero_sum_radical_bound : Prop := ∀ n : ℕ, 3 ≤ n → ∀ ε > (0 : ℝ), ∃ (G : MvPolynomial (Fin n) ℤ) (e : ℕ) (C : ℝ),
  G.IsHomogeneous e ∧ ¬ (∑ i, MvPolynomial.X i) ∣ G ∧
  ∀ a : Fin n → ℤ, ∑ i, a i = 0 → Finset.univ.gcd a = 1 → (∀ i, a i ≠ 0) → MvPolynomial.eval a G ≠ 0 →
    ∀ i, |(a i : ℝ)| ≤ C * (naturalRadical_1 (∏ j, a j).natAbs : ℝ) ^ (1 + ε)
def differential_exactness (f : ℤ[X]) (a b : ℤ) : ℤ :=
  ∑ i ∈ Finset.range (f.natDegree + 1), f.coeff i * a ^ i * b ^ (f.natDegree - i)
def differential_exactness_dedekind_property : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ ε > (0 : ℝ), ∃ c > (0 : ℝ), ∀ a b : ℤ, IsCoprime a b →
    b * differential_exactness f a b ≠ 0 →
      c * max |(a : ℝ)| |(b : ℝ)| ^ ((f.natDegree : ℝ) - 1 - ε) ≤ (naturalRadical_1 (b * differential_exactness f a b).natAbs : ℝ)
end SmoothCenterResolutionWithNormalizedGap

def system_label_condition {R : Type} [AddCommGroup R] (s : Fin 4 → R) : Prop :=
  ∑ i, s i = 0 ∧ (∀ i, s i ≠ 0) ∧ ∀ i j, i ≠ j → s i + s j ≠ 0

def rational_abc_condition : Prop := {s : Fin 4 → ℤ | system_label_condition s ∧ Finset.univ.gcd s = 1 ∧ (∀ i, Odd (s i)) ∧
  ∀ i (l : ℕ), l.Prime → (l : ℤ) ∣ s i → (l : ℤ) ^ 7 ∣ s i}.Finite
def rational_abc_bound_1 : Prop := {s : Fin 4 → ℤ | ∑ i, s i = 0 ∧ (∀ i j, i ≠ j → IsCoprime (s i) (s j)) ∧
  ∀ i (l : ℕ), l.Prime → (l : ℤ) ∣ s i → (l : ℤ) ^ 7 ∣ s i}.Finite
def valuation_extension_condition_2 : Prop := ∀ c : Fin 4 → ℤ, {s : Fin 4 → ℤ | system_label_condition s ∧ ∃ (x : Fin 4 → ℤ) (k : Fin 4 → ℕ),
  (∀ i, 7 ≤ k i ∧ s i = c i * x i ^ k i) ∧ Finset.univ.gcd x = 1 ∧
  ((∀ i j, k i = 8 → k j = 8 → i = j) ∨ ∀ i, Odd (s i))}.Finite

def Cone (T : Fin 4 → Set ℕ) : Prop := ∀ i, 0 ∈ T i ∧ ∀ n ∈ T i, (n = 0 ∨ 7 ≤ n) ∧ ∀ e, e * n ∈ T i
def EncodingSizeBounds (M : ℕ) (T : Fin 4 → Set ℕ) : Set (Fin 4 → ℤ) := {s | system_label_condition s ∧ Finset.univ.gcd s = 1 ∧
  ∀ i (l : ℕ), l.Prime → ¬ l ∣ M → padicValInt l (s i) ∈ T i}
def PrescribedLocalFactors {L : Type} [Field L] [Algebra ℚ L] (u : Fin 4 → L) (S : Set (Fin 4 → ℤ)) : Prop :=
  system_label_condition u ∧ u 0 = 1 ∧ {r : Fin 4 → ℚ | (∃ s ∈ S, r = fun i => (s i : ℚ) / s 0) ∧
    ∃ O ∈ poi_100 ℚ L, ∀ i, O.valuation (u i - algebraMap ℚ L (r i)) < 1}.Infinite
def BoundedFiltration {L : Type} [Field L] [Algebra ℚ L] (u : Fin 4 → L) (T : Fin 4 → Set ℕ) : Prop :=
  ∀ v : Valuation L Γ, Place_1 ℚ v → ∀ i, (valuation_pow_degree_le_of_total_degree_le v u i).toNat ∈ T i
def quadruple_transfer_condition (Q : ∀ {L : Type} [Field L] [Algebra ℚ L], (Fin 4 → L) → Prop) : Prop :=
  ∀ (L : Type) [Field L] [Algebra ℚ L] (f : ℚ[X]) (t y : L) (u : Fin 4 → L), Squarefree f → f.natDegree = 3 →
    polynomial_point_condition f t y → Q u

def rational_abc_inequality_5 : Prop := quadruple_transfer_condition fun u => ∀ k : Fin 4 → ℕ, (∀ i, 7 ≤ k i ∧ k i ≤ 14) →
  (∀ i j, k i = 8 → k j = 8 → i = j) → (1 : ℚ) / 2 ≤ ∑ i, 1 / (k i : ℚ) →
  BoundedFiltration u (fun i => {n | k i ∣ n}) → ¬ PrescribedLocalFactors u Set.univ
def not_odd_local_factors_of_seven_gap : Prop := quadruple_transfer_condition fun u => BoundedFiltration u (fun _ => {n | n = 0 ∨ 7 ≤ n}) →
  ¬ PrescribedLocalFactors u {s | ∀ i, Odd (s i)}
def rational_abc_bound_3 : Prop := quadruple_transfer_condition fun u => ∀ k : Fin 4 → ℕ, (∀ i, 7 ≤ k i) → ∑ i, 1 / (k i : ℚ) < 1 / 2 →
  BoundedFiltration u (fun i => {n | n = 0 ∨ k i ≤ n}) → ¬ PrescribedLocalFactors u Set.univ

def GaloisEquivariantPlaneData : Prop := ∀ (M : ℕ) (T : Fin 4 → Set ℕ) (S : Set (Fin 4 → ℤ)), M ≠ 0 → Cone T → S ⊆ EncodingSizeBounds M T →
  S.Infinite → ∃ (L : Type) (_ : Field L) (_ : Algebra ℚ L) (u : Fin 4 → L), field_algebra_condition_11 ℚ L ∧ PrescribedLocalFactors u S
def not_encoded_local_factors_of_adjoin_eq_top : Prop := ∀ (M : ℕ) (T : Fin 4 → Set ℕ) (L : Type) [Field L] [Algebra ℚ L] (t : L) (u : Fin 4 → L),
  M ≠ 0 → Cone T → ℚ⟮t⟯ = ⊤ → ¬ PrescribedLocalFactors u (EncodingSizeBounds M T)
def ideal_growth_bound : Prop := quadruple_transfer_condition fun u => ∀ (M : ℕ) (T : Fin 4 → Set ℕ), M ≠ 0 → Cone T → PrescribedLocalFactors u (EncodingSizeBounds M T) →
  BoundedFiltration u T

def galois_plane_data_of_integral_zero_bounds : Prop := primitive_zero_sum_radical_bound → Mordell_1 → fueter_polya_condition → GaloisEquivariantPlaneData
def rational_abc_inequality : Prop := differential_exactness_dedekind_property → square_corner_absolute_value_condition → not_encoded_local_factors_of_adjoin_eq_top
def residue_ring_linear_independence_condition : Prop := differential_exactness_dedekind_property → ideal_growth_bound
def effective_rational_abc : Prop := regular_derivation_at_two_spec → excludes_binary_exponent_divisibility → rational_abc_inequality_5
def rational_radical_bound : Prop := regular_derivation_at_two_spec → intermediate_field_continuity_1 → weighted_valuation_condition_2 → not_odd_local_factors_of_seven_gap
def uniform_rational_abc : Prop := regular_derivation_at_two_spec → rational_abc_bound_3
def full_of_binary_value_condition : Prop := GaloisEquivariantPlaneData → not_encoded_local_factors_of_adjoin_eq_top → ideal_growth_bound → not_odd_local_factors_of_seven_gap → rational_abc_condition ∧ rational_abc_bound_1
def ring_of_integers_condition : Prop := GaloisEquivariantPlaneData → not_encoded_local_factors_of_adjoin_eq_top → ideal_growth_bound → not_odd_local_factors_of_seven_gap → rational_abc_inequality_5 → rational_abc_bound_3 → valuation_extension_condition_2

end w_arith.LevelSeven_1
