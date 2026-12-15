import P.InvariantSiegelFamily_M53115
import P.ModelLiftingPrinciples_M90662

noncomputable section

namespace w_arith.PolynomialLinearAlgebra_1.Cone
open MvPolynomial NumberField Height Module Real w_arith.V.EffectiveForm_1 residue_model_polynomial_vector_condition DenseRationalPlaceSystem

abbrev Place_1 (F : Type) [Field F] [NumberField F] : Type := InfinitePlace F ⊕ FinitePlace F

namespace Place_1
variable {F : Type} [Field F] [NumberField F]

def norm : Place_1 F → F → ℝ
  | .inl v, x => v x ^ v.mult
  | .inr v, x => v x

def log_residue_norm : Place_1 F → ℝ
  | .inl _ => 0
  | .inr v => log (Ideal.absNorm v.maximalIdeal.asIdeal)

def bound (w : Place_1 F) (N : ℕ+) : ℝ := max (w.norm ((N : ℕ) : F)) (w.norm ((N : ℕ) : F))⁻¹

open Classical in
def local_height_1 {ι : Type} (w : Place_1 F) (u : ι → F) : ℝ := if ∃ i, w.norm (u i) ≠ 1 then w.log_residue_norm else 0
end Place_1

def counting_profile_condition_factorial (g : ℕ) : ℕ+ := ⟨g.factorial, g.factorial_pos⟩

structure AbsoluteValueExtensionPoint (K F : Type) [Field K] [Field F] where
  A : Subring K
  φ : A →+* F

open Classical in
def AbsoluteValueExtensionPoint.val {K F : Type} [Field K] [Field F] (z : AbsoluteValueExtensionPoint K F) (y : K) : F := if h : y ∈ z.A then z.φ ⟨y, h⟩ else 0

section
variable (F : Type) {E : Type} [Field F] [Field E] [Algebra F E]

def adjoin_values_realized_in_base (v : E → ℝ) (T : Set E) : Prop := ∀ a ∈ IntermediateField.adjoin F T, ∃ b : F, v a = v (algebraMap F E b)

def RootTranslationBounds [NumberField E] (v : FinitePlace E) (c : ℝ) : Prop :=
  ∃ a ≠ (0 : F), v (algebraMap F E a) < 1 ∧ c ≤ Place_1.log_residue_norm (.inr v) + log (v (algebraMap F E a))
end

namespace Mie_100
variable {n : ℕ} (X : Mie_100 n) {E : Type} [Field E] (z : AbsoluteValueExtensionPoint X.K E)

def DifferentialCoordinateSystem (e : ℕ) : Prop := ∀ f, Alg_102 e X.τ f → f ∈ z.A
def IntegralDifferentialBasis (s : ℕ) (u : Fin n → X.K) : Prop := (∀ l, Alg_102 s X.τ (u l)) ∧ derivation_height X.D u ≠ 0
def Over (F : Type) [Field F] [Algebra F E] (s : ℕ) : Prop := n ≤ s ∧ (∀ l, z.val (X.τ l) ∈ (algebraMap F E).range) ∧
  ∃ (r : ℕ) (w : Fin r → X.K), X.Inv_100 s w ∧ gen w = ⊤ ∧ IntermediateField.adjoin F (Set.range (z.val ∘ w)) = ⊤

variable [NumberField E]

def height_1 : ℝ := logHeight (Fin.cons 1 (z.val ∘ X.τ) : Fin (n + 1) → E)
def place_vector_norm (w : Place_1 E) (u : Fin n → X.K) : ℝ := log (w.norm (z.val (derivation_height X.D u))) - w.local_height_1 (z.val ∘ u)
def evaluation_at_injective_places (w : Place_1 E) (m : ℕ) (b : X.K) : ℝ := log⁺ (w.norm (z.val b)) + 2 * m * ∑ l, log⁺ (w.norm (z.val (X.τ l)))
def EtaleSolution (P : ∀ {r : ℕ}, (Fin r → X.K) → ℕ → X.K → Prop) (val : X.K → E) (w : Place_1 E) (s m : ℕ) (b : X.K) : Prop :=
  b ≠ 0 ∧ Alg_102 s X.τ b ∧ ∃ (r : ℕ) (t : Fin r → X.K), X.Inv_100 s t ∧ (∀ j, w.norm (val (t j)) ≤ 1) ∧ P t m b
def local_vojta_condition (F : Type) [Field F] [Algebra F E] (v : FinitePlace E) (s m : ℕ) (b : X.K) : Prop :=
  ∃ (Y : Mie_100 n) (ι : Y.K →+* X.K) (r : ℕ) (w : Fin r → Y.K) (b' : Y.K), ι ∘ Y.τ = X.τ ∧ Y.Inv_100 s w ∧ gen w = ⊤ ∧
    adjoin_values_realized_in_base F v (Set.range (z.val ∘ ι ∘ w)) ∧ ι b' = b ∧ Y.EtaleSolution Y.bounded_frame_representation (z.val ∘ ι) (.inr v) s m b'
end Mie_100

def AbsoluteValueExtensionLaws : Prop := ∀ (F : Type) [Field F] [NumberField F],
  (∀ (w : Place_1 F) (x y : F), w.norm (x * y) = w.norm x * w.norm y ∧ w.norm x⁻¹ = (w.norm x)⁻¹ ∧ 0 ≤ w.norm x ∧
    (w.norm x = 0 ↔ x = 0) ∧ w.norm (x + y) ≤ w.bound 2 * max (w.norm x) (w.norm y)) ∧
  (∀ (w : Place_1 F) (N N' : ℕ+), 1 ≤ w.bound N ∧ w.bound (N * N') = w.bound N * w.bound N' ∧ 0 ≤ w.log_residue_norm ∧
    (w.bound N ≠ 1 → w.log_residue_norm ≤ log (w.bound N))) ∧
  (∀ x : F, x ≠ 0 → {w : Place_1 F | w.norm x ≠ 1}.Finite ∧ ∑ᶠ w : Place_1 F, log (w.norm x) = 0) ∧
  (∀ N : ℕ+, ∑ᶠ w : Place_1 F, log (w.bound N) = 2 * finrank ℚ F * log (N : ℕ)) ∧
  ∀ (ι : Type) [Fintype ι] (x : ι → F), x ≠ 0 → logHeight x = ∑ᶠ w : Place_1 F, log (⨆ i, w.norm (x i))

def absolute_value_valuation_compatibility : Prop := ∀ (E : Type) [Field E] [NumberField E] (v : FinitePlace E),
  (∃ ϖ ≠ (0 : E), v ϖ < 1 ∧ log (v ϖ) = -Place_1.log_residue_norm (.inr v) ∧ ∀ x, v x < 1 → v x ≤ v ϖ) ∧
  ∀ (F : Type) [Field F] [NumberField F] [Algebra F E], ∃ (w : FinitePlace F) (k : ℕ), 0 < k ∧ v ∈ exists_field_extension_of_integral E {w} ∧
    ∀ x, v (algebraMap F E x) = w x ^ k

def insert_simple_root_preserves_height_condition : Prop := ∀ (F E : Type) [Field F] [Field E] [NumberField E] [Algebra F E] (v : FinitePlace E)
  (T : Set E) (θ : E) (P : Polynomial E), adjoin_values_realized_in_base F v T → P.Monic →
  (∀ i, P.coeff i ∈ IntermediateField.adjoin F T ∧ v (P.coeff i) ≤ 1) → P.eval θ = 0 → v (P.derivative.eval θ) = 1 →
    adjoin_values_realized_in_base F v (insert θ T)

def local_sum_add_base_le_bound : Prop := ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [IsGalois F E]
  (S : Set (FinitePlace F)) (N : ℕ), S.Finite → 0 < N → ∃ c : FinitePlace E → ℝ, c.support.Finite ∧
    (∀ v, (v ∈ exists_field_extension_of_integral E S ∨ v (N : E) ≠ 1 → c v = Place_1.log_residue_norm (.inr v)) ∧ (adjoin_values_realized_in_base F v Set.univ → 0 ≤ c v) ∧
      ∀ c', RootTranslationBounds F v c' → c' ≤ c v) ∧
    ∑ᶠ v, c v + log |(discr E : ℝ)| ≤
      finrank F E * (finite_place_set_weight S + log |(discr F : ℝ)|) + finrank ℚ E * (log N + log (finrank F E))

variable (G : ℕ → ℕ)

def vojta_height_condition_3 : Prop := ∀ (s n r : ℕ) (X : Mie_100 n) (x : Fin (r + 1) → X.K), x 0 = 1 → (∀ b, x b ≠ 0) → gen x = ⊤ →
  (∀ l, ∃ b, x b = X.τ l) → X.Inv_100 s x → ∀ (E : Type) [Field E] [NumberField E] (z : AbsoluteValueExtensionPoint X.K E),
  X.DifferentialCoordinateSystem z (G (s + finrank ℚ E)) → Exceptional_1 (G (s + finrank ℚ E)) (z.val ∘ X.τ) ∨ ∀ ℓ : Place_1 E → ℝ,
    ℓ.support.Finite → (∀ w, ∃ u, X.IntegralDifferentialBasis s u ∧ ℓ w ≤ X.place_vector_norm z w u + log (w.bound (counting_profile_condition_factorial s))) →
      ∑ᶠ w, ℓ w ≤ 1 / (s + 1) * logHeight (z.val ∘ x) + (log |(discr E : ℝ)| + G (s + finrank ℚ E))

def vojta_approximation_condition : Prop := ∀ (s n m : ℕ) (X : Mie_100 n) (b : X.K) (E : Type) [Field E] [NumberField E] (z : AbsoluteValueExtensionPoint X.K E)
  (w : Place_1 E), polynomial_direction_condition_1 s X.τ → m ≤ s → X.DifferentialCoordinateSystem z (G s) →
  (X.EtaleSolution X.valuation_subring_derivation_condition z.val w s m b → ∃ u, X.IntegralDifferentialBasis (G s) u ∧
    log (w.norm (z.val b)) ≤ m * (X.place_vector_norm z w u + w.log_residue_norm) + log (w.bound (counting_profile_condition_factorial (G s)))) ∧
  (X.EtaleSolution X.bounded_frame_representation z.val w s m b → ∃ u, X.IntegralDifferentialBasis (G s) u ∧
    log (w.norm (z.val b)) ≤ m * X.place_vector_norm z w u + log (w.bound (counting_profile_condition_factorial (G s))) + X.evaluation_at_injective_places z w m b / (s + 1))

def ded_100 : Prop := ∀ (s n : ℕ) (X : Mie_100 n) (E : Type) [Field E] (z : AbsoluteValueExtensionPoint X.K E), n ≤ s → X.DifferentialCoordinateSystem z (G s) →
  ¬ Exceptional_1 s (z.val ∘ X.τ) ∧ (∀ x ≠ (0 : X.K), Alg_102 s X.τ x → z.val x ≠ 0 ∧ z.val x⁻¹ = (z.val x)⁻¹) ∧
  ∀ (ι : Type) [Fintype ι] (w : ι → X.K), (∀ i, Alg_102 s X.τ (w i)) →
    (∀ p : MvPolynomial ι ℤ, z.val (aeval w p) = aeval (z.val ∘ w) p ∧
      (Bounded_1 s p → aeval (z.val ∘ w) p = 0 → aeval w p = 0)) ∧
    (Fintype.card ι ≤ s → ∀ x ∈ gen w, Alg_102 s X.τ x → z.val x ∈ Subfield.closure (Set.range (z.val ∘ w)))

def padic_direction_condition : Prop := ∀ (s n : ℕ) (X : Mie_100 n) (E : Type) [Field E] [NumberField E] (z : AbsoluteValueExtensionPoint X.K E), n ≤ s →
  X.DifferentialCoordinateSystem z (G s) → ∃ c : Place_1 E → ℝ, c.support.Finite ∧ ∑ᶠ w, c w ≤ G s * (finrank ℚ E + X.height_1 z) ∧
    ∀ w, 0 ≤ c w ∧ ∀ x, Alg_102 s X.τ x → log (w.norm (z.val x)) ≤ c w

def exists_basis_change_with_small_factor : Prop := ∀ (s n : ℕ) (X : Mie_100 n) (E : Type) [Field E] [NumberField E] (z : AbsoluteValueExtensionPoint X.K E) (v : FinitePlace E)
  (u : Fin n → X.K) (x : X.K), polynomial_direction_condition_1 s X.τ → X.DifferentialCoordinateSystem z (G s) → v ((G s).factorial : E) = 1 → X.IntegralDifferentialBasis s u →
  (∀ l, v (z.val (u l)) = 1) → Alg_102 s X.τ x → 1 < v (z.val x) → ∃ u' c, X.IntegralDifferentialBasis (G s) u' ∧ c ∈ gen u ∧
    Alg_102 (G s) X.τ c ∧ derivation_height X.D u = c * derivation_height X.D u' ∧ v (z.val c) < 1

def vojta_proximity_condition : Prop := ∀ (s n : ℕ) (X : Mie_100 n) (F E : Type) [Field F] [Field E] [NumberField E] [Algebra F E]
  (z : AbsoluteValueExtensionPoint X.K E) (v : FinitePlace E), X.Over z F s → X.DifferentialCoordinateSystem z (G s) →
  (∀ x, Alg_102 (G s) X.τ x → v (z.val x) ≤ 1) → adjoin_values_realized_in_base F v Set.univ

def vojta_discriminant_condition : Prop := ∀ (s n m : ℕ) (X : Mie_100 n) (b : X.K) (F E : Type) [Field F] [Field E] [NumberField E]
  [Algebra F E] (z : AbsoluteValueExtensionPoint X.K E) (v : FinitePlace E), n ≤ s → m ≤ s → X.DifferentialCoordinateSystem z (G s) →
  v ((G s).factorial : E) = 1 → X.local_vojta_condition z F v s m b → ∃ u c, X.IntegralDifferentialBasis (G s) u ∧
    adjoin_values_realized_in_base F v (Set.range (z.val ∘ u)) ∧ (c = 0 ∧ (∀ l, v (z.val (u l)) = 1) ∨ RootTranslationBounds F v c) ∧
      log (v (z.val b)) ≤ m * (X.place_vector_norm z (.inr v) u + c) + X.evaluation_at_injective_places z (.inr v) m b / (s + 1)

def LocalFieldTower : Prop := ∀ (s n m : ℕ) (X : Mie_100 n) (b : X.K) (F E : Type) [Field F] [Field E] [NumberField E]
  [Algebra F E] (z : AbsoluteValueExtensionPoint X.K E) (v : FinitePlace E), X.Over z F s → m ≤ s → X.DifferentialCoordinateSystem z (G s) →
  v ((G s).factorial : E) = 1 → X.local_vojta_condition z F v s m b → ∃ u c, X.IntegralDifferentialBasis (G s) u ∧
    (c = 0 ∧ adjoin_values_realized_in_base F v Set.univ ∨ RootTranslationBounds F v c) ∧
      log (v (z.val b)) ≤ m * (X.place_vector_norm z (.inr v) u + c) + X.evaluation_at_injective_places z (.inr v) m b / (s + 1)

def vojta_exceptional_set_condition : Prop := ∀ (s n : ℕ) (X : Mie_100 n) (E : Type) [Field E] [NumberField E] (z : AbsoluteValueExtensionPoint X.K E), polynomial_direction_condition_1 s X.τ →
  finrank ℚ E ≤ s → X.DifferentialCoordinateSystem z (G s) → ∀ ℓ : Place_1 E → ℝ, ℓ.support.Finite →
    (∀ w, ∃ u, X.IntegralDifferentialBasis s u ∧ ℓ w ≤ X.place_vector_norm z w u + log (w.bound (counting_profile_condition_factorial s))) →
      ∑ᶠ w, ℓ w ≤ X.height_1 z / (s + 1) + log |(discr E : ℝ)| + G s

def vojta_amplitude_condition : Prop := ∀ s : ℕ, ∃ N : ℕ, s.factorial ∣ N ∧ ∀ (n m : ℕ) (X : Mie_100 n) (F E : Type) [Field F]
  [NumberField F] [Field E] [NumberField E] [Algebra F E] [IsGalois F E] (z : AbsoluteValueExtensionPoint X.K E) (S : Set (FinitePlace F))
  (b : Place_1 E → X.K), X.Over z F s → 0 < m → m ≤ s → finrank ℚ E ≤ s → X.DifferentialCoordinateSystem z (G s) → S.Finite →
  {w : Place_1 E | w.norm (z.val (b w)) ≠ 1}.Finite → (∀ v, X.EtaleSolution X.valuation_subring_derivation_condition z.val (.inl v) s m (b (.inl v))) →
  (∀ v : FinitePlace E, (v ∈ exists_field_extension_of_integral E S ∨ v (N : E) ≠ 1 → X.EtaleSolution X.valuation_subring_derivation_condition z.val (.inr v) s m (b (.inr v))) ∧
    (v ∉ exists_field_extension_of_integral E S → v (N : E) = 1 → X.local_vojta_condition z F v s m (b (.inr v)))) →
    ∑ᶠ w : Place_1 E, log (w.norm (z.val (b w))) ≤
      m * (finrank F E * (finite_place_set_weight S + log |(discr F : ℝ)|)) + X.height_1 z + G s

def vojta_divisor_condition : Prop := number_field_absolute_value_condition_12 → extension_discriminant_place_bound → Curves_1.number_field_polynomial_degree_condition_2 → absolute_value_valuation_compatibility → local_sum_add_base_le_bound
def vojta_truncation_condition : Prop := absolute_value_valuation_compatibility → insert_simple_root_preserves_height_condition
def admissibility_core_hypothesis_1 : Prop := ∀ G G', Lift G G' → Pol_100.EquivariantRadialContraction G → ded_100 G'
def vojta_height_condition_1 : Prop := AbsoluteValueExtensionLaws → ∀ G G', Lift G G' → chart_good_locus G → ded_100 G → padic_direction_condition G'
def vojta_condition : Prop := polynomial_expansion_condition_2 → ∀ G G', Lift G G' → Pol_100.EquivariantRadialContraction G → ded_100 G → exists_basis_change_with_small_factor G'
def vojta_uniformity_condition : Prop := insert_simple_root_preserves_height_condition → ∀ G G', Lift G G' → Pol_100.EquivariantRadialContraction G → valuation_extension_bound G → ded_100 G →
  vojta_proximity_condition G'
def vojta_effectivity_condition : Prop := valuation_extension_property_3 → absolute_value_valuation_compatibility → ∀ G G', Lift G G' → Pol_100.EquivariantRadialContraction G → ded_100 G → vojta_approximation_condition G →
  vojta_discriminant_condition G'
def vojta_conjecture_2 : Prop := AbsoluteValueExtensionLaws → ∀ G G', Lift G G' → Pol_100.EquivariantRadialContraction G → ded_100 G → exists_basis_change_with_small_factor G → vojta_proximity_condition G →
  vojta_discriminant_condition G → LocalFieldTower G'
def vojta_degree_condition : Prop := AbsoluteValueExtensionLaws → absolute_height_condition_26 → ∀ G G', Lift G G' → ded_100 G → padic_direction_condition G → vojta_height_condition_3 G →
  vojta_exceptional_set_condition G'
def vojta_arithmetic_condition : Prop := AbsoluteValueExtensionLaws → valuation_extension_property_3 → local_sum_add_base_le_bound → ∀ G G', Lift G G' → padic_direction_condition G → vojta_approximation_condition G →
  LocalFieldTower G → vojta_exceptional_set_condition G → vojta_amplitude_condition G'

end w_arith.PolynomialLinearAlgebra_1.Cone
