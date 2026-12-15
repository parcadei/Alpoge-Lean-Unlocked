module
public import P.CoeffHeight_M88948
public import P.GrowthDualityHypotheses_M48503

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1
open NumberField Height Module MvPolynomial w_arith.V.EffectiveForm_1

def differential_expression {r : ℕ} {L : Type} [Field L] (Λ : Finset (Fin (r + 1))) (b : Fin (r + 1)) (x : Fin (r + 1) → L)
    (c : Fin (r + 1) → L) (D : L → L) : L :=
  ∑ l, c l * if l ∈ Λ then D (x l / x b) / (x l / x b) else D (x l / x b)

def SmoothHomogeneousPresentation.homogeneous_presentation_relations (S : SmoothHomogeneousPresentation) {ι' : Type} (σ : ι' → MvPolynomial (Fin (S.r + 1)) S.k) {p : ℕ}
    (c : Fin p → Fin (S.r + 1) → Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.k) : Prop :=
  ∃ μ : Fin S.ω.g → Fin p → S.E, ∀ (L : Type) [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]
    (o : Fin (S.r + 1)) (x : Fin (S.r + 1) → L), S.ω.Λ o = ∅ → x o = 1 → (∀ i, aeval x (σ i) = 0) →
    S.ω.projective_chart_condition_1 o x ∧ ∀ D : Derivation S.E L L,
      (∀ a, S.ω.value_1 a o x D = ∑ i, μ a i • ∑ l, aeval x (c i o l) * D (x l)) ∧
      ∀ i b, x b ≠ 0 → ∑ l, aeval x (c i o l) * D (x l) =
        differential_expression (S.ω.Λ b) b x (fun l => aeval (fun j => x j / x b) (c i b l)) D

variable (G G' : ℕ → ℕ)

def number_field_tower_condition_5 : Prop :=
  ∀ (g : ℕ) (γ ι E : Type) [Fintype γ] [Fintype ι] [DecidableEq ι] [Field E] [CharZero E] [IsAlgClosed E]
    [Algebra.IsAlgebraic ℚ E] (c : γ → E) (x : ι → E), Fintype.card γ + Fintype.card ι ≤ g →
    ∃ (m : ℕ) (K K₀ : Type) (_ : Field K) (_ : CharZero K) (_ : Field K₀) (_ : Algebra E K₀) (W : γ ⊕ ι → K)
      (U : Finset γ) (T : Finset ι) (h_loc_13854 : ι → K₀) (D : T → Derivation ℚ K K) (D₀ : T → Derivation E K₀ K₀)
      (z : w_arith.V.FieldValuedPoint K K₀),
      let v : U ⊕ T → K := Sum.elim (fun j => W (.inl j)) fun t => W (.inr t)
      g ≤ m ∧ G^[30] m ≤ G' g ∧ gen W = ⊤ ∧ AlgebraicIndependent ℚ v ∧ (∀ i, Alg_102 m v (W i)) ∧
      (∀ t, (∀ j, D t (W (.inl j)) = 0) ∧ ∀ t' : T, D t (W (.inr t')) = if t = t' then 1 else 0) ∧
      Specialises_1 W (Sum.elim c x) ∧
      (∀ h : MvPolynomial (γ ⊕ ι) ℤ, Bounded_1 (G^[30] m) h → aeval W h ≠ 0 → aeval (Sum.elim c x) h ≠ 0) ∧
      IntermediateField.adjoin E (Set.range h_loc_13854) = ⊤ ∧ IsTranscendenceBasis E (fun t : T => h_loc_13854 t) ∧
      is_specialization_over E h_loc_13854 x ∧ (∀ j, z.val (W (.inl j)) = algebraMap E K₀ (c j)) ∧ (∀ l, z.val (W (.inr l)) = h_loc_13854 l) ∧
      (∀ t, ∀ a ∈ z.A, D t a ∈ z.A ∧ z.val (D t a) = D₀ t (z.val a)) ∧
      ∀ a, Alg_102 (G^[25] m) v a → a ∈ z.A ∧ (a ≠ 0 → z.val a ≠ 0)

def projective_height_bound : Prop :=
  ∀ (g r p : ℕ) (γ K : Type) [Fintype γ] [Field K] [CharZero K] (W : γ ⊕ Fin (r + 1) → K) (U : Finset γ)
    (T : Finset (Fin (r + 1))) (D : T → Derivation ℚ K K) (Λ : Fin (r + 1) → Finset (Fin (r + 1))) (o : Fin (r + 1))
    (q : Fin p → Fin (r + 1) → Fin (r + 1) → MvPolynomial (γ ⊕ Fin (r + 1)) ℤ) (J : Option T → T → Fin p),
    let v : U ⊕ T → K := Sum.elim (fun j => W (.inl j)) fun t => W (.inr t)
    let ξ : Fin (r + 1) → K := fun l => W (.inr l)
    let w : Fin p → T → K := fun i t => ∑ l, aeval W (q i o l) * D t (ξ l)
    let f : Option T → K := fun s => (Matrix.of fun t t' => w (J s t) t').det
    Fintype.card γ + r + p + 1 ≤ g → gen W = ⊤ → AlgebraicIndependent ℚ v → (∀ i, Alg_102 g v (W i)) →
    (∀ t, (∀ j, D t (W (.inl j)) = 0) ∧ ∀ t' : T, D t (ξ t') = if t = t' then 1 else 0) →
    (∀ i b l, Bounded_1 g (q i b l)) → ξ o = 1 →
    (∀ b, ξ b ≠ 0 → (∀ l ∈ Λ b, ξ l ≠ 0) ∧ ∀ i t, w i t = differential_expression (Λ b) b ξ
      (fun l => aeval (Sum.elim (fun j => W (.inl j)) fun j => ξ j / ξ b) (q i b l)) (D t)) →
    f none ≠ 0 → (Matrix.of fun s t : T => D t (f (some s) / f none)).det ≠ 0 →
    ∃ h : MvPolynomial (γ ⊕ Fin (r + 1)) ℤ, Bounded_1 (G g) h ∧ aeval W h ≠ 0 ∧
      ∀ (F : Type) [Field F] [NumberField F] (c : γ → F) (x : Fin (r + 1) → F), Specialises_1 W (Sum.elim c x) →
        aeval (Sum.elim c x) h ≠ 0 → ∀ V : Finset (FinitePlace F), (∀ u ∉ V, finite_place_coordinate_condition_1 Λ u x) →
        logHeight x ≤ G g * (∑ u ∈ V, Real.log (Ideal.absNorm u.maximalIdeal.asIdeal) + ∑ j, logHeight₁ (c j)) +
          G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def intermediate_extension_condition_4 : Prop :=
  ∀ (S : SmoothHomogeneousPresentation) (K : Type) [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K] (P : S.G.FieldValuedPoint K),
    S.projective_polynomial_condition P → ∀ D ≠ 0, derivation_coordinate_condition_1 (fun D : Derivation S.E K K => S.point_derivation_coordinate D P) D → Infinite (S.point_subgroup P)

def number_field_extension_condition_22 : Prop :=
  ∀ (S : SmoothHomogeneousPresentation) (g p : ℕ) (ι' : Type) [Fintype ι'] (σ : ι' → MvPolynomial (Fin (S.r + 1)) S.k)
    (c : Fin p → Fin (S.r + 1) → Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.k), Homogeneous_1 σ → S.homogeneous_presentation_relations σ c →
    Fintype.card ι' + S.r + p ≤ g → (∀ i, (σ i).totalDegree ≤ g) → (∀ i b l, (c i b l).totalDegree ≤ g) →
    ∀ (z : Fin (S.r + 1) → S.k) (P : S.G.FieldValuedPoint S.E), P.BaseChangeCompatibility (fun l => algebraMap S.k S.E (z l)) → P.power_series_evaluation_condition σ →
      (∃ H : AddSubgroup (S.G.FieldValuedPoint S.E), Infinite H ∧ ∀ b ∈ H, (P + b).power_series_evaluation_condition σ) ∨
        logHeight z ≤ G g * (S.ω.filtered_finite_place_log_norm_sum z + ∑ i, coeffHeight_1 (σ i) + ∑ a, ∑ b, ∑ l, coeffHeight_1 (c a b l)) +
          G (g + finrank ℚ S.k) * (1 + Real.log |(discr S.k : ℝ)|)

def arithmetic_descent_condition_1 : Prop :=
  ∀ (g m : ℕ) (F ι κ : Type) [Field F] [NumberField F] [Fintype ι] [Fintype κ] (f : κ → MvPolynomial ι F),
    Fintype.card ι + Fintype.card κ + m ≤ g → (∀ i, (f i).IsHomogeneous m) →
    (∀ x : ι → AlgebraicClosure F, (∀ i, aeval x (f i) = 0) → x = 0) → ∀ b, ∃ (N : ℕ) (a : κ → MvPolynomial ι F),
      ∑ i, a i * f i = X b ^ N ∧ ∀ i, (a i).totalDegree ≤ G g ∧
        coeffHeight_1 (a i) ≤ G g * (∑ j, coeffHeight_1 (f j) + finrank ℚ F)

def number_field_extension_condition_2 : Prop :=
  ∀ (S : SmoothHomogeneousPresentation) (g m n : ℕ) (σ : Fin m → MvPolynomial (Fin (S.r + 1)) S.k)
    (law : Fin n → Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) S.k), (∀ b, S.ω.Λ b = ∅) →
    Homogeneous_1 σ → (∀ y : Fin (S.r + 1) → S.E, y ≠ 0 → (∀ i, aeval y (σ i) = 0) → ∃ P : S.G.FieldValuedPoint S.E, P.BaseChangeCompatibility y) →
    (∀ (P Q : S.G.FieldValuedPoint S.E) x y, P.power_series_evaluation_condition σ → Q.power_series_evaluation_condition σ → P.BaseChangeCompatibility x → Q.BaseChangeCompatibility y → (∃ j l, aeval (Sum.elim x y) (law j l) ≠ 0) ∧
      ∀ j l, aeval (Sum.elim x y) (law j l) ≠ 0 → (P - Q).BaseChangeCompatibility fun l => aeval (Sum.elim x y) (law j l)) →
    m + n + S.r ≤ g → (∀ i, (σ i).totalDegree ≤ g) → (∀ j l, (law j l).totalDegree ≤ g) →
    ∃ c : Fin (S.r + 1) → Fin (S.r + 1) → Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.k, S.homogeneous_presentation_relations σ c ∧
      ∀ i b l, (c i b l).totalDegree ≤ G g ∧
        coeffHeight_1 (c i b l) ≤ G g * (∑ i, coeffHeight_1 (σ i) + ∑ j, ∑ l, coeffHeight_1 (law j l) + finrank ℚ S.k)

def field_tower_compatibility : Prop := ∀ G G', Num_100 G → GrowthDualityHypotheses G → growth_duality_valuation_comparison G G' → number_field_tower_condition_5 G G'
def projective_height_bound_of_valuation_data : Prop := ∀ G G', theta_locus_at 1 G G' → GrowthDualityHypotheses G → projective_height_bound G'
def is_intermediate_number_field_1 : Prop := intermediate_field_of_derivation_constants → subfield_derivation_condition → fiber_difference_membership → intermediate_extension_condition_4
def is_intermediate_number_field : Prop := intermediate_extension_condition_4 → ∀ G G' G'', theta_locus_at 1 G G' → theta_locus_at 1 G' G'' → GrowthDualityHypotheses G →
  number_field_tower_condition_5 G G' → projective_height_bound G → number_field_extension_condition_22 G''
def is_finite_subextension : Prop := ∀ G, number_field_extension_condition_22 G → effective_faltings_bounds G (faltings_coset_bound G)
def subfield_growth_condition_1 : Prop := ∀ G G', theta_locus_at 1 G G' → arithmetic_descent_condition_1 G'
def number_field_extension_hypothesis_6 : Prop := ∀ G G', theta_locus_at 1 G G' → arithmetic_descent_condition_1 G → number_field_extension_condition_2 G'

end Corollaries_1.LogCotangent_1
