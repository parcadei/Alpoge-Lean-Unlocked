module
public import P.Specialise_M96793

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1
open NumberField Height Module MvPolynomial IsDedekindDomain w_arith.AmpleCotangent_1
variable {k : Type} [Field k] {r : ℕ} {ι ι' : Type}

def Homogeneous_1 {L : Type} [Field L] (ρ : ι → MvPolynomial (Fin (r + 1)) L) : Prop :=
  ∀ i, ∃ e, (ρ i).IsHomogeneous e

def Interior_1 (Λ : Fin (r + 1) → Finset (Fin (r + 1))) {L : Type} [Field L] (x : Fin (r + 1) → L) : Prop :=
  ∃ o, Λ o = ∅ ∧ x o ≠ 0

def logValue_1 (M : ℕ) (c : Fin (r + 1) → MvPolynomial (Fin (r + 1)) k) (Λ : Finset (Fin (r + 1))) (b : Fin (r + 1))
    {L : Type} [Field L] [Algebra k L] (x y : Fin (r + 1) → L) : L :=
  (∑ l, aeval x (c l) * (if l ∈ Λ then x b / x l else 1) * y l) / x b ^ (M + 1)

structure HomogeneousCoefficientSystem (ρ : ι → MvPolynomial (Fin (r + 1)) k) where
  M : ℕ
  g : ℕ
  c : Fin g → Fin (r + 1) → Fin (r + 1) → MvPolynomial (Fin (r + 1)) k
  Λ : Fin (r + 1) → Finset (Fin (r + 1))
  homogeneous : ∀ a b l, (c a b l).IsHomogeneous M
  unit : ∀ (L : Type) [Field L] [Algebra k L] (x : Fin (r + 1) → L), (∀ i, aeval x (ρ i) = 0) → Interior_1 Λ x →
    ∀ b, x b ≠ 0 → ∀ l ∈ Λ b, x l ≠ 0
  split_coordinate_poly : ∀ (L : Type) [Field L] [Algebra k L] (x : Fin (r + 1) → L), (∀ i, aeval x (ρ i) = 0) → Interior_1 Λ x →
    ∀ a b, x b ≠ 0 → logValue_1 M (c a b) (Λ b) b x x = 0
  glue : ∀ (L : Type) [Field L] [Algebra k L] (x y : Fin (r + 1) → L), Tangent_1 ρ x y → Interior_1 Λ x →
    ∀ a b b', x b ≠ 0 → x b' ≠ 0 → logValue_1 M (c a b) (Λ b) b x y = logValue_1 M (c a b') (Λ b') b' x y

namespace HomogeneousCoefficientSystem
variable {ρ : ι → MvPolynomial (Fin (r + 1)) k} (ω : HomogeneousCoefficientSystem ρ)

def projective_chart_condition_1 (o : Fin (r + 1)) {L : Type} [Field L] [Algebra k L] (x : Fin (r + 1) → L) : Prop :=
  ω.Λ o = ∅ ∧ x o = 1 ∧ ∀ i, aeval x (ρ i) = 0

def value_1 (a : Fin ω.g) (o : Fin (r + 1)) {L : Type} [Field L] [Algebra k L] (x : Fin (r + 1) → L) (D : L → L) : L :=
  ∑ l, aeval x (ω.c a o l) * D (x l)

def IntegralSubsetMonomials : Prop :=
  ∀ (L : Type) [Field L] [Algebra k L] (o : Fin (r + 1)) (x : Fin (r + 1) → L), ω.projective_chart_condition_1 o x →
    ∀ D : Derivation k L L, (∀ a, ω.value_1 a o x D = 0) → ∀ l, D (x l) = 0

def Closed_1 : Prop :=
  ∀ (L : Type) [Field L] [Algebra k L] (o : Fin (r + 1)) (x : Fin (r + 1) → L), ω.projective_chart_condition_1 o x →
    ∀ a (D D' : Derivation k L L),
      D (ω.value_1 a o x D') - D' (ω.value_1 a o x D) = ω.value_1 a o x (⁅D, D'⁆ : Derivation k L L)

def dyadic_derivation_condition {E : Type} [Field E] [Algebra k E] (z : Fin (r + 1) → E) : Prop :=
  ∃ (o : Fin (r + 1)) (K : Type) (_ : Field K) (_ : Algebra E K) (ξ : Fin (r + 1) → K), ω.Λ o = ∅ ∧ z o ≠ 0 ∧
    ξ o = 1 ∧ IntermediateField.adjoin E (Set.range ξ) = ⊤ ∧ (∀ i, aeval ξ (map (algebraMap k E) (ρ i)) = 0) ∧
    (∀ q : MvPolynomial (Fin (r + 1)) E, aeval ξ q = 0 → eval (fun l => z l / z o) q = 0) ∧
    0 < finrank K (KaehlerDifferential E K) ∧
    finrank E (Submodule.span E (Set.range fun a =>
      ∑ l, aeval ξ (map (algebraMap k E) (ω.c a o l)) • KaehlerDifferential.D E K (ξ l))) =
      finrank K (KaehlerDifferential E K)

def filtered_finite_place_log_norm_sum {F : Type} [Field F] [NumberField F] (z : Fin (r + 1) → F) : ℝ :=
  ∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : ∀ o, ω.Λ o = ∅ → ∃ j, v.valuation F (z o) < v.valuation F (z j)),
    Real.log (Ideal.absNorm v.asIdeal)

def FieldValuedPoint (L : Type) [Field L] [Algebra k L] : Type :=
  {P : Projectivization L (Fin (r + 1) → L) // (∀ i, aeval P.rep (ρ i) = 0) ∧ Interior_1 ω.Λ P.rep}

def FieldValuedPoint.BaseChangeCompatibility {ω : HomogeneousCoefficientSystem ρ} {L : Type} [Field L] [Algebra k L] (P : ω.FieldValuedPoint L) (x : Fin (r + 1) → L) : Prop :=
  ∃ h : x ≠ 0, Projectivization.mk L x h = P.1

def FieldValuedPoint.power_series_evaluation_condition {ω : HomogeneousCoefficientSystem ρ} {E L : Type} [Field E] [Field L] [Algebra k L] [Algebra E L] (P : ω.FieldValuedPoint L)
    (σ : ι' → MvPolynomial (Fin (r + 1)) E) : Prop :=
  ∀ i, aeval P.1.rep (σ i) = 0

structure CompleteProjectiveAdditionLaws where
  group : ∀ (L : Type) [Field L] [Algebra k L], AddCommGroup (ω.FieldValuedPoint L)
  n : ℕ
  law : Fin n → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k
  complete : ∀ (L : Type) [Field L] [Algebra k L] (P Q : ω.FieldValuedPoint L) x y, P.BaseChangeCompatibility x → Q.BaseChangeCompatibility y →
    ∃ j l, aeval (Sum.elim x y) (law j l) ≠ 0
  sound : ∀ (L : Type) [Field L] [Algebra k L] (P Q : ω.FieldValuedPoint L) x y, P.BaseChangeCompatibility x → Q.BaseChangeCompatibility y → ∀ j l,
    aeval (Sum.elim x y) (law j l) ≠ 0 → ((group L).sub P Q).BaseChangeCompatibility fun l => aeval (Sum.elim x y) (law j l)
  invariant : ∀ (L : Type) [Field L] [Algebra k L] (P Q : ω.FieldValuedPoint L) x y z o o' h_arg_10390, P.BaseChangeCompatibility x → Q.BaseChangeCompatibility y →
    ((group L).sub P Q).BaseChangeCompatibility z → ω.projective_chart_condition_1 o x → ω.projective_chart_condition_1 o' y → ω.projective_chart_condition_1 h_arg_10390 z →
      ∀ a (D : Derivation k L L), ω.value_1 a h_arg_10390 z D = ω.value_1 a o x D - ω.value_1 a o' y D

def CompleteProjectiveAdditionLaws.FieldValuedPoint {ω : HomogeneousCoefficientSystem ρ} (_ : ω.CompleteProjectiveAdditionLaws) (L : Type) [Field L] [Algebra k L] : Type := ω.FieldValuedPoint L

instance {ω : HomogeneousCoefficientSystem ρ} (G : ω.CompleteProjectiveAdditionLaws) (L : Type) [Field L] [Algebra k L] : AddCommGroup (G.FieldValuedPoint L) :=
  G.group L

end HomogeneousCoefficientSystem

def Sized_1 (g : ℕ) (θ : k) (p : MvPolynomial (Fin (r + 1)) k) : Prop :=
  ∃ q, w_arith.V.EffectiveForm_1.Bounded_1 g q ∧ GeneratedCotangent_1.specialise_1 θ q = p

def effective_coset_condition_1 (g : ℕ) [NumberField k] (θ : k) [Fintype ι] (ρ : ι → MvPolynomial (Fin (r + 1)) k)
    (ω : HomogeneousCoefficientSystem ρ) : Prop :=
  IntermediateField.adjoin ℚ {θ} = ⊤ ∧
  (∃ μ : MvPolynomial Unit ℤ, μ ≠ 0 ∧ w_arith.V.EffectiveForm_1.Bounded_1 g μ ∧ aeval (fun _ => θ) μ = 0) ∧
  Fintype.card ι ≤ g ∧ r + 1 ≤ g ∧ ω.M ≤ g ∧ ω.g ≤ g ∧ (∀ i, Sized_1 g θ (ρ i)) ∧ ∀ a b l, Sized_1 g θ (ω.c a b l)

def effective_faltings_coset_bound_1 (A : ℕ → ℕ) (B : ℕ → ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (θ : k) (r : ℕ) (ι : Type) [Fintype ι]
    (ρ : ι → MvPolynomial (Fin (r + 1)) k), Homogeneous_1 ρ → ∀ ω : HomogeneousCoefficientSystem ρ, ω.IntegralSubsetMonomials → ω.Closed_1 →
    effective_coset_condition_1 g θ ρ ω → ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (z : Fin (r + 1) → F),
      (∀ i, aeval z (ρ i) = 0) → Interior_1 ω.Λ z → ¬ ω.dyadic_derivation_condition (fun l => algebraMap F (AlgebraicClosure F) (z l)) →
      logHeight z ≤ A g * ω.filtered_finite_place_log_norm_sum z + B g (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def growth_comparison (A : ℕ → ℕ) (B : ℕ → ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (θ : k) (r : ℕ) (ι ι' : Type) [Fintype ι] [Fintype ι']
    (ρ : ι → MvPolynomial (Fin (r + 1)) k), Homogeneous_1 ρ → ∀ (ω : HomogeneousCoefficientSystem ρ) (G : ω.CompleteProjectiveAdditionLaws), ω.IntegralSubsetMonomials →
    ω.Closed_1 → effective_coset_condition_1 g θ ρ ω → ∀ σ : ι' → MvPolynomial (Fin (r + 1)) k, Homogeneous_1 σ →
    Fintype.card ι + Fintype.card ι' ≤ g → (∀ i, Sized_1 g θ (σ i)) →
    ∀ (F E : Type) [Field F] [NumberField F] [Algebra k F] [Field E] [Algebra k E] [Algebra F E]
      [IsScalarTower k F E] [IsAlgClosure F E] (z : Fin (r + 1) → F) (P : G.FieldValuedPoint E),
      P.BaseChangeCompatibility (fun l => algebraMap F E (z l)) → P.power_series_evaluation_condition σ →
      (∃ H : AddSubgroup (G.FieldValuedPoint E), Infinite H ∧ ∀ b ∈ H, (P + b).power_series_evaluation_condition σ) ∨
        logHeight z ≤ A g * ω.filtered_finite_place_log_norm_sum z + B g (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def effective_faltings_cosets_3 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (r : ℕ) (ι ι' : Type) [Finite ι] [Finite ι']
    (ρ : ι → MvPolynomial (Fin (r + 1)) k), Homogeneous_1 ρ → ∀ (ω : HomogeneousCoefficientSystem ρ) (G : ω.CompleteProjectiveAdditionLaws), ω.IntegralSubsetMonomials →
    ω.Closed_1 → ∀ σ : ι' → MvPolynomial (Fin (r + 1)) k, Homogeneous_1 σ → ∃ (A : ℝ) (B : ℕ → ℝ),
    ∀ (F E : Type) [Field F] [NumberField F] [Algebra k F] [Field E] [Algebra k E] [Algebra F E]
      [IsScalarTower k F E] [IsAlgClosure F E] (z : Fin (r + 1) → F) (P : G.FieldValuedPoint E),
      P.BaseChangeCompatibility (fun l => algebraMap F E (z l)) → P.power_series_evaluation_condition σ →
      (∃ H : AddSubgroup (G.FieldValuedPoint E), Infinite H ∧ ∀ b ∈ H, (P + b).power_series_evaluation_condition σ) ∨
        logHeight z ≤ A * ω.filtered_finite_place_log_norm_sum z + B (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def effective_coset_index_condition (p : ∀ {r : ℕ}, (Fin (r + 1) → Finset (Fin (r + 1))) → Prop) : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (r : ℕ) (ι ι' : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k),
    Homogeneous_1 ρ → ∀ (ω : HomogeneousCoefficientSystem ρ) (G : ω.CompleteProjectiveAdditionLaws), ω.IntegralSubsetMonomials → ω.Closed_1 → p ω.Λ →
    ∀ (E : Type) [Field E] [Algebra k E] [IsAlgClosure k E] (σ : ι' → MvPolynomial (Fin (r + 1)) E), Homogeneous_1 σ →
    ∀ Γ : AddSubgroup (G.FieldValuedPoint E), Γ.FG →
      ∃ s : Finset (G.FieldValuedPoint E × AddSubgroup (G.FieldValuedPoint E)), ∀ P, (P ∈ Γ ∧ P.power_series_evaluation_condition σ) ↔ ∃ c ∈ s, P - c.1 ∈ c.2

def empty_family_coset_index_condition : Prop := effective_coset_index_condition fun Λ => ∀ b, Λ b = ∅

def subgroup_locus_finite_coset_cover : Prop := effective_coset_index_condition fun _ => True

end Corollaries_1.LogCotangent_1
