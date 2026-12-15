module
public import P.NatFunctionGrowthCondition_M78596
public import P.WeightedRingFiltration_M32676
public import P.TangentMinorCrossIdentity_M43764
public import P.ExistsBoundedHomogeneousReduction_M48012

@[expose] public section

noncomputable section
namespace Corollaries_1.Curves_1
open NumberField Module Polynomial IntermediateField w_arith.V w_arith.V.EffectiveForm_1 AbcStatement_1 Corollaries_1.DifferentialMatrixModel Finset

section Defs
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

open Classical in
def value_1 (O : poi_100 F K) (f : K) : F := if h : f ∈ O.1 then (O.2.2 f h).choose else 0

def SubmoduleLimitModel (F : Type) [Field F] [NumberField F] [Algebra F K] (t y : K) (g : ℕ) (H : ℝ) (f : K) : Prop :=
  ∃ (A : F[X][X]) (B : F[X]), B ≠ 0 ∧ DegreeLe_1 A g ∧ B.natDegree ≤ g ∧ (∀ i j, ht ((A.coeff i).coeff j) ≤ H) ∧
    (∀ j, ht (B.coeff j) ≤ H) ∧ aeval t B * f = A.eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y

structure Sized_1 (𝓑 : Med_100 F K) (P : F[X][X]) (y : K) (g : ℕ) (H : ℝ) : Prop where
  has_100 : IsCurveFunctionField F K
  model : IntegralProjectiveFamily P 𝓑.t y
  degree : DegreeLe_1 P g
  height_le : height_1 P ≤ H
  smooth : 𝓑.Smooth_1
  integral : ∀ f : K, IsIntegral (Algebra.adjoin F {𝓑.t}) f →
    ∃ c : Fin (𝓑.m + 1) → F[X], f = ∑ l, aeval 𝓑.t (c l) * 𝓑.ω l
  integral_inv : ∀ f : K, IsIntegral (Algebra.adjoin F {𝓑.t⁻¹}) f →
    ∃ c : Fin (𝓑.m + 1) → F[X], f = ∑ l, aeval 𝓑.t⁻¹ (c l) * (𝓑.ω l / 𝓑.t ^ 𝓑.d l)
  card_le : Fintype.card 𝓑.sta_100 ≤ g
  degree_le_card_standard_monomials : ∀ l, 𝓑.d l ≤ g
  basis : ∀ l, SubmoduleLimitModel F 𝓑.t y g H (𝓑.ω l) ∧ SubmoduleLimitModel F 𝓑.t y g H (𝓑.dual l)
  table : ∀ l l' a j, ht ((𝓑.table l l' a).coeff j) ≤ H

def Int_103 (𝓑 : Med_100 F K) (y : K) (H : ℝ) (O : poi_100 F K) : Prop := (∀ f ∈ O.1, 𝓑.D f ∈ O.1) ∧
  (Matrix.of fun l l' => 𝓑.table l l' 0).det.eval (value_1 O 𝓑.t) ≠ 0 ∧
  ∀ f, f = 𝓑.t ∨ f = y ∨ f ∈ Set.range 𝓑.ω ∨ f ∈ Set.range 𝓑.dual → f ∈ O.1 ∧ ht (value_1 O f) ≤ H

def Moc_102 (𝓑 : Med_100 F K) (q : 𝓑.sta_100 → poi_100 F K) : Prop :=
  Function.Injective (fun j => value_1 (q j) 𝓑.t) ∧ (∀ j, ∀ e ≤ Fintype.card 𝓑.sta_100, value_1 (q j) 𝓑.t ≠ (e : ℕ)) ∧
    (Matrix.of fun j b => value_1 (q j) (𝓑.s b)).det ≠ 0

structure CompatiblePointEvaluation {D : Derivation F K K} {ι : Type} [DecidableEq ι] (P : DerivationEmbeddingFamily D ι) (z : FieldValuedPoint P.L F)
    (O : ι → poi_100 F K) : Prop where
  mem : ∀ i, ∀ f ∈ (O i).1, P.x i f ∈ z.A ∧ z.val (P.x i f) = value_1 (O i) f
  const : ∀ c : F, algebraMap F P.L c ∈ z.A ∧ z.val (algebraMap F P.L c) = c
  der_100 : ∀ i, ∀ a ∈ z.A, P.pd i a ∈ z.A
  inv : ∀ a ∈ z.A, z.val a ≠ 0 → a⁻¹ ∈ z.A

def projective_functional {L A : Type} [Field L] (z : FieldValuedPoint L F) (H : MvPolynomial A L) : MvPolynomial A F :=
  ∑ β ∈ H.support, MvPolynomial.monomial β (z.val (H.coeff β))

structure PeriodDerivativeBounds (𝓑 : Med_100 F K) (q : 𝓑.sta_100 → poi_100 F K) {M : Type} [DecidableEq M] (x : M → poi_100 F K)
    (Γ : Finset K) {L : ℕ} (S : WeightedRingFiltration F M L) : Prop where
  deriv : ∀ i, ∀ f ∈ Γ, f ∈ (x i).1 ∧ ∀ j : ℕ, j ≤ L → value_1 (x i) (𝓑.D^[j] f) ∈ S.V (Pi.single i (j : ℤ)) 1 0
  diff : ∀ i (c : F), (∃ l ≠ i, c = value_1 (x l) 𝓑.t) ∨ (∃ j, c = value_1 (q j) 𝓑.t) ∨
    (∃ e ≤ Fintype.card 𝓑.sta_100, c = (e : ℕ)) → value_1 (x i) 𝓑.t ≠ c ∧ (value_1 (x i) 𝓑.t - c)⁻¹ ∈ S.V (Pi.single i 1) 0 0
end Defs

variable (G : ℕ → ℕ)

def genus_bound_1 (g : ℕ) : ℕ := 12 * g ^ 3

def chart_representation_and_extension_laws : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (P : F[X][X]) (t y : K)
  (D : Derivation F K K) (g : ℕ) (H : ℝ), IntegralProjectiveFamily P t y → D t = 1 → DegreeLe_1 P g → height_1 P ≤ H →
    {O : poi_100 F K | ¬ (t ∈ O.1 ∧ y ∈ O.1 ∧ ∀ f ∈ O.1, D f ∈ O.1)}.encard ≤ G g ∧
    ∀ a b, SubmoduleLimitModel F t y g H a → SubmoduleLimitModel F t y g H b →
      (∀ f, f = a + b ∨ f = a * b ∨ f = a⁻¹ ∨ f = D a → SubmoduleLimitModel F t y (G g) (G g * (1 + H)) f) ∧
      (a ≠ 0 → {O : poi_100 F K | value_1 O a = 0 ∨
        G g * (1 + H + ht (value_1 O t) + ht (value_1 O y)) < ht (value_1 O a)}.encard ≤ G g) ∧
      (D a ≠ 0 → {O : poi_100 F K | G g * (1 + H + ht (value_1 O a)) < ht (value_1 O b)}.encard ≤ G g) ∧
      ∀ O : poi_100 F K, t ∈ O.1 → ht (value_1 O a) ≤ G g * (1 + H + ht (value_1 O t))

def reduced_model_with_bounded_coordinates : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (P₀ : F[X][X]) (t₀ y₀ : K)
  (g : ℕ) (H : ℝ), IsCurveFunctionField F K → IntegralProjectiveFamily P₀ t₀ y₀ → DegreeLe_1 P₀ g → height_1 P₀ ≤ H →
    ∃ (𝓑 : Med_100 F K) (P : F[X][X]) (y : K), Sized_1 𝓑 P y (G g) (G g * (1 + H)) ∧
      SubmoduleLimitModel F 𝓑.t y (G g) (G g * (1 + H)) t₀ ∧ SubmoduleLimitModel F 𝓑.t y (G g) (G g * (1 + H)) y₀

def absolute_value_bound_condition_5 : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (𝓑 : Med_100 F K)
  (P : F[X][X]) (y : K) (g : ℕ) (H : ℝ), Sized_1 𝓑 P y g H → ∃ (Ξ : Finset K) (S : Finset F), Ξ.card + S.card ≤ G g ∧
    (∀ u ∈ Ξ, 𝓑.D u ≠ 0 ∧ SubmoduleLimitModel F 𝓑.t y (G g) (G g * (1 + H)) u) ∧ (∀ c ∈ S, c ≠ 0 ∧ ht c ≤ G g * (1 + H)) ∧
    ∀ (O : poi_100 F K) (H' : ℝ), Int_103 𝓑 y H' O → (∀ u ∈ Ξ, value_1 O u ≠ 0) → ∀ w : AbsoluteValue F ℝ,
      (∀ ν : ℝ, 1 ≤ ν → (∀ c ∈ S, w c ≤ ν) → ∃ u ∈ Ξ, ∀ a,
        abs_value_bound w (G g) (value_1 O (𝓑.s a)) (ν ^ G g * w (value_1 O (𝓑.D u / u)))) ∧
      (IsNonarchimedean w → (∀ c ∈ S, w c ≤ 1) → ∃ u ∈ Ξ, w (value_1 O u) = 1 ∧ ∀ a b,
        w (value_1 O (𝓑.s a)) ≤ w (value_1 O (𝓑.D u)) ∧
          w (value_1 O (𝓑.s a * 𝓑.D (𝓑.s b) - 𝓑.s b * 𝓑.D (𝓑.s a))) ≤ w (value_1 O (𝓑.D u)) ^ 3)

def absolute_value_bound_4 : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (D : Derivation F K K)
  (ι : Type) [Fintype ι] [DecidableEq ι] (P : DerivationEmbeddingFamily D ι) (O : ι → poi_100 F K), (∀ i, ∀ f ∈ (O i).1, D f ∈ (O i).1) →
    ∃ z, CompatiblePointEvaluation P z O

def absolute_height_condition : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (𝓑 : Med_100 F K)
  (P₀ : F[X][X]) (y : K) (g D₀ : ℕ) (H : ℝ) (q : 𝓑.sta_100 → poi_100 F K) (P : DerivationEmbeddingFamily 𝓑.D (𝓑.sta_100 ⊕ Empty))
  (z : FieldValuedPoint P.L F), Sized_1 𝓑 P₀ y g H → (∀ j, Int_103 𝓑 y H (q j)) → Moc_102 𝓑 q → CompatiblePointEvaluation P z (Sum.elim q Empty.elim) →
    ∀ v : 𝓑.sta_100 → AlgebraicClosure F, (∀ e ≤ Fintype.card 𝓑.sta_100, ∀ D, D₀ ≤ D → D ≤ G (g + D₀) →
      MvPolynomial.aeval v (projective_functional z (standard_monomial_polynomial_1 P e D)) = 0) → v = 0

def global_height_bound : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (𝓑 : Med_100 F K)
  (P₀ : F[X][X]) (y : K) (g : ℕ) (H : ℝ) (q : 𝓑.sta_100 → poi_100 F K) (P : DerivationEmbeddingFamily 𝓑.D (𝓑.sta_100 ⊕ Empty))
  (z : FieldValuedPoint P.L F), Sized_1 𝓑 P₀ y g H → (∀ j, Int_103 𝓑 y H (q j)) → Moc_102 𝓑 q → CompatiblePointEvaluation P z (Sum.elim q Empty.elim) →
    ∀ e ≤ Fintype.card 𝓑.sta_100, ∀ D β, ht ((projective_functional z (standard_monomial_polynomial_1 P e D)).coeff β) ≤ G (g + D) * (1 + H)

def monomial_coeff_membership_condition : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (𝓑 : Med_100 F K)
  (P₀ : F[X][X]) (y : K) (g : ℕ) (H : ℝ) (q : 𝓑.sta_100 → poi_100 F K) (P : DerivationEmbeddingFamily 𝓑.D (𝓑.sta_100 ⊕ Empty))
  (z : FieldValuedPoint P.L F), Sized_1 𝓑 P₀ y g H → (∀ j, Int_103 𝓑 y H (q j)) → Moc_102 𝓑 q → CompatiblePointEvaluation P z (Sum.elim q Empty.elim) →
    ∃ Γ : Finset K, Γ.card ≤ G g ∧ (∀ f ∈ Γ, SubmoduleLimitModel F 𝓑.t y (G g) (G g * (1 + H)) f) ∧
      ∀ (M : Type) [Fintype M] [DecidableEq M] [Nonempty M] (x : M → poi_100 F K) (k D L : ℕ) (S : WeightedRingFiltration F M L),
        Fintype.card M ≤ g → (∀ i, ∀ f ∈ (x i).1, 𝓑.D f ∈ (x i).1) → G (g + k) ≤ D → 4 * D ≤ L → PeriodDerivativeBounds 𝓑 q x Γ S →
          ∀ e ≤ Fintype.card 𝓑.sta_100, ∀ β : M →₀ ℕ,
            (map_of_equiv_add_smul (fun i a => value_1 (x i) (𝓑.s a)) (projective_functional z (standard_monomial_polynomial_1 P e D))).coeff β ∈
              S.V (fun i => β i) (D ^ 2 / (k + 1)) (G (g + D))

def coordinate_height_estimate_condition : Prop := ∀ (N : ℕ → ℕ) (Q : ℕ → ℕ → Prop) (err : ℕ → ℕ → ℝ → ℝ), rational_fiber_card_bound N Q err →
  ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (P₀ : F[X][X]) (t y : K) (D : Derivation F K K)
    (g g' : ℕ) (H : ℝ) (A M φ : Type) [Fintype A] [Fintype M] [Fintype φ] [DecidableEq A] [DecidableEq M]
    (P : DerivationEmbeddingFamily D (A ⊕ M)) (q : A → poi_100 F K) (Φ : φ → K) (𝒰 : Finset P.L) (S : Finset F) (T : Set (poi_100 F K)),
    IntegralProjectiveFamily P₀ t y → D t = 1 → DegreeLe_1 P₀ g → height_1 P₀ ≤ H → (∀ j, ∀ f ∈ (q j).1, D f ∈ (q j).1) →
    Fintype.card M + Fintype.card φ + 𝒰.card + S.card ≤ g → (∀ f, SubmoduleLimitModel F t y g H (Φ f)) →
    (∀ u ∈ 𝒰, u ≠ 0 ∧ Quo_100 g (fun p : M × φ => P.x (.inr p.1) (Φ p.2)) u) → (∀ c ∈ S, c ≠ 0 ∧ ht c ≤ H) →
    G g ≤ g' → Q g' (finrank ℚ F) → G (g + N g') < T.encard →
      ∃ (x : M → poi_100 F K) (z : FieldValuedPoint P.L F), (∀ i, x i ∈ T ∧ (∀ f, Φ f ∈ (x i).1) ∧ ∀ f ∈ (x i).1, D f ∈ (x i).1) ∧
        CompatiblePointEvaluation P z (Sum.elim q x) ∧ (∀ u ∈ 𝒰, z.val u ≠ 0) ∧ ∀ Ξ : M → Finset P.L, derivation_finset_family_compatibility (P.pd ∘ Sum.inr) Ξ →
          (∀ i, ∀ u ∈ Ξ i, u ∈ 𝒰 ∧ P.pd (.inr i) u ∈ 𝒰) →
            projective_point_field_condition (P.pd ∘ Sum.inr) z (S.map ⟨algebraMap F P.L, (algebraMap F P.L).injective⟩) Ξ
              (G g * (1 + H + ∑ i, (ht (value_1 (x i) t) + ht (value_1 (x i) y))) / (g' + 1) +
                max 0 (err g' (finrank ℚ F) (Real.log |(discr F : ℝ)|)))

def place_comparison_condition_1 : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (𝓑 : Med_100 F K)
  (P₀ : F[X][X]) (y : K) (g k : ℕ) (H₀ H : ℝ) (q : 𝓑.sta_100 → poi_100 F K) (M : Type) [Fintype M] [DecidableEq M]
  (P : DerivationEmbeddingFamily 𝓑.D (𝓑.sta_100 ⊕ M)) (j : 𝓑.sta_100 ↪ M) (o : M) (a₀ a₁ : 𝓑.sta_100), Sized_1 𝓑 P₀ y g H₀ → H₀ ≤ H →
    (∀ b, Int_103 𝓑 y H (q b)) → Moc_102 𝓑 q → Fintype.card M ≤ g → o ∉ Set.range j → a₀ ≠ a₁ →
    ∃ (n : ℕ) (Φ : Fin n → K) (𝒰 : Finset P.L) (S : Finset F) (Ξ h_arg_3910 : M → Finset P.L) (B : Set (poi_100 F K)),
      n + 𝒰.card + S.card ≤ G (g + k) ∧ (∀ f, SubmoduleLimitModel F 𝓑.t y (G (g + k)) (G (g + k) * (1 + H)) (Φ f)) ∧
      (∀ u ∈ 𝒰, u ≠ 0 ∧ Quo_100 (G (g + k)) (fun p : M × Fin n => P.x (.inr p.1) (Φ p.2)) u) ∧
      (∀ c ∈ S, c ≠ 0 ∧ ht c ≤ G (g + k) * (1 + H)) ∧ derivation_finset_family_compatibility (P.pd ∘ Sum.inr) Ξ ∧ derivation_finset_family_compatibility (P.pd ∘ Sum.inr) h_arg_3910 ∧
      (∀ i, ∀ u, u ∈ Ξ i ∨ u ∈ h_arg_3910 i → u ∈ 𝒰 ∧ P.pd (.inr i) u ∈ 𝒰) ∧ B.encard ≤ G g ∧
      ∀ (x : M → poi_100 F K) (z : FieldValuedPoint P.L F) (E : ℝ), 0 ≤ E → (∀ i, x i ∉ B ∧ Int_103 𝓑 y H (x i) ∧ ∀ f, Φ f ∈ (x i).1) →
        CompatiblePointEvaluation P z (Sum.elim q x) → (∀ u ∈ 𝒰, z.val u ≠ 0) →
        projective_point_field_condition (P.pd ∘ Sum.inr) z (S.map ⟨algebraMap F P.L, (algebraMap F P.L).injective⟩) Ξ E →
        projective_point_field_condition (P.pd ∘ Sum.inr) z (S.map ⟨algebraMap F P.L, (algebraMap F P.L).injective⟩) h_arg_3910 E →
          (∀ i, ht (value_1 (x i) 𝓑.t) ≤ G g * (1 + H₀ + E + H / (k + 1)) + G (g + k)) ∧
          (Matrix.of fun b c => value_1 (x (j c)) (𝓑.s b)).det ≠ 0 ∧ (∀ a, z.val (dual_number_eval_1 P j a o) ≠ 0) ∧
          ∀ i ∉ insert o (Set.range j), z.val (dual_number_eval_1 P j a₀ i) ≠ 0 ∧ z.val (finsum_over_fiber_eq_base_add_ite P j o a₀ a₁ i) ≠ 0 ∧
            (∀ a, ht (z.val (tangent_minor_cross_identity P j o a₀ a i)) ≤ G g * (E + H / (k + 1)) + G (g + k)) ∧
            ∀ i' ∉ insert o (Set.range j), (i ≠ i' → z.val (tangent_minor_cross_identity P j o a₀ a₁ i) ≠ z.val (tangent_minor_cross_identity P j o a₀ a₁ i')) ∧
              ht (z.val (finsum_over_fiber_eq_base_add_ite P j o a₀ a₁ i) / z.val (finsum_over_fiber_eq_base_add_ite P j o a₀ a₁ i')) ≤ G g * (E + H / (k + 1)) + G (g + k)

def absolute_value_property : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (𝓑 : Med_100 F K) (y : K)
  (H B : ℝ) (q : 𝓑.sta_100 → poi_100 F K) (M : Type) [Fintype M] [DecidableEq M] (P : DerivationEmbeddingFamily 𝓑.D (𝓑.sta_100 ⊕ M))
  (j : 𝓑.sta_100 ↪ M) (o : M) (a₀ a₁ : 𝓑.sta_100) (x : M → poi_100 F K) (z : FieldValuedPoint P.L F), IsCurveFunctionField F K → 𝓑.Smooth_1 →
    o ∉ Set.range j → prime_matrix_condition_of_siegel_geometry F K + 2 * genus_bound_1 (prime_matrix_condition_of_siegel_geometry F K) ^ 2 + 2 ≤ Fintype.card M → (∀ i, Int_103 𝓑 y H (x i)) →
    CompatiblePointEvaluation P z (Sum.elim q x) → (Matrix.of fun b c => value_1 (x (j c)) (𝓑.s b)).det ≠ 0 →
    (∀ a, z.val (dual_number_eval_1 P j a o) ≠ 0) →
    (∀ i ∉ insert o (Set.range j), z.val (dual_number_eval_1 P j a₀ i) ≠ 0 ∧ z.val (finsum_over_fiber_eq_base_add_ite P j o a₀ a₁ i) ≠ 0 ∧
      (∀ a, ht (z.val (tangent_minor_cross_identity P j o a₀ a i)) ≤ B) ∧ ∀ i' ∉ insert o (Set.range j),
        (i ≠ i' → z.val (tangent_minor_cross_identity P j o a₀ a₁ i) ≠ z.val (tangent_minor_cross_identity P j o a₀ a₁ i')) ∧
          ht (z.val (finsum_over_fiber_eq_base_add_ite P j o a₀ a₁ i) / z.val (finsum_over_fiber_eq_base_add_ite P j o a₀ a₁ i')) ≤ B) →
      ∃ (P' : F[X][X]) (t' y' : K), IntegralProjectiveFamily P' t' y' ∧ DegreeLe_1 P' (genus_bound_1 (prime_matrix_condition_of_siegel_geometry F K)) ∧
        height_1 P' ≤ G (prime_matrix_condition_of_siegel_geometry F K) * (1 + B)

def exceptional_height_cardinality_bound : Prop := ∀ (N : ℕ → ℕ) (Q : ℕ → ℕ → Prop) (err : ℕ → ℕ → ℝ → ℝ), rational_fiber_card_bound N Q err →
  ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (P : F[X][X]) (t y : K) (g g' : ℕ), IsCurveFunctionField F K →
    2 ≤ prime_matrix_condition_of_siegel_geometry F K → IntegralProjectiveFamily P t y → DegreeLe_1 P g → G g ≤ g' → Q g' (finrank ℚ F) →
      {O : poi_100 F K | G g * (1 + height_1 P + max 0 (err g' (finrank ℚ F) (Real.log |(discr F : ℝ)|))) <
        ht (value_1 O t) + ht (value_1 O y)}.encard ≤ G (g + N g')

def number_field_norm_condition : Prop := ∀ (N : ℕ → ℕ) (Q : ℕ → ℕ → Prop) (err : ℕ → ℕ → ℝ → ℝ), rational_fiber_card_bound N Q err →
  ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (P : F[X][X]) (t y : K) (g k g' : ℕ) (H E : ℝ)
    (T : Set (poi_100 F K)), IsCurveFunctionField F K → 2 ≤ prime_matrix_condition_of_siegel_geometry F K → IntegralProjectiveFamily P t y → DegreeLe_1 P g → height_1 P ≤ H →
    (∀ O ∈ T, ht (value_1 O t) ≤ H) → G (g + k) ≤ g' → Q g' (finrank ℚ F) → G (g + k + N g') < T.encard →
    H / (k + 1) + G g * max 0 (err g' (finrank ℚ F) (Real.log |(discr F : ℝ)|)) + G (g + k) ≤ E →
      (∃ (P' : F[X][X]) (t' y' : K), IntegralProjectiveFamily P' t' y' ∧ DegreeLe_1 P' (genus_bound_1 (prime_matrix_condition_of_siegel_geometry F K)) ∧ height_1 P' ≤ E) ∧
        ∃ O ∈ T, ht (value_1 O t) + ht (value_1 O y) ≤ G g * height_1 P + E

end Corollaries_1.Curves_1
