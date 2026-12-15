import P.EffectiveFaltingsBound_M84867
import P.FinitePlaceHeight_M52505

namespace AbelianSetting_1

open CategoryTheory AlgebraicGeometry MonObj NumberField Height Module MvPolynomial Corollaries_1.LogCotangent_1
  Corollaries_1.GeneratedCotangent_1 w_arith.V.EffectiveForm_1

namespace AbelianVariety_1.AffineRatioCover
variable {K : Ground_1} {A : AbelianVariety_1 K} {r : ℕ} (c : A.AffineRatioCover (r + 1))

def homogeneous_chart_data (g : ℕ) (θ : K) : Prop :=
  IntermediateField.adjoin ℚ {θ} = ⊤ ∧ Exceptional_1 g (fun _ : Unit => θ) ∧
    ∃ (m n : ℕ) (ρ : Fin m → MvPolynomial (Fin (r + 1)) K)
      (law : Fin n → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) K), m + n + r ≤ g ∧ Homogeneous_1 ρ ∧
      (∀ i, Sized_1 g θ (ρ i)) ∧ (∀ j l, ∃ q, Bounded_1 g q ∧
        aeval (fun o : Option (Fin (r + 1) ⊕ Fin (r + 1)) => o.elim (C θ) X) q = law j l) ∧ c.projective_law_condition Set.univ law ∧
      ∀ (f : MvPolynomial (Fin (r + 1)) K) (e : ℕ), f.IsHomogeneous e →
        ((∀ P y, c.affine_ratio_cover_point_coordinates P y → aeval y f = 0) ↔ ∀ j, ∃ N, X j ^ N * f ∈ Ideal.span (Set.range ρ))

def point_subgroup_condition_1 (a : ℕ) (H : Subgroup (A.FieldValuedPoint (algebraMap K Algebraic_1))) : Prop :=
  ∃ (L : Type) (_ : Field L) (_ : Algebra Algebraic_1 L) (o : Fin (r + 1)) (b : Fin (r + 1) → L)
    (T : Finset (Fin (r + 1))), b o = 1 ∧ AlgebraicIndependent Algebraic_1 (fun t : T => b t) ∧
    (∀ l, Alg_102 a (fun t : T => b t) (b l)) ∧ ∀ P y, c.affine_ratio_cover_point_coordinates P y → (P ∈ H ↔
      ∀ (q : MvPolynomial (Fin (r + 1)) Algebraic_1) (e : ℕ), q.IsHomogeneous e → aeval b q = 0 → aeval y q = 0)

end AbelianVariety_1.AffineRatioCover

def coordinate_growth_condition (α : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (K : Ground_1) [NumberField K] (θ : K) (A : AbelianVariety_1 K) (r : ℕ) (c : A.AffineRatioCover (r + 1)), c.homogeneous_chart_data g θ →
    ∀ (κ : Type) (σ : κ → MvPolynomial (Fin (r + 1)) K), Homogeneous_1 σ → (∀ i, Sized_1 g θ (σ i)) →
    ∀ (F : Ground_1) [NumberField F], K ≤ F → ∀ (P : A.FieldValuedPoint (algebraMap K Algebraic_1)) (x : Fin (r + 1) → Algebraic_1) (n : ℕ)
      (z : Fin (r + 1) → F), c.affine_ratio_cover_point_coordinates P x → (∀ i, aeval x (σ i) = 0) → n ≠ 0 →
      c.affine_ratio_cover_point_coordinates (P ^ n) (fun l => z l) → ∃ (H : Subgroup (A.FieldValuedPoint (algebraMap K Algebraic_1)))
        (Q : A.FieldValuedPoint (algebraMap K Algebraic_1)) (F' : Ground_1) (_ : NumberField F') (y : Fin (r + 1) → F'),
        c.point_subgroup_condition_1 (α (g + finrank ℚ F)) H ∧ F ≤ F' ∧ c.affine_ratio_cover_point_coordinates Q (fun l => y l) ∧ Q⁻¹ * P ∈ H ∧
        (∀ b ∈ H, ∀ w, c.affine_ratio_cover_point_coordinates (Q * b) w → ∀ i, aeval w (σ i) = 0) ∧
        finrank ℚ F' ≤ α (g + finrank ℚ F) ∧ logHeight y ≤ α (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def extension_growth_condition_1 (α : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (K : Ground_1) [NumberField K] (θ : K) (A : AbelianVariety_1 K) (r : ℕ) (c : A.AffineRatioCover (r + 1)), c.homogeneous_chart_data g θ →
    ∀ (n : ℕ) (σ : Fin n → MvPolynomial (Fin (r + 1)) K) (e : ℕ), n ≤ g → (∀ i, (σ i).IsHomogeneous e) →
    (∀ i, Sized_1 g θ (σ i)) → ∀ (F : Ground_1) [NumberField F] (h : K ≤ F) (P : A.FieldValuedPoint (algebraMap K Algebraic_1))
      (z : Fin (r + 1) → F), c.affine_ratio_cover_point_coordinates P (fun l => z l) → (∃ i, eval₂ (IntermediateField.inclusion h : K →+* F) z (σ i) ≠ 0) →
      ∀ V : Finset (FinitePlace F), finite_place_height e z (fun i => eval₂ (IntermediateField.inclusion h : K →+* F) z (σ i)) V ≤
        (1 / (g + 1) : ℝ) * logHeight z + α g * ∑ w ∈ V, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) +
          α (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def field_degree_growth_condition_1 (α : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (K : Ground_1) [NumberField K] (θ : K) (A : AbelianVariety_1 K) (r : ℕ) (c : A.AffineRatioCover (r + 1)), c.homogeneous_chart_data g θ →
    ∀ (s : MvPolynomial (Fin (r + 1)) K) (e : ℕ), s.IsHomogeneous e → Sized_1 g θ s →
    (∃ P y, c.affine_ratio_cover_point_coordinates P y ∧ aeval y s ≠ 0) →
    (∀ (f : MvPolynomial (Fin (r + 1)) K) (m : ℕ), f.IsHomogeneous m →
      (∀ P y, c.affine_ratio_cover_point_coordinates P y → aeval y s = 0 → aeval y f = 0) → ∀ j, ∃ t : MvPolynomial (Fin (r + 1)) K,
        ∀ P y, c.affine_ratio_cover_point_coordinates P y → y j = 1 → aeval y f = aeval y (s * t)) →
    ∃ (q : MvPolynomial (Fin (r + 1)) K) (m : ℕ), Sized_1 (α g) θ q ∧ q.IsHomogeneous m ∧
      (∃ P y, c.affine_ratio_cover_point_coordinates P y ∧ aeval y q ≠ 0) ∧ ∀ (F : Ground_1) [NumberField F] (h : K ≤ F)
      (P : A.FieldValuedPoint (algebraMap K Algebraic_1)) (z : Fin (r + 1) → F), c.affine_ratio_cover_point_coordinates P (fun l => z l) →
      (∃ H : Subgroup (A.FieldValuedPoint (algebraMap K Algebraic_1)), Infinite H ∧
        ∀ b ∈ H, ∀ y, c.affine_ratio_cover_point_coordinates (P * b) y → aeval y q = 0) ∨
        (e - 1 / (g + 1) : ℝ) * logHeight z ≤ tuple_height_weight z (eval₂ (IntermediateField.inclusion h : K →+* F) z s) e +
          α (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def generator_growth_condition (α : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (K : Ground_1) [NumberField K] (θ : K) (A : AbelianVariety_1 K) (r : ℕ) (c : A.AffineRatioCover (r + 1)), c.homogeneous_chart_data g θ →
    ∀ (n : ℕ) (σ : Fin n → MvPolynomial (Fin (r + 1)) K) (e : ℕ), n ≤ g → (∀ i, (σ i).IsHomogeneous e) →
    (∀ i, Sized_1 g θ (σ i)) → ∀ W : Set A.X.left, IsClosed W →
    (∀ P y, c.affine_ratio_cover_point_coordinates P y → (∀ i, aeval y (σ i) = 0) → Set.range P.left ⊆ W) →
    (∀ Y ⊆ W, IsClosed Y → IsIrreducible Y → ∃ Y', IsClosed Y' ∧ IsIrreducible Y' ∧ Y ⊂ Y' ∧ Y' ≠ Set.univ) →
    ∃ (q : MvPolynomial (Fin (r + 1)) K) (m : ℕ), Sized_1 (α g) θ q ∧ q.IsHomogeneous m ∧
      (∃ P y, c.affine_ratio_cover_point_coordinates P y ∧ aeval y q ≠ 0) ∧ ∀ (F : Ground_1) [NumberField F] (h : K ≤ F)
      (P : A.FieldValuedPoint (algebraMap K Algebraic_1)) (z : Fin (r + 1) → F), c.affine_ratio_cover_point_coordinates P (fun l => z l) →
      (∃ H : Subgroup (A.FieldValuedPoint (algebraMap K Algebraic_1)), Infinite H ∧
        ∀ b ∈ H, ∀ y, c.affine_ratio_cover_point_coordinates (P * b) y → aeval y q = 0) ∨
        (e - 1 / (g + 1) : ℝ) * logHeight z ≤ logHeight (fun i => eval₂ (IntermediateField.inclusion h : K →+* F) z (σ i)) +
          α (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def intermediate_field_size_hypothesis : Prop :=
  ∀ (K : Ground_1) [NumberField K] (A : AbelianVariety_1 K) (r : ℕ) (c : A.AffineRatioCover (r + 1)) (n : ℕ)
    (σ : Fin n → MvPolynomial (Fin (r + 1)) K), ∃ g θ, c.homogeneous_chart_data g θ ∧ ∀ i, Sized_1 g θ (σ i)

end AbelianSetting_1
