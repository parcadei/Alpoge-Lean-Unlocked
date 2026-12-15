import P.ReductionAndAtlasHypotheses_M18148
import P.CompatibleModelRelation_M91714

noncomputable section

open MvPolynomial SmoothHypersurfaces_1 Matrix

namespace ProjectiveVarieties_1.B

section Defs
variable {N n r m p : ℕ} {k E L J J' : Type} [Field k] [Field E] [Field L] [Algebra k L] [Algebra E L]

def polynomial_family_condition_at (G : J → is_polynomial_map N E) (x : Fin N → L) : Prop :=
  power_series_evaluation_condition (gen G) (algebraMap E L) x ∧ IntermediateField.adjoin E {w | ∃ i j, w = x i / x j} = ⊤

def valuation_derivative_bound {A T I : Type} [CommRing A] [Fintype I] [DecidableEq I] (φ : A →+* L) (G : J → is_polynomial_map N A) (x : I → Fin N → L)
    (D : T ⊕ I × Fin n → Derivation k L L) (M : ℕ) (g : L) (O : ValuationSubring L) : Prop :=
  ∀ (l : I → Fin N) (S : I → Fin n → Fin N) (ι : I → Fin (N - (n + 1)) → J) (κ : I → Fin (N - (n + 1)) → Fin N),
    (∀ i, (∀ j, j ∈ Set.range (κ i) ↔ j ≠ l i ∧ j ∉ Set.range (S i)) ∧ x i (l i) ≠ 0 ∧ (∀ j, x i j / x i (l i) ∈ O) ∧
      O.valuation (eval₂ φ ((x i (l i))⁻¹ • x i) (row_100 G (ι i) (κ i))) = 1) → O.valuation g ≤ O.valuation
        (Matrix.of fun u v : I × Fin n => D (.inr u) (x v.1 (S v.1 v.2) / x v.1 (l v.1))).det ^ M

structure IsForm_1 (κ : ℕ) (τ : Fin p → E) (y : Fin m → E) (η : Fin r × Fin n → L)
    (D : Fin p ⊕ Fin r × Fin n → Derivation k L L) (ω : L) : Prop where
  fg : (⊤ : IntermediateField E L).FG
  basis : IsTranscendenceBasis E η
  dual : ∀ u v, D u (Sum.elim (fun i => algebraMap E L (τ i)) η v) = if u = v then 1 else 0
  ne : ω ≠ 0
  reg : ∀ i, Regular_1 D (ω * algebraMap E L (tendsto_of_flat_valuation_transfer y i) ^ κ)

structure DifferentialPointConfiguration (d : ℕ) (G : J → is_polynomial_map N E) (x : Fin r → Fin N → L) (D : Fin p ⊕ Fin r × Fin n → Derivation k L L)
    (ω : L) : Prop where
  pro_100 : polynomial_family_bounds n d 0 0 G
  on : ∀ i, power_series_evaluation_condition (gen G) (algebraMap E L) (x i)
  eval_sum_elim_eq_algebra_map_mul : ∀ u i j, u.1 ≠ i → D (.inr u) (x i j) = 0
  int : ∀ O, Over E O → valuation_derivative_bound (algebraMap E L) G x D 1 ω O

structure ProjectiveGeneratorBounds {σ : ValuativeRankOneBounds} (G' : J' → is_polynomial_map σ.N' E) (P : CompatibleCoordinateModel σ E) (x : Fin σ.r → Fin σ.N → L)
    (D : Fin p ⊕ Fin σ.r × Fin σ.n → Derivation k L L) (ω : L) (z : Fin σ.N' → L) : Prop where
  pro_100 : polynomial_family_bounds (σ.r * σ.n) σ.d' 0 0 G'
  tangent_finrank_eq_trdeg_of_adjoin_eq_top : DifferentialCoordinateSystem G' z
  top : IntermediateField.adjoin E {w | ∃ i j, w = z i / z j} = ⊤
  pos : 0 < σ.e
  hom : ∀ β, (P.h β).IsHomogeneous σ.e ∧ (P.u β).IsHomogeneous σ.e ∧
    ∀ i, P.ψ β i (σ.l β i) = P.h β ∧ ∀ j, (P.ψ β i j).IsHomogeneous σ.e
  cover : ∀ (K : Type) [Field K] (φ : E →+* K) w, power_series_evaluation_condition (gen G') φ w → ∃ β, eval₂ φ w (P.h β) ≠ 0
  val : ∀ β, P.h β ≠ 0 → aeval z (P.h β) ≠ 0 ∧ (∀ i, P.field_range_le_of_ratios_generate (algebraMap E L) β z i = (x i (σ.l β i))⁻¹ • x i) ∧
    aeval z (P.u β) / aeval z (P.h β) * (Matrix.of fun u v : Fin σ.r × Fin σ.n =>
      D (.inr u) (P.field_range_le_of_ratios_generate (algebraMap E L) β z v.1 (σ.S β v.1 v.2))).det = ω

end Defs

def valuation_bound_condition_5 : Prop := ∀ (N n d q M : ℕ) (k A L J T I : Type) [Field k] [CharZero k] [CommRing A] [Field L] [Algebra k L]
  [Fintype J] [Fintype T] [DecidableEq T] [Fintype I] [DecidableEq I] (φ : A →+* L) (G : J → is_polynomial_map N A) (t : T → L)
  (η : I × Fin n → L) (y : Fin q → L) (x : I → Fin N → L) (D : T ⊕ I × Fin n → Derivation k L L) (g : L),
  (∀ j, (G j).IsHomogeneous d) → (∀ i, power_series_evaluation_condition (gen G) φ (x i)) → (∀ c, φ c ∈ Algebra.adjoin k (Set.range y)) →
  (∀ i, (∀ u, D (.inl u) (y i) ∈ Algebra.adjoin k (Set.range y)) ∧ ∀ u, D (.inr u) (y i) = 0) →
  IntermediateField.adjoin k (Set.range y ∪ {w | ∃ i j j', w = x i j / x i j'}) = ⊤ → UniformBounds_1.OrthogonalTripotentDecomposition (Sum.elim t η) D →
  UniformBounds_1.PairedRepresentationBounds D M (fun _ => 1) g → ∀ O : ValuationSubring L, Over k O → (∀ i, y i ∈ O) → valuation_derivative_bound φ G x D M g O

def differential_system_condition_3 (Q : ∀ (N _n _d p : ℕ) (E J H : Type) [Field E] [Algebra Alg_100 E] [Fintype J] (_ : Fin p → E)
    (_ : Fin p → Derivation Alg_100 E E) (_ : Option H → J → is_polynomial_map N E), Prop) : Prop :=
  ∀ (N n d p : ℕ) (E R J H : Type) [Field E] [Algebra Alg_100 E] [Field R] [Algebra E R] [Fintype J] [Fintype H]
    (τ : Fin p → E) (δ : Fin p → Derivation Alg_100 E E) (G : Option H → J → is_polynomial_map N E) (x : Option H → Fin N → R), TrivialPolynomialReduction τ δ →
    Algebra.trdeg E R = n → UniformBounds_1.GeometricReductionHypotheses E R → GT.GeneralType_1 E R → tower_embedding_algebraicity_condition E R →
    (∀ h, polynomial_family_bounds n d 0 0 (G h) ∧ polynomial_family_condition_at (G h) (x h)) → Q N n d p E J H τ δ G

def differential_configuration_valuation_bound : Prop := differential_system_condition_3 fun N n d p E _ H _ _ _ τ δ G => ∀ (m κ : ℕ) (y : Fin m → E) (A : Subalgebra Alg_100 E),
  DifferentialAffineModel τ δ y A → (∀ j α, (G none j).coeff α ∈ A) → ∃ (r : ℕ) (L : Type) (_ : Field L) (_ : Algebra Alg_100 L)
    (_ : Algebra E L) (_ : IsScalarTower Alg_100 E L) (η : Fin r × Fin n → L) (D : Fin p ⊕ Fin r × Fin n → Derivation Alg_100 L L)
    (ω : L) (x : Option H → Fin r → Fin N → L), IsForm_1 κ τ y η D ω ∧ (∀ h, DifferentialPointConfiguration d (G h) (x h) D ω) ∧
      ∀ O : ValuationSubring L, Over Alg_100 O → (∀ i, algebraMap E L (y i) ∈ O) → valuation_derivative_bound (algebraMap E L) (G none) (x none) D 1 ω O

def field_derivation_criterion (Q : ∀ (k E L J : Type) [Field k] [Algebra k ℂ] [Field E] [Field L] [Algebra k E] [Algebra k L] [Algebra E L]
    (n r m p _κ : ℕ) (_ : Fin p → E) (_ : Fin m → E) (_ : Subalgebra k E)
    (_ : Fin p ⊕ Fin r × Fin n → Derivation k L L) (_ : L), Prop) : Prop :=
  ∀ (k E L J : Type) [Field k] [Algebra k ℂ] [Field E] [Field L] [Algebra k E] [Algebra k L] [Algebra E L]
    [IsScalarTower k E L] [Fintype J] (n r m p κ : ℕ) (τ : Fin p → E) (δ : Fin p → Derivation k E E) (y : Fin m → E)
    (A : Subalgebra k E) η D ω, TrivialPolynomialReduction τ δ → DifferentialAffineModel τ δ y A → IsForm_1 κ τ y η D ω → Q k E L J n r m p κ τ y A D ω

def exists_common_projective_generator_model : Prop := field_derivation_criterion fun _ E L J _ _ _ _ _ _ _ n r _ _ _ _ _ _ D ω => ∀ (N d : ℕ) (H : Type) [Fintype H]
  (G : H → J → is_polynomial_map N E) (x : H → Fin r → Fin N → L), (∀ h, DifferentialPointConfiguration d (G h) (x h) D ω) →
  ∃ (N' d' q e q' : ℕ) (l : _) (S : _) (G' : Fin q' → is_polynomial_map N' E) (P : H → CompatibleCoordinateModel ⟨N, n, d, N', d', r, q, e, l, S⟩ E)
    (z : Fin N' → L), ∀ h, ProjectiveGeneratorBounds G' (P h) (x h) D ω z

def compatible_model_predicate (Q : ∀ (k A J J' : Type) [Field k] [Algebra k ℂ] [CommRing A] [Algebra k A] (σ : ValuativeRankOneBounds) (m p _κ : ℕ)
    (_ : Fin p → A) (_ : Fin m → A) (_ : J → is_polynomial_map σ.N A) (_ : J' → is_polynomial_map σ.N' A) (_ _ : CompatibleCoordinateModel σ A) (_ : Prop), Prop) : Prop :=
  field_derivation_criterion fun k E L J _ _ _ _ _ _ _ n r m p κ τ y A₀ D ω => ∀ (N d N' d' q e q' : ℕ) (l : _) (S : _) (G : J → is_polynomial_map N E)
    (x x₂ : Fin r → Fin N → L) (G' : Fin q' → is_polynomial_map N' E) (P P₂ : CompatibleCoordinateModel ⟨N, n, d, N', d', r, q, e, l, S⟩ E) (z : Fin N' → L),
    DifferentialPointConfiguration d G x D ω → ProjectiveGeneratorBounds G' P x D ω z → ProjectiveGeneratorBounds G' P₂ x₂ D ω z → ∃ T : Set E, T.Finite ∧
      ∀ (A : Subalgebra k E) (τ₁ : Fin p → A) (y₁ : Fin m → A) (G₁ : J → is_polynomial_map N A) (group_eq : Fin q' → is_polynomial_map N' A)
        (P₁ P₃ : CompatibleCoordinateModel ⟨N, n, d, N', d', r, q, e, l, S⟩ A), A.FG → T ⊆ A → (∀ i, (τ₁ i : E) = τ i) →
        (∀ i, (y₁ i : E) = y i) → eval_eq_zero_of_aeval_eq_zero_of_indep (A.val : A →+* E) G₁ = G → eval_eq_zero_of_aeval_eq_zero_of_indep (A.val : A →+* E) group_eq = G' →
        P₁.eval_eq_zero_of_aeval_eq_zero_of_indep (A.val : A →+* E) = P → P₃.eval_eq_zero_of_aeval_eq_zero_of_indep (A.val : A →+* E) = P₂ → Q k A J (Fin q') _ m p κ τ₁ y₁ G₁ group_eq P₁ P₃
          ((∃ G₀ : J → is_polynomial_map N A₀, eval_eq_zero_of_aeval_eq_zero_of_indep (A₀.val : A₀ →+* E) G₀ = G ∧ polynomial_family_bounds n d 0 0 G₀) ∧ ∀ O : ValuationSubring L, Over k O →
            (∀ i, algebraMap E L (y i) ∈ O) → valuation_derivative_bound (algebraMap E L) G x D 1 ω O)

def related_homogeneous_model_bounds : Prop := compatible_model_predicate fun _ _ _ _ _ _ _ _ σ _ _ _ _ _ G G' P P₂ _ =>
  polynomial_family_bounds (σ.r * σ.n) σ.d' 0 0 G' ∧ HomogeneousCoordinateCompatibility G G' P ∧ compatible_model_relation G' P P₂

def paired_model_polynomial_compatibility : Prop := compatible_model_predicate fun k _ _ _ _ _ _ _ _ _ _ _ _ _ _ G' P _ _ => compatible_polynomial_coordinates k G' P

def paired_model_coordinate_compatibility : Prop := compatible_model_predicate fun k _ _ _ _ _ _ _ _ _ _ κ τ y _ G' P _ _ => coordinate_model_compatible k κ τ y G' P

def BoundedArithmeticTheta : Prop := ∀ (k L ι κ : Type) [Field k] [Algebra k ℂ] [Field L] [Algebra k L] [Finite ι] [Finite κ] (y : ι → L)
  (f : L) (g : κ → L), (∀ O : ValuationSubring L, Over k O → (∀ i, y i ∈ O) → ∃ j, O.valuation f ≤ O.valuation (g j)) →
  ∃ (B : ℝ) (c : ℕ), ∀ (C : Subalgebra k L) (φ : C →ₐ[k] ℂ) (y' : ι → C) (f' : C) (g' : κ → C) (R : ℝ),
    (∀ i, (y' i : L) = y i) → (f' : L) = f → (∀ j, (g' j : L) = g j) → 1 ≤ R → (∀ i, ‖φ (y' i)‖ ≤ R) →
      ∃ j, ‖φ f'‖ ≤ B * R ^ c * ‖φ (g' j)‖

def form_valuation_extension_condition : Prop := compatible_model_predicate fun k _ _ _ _ _ _ _ _ _ _ _ _ y G G' P _ h => h → coordinate_model_compatibility k y G G' P

end ProjectiveVarieties_1.B
