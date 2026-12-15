import P.ModelLiftingPrinciples_M58238
import P.MatrixSplittingConditions_M70414

noncomputable section
namespace w_arith.SmoothCurve_1.CyclicInvariantDivisor
open CategoryTheory AlgebraicGeometry Module NumberField KaehlerDifferential Height IntermediateField Filter
open witt_homogeneous_certificate SchemeFamilyOverRationals MeasureTheory

section
variable {X : Scheme.{0}} [IsIntegral X] {K L : Type} [Field K] [Field L] [Algebra K L]

def specialization_at_marked_point (q : Spec (.of L) ⟶ X) : Set L := {w | ∃ f, has_rational_function_value q f w}

def ultrafilter_point_condition (𝒰 : Ultrafilter ℕ) {E : ℕ → Type} [∀ k, Field (E k)] (ℓ : (∀ k, E k) →+* L)
    (p : ∀ k, Spec (.of (E k)) ⟶ X) (q : Spec (.of L) ⟶ X) : Prop :=
  (∀ U : X.Opens, combine_projector_height_bounds q ∈ U ↔ ∀ᶠ k in 𝒰, combine_projector_height_bounds (p k) ∈ U) ∧ ∀ f w, has_rational_function_value q f (ℓ w) ↔ ∀ᶠ k in 𝒰, has_rational_function_value (p k) f (w k)

def Specialises_1 (q : Spec (.of L) ⟶ X) (W : ValuationSubring L) (p : Spec (.of K) ⟶ X) : Prop :=
  Over K W ∧ ∀ f a, has_rational_function_value p f a → ∃ w, has_rational_function_value q f w ∧ W.valuation (w - algebraMap K L a) < 1

def LiftableKernelTuple (Φ : SchemeFamilyOverRationals) (t : Spec (.of K) ⟶ Φ.T) (q : Spec (.of L) ⟶ Φ.X) : Prop :=
  q ≫ Φ.π = spec (algebraMap K L) ≫ t ∧ adjoin K (specialization_at_marked_point q) = ⊤ ∧ Algebra.Transcendental K L ∧ Φ.parameter_condition_1 (combine_projector_height_bounds t)

structure MarkedCurveLiftData (Φ : EtaleMarkedSchemeFamily) {n : ℕ} (q : Spec (.of L) ⟶ Φ.X) (W : Fin (n + 1) → ValuationSubring L)
    (p : Fin (n + 1) → (Spec (.of K) ⟶ Φ.X)) : Prop where
  tangent_finrank_eq_trdeg_of_adjoin_eq_top : LiftableKernelTuple Φ.toSchemeFamilyOverRationals (p 0 ≫ Φ.π) q
  base : ∀ j, p j ≫ Φ.π = p 0 ≫ Φ.π
  injective : Function.Injective p
  derivation_minor_specialises : ∀ j, Specialises_1 q (W j) (p j)
  mem : ∀ j : Fin n, combine_projector_height_bounds (p j.succ) ∈ Set.range Φ.z

def bivariate_valuation_condition {n : ℕ} (W : Fin n → ValuationSubring L) (N : ℕ) (z : Fin 2 → L) (G : MvPolynomial (Fin 2) K)
    (a : Fin n → K) : Prop :=
  QuadraticAlgebraPresentation N z G ∧ Transcendental K (z 0) ∧ ∀ j, z 0 ∉ W j ∨ (W j).valuation (z 0 - algebraMap K L (a j)) < 1

def polynomial_triple_condition_1 (b : Set L) (m : ℕ) (s : L) (z : L × L × K) : Prop :=
  AuxiliarySizeBounds b m s z ∨ z.1 ∈ b ∧ s * (z.1 / z.2.1) ^ m ∈ b ∧ s * (z.1 / z.2.1) ^ m / z.1 ∈ b

end

def field_point_compatibility (P : ∀ (Φ : SchemeFamilyOverRationals) (_ : Ultrafilter ℕ) {E : ℕ → Type} [∀ k, Field (E k)] {K : Type} [Field K],
    ((∀ k, E k) →+* K) → (∀ k, Spec (.of (E k)) ⟶ Φ.X) → Prop) : Prop := ∀ (Φ : SchemeFamilyOverRationals) (𝒰 : Ultrafilter ℕ)
  (E : ℕ → Type) [∀ k, Field (E k)] (K : Type) [Field K] (e : (∀ k, E k) →+* K) p, ultrafilter_map_condition 𝒰 e → P Φ 𝒰 e p

def number_field_valuation_condition_211 : Prop := field_point_compatibility fun _ 𝒰 _ _ _ _ e p => ∃ q, ultrafilter_point_condition 𝒰 e p q

def valuation_height_bound_4 : Prop := field_point_compatibility fun _ 𝒰 _ _ _ _ e p => ∀ p' q, ultrafilter_point_condition 𝒰 e p q → ultrafilter_point_condition 𝒰 e p' q →
  ∀ᶠ k in 𝒰, p k = p' k

def valuation_norm_bound_1 : Prop := field_point_compatibility fun Φ 𝒰 {E} _ {K} _ e p => ∀ (L : ℕ → Type) [∀ k, Field (L k)] (Ω : Type) [Field Ω]
  (ℓ : (∀ k, L k) →+* Ω) (σ : ∀ k, E k →+* L k) (ψ : K →+* Ω) q p' q', ultrafilter_map_condition 𝒰 ℓ →
  (∀ w, ψ (e w) = ℓ fun k => σ k (w k)) → (∀ k, q k ≫ Φ.π = spec (σ k) ≫ p k ≫ Φ.π) → ultrafilter_point_condition 𝒰 e p p' →
    ultrafilter_point_condition 𝒰 ℓ q q' → q' ≫ Φ.π = spec ψ ≫ p' ≫ Φ.π

def subfield_valuation_condition_1 : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] (ψ : L →+* Ω), Epi (spec ψ) ∧ ∀ (X : Scheme.{0}) [IsIntegral X]
  (q : Spec (.of Ω) ⟶ X), specialization_at_marked_point q ⊆ Set.range ψ → ∃ q₀, spec ψ ≫ q₀ = q

def valuation_sum_bound_2 : Prop := ∀ (Φ : SchemeFamilyOverRationals) (P : Φ.FinitePadicDifferentialData) (K L : Type) [Field K] [Field L] [Algebra K L]
  (t : Spec (.of K) ⟶ Φ.T) (q : Spec (.of L) ⟶ Φ.X), q ≫ Φ.π = spec (algebraMap K L) ≫ t → combine_projector_height_bounds q ∈ P.U →
    ∃ (t' : P.A →+* K) (ρ : P.B →+* L), (∀ g, section_has_value t (V := P.V) g (t' g)) ∧ (∀ a, has_rational_function_value q (P.ι a) (ρ a)) ∧
      ρ.comp (algebraMap _ _) = (algebraMap K L).comp t' ∧ adjoin K (Set.range ρ) = adjoin K (specialization_at_marked_point q)

def valuation_product_bound_2 : Prop := ∀ (Φ : EtaleMarkedSchemeFamily) (χ : Φ.AnalyticLocalSection) (u : χ.B) (n N : ℕ) (𝒰 : Ultrafilter ℕ) (E L : ℕ → Type)
  [∀ k, Field (E k)] [∀ k, CharZero (E k)] [∀ k, Field (L k)] [∀ k, Algebra (E k) (L k)] (K : Type) [Field K]
  (e : (∀ k, E k) →+* K) (q : ∀ k, Spec (.of (L k)) ⟶ Φ.X) (W : ∀ k, Fin (n + 1) → ValuationSubring (L k))
  (p : ∀ k, Fin (n + 1) → (Spec (.of (E k)) ⟶ Φ.X)) (z : ∀ k, Fin 2 → L k) (G : ∀ k, MvPolynomial (Fin 2) (E k))
  (a : ∀ k, Fin (n + 1) → E k), ultrafilter_map_condition 𝒰 e → (∀ k, MarkedCurveLiftData Φ (q k) (W k) (p k) ∧
    bivariate_valuation_condition (W k) N (z k) (G k) (a k) ∧ combine_projector_height_bounds (q k) ∈ Φ.X.basicOpen (U := χ.U) (χ.δ u)) →
      ∃ (L' : Type) (_ : Field L') (_ : Algebra K L') (q' : Spec (.of L') ⟶ Φ.X) (W' : _)
        (p' : Fin (n + 1) → (Spec (.of K) ⟶ Φ.X)) (z' : _) (G' : MvPolynomial (Fin 2) K), MarkedCurveLiftData Φ q' W' p' ∧
        bivariate_valuation_condition W' N z' G' (fun j => e fun k => a k j) ∧ (∀ m, G'.coeff m = e fun k => (G k).coeff m) ∧
          ultrafilter_point_condition 𝒰 e (fun k => p k 0) (p' 0)

def marked_curve_specialization_condition (P : ∀ (Φ : EtaleMarkedSchemeFamily) {n : ℕ} {K L : Type} [Field K] [Field L] [Algebra K L],
    (Spec (.of L) ⟶ Φ.X) → (Fin (n + 1) → ValuationSubring L) → (Fin (n + 1) → (Spec (.of K) ⟶ Φ.X)) → Prop) : Prop :=
  ∀ (Φ : EtaleMarkedSchemeFamily) (n : ℕ) (K L : Type) [Field K] [CharZero K] [Field L] [Algebra K L] (q : Spec (.of L) ⟶ Φ.X) W
    (p : Fin (n + 1) → (Spec (.of K) ⟶ Φ.X)), MarkedCurveLiftData Φ q W p → P Φ q W p

def valuation_bound_condition_4 : Prop := marked_curve_specialization_condition fun Φ _ {K L} _ _ _ q W p => ∀ (K' L' : Type) [Field K'] [Field L'] [Algebra K' L']
  (σ : K →+* K') (ψ : L →+* L') (W' : _ → ValuationSubring L'), ψ.comp (algebraMap K L) = (algebraMap K' L').comp σ →
  adjoin K' (Set.range ψ) = ⊤ → Algebra.Transcendental K' L' → (∀ j, Over K' (W' j) ∧ (W' j).comap ψ = W j) →
    MarkedCurveLiftData Φ (spec ψ ≫ q) W' fun j => spec σ ≫ p j

def exists_differential_model_of_liftable_tuple : Prop := ∀ (Φ : SchemeFamilyOverRationals) (K L : Type) [Field K] [CharZero K] [Field L] [Algebra K L]
  (t : Spec (.of K) ⟶ Φ.T) (q : Spec (.of L) ⟶ Φ.X), LiftableKernelTuple Φ t q →
    ∃ (φ : Φ.DifferentialMatrixModel K) (e : φ.C.field ≃ₐ[K] L), φ.t = t ∧ q = spec (e : φ.C.field →+* L) ≫ φ.q

def valuation_condition_on_number_fields : Prop := forall_differential_models fun {Φ E} _ _ φ => LiftableKernelTuple Φ φ.t φ.q ∧
  (Function.Injective fun x : φ.C.FieldValuedPoint => x.1 ≫ φ.i) ∧ (∀ p : Spec (.of E) ⟶ Φ.X, p ≫ Φ.π = φ.t ↔ ∃ x : φ.C.FieldValuedPoint,
    x.1 ≫ φ.i = p) ∧ ∀ (x : φ.C.FieldValuedPoint) W, Specialises_1 φ.q W (x.1 ≫ φ.i) ↔ W.toSubring = localRing_1 x.exists_balanced_affine_rescaling

def FinitePrefixPermutation : Prop := ∀ (F : Type) [Field F] (C C' : SmoothCurve_1 F) (e : C'.field ≃ₐ[F] C.field), ∃ f : C.X ≅ C'.X,
  f.hom ≫ C'.hom = C.hom ∧ ∀ (x : C.FieldValuedPoint) (x' : C'.FieldValuedPoint),
    (∀ g, e g ∈ localRing_1 x.exists_balanced_affine_rescaling ↔ g ∈ localRing_1 x'.exists_balanced_affine_rescaling) → x.1 ≫ f.hom = x'.1

def valuation_power_bound_2 : Prop := marked_curve_specialization_condition fun Φ {n K _} _ _ _ _ W _ => Φ.relative_scheme_condition_1 n →
  {x : Spec (.of K) ⟶ Φ.X | ∃ q p, MarkedCurveLiftData Φ q W p ∧ p 0 = x}.Finite

def valuation_difference_bound_2 : Prop := ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (k : Subfield K) (α : K),
  Transcendental k α → ∃ σ : ℕ → K ≃+* K, (Function.Injective fun i => σ i α) ∧ ∀ i, ∀ a ∈ k, σ i a = a

def dedekind_arithmetic_condition_2 : Prop := ∀ (K L : Type) [Field K] [CharZero K] [IsAlgClosed K] [Field L] [Algebra K L]
  (k : Subfield K) (α : K) (N : ℕ) (z : Fin 2 → L) (G : MvPolynomial (Fin 2) K), Transcendental k α → QuadraticAlgebraPresentation N z G →
  Transcendental K (z 0) → (∀ m, G.coeff m ∈ k) → ∃ (σ : ℕ → K ≃+* K) (ψ : ℕ → L ≃+* L),
    (Function.Injective fun i => σ i α) ∧ ∀ i, (∀ a ∈ k, σ i a = a) ∧ ψ i (z 0) = z 0 ∧
      ∀ a, ψ i (algebraMap K L a) = algebraMap K L (σ i a)

def valuation_center_condition_1 (Φ : EtaleMarkedSchemeFamily) {n : ℕ} {K L : Type} [Field K] [Field L] [Algebra K L]
    (W : Fin (n + 1) → ValuationSubring L) (x : Spec (.of K) ⟶ Φ.X) : Prop := Φ.relative_scheme_condition_1 n → ∀ (k : Subfield K) N z
  (G : MvPolynomial (Fin 2) K) a, bivariate_valuation_condition W N z G a → (∀ m, G.coeff m ∈ k) → (∀ j, a j ∈ k) →
    ∀ α ∈ specialization_at_marked_point x, IsAlgebraic k α

def valuation_ratio_bound : Prop := marked_curve_specialization_condition fun Φ _ {K _} _ _ _ _ W p => IsAlgClosed K → valuation_center_condition_1 Φ W (p 0)

def valuation_extension_bound_15 : Prop := marked_curve_specialization_condition fun Φ _ _ _ _ _ _ _ W p => valuation_center_condition_1 Φ W (p 0)

def marked_open_condition (Φ : EtaleMarkedSchemeFamily) (U : Φ.X.Opens) : Prop := ∀ (n N : ℕ) (f : Φ.K), Φ.relative_scheme_condition_1 n → ∃ c : ℕ,
  ∀ (E L : Type) [Field E] [NumberField E] [Field L] [Algebra E L] (q : Spec (.of L) ⟶ Φ.X) W
    (p : Fin (n + 1) → (Spec (.of E) ⟶ Φ.X)) z (G : MvPolynomial (Fin 2) E) a α, MarkedCurveLiftData Φ q W p →
    bivariate_valuation_condition W N z G a → combine_projector_height_bounds q ∈ U → has_rational_function_value (p 0) f α →
      logHeight₁ α ≤ c * (bivariate_height_1 G + ∑ j, logHeight₁ (a j) + finrank ℚ E)

def valuation_restriction_bound_1 : Prop := ∀ (Φ : EtaleMarkedSchemeFamily) (χ : Φ.AnalyticLocalSection) (u : χ.B), marked_open_condition Φ (Φ.X.basicOpen (U := χ.U) (χ.δ u))

def valuation_approximation_condition_5 : Prop := ∀ Φ : EtaleMarkedSchemeFamily, marked_open_condition Φ ⊤

def differential_matrix_point_principle (Φ : EtaleMarkedSchemeFamily) (n N : ℕ) (P : ∀ {E : Type} [Field E] [NumberField E] (φ : Φ.DifferentialMatrixModel E), φ.C.FieldValuedPoint → ℝ →
    Prop) : Prop := ∀ (E : Type) [Field E] [NumberField E] (φ : Φ.DifferentialMatrixModel E) (x : φ.C.FieldValuedPoint) (y : Fin n → φ.C.FieldValuedPoint) H,
  Function.Injective y → φ.i x.exists_balanced_affine_rescaling ∉ Set.range Φ.z → (∀ j, φ.i (y j).exists_balanced_affine_rescaling ∈ Set.range Φ.z) → 0 ≤ H →
    curve_point_height_bound (insert x (Set.range y)) N H → P φ x H

def sharp_mordell_count_condition : Prop := ∀ (Φ : EtaleMarkedSchemeFamily) (n N : ℕ) (f : Φ.K), Φ.relative_scheme_condition_1 n → ∃ c : ℕ,
  differential_matrix_point_principle Φ n N fun {E} _ _ φ x H => ∀ α, has_rational_function_value (x.1 ≫ φ.i) f α → logHeight₁ α ≤ c * (H + finrank ℚ E)

def exists_trans_det_ne_zero_of_smooth_form : Prop := derivation_property fun {A B} _ _ _ δ => relative_derivation_condition_1 δ → ∀ (p : Ideal B) [p.IsPrime], ∀ a ∈ p,
  Algebra.FormallyUnramified A (Localization.AtPrime p ⧸ Ideal.span {algebraMap B (Localization.AtPrime p) a}) → δ a ∉ p

def marked_family_local_unit_locus : Prop := ∀ Φ : EtaleMarkedSchemeFamily, kernel_continuity_condition Φ.f ∧ kernel_continuity_condition Φ.log_abs_eq_neg_weight_mul_ord ∧
  ∀ y, Φ.f y ∈ localRing_1 y ∧ (is_unit_at y (Φ.f y) ↔ y ∉ Set.range Φ.z)

def valuation_integrality_condition_2 : Prop := ∀ (Φ : EtaleMarkedSchemeFamily) (χ : Φ.AnalyticLocalSection) (a : χ.B), ∀ y ∈ χ.U, y ∈ Set.range Φ.z →
  is_unit_at y (χ.ι a / Φ.f y) → is_unit_at y (χ.ι (χ.δ a))

def global_valuation_bound : Prop := ∀ Φ : EtaleMarkedSchemeFamily, ∃ (ν : ℕ) (U : Fin ν → Φ.X.Opens) (P : Fin ν → Φ.CompatibleCoordinateModel) (a : ∀ j, (P j).B),
  ⨆ j, U j = ⊤ ∧ ∀ j, IsAffineOpen (U j) ∧ U j ≤ (P j).U ∧ (∀ z ∈ U j, is_unit_at z ((P j).ι (a j) / Φ.f z)) ∧
    ((∀ z ∈ U j, is_unit_at z ((P j).ι (a j))) ∨ ∀ z ∈ U j, is_unit_at z ((P j).ι ((P j).δ (a j))))

def valuation_nonvanishing_condition : Prop := ∀ (X : Scheme.{0}) [IsIntegral X] (U : X.Opens) (c f : X → X.functionField) s g,
  IsCompact (U : Set X) → kernel_continuity_condition c → kernel_continuity_condition f →
  (∀ z ∈ U, s / c z ∈ localRing_1 z ∧ (is_unit_at z (s / c z) → g / f z ∈ localRing_1 z)) →
    ∃ N > 0, ∀ z ∈ U, (s / c z) ^ N * (g / f z) ∈ localRing_1 z

def valuation_degree_bound_4 : Prop := ∀ (Φ : SchemeFamilyOverRationals) (c f : Φ.X → Φ.K) (O : Φ.X → Φ.X.Opens), kernel_continuity_condition c → kernel_continuity_condition f →
  relative_function_field_condition Φ.π c → (∀ y, y ∈ O y) → ∃ m > 0, ∃ (ν : ℕ) (y : Fin ν → Φ.X) (W : Fin ν → Φ.X.Opens) (V : Fin ν → Φ.T.Opens)
    (η : Fin ν → Φ.K), ⨆ i, W i = ⊤ ∧ ∀ i, W i ≤ O (y i) ∧ W i ≤ Φ.π ⁻¹ᵁ V i ∧ IsAffineOpen (V i) ∧
      (∀ z ∈ W i, is_unit_at z (η i / c z ^ m) ∧ is_unit_at z (f (y i) / f z)) ∧
        ∀ z, Φ.π z ∈ V i → η i / c z ^ m ∈ localRing_1 z ∧ η i / c z ^ m * (f (y i) / f z) ∈ localRing_1 z

def valuation_ramification_condition_2 : Prop := ∀ (m M N : ℕ) (δ : ℝ), 0 < m → 0 < δ → ∃ c ≥ (1 : ℝ), number_field_extension_predicate_condition fun F K _ _ _ _ =>
  ∀ (σ : F →+* ℂ) (τ s : K) (H : ℝ) (Z : Finset (K × K × F)), Transcendental F τ → Z.card ≤ M →
    (∀ z ∈ Z, bounded_triple τ M H z) → (∀ χ : ProjectiveCoordinateCover K σ, ∃ z ∈ Z, polynomial_triple_condition_1 {x | ‖χ.1 x‖ ≤ N} m s z) →
      embedding_pair_size σ m s τ ≤ ENNReal.ofReal (c * ∏ z ∈ Z, (max 1 ‖σ z.2.2‖⁻¹) ^ δ)

def degree_valuation_restriction_condition : Prop := ∀ (E : Type) [Field E] [NumberField E] (R : Finset E) (α e : InfinitePlace E → E)
  (α' e' : FinitePlace E → E), 0 ∉ R → (∀ v, α v ≠ 0 ∧ e v ∈ R) → (∀ v, α' v ≠ 0 ∧ e' v ∈ R) → (Set.range α').Finite →
    ∑ v : InfinitePlace E, v.mult * Real.log (v (α v / e v)) + ∑ᶠ v : FinitePlace E, Real.log (v (α' v / e' v)) ≤
      ∑ v : InfinitePlace E, v.mult * Real.log (v (α v)) + ∑ᶠ v : FinitePlace E, Real.log (v (α' v)) +
        ∑ x ∈ R, logHeight₁ x

def height_parameter_condition {E : Type} [Field E] [NumberField E] {C : SmoothCurve_1 E} (x : C.FieldValuedPoint) (T : Set C.X) {n n' : ℕ}
    (a : Fin n → E) (b : Fin n' → E) (m k M : ℕ) (N : ℕ+) (H : ℝ) : Prop := ∃ (τ : C.field) (l : E)
  (Y : Set (C.field × E)) (Z : Finset (C.field × C.field × E)) (R : Finset E), witt_point_condition x τ ∧ l ≠ 0 ∧ Y.Finite ∧
    (∀ y ∈ Y, Wei_100 x T m τ y.1 y.2) ∧ Z.card ≤ M ∧ (∀ z ∈ Z, bounded_triple τ M H z) ∧ 0 ∉ R ∧ ∑ e ∈ R, logHeight₁ e ≤ H ∧
    ∀ β : ℕ+ → Set E, InvariantBoundaryPotential β → ∃ y ∈ Y, (∃ e ∈ R, ∃ j, ∀ i, ∃ G ∈ β N, l * a i ^ m = G * b j ^ m * (y.2 / e) ^ k) ∧
      ∀ β' : ℕ+ → Set C.field, InvariantBoundaryPotential β' → (∀ M, Set.MapsTo (algebraMap E _) (β M) (β' M)) →
        ∃ z ∈ Z, polynomial_triple_condition_1 (β' N) m y.1 z

def valuation_residue_condition_3 : Prop := ∀ (m k M : ℕ) (N : ℕ+), 0 < m → ∃ c : ℝ, ∀ (E : Type) [Field E] [NumberField E]
  (C : SmoothCurve_1 E) (x : C.FieldValuedPoint) T (n n' : ℕ) (a : Fin n → E) (b : Fin n' → E) (H h : ℝ), a ≠ 0 → b ≠ 0 →
  height_parameter_condition x T a b m k M N H → point_height_condition x T m h →
    m * (logHeight a - logHeight b) ≤ k * h + (k + 1) * H + c * finrank ℚ E

def section_family_bound (Φ : SchemeFamilyOverRationals) (U : Φ.X.Opens) (S : Φ.K → Set Φ.K) {V : Φ.T.Opens} (g : Set Γ(Φ.T, V)) (m : ℕ) :
    Prop := ∀ N : ℕ+, ∃ (M : ℕ) (N' : ℕ+),
  ∀ (E : Type) [Field E] [NumberField E] (φ : Φ.DifferentialMatrixModel E) (τ κ : φ.C.field) (H : ℝ), 0 ≤ H →
    φ.IsForm_1 (κ • D E _ τ) → (∀ a ∈ g, ∀ γ, section_has_value φ.t a γ → logHeight₁ γ ≤ H) →
      ∃ Z : Finset (φ.C.field × φ.C.field × E), Z.card ≤ M ∧ (∀ z ∈ Z, bounded_triple τ M H z) ∧ ∀ β (η : Φ.K) η', InvariantBoundaryPotential β →
        local_value_condition φ.q (β N) U (S η) → has_rational_function_value φ.q (η / Φ.c (combine_projector_height_bounds φ.q) ^ m) η' →
          ∃ z ∈ Z, polynomial_triple_condition_1 (β (N * N')) m (η' * κ ^ m) z

def arithmetic_valuation_condition_3 : Prop := ∀ (Φ : SchemeFamilyOverRationals) (P : Φ.CompatibleCoordinateModel) (U : Φ.X.Opens) (m : ℕ), U ≤ P.U →
  section_family_bound Φ U (fun η => insert (η / P.e ^ m) P.period_generator_1) (V := P.V) P.g m

def valuation_specialization_condition_10 : Prop := ∀ (Φ : SchemeFamilyOverRationals) (P : Φ.CompatibleCoordinateModel) (U : Φ.X.Opens) (a : P.B) (m : ℕ), 0 < m → U ≤ P.U →
  (∀ z ∈ U, is_unit_at z (P.ι (P.δ a))) →
    section_family_bound Φ U (fun η => {P.ι a, η * P.ι a ^ (m - 1) / (P.e * P.ι (P.δ a)) ^ m}) (V := P.V) P.g m

def number_field_place_extension_condition : Prop := ∀ Φ : EtaleMarkedSchemeFamily, ∃ (ν : ℕ) (U : Fin ν → Φ.X.Opens) (P : Fin ν → Φ.CompatibleCoordinateModel), ⨆ j, U j = ⊤ ∧
  ∀ j, IsAffineOpen (U j) ∧ ∀ m > 0, ∃ S, section_family_bound Φ.toSchemeFamilyOverRationals (U j) S (V := (P j).V) (P j).g m ∧
    ∀ η, (S η).Finite ∧ ∀ z ∈ U j, η / (Φ.log_abs_eq_neg_weight_mul_ord z ^ m * Φ.f z) ∈ localRing_1 z → S η ⊆ localRing_1 z

def number_field_valuation_condition_202 : Prop := ∀ (Φ : EtaleMarkedSchemeFamily) (ν ν' : ℕ) (s : Fin ν → Φ.K) (r : Fin ν' → Φ.K) (k n N₀ : ℕ),
  relative_function_field_condition Φ.π Φ.log_abs_eq_neg_weight_mul_ord → Φ.relative_scheme_condition_1 n → BoundedIntegralFrame Φ.log_abs_eq_neg_weight_mul_ord s r k → ∃ c : ℕ, ∀ m₀, ∃ m > m₀, ∃ (M : ℕ) (N : ℕ+),
    differential_matrix_point_principle Φ n N₀ fun {E} _ _ φ x H => ∀ a b, rational_functions_take_values (x.1 ≫ φ.i) s a → rational_functions_take_values (x.1 ≫ φ.i) r b →
      height_parameter_condition x (φ.i ⁻¹' Set.range Φ.z) a b m k M N (c * (H + finrank ℚ E))

end w_arith.SmoothCurve_1.CyclicInvariantDivisor
