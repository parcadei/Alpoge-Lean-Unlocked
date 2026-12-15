import P.GaloisEquivariantPlaneData_M80287
import P.MonotoneChainCompleteness_M82969
import P.ModelLiftingPrinciples_M13235

noncomputable section
namespace w_arith.UniformTestBounds
open has_bounded_polynomial_representation.V IsLocalRing Polynomial IntermediateField Module TensorProduct CategoryTheory AlgebraicGeometry SmoothCurve_1
open scoped Classical Polynomial.Bivariate

structure ProperIntegralVariety (F : Type) [Field F] : Type 1 where
  X : Scheme.{0}
  b : X ⟶ Spec (.of ℚ)
  [integral : IsIntegral X]
  [proper : IsProper b]
  ι : X.functionField →+* F

attribute [instance] ProperIntegralVariety.integral ProperIntegralVariety.proper

namespace ProperIntegralVariety
variable {F : Type} [Field F] (M : ProperIntegralVariety F)

def Pol_101 (y : M.X) : Subring F := (localRing_1 y).map M.ι

def AnalyticGroupCoordinatesAtOne (U : M.X.Opens) (A : Subring F) : Prop := IsAffineOpen U ∧ genericPoint M.X ∈ U ∧
  M.ι '' exists_polynomial_of_independent_ratios U = A ∧ ∀ y, y ∈ U ↔ A ≤ M.Pol_101 y

end ProperIntegralVariety

variable {K L : Type} [Field K] [Field L] [Algebra K L] {m : ℕ}

structure Space_1 {Q : Fin m → PadicComplexValuation K L} {d : Derivation K L L} {k : ℕ} (A : PolynomialReconstructionConditions Q d k) : Type 1 where
  X : ProperIntegralVariety L
  T : ProperIntegralVariety K
  π : X.X ⟶ T.X
  [proper : IsProper π]
  V : Fin A.n → T.X.Opens
  U : Fin A.n → Bool → X.X.Opens
  exists_chart_for_parameter_fiber : ∀ j ∈ A.J, T.AnalyticGroupCoordinatesAtOne (V j) (hypersurface_of_finite_trdeg A.ρ j) ∧ (∀ b, X.AnalyticGroupCoordinatesAtOne (U j b) ((A.Δ j).ring (hypersurface_of_finite_trdeg A.ρ j) b)) ∧
    π ⁻¹ᵁ V j = U j false ⊔ U j true
  cover : ∀ t, ∃ j ∈ A.J, t ∈ V j
  compat : ∀ (y : X.X) (a : T.X.presheaf.stalk (π y)),
    X.ι (algebraMap _ _ (π.stalkMap y a)) = algebraMap K L (T.ι (algebraMap _ _ a))
  local_sq_error_cutoff_estimate : ∀ y, ∃ j ∈ A.J, ∃ b, ∃ c ∈ (A.Δ j).exists_curve_derivation_bound b, ∃ O, y ∈ O ∧ O ≤ U j b ∧ X.AnalyticGroupCoordinatesAtOne O (c.ring (hypersurface_of_finite_trdeg A.ρ j))

def Space_1.PolynomialBaseCompatibility {Q : Fin m → PadicComplexValuation K L} {d : Derivation K L L} {k : ℕ} {A : PolynomialReconstructionConditions Q d k} (S : Space_1 A) (l : L)
    (g : S.X.X → S.X.X.functionField) (w : AnalyticLocalSection K L m → L) : Prop := ∀ j ∈ A.J, ∀ b, ∀ c ∈ (A.Δ j).exists_curve_derivation_bound b, ∀ y,
  c.ring (hypersurface_of_finite_trdeg A.ρ j) ≤ S.X.Pol_101 y → subring_element_condition (S.X.Pol_101 y) (l * S.X.ι (g y) / w c)

structure DifferentialMatrixModel (Δ : ApproximateRootTranslations K L m) (R : Subring K) (Q : Fin m → PadicComplexValuation K L) (E : Type) {M : Type} [Field E] [Field M]
    [Algebra E M] (P : Set (ValuationSubring M)) : Type where
  ψ : R →+* E
  χ : ∀ b, Δ.ring R b →+* M
  x : M
  tr : Transcendental E x
  const : ∀ b a, χ b (algebraMap R _ a) = algebraMap E M (ψ a)
  overlap : ∀ (y : Δ.ring R false) (y' : Δ.ring R true) (n : ℕ), y.1 = y'.1 * Δ.f ^ n → χ false y = χ true y' * x ^ n
  range : ∀ b, gen (⊤ : Subring E) (Set.range (χ b)) = preserves_product_and_polynomial_of_approx (⊤ : Subring E) (if b then x⁻¹ else x)
  inj : ∀ b, letI := ψ.toAlgebra; ∀ Λ : E ⊗[R] Δ.ring R b →+* M, (∀ a y, Λ (a ⊗ₜ y) = algebraMap E M a * χ b y) →
    Function.Injective Λ
  marks : ∀ b, ∀ c ∈ Δ.exists_curve_derivation_bound b, ∀ (h a : Δ.ring R b) (O : ValuationSubring M), h.1 = c.val c.h → a.1 = c.alg_hom_eq_of_separable_pow Q →
    Over E O → (if b then x⁻¹ else x) ∈ O → O.valuation (χ b h) = 1 → (O.valuation (χ b a) < 1 ↔ O ∈ P)

structure Moc_100 (m : ℕ) : Type 1 where
  K : Type
  L : Type
  [small : Field K]
  [closed : IsAlgClosed K]
  [zero : CharZero K]
  [fil_101 : Field L]
  [algebra : Algebra K L]
  [fn : Mie_100 K L]
  Q : Fin m → PadicComplexValuation K L
  d : Derivation K L L
  ne : d ≠ 0
  A : PolynomialReconstructionConditions Q d 16
  j : Fin A.n
  mem : j ∈ A.J

attribute [instance] Space_1.proper Moc_100.small Moc_100.closed Moc_100.zero Moc_100.fil_101 Moc_100.algebra Moc_100.fn

def Moc_100.BaseChangeCompatibility (σ : Moc_100 m) (E : Type) {M : Type} [Field E] [Field M] [Algebra E M] (P : Set (ValuationSubring M)) :
    Prop := Nonempty (DifferentialMatrixModel (σ.A.Δ σ.j) (hypersurface_of_finite_trdeg σ.A.ρ σ.j) σ.Q E P)

structure IntegralProjectiveFamily (N : ℕ) (P : Fin m → PadicComplexValuation K L) (x y : L) (G : K[X][Y]) (a b : Fin m → K) : Prop where
  tr : Transcendental K x
  monic : G.Monic
  degree : G.natDegree = finrank K⟮x⟯ L
  le : G.natDegree ≤ N ∧ ∀ i, (G.coeff i).natDegree ≤ N
  root : aevalAeval x y G = 0
  top : K⟮x, y⟯ = ⊤
  point : ∀ j (P' : PadicComplexValuation K L), P' = P j ↔ P'.1 (x - algebraMap K L (a j)) < 1 ∧ P'.1 (y - algebraMap K L (b j)) < 1

def reconstruction_space_condition (P : ∀ {K L : Type} [Field K] [Field L] [Algebra K L] {m : ℕ} {Q : Fin m → PadicComplexValuation K L} {d : Derivation K L L}
    {k : ℕ} {A : PolynomialReconstructionConditions Q d k}, Space_1 A → Prop) : Prop := field_extension_predicate_condition fun K L _ _ _ => ∀ (m : ℕ) (Q : Fin m → PadicComplexValuation K L)
  (d : Derivation K L L) (k : ℕ) (A : PolynomialReconstructionConditions Q d k) (S : Space_1 A), d ≠ 0 → 0 < k → P S

def number_field_valuation_condition_1 : Prop := ∀ (F : Type) [Field F] [CharZero F], (∀ (ι : Type) [Fintype ι] (ρ : ι → F), ρ ≠ 0 →
  ∃ (M : ProperIntegralVariety F) (U : ι → M.X.Opens), (∀ j, ρ j ≠ 0 → M.AnalyticGroupCoordinatesAtOne (U j) (hypersurface_of_finite_trdeg ρ j)) ∧ ∀ y, ∃ W : ValuationSubring F,
    M.Pol_101 y ≤ W.toSubring ∧ ∀ j, ρ j ≠ 0 → hypersurface_of_finite_trdeg ρ j ≤ W.toSubring → y ∈ U j) ∧ ∀ M : ProperIntegralVariety F,
  (∀ U A, M.AnalyticGroupCoordinatesAtOne U A → ∀ h ∈ A, h ≠ 0 → ∃ O ≤ U, M.AnalyticGroupCoordinatesAtOne O (Subring.closure (insert h⁻¹ A))) ∧
    ∀ (F' : Type) [Field F'] (i : F →+* F') (M' : ProperIntegralVariety F'), (∀ y, ∃ U A, M.AnalyticGroupCoordinatesAtOne U A ∧ A.map i ≤ M'.Pol_101 y) →
      ∃ π : M'.X ⟶ M.X, IsProper π ∧ ∀ (y : M'.X) (a : M.X.presheaf.stalk (π y)),
        M'.ι (algebraMap _ _ (π.stalkMap y a)) = i (M.ι (algebraMap _ _ a))

def reconstruction_space_nonempty : Prop := field_extension_predicate_condition fun K L _ _ _ => ∀ (m : ℕ) (Q : Fin m → PadicComplexValuation K L) (d : Derivation K L L) (k : ℕ)
  (A : PolynomialReconstructionConditions Q d k), Nonempty (Space_1 A)

def reconstruction_geometrically_connected : Prop := reconstruction_space_condition fun S => GeometricallyConnected S.π

def chart_index_type : Prop := field_extension_predicate_condition fun K L _ _ _ => ∀ (m : ℕ) (Q : Fin m → PadicComplexValuation K L) (R : Subring K) (c : AnalyticLocalSection K L m),
  c.Num_100 R Q → (∃ δ : Derivation R (c.ring R) (c.ring R), relative_derivation_condition_1 δ ∧ mordell_derivation_hypothesis δ ∧ ∀ y : c.ring R, y.1 = c.φ →
    subring_element_condition (c.ring R) ((δ y).1 / c.val (derivative c.G))) ∧ ∃ a : c.ring R, a.1 = c.alg_hom_eq_of_separable_pow Q ∧ a ≠ 0 ∧
      Algebra.Etale R (c.ring R ⧸ Ideal.span {a}) ∧ ∀ y : c.ring R, y ∈ Ideal.span {a} ↔
        ∀ j, (∀ z ∈ c.ring R, (Q j).1 z ≤ 1) → (Q j).1 y.1 < 1

def number_field_valuation_restriction : Prop := reconstruction_space_condition fun {_ L} _ _ _ {_ _ d _ _} S => ∃ (θ : Ω[S.X.X.functionField⁄Base S.π])
  (c : S.X.X → S.X.X.functionField) (l : L), θ ≠ 0 ∧
  (∀ y, ∃ U e, y ∈ U ∧ regular_differential_on S.π U (e • θ) ∧ ∀ z ∈ U, is_unit_at z (e / c z)) ∧
    S.PolynomialBaseCompatibility l c fun c => d c.φ / c.val (derivative c.G)

def number_field_valuation_normalization : Prop := reconstruction_space_condition fun {_ _} _ _ _ {_ Q _ _ _} S => ∃ (Z : Scheme.{0}) (z : Z ⟶ S.X.X)
  (f : S.X.X → S.X.X.functionField), IsClosedImmersion z ∧ Etale (z ≫ S.π) ∧ (∀ y, ∃ (U : S.X.X.affineOpens)
    (h : genericPoint S.X.X ∈ U.1) (a : Γ(S.X.X, U.1)), y ∈ U.1 ∧ z.ker.ideal U = Ideal.span {a} ∧
      ∀ w ∈ U.1, is_unit_at w ((S.X.X.presheaf.germ U.1 _ h a : S.X.X.functionField) / f w)) ∧
    S.PolynomialBaseCompatibility 1 f (fun c => c.alg_hom_eq_of_separable_pow Q) ∧ ∀ y, y ∈ Set.range z ↔ ¬ is_unit_at y (f y)

def reconstruction_bounded_integral_frame : Prop := reconstruction_space_condition fun {_ L} _ _ _ {_ Q d k _} S => ∀ (l : L) g, S.PolynomialBaseCompatibility l g (fun c => c.log_abs_eq_neg_weight_mul_ord Q d) →
  relative_function_field_condition S.π g ∧ ∃ (n n' : ℕ) (s : Fin n → _) (r : Fin n' → _), BoundedIntegralFrame g s r k

def reconstruction_pullback_with_nonunit_locus : Prop := reconstruction_space_condition fun {_ _} _ _ _ {_ Q _ _ A} S => ∀ j ∈ A.J, ∀ (E : Type) [Field E] [CharZero E]
  (C : SmoothCurve_1 E) (P : Set (ValuationSubring C.field)) f, DifferentialMatrixModel (A.Δ j) (hypersurface_of_finite_trdeg A.ρ j) Q E P →
  S.PolynomialBaseCompatibility 1 f (fun c => c.alg_hom_eq_of_separable_pow Q) → ∃ (t : Spec (.of E) ⟶ S.T.X) (i : C.X ⟶ S.X.X), IsPullback i C.hom S.π t ∧
    ∀ p : C.X, ¬ is_unit_at (i p) (f (i p)) ↔ ∃ O ∈ P, O.toSubring = localRing_1 p

def endpoint_order_condition : Prop := ∀ g m : ℕ, ∃ N, field_extension_predicate_condition fun K L _ _ _ => ∀ P : Fin m → PadicComplexValuation K L, prime_matrix_condition_of_siegel_geometry K L = g → Function.Injective P →
  ∃ x y G a b, IntegralProjectiveFamily N P x y G a b

def local_dedekind_condition : Prop := valuation_subring_predicate_condition_1 fun {K} L _ _ _ W => ∀ (m : ℕ) (Q : Fin m → PadicComplexValuation K L) d k (Δ : ApproximateRootTranslations K L m) (R : Subring K),
  d ≠ 0 → Δ.Num_100 R Q d k → (∀ b, ∀ c ∈ Δ.exists_curve_derivation_bound b, c.FiberwisePrimePresentation ⊤) ∧ (R ≤ W.toSubring →
    (∀ b, ∀ c ∈ Δ.exists_curve_derivation_bound b, c.FiberwisePrimePresentation R) → ∀ V, exists_bounded_irreducible_cover W Δ.f = {V} → Nonempty (DifferentialMatrixModel Δ R Q (ResidueField W)
      {O | ∃ j P, O = P.1.valuationSubring ∧ PolynomialIdentityWitness.exists_column_choice_for_det_product ⟨V, P⟩ Δ.f = exists_column_choice_for_det_product W Δ.f (exists_etale_factorization_1 W (Q j))}))

def integer_polynomial_pair_condition : Prop := valuation_subring_predicate_condition_1 fun {K} L _ _ _ W => ∀ (k M : Type) [Field k] [IsAlgClosed k] [Field M] [Algebra k M] [Mie_100 k M]
  (ψ : W →+* k) (x y : L) (G : W[X][Y]) (x' y' : M), Function.Surjective ψ → Transcendental K x → G.Monic →
  K⟮x, y⟯ = ⊤ → aevalAeval x y (G.map (mapRingHom W.subtype)) = 0 → Transcendental k x' → k⟮x', y'⟯ = ⊤ →
  G.natDegree = finrank k⟮x'⟯ M → aevalAeval x' y' (G.map (mapRingHom ψ)) = 0 → prime_matrix_condition_of_siegel_geometry k M ≤ prime_matrix_condition_of_siegel_geometry K L ∧
    ∃ (V : ValuationExtensionWithFrame L W) (e : ResidueField W ≃+* k) (e' : V.extended_coordinate_values ≃+* M), exists_bounded_irreducible_cover W x = {V} ∧ y ∈ V.V ∧ e' (V.dist_le_of_rare_residue_error x) = x' ∧
      e' (V.dist_le_of_rare_residue_error y) = y' ∧ (∀ a, e (residue W a) = ψ a) ∧ (∀ a, e' (algebraMap _ _ a) = algebraMap k M (e a)) ∧
      G.natDegree = finrank K⟮x⟯ L

def DifferentialCoordinateSystem : Prop := ∀ g m : ℕ, 2 < 2 * g + m → ∃ (N : ℕ) (σ : Fin N → Moc_100 m), ∀ (M : Type) [Field M]
  [Algebra (AlgebraicClosure ℚ) M] [Mie_100 (AlgebraicClosure ℚ) M] (P : Fin m → PadicComplexValuation (AlgebraicClosure ℚ) M),
  prime_matrix_condition_of_siegel_geometry (AlgebraicClosure ℚ) M = g → Function.Injective P →
    ∃ i, (σ i).BaseChangeCompatibility (AlgebraicClosure ℚ) (Set.range fun j => (P j).1.valuationSubring)

def homogeneous_test_restricted_valuation_condition : Prop := ∀ (F : Type) [Field F] [NumberField F] (P : Pair F) (m : ℕ), P.residue_degree_eq_finrank_of_surjective = m → ∃ (M : Type)
  (_ : Field M) (_ : Algebra (AlgebraicClosure ℚ) M) (_ : Mie_100 (AlgebraicClosure ℚ) M)
  (y : Fin m → PadicComplexValuation (AlgebraicClosure ℚ) M), prime_matrix_condition_of_siegel_geometry (AlgebraicClosure ℚ) M = P.C.prime_matrix_condition_of_siegel_geometry ∧ Function.Injective y ∧
  ∀ σ : Moc_100 m, σ.BaseChangeCompatibility (AlgebraicClosure ℚ) (Set.range fun j => (y j).1.valuationSubring) → ∃ (E : Type) (_ : Field E)
    (_ : NumberField E) (_ : Algebra F E) (τ : P.MatrixSplittingConditions E m),
      σ.BaseChangeCompatibility E {O : ValuationSubring τ.C.field | ∃ j, O.toSubring = localRing_1 (τ.y j).exists_balanced_affine_rescaling}

end w_arith.UniformTestBounds
