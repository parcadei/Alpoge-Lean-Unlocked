import P.ConjugateDualListCriterion_M56369
import P.FieldPolynomialGeneration_M11862

noncomputable section

open MvPolynomial w_arith.V.SchemeSetting_1 Filter CategoryTheory AlgebraicGeometry

namespace w_arith.Hyperbolic_1.Log_1

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n N s : ℕ}

def OffBoundary_1 (g : Fin s → MvPolynomial (Fin N) k) (d : ℕ) (x : Fin N → K) (O : ValuationSubring K) : Prop :=
  ∀ b, x b ≠ 0 → (∀ i, x i / x b ∈ O) → ∃ l, 1 ≤ O.valuation (aeval x (g l) / x b ^ d)

def IsLogOn_1 (g : Fin s → MvPolynomial (Fin N) k) (d : ℕ) (x : Fin N → K) (O : ValuationSubring K) {p m : ℕ}
    (ω : PluriForm_1 k K p m) : Prop := ∃ (t : ℕ) (c : Fin t → K) (z : Fin t → Fin m → Fin p → K), (∀ a, c a ∈ O) ∧
  (∀ a e i, z a e i ≠ 0 ∧ (OffBoundary_1 g d x O → O.valuation (z a e i) = 1)) ∧
    ω = ∑ a, (c a / ∏ e, ∏ i, z a e i) • (PiTensorProduct.tprod K fun e => wedgeD_1 k p (z a e) : PluriForm_1 k K p m)

def IsLogGeneralType_1 (g : Fin s → MvPolynomial (Fin N) k) (d : ℕ) (x : Fin N → K) (n : ℕ) : Prop := HasTrdeg_1 k K n ∧
  ∃ (m : ℕ) (ω : Fin (n + 1) → PluriForm_1 k K n m), IndependentRatios_1 k n m ω ∧
    ∀ i (O : ValuationSubring K), (∀ a : k, algebraMap k K a ∈ O) → IsLogOn_1 g d x O (ω i)

def bombieri_lang_height_bound_1 : Prop := ∀ (k K : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] (Y : ProjectiveImageCriterion k K)
  (n s d e : ℕ) (g : Fin s → MvPolynomial (Fin (Y.M + 1)) k) (G : MvPolynomial (Fin (Y.M + 1)) k), 0 < n →
  HasTrdeg_1 k K n → (∀ l, (g l).IsHomogeneous d) → (∃ l, aeval Y.x (g l) ≠ 0) → G.IsHomogeneous e → aeval Y.x G ≠ 0 →
  height_exceptional_set_condition {y : Space_1 (Y.M + 1) | dyadic_derivation_condition.point_character_compatible Y y ∧ ∃ l, aeval y (g l) ≠ 0} {y | aeval y G = 0} →
    IsLogGeneralType_1 g d Y.x n

def polynomial_relation_bombieri_lang_condition : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (Y : ProjectiveImageCriterion k K)
  (n s d : ℕ) (g : Fin s → MvPolynomial (Fin (Y.M + 1)) k), 0 < n → (⊤ : IntermediateField ℚ k).FG →
  (∀ l, (g l).IsHomogeneous d) → (∃ l, aeval Y.x (g l) ≠ 0) → IsLogGeneralType_1 g d Y.x n →
    ∃ (G : MvPolynomial (Fin (Y.M + 1)) k) (e : ℕ), G.IsHomogeneous e ∧ aeval Y.x G ≠ 0 ∧
      ∀ (F : Type) [Field F] [Algebra k F] (T : Finset F), (⊤ : IntermediateField k F).FG →
        {y : Projectivization F (Fin (Y.M + 1) → F) | dyadic_derivation_condition.point_character_compatible Y y.rep ∧ aeval y.rep G ≠ 0 ∧
          ∀ O : ValuationSubring F, (∀ c ∈ T, c ∈ O) → OffBoundary_1 g d y.rep O}.Finite

def height_filtration_condition : Prop := ∀ (k : Type) [Field k] [CharZero k] [Algebra k ℂ] (N s d : ℕ)
  (G H : Set (MvPolynomial (Fin N) k)) (g : Fin s → MvPolynomial (Fin N) k), (⊤ : IntermediateField ℚ k).FG →
  (∀ f ∈ G ∪ H, ∃ e, f.IsHomogeneous e) → (∀ l, (g l).IsHomogeneous d) →
  height_exceptional_set_condition {y : Space_1 N | y ≠ 0 ∧ (∀ f ∈ G, aeval y f = 0) ∧ ∃ l, aeval y (g l) ≠ 0} {y | ∀ h ∈ H, aeval y h = 0} →
  ∀ (F : Type) [Field F] [Algebra k F] [FiniteDimensional k F] (T : Finset F),
    {x : Projectivization F (Fin N → F) | (∀ f ∈ G, aeval x.rep f = 0) ∧ (∃ h ∈ H, aeval x.rep h ≠ 0) ∧
      ∀ O : ValuationSubring F, (∀ c ∈ T, c ∈ O) → OffBoundary_1 g d x.rep O}.Finite

def height_growth_condition : Prop := ∃ R : SchemeGeometry_7.scheme_family.{0}, SchemeGeometry_7.scheme_ring_condition_2 R

def ideal_character_condition : Prop := ∀ (k : Type) [Field k] [CharZero k] (X : Scheme.{0}) (f : X ⟶ Spec (CommRingCat.of k))
  [Smooth f] [QuasiCompact f] [IsIntegral X] (J : X.IdealSheafData), J ≠ ⊥ → ∃ t : SchemeGeometry_7.BlowupSequence_1 X,
    Nonempty t.top ∧ Smooth (t.terminal_tower_map ≫ f) ∧ SchemeGeometry_7.ideal_sheaf_condition_3 (J.comap t.terminal_tower_map) ∧
      SchemeGeometry_7.ideal_sheaf_condition_2 (SchemeGeometry_7.preimage_ideal_sheaf t.terminal_tower_map J.support)

def projective_chart_overlap_condition (Y : ProjectiveImageCriterion k K) {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of k)) (η : Spec (CommRingCat.of K) ⟶ X) :
    Prop := ∃ ι : ∀ b, Spec (CommRingCat.of (Y.exists_chart_for_parameter_fiber b)) ⟶ X,
  (∀ b, IsOpenImmersion (ι b) ∧ ι b ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k (Y.exists_chart_for_parameter_fiber b))) ∧
    Spec.map (CommRingCat.ofHom (Y.exists_chart_for_parameter_fiber b).val.toRingHom) ≫ ι b = η) ∧ (∀ x : X, ∃ b q, (ι b).base q = x) ∧
  ∀ b c (q : PrimeSpectrum (Y.exists_chart_for_parameter_fiber b)), (∃ q', (ι c).base q' = (ι b).base q) ↔
    (⟨Y.x c / Y.x b, Algebra.subset_adjoin ⟨c, rfl⟩⟩ : Y.exists_chart_for_parameter_fiber b) ∉ q.asIdeal

def bombieri_lang_height_statement : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (Y : ProjectiveImageCriterion k K) (X : Scheme.{0})
  (f : X ⟶ Spec (CommRingCat.of k)) (η : Spec (CommRingCat.of K) ⟶ X) (t : SchemeGeometry_7.BlowupSequence_1 X), projective_chart_overlap_condition Y f η →
    Nonempty t.top → ∃ (Y' : ProjectiveImageCriterion k K) (η' : Spec (CommRingCat.of K) ⟶ t.top), projective_chart_overlap_condition Y' (t.terminal_tower_map ≫ f) η' ∧
      η' ≫ t.terminal_tower_map = η ∧ ∀ b', ∃ b, Y.exists_chart_for_parameter_fiber b ≤ Y'.exists_chart_for_parameter_fiber b'

def projective_image_polynomial_condition (Y₀ Y : ProjectiveImageCriterion k K) (g : Fin s → MvPolynomial (Fin (Y₀.M + 1)) k) (d n : ℕ) : Prop := ∀ b,
  Algebra.Smooth k (Y.exists_chart_for_parameter_fiber b) ∧ ∃ b₀, Y₀.exists_chart_for_parameter_fiber b₀ ≤ Y.exists_chart_for_parameter_fiber b ∧ ∀ q : PrimeSpectrum (Y.exists_chart_for_parameter_fiber b), q.asIdeal.IsMaximal →
    ∃ (z : Fin n → K) (a : Fin n → ℕ) (l : Fin s), (∀ i, z i ∈ Y.localRing_1 b q ∧ z i ≠ 0 ∧
        ∀ w ∈ Y.localRing_1 b q, w * (∏ j ∈ Finset.univ.erase i, z j) / z i ∈ Y.localRing_1 b q → w / z i ∈ Y.localRing_1 b q) ∧
      (∀ w ∈ Y.localRing_1 b q, ∃ c : Fin n → K, (∀ i, c i ∈ Y.localRing_1 b q) ∧
        KaehlerDifferential.D k K w = ∑ i, c i • KaehlerDifferential.D k K (z i)) ∧
      aeval Y₀.x (g l) ≠ 0 ∧ (∏ i, z i ^ a i) / (aeval Y₀.x (g l) / Y₀.x b₀ ^ d) ∈ Y.localRing_1 b q ∧
        ∀ l', aeval Y₀.x (g l') / Y₀.x b₀ ^ d / ∏ i, z i ^ a i ∈ Y.localRing_1 b q

def valuation_subalgebra_condition : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (Y₀ : ProjectiveImageCriterion k K) (n s d : ℕ)
  (g : Fin s → MvPolynomial (Fin (Y₀.M + 1)) k), HasTrdeg_1 k K n → (∀ l, (g l).IsHomogeneous d) →
    (∃ l, aeval Y₀.x (g l) ≠ 0) → ∃ Y, projective_image_polynomial_condition Y₀ Y g d n

def height_comparison_condition : Prop := ∀ (k K W : Type) [Field k] [Field K] [Algebra k K] [AddCommGroup W] [Module K W]
  (Y : ProjectiveImageCriterion k K) (M : ∀ b, Submodule (Y.exists_chart_for_parameter_fiber b) W), (∀ b, (M b).FG) →
  (∀ b c, ∀ w ∈ M b, ∃ e : ℕ, (Y.x b / Y.x c) ^ e • w ∈ M c) → ∃ (R e : ℕ) (ν : Fin R → W),
    ∀ b, M b = Submodule.span (Y.exists_chart_for_parameter_fiber b) (Set.range fun i => (Y.x b ^ e)⁻¹ • ν i)

def homogeneous_expansion_after_coordinate_mul : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (Y : ProjectiveImageCriterion k K) (s d e : ℕ)
  (g : Fin s → K) (w : K), (∀ b, w / Y.x b ^ (d + e) ∈ Submodule.span (Y.exists_chart_for_parameter_fiber b) (Set.range fun l => g l / Y.x b ^ d)) →
    ∀ᶠ t : ℕ in atTop, ∀ b, ∃ A : Fin s → MvPolynomial (Fin (Y.M + 1)) k, (∀ l, (A l).IsHomogeneous (e + t)) ∧
      Y.x b ^ t * w = ∑ l, aeval Y.x (A l) * g l

def derivation_pair_condition [Algebra k ℂ] {M : ℕ} (x : Fin (M + 1) → K) (C : Pair (M + 1) n)
    (ω : Fin C.P → Derivation k K K →ₗ[K] K) (ε : Fin C.P → K) : Prop := coordinate_locus_condition (k := k) x C.homogeneous_system_of_integral_extension ∧
  ∃ (σ : Fin C.R → Fin (M + 1) → MvPolynomial (Fin (M + 1)) k) (θ : Fin C.R → Fin C.P → MvPolynomial (Fin (M + 1)) k)
    (u : Fin C.P → MvPolynomial (Fin (M + 1)) k), (∀ i l, C.field i l = map (algebraMap k ℂ) (σ i l)) ∧
    (∀ i a, C.value i a = map (algebraMap k ℂ) (θ i a)) ∧ (∀ a, C.euler a = map (algebraMap k ℂ) (u a) ∧ ε a = aeval x (u a)) ∧
      ∀ D : Derivation k K K, ∃ c : Fin C.R → K, (∀ l, ∑ i, c i * aeval x (σ i l) = D (x l)) ∧
        ∀ a, ∑ i, c i * aeval x (θ i a) = ω a D

def augmented_derivation_rows {P : ℕ} (ω : Fin P → Derivation k K K →ₗ[K] K) (ε : Fin P → K) (D : Fin n → Derivation k K K) :
    Fin (n + 1) → Fin P → K := Fin.cons ε fun j a => ω a (D j)

def derivation_pairing_condition (Y₀ Y : ProjectiveImageCriterion k K) (g : Fin s → MvPolynomial (Fin (Y₀.M + 1)) k) (d n r : ℕ) {P : ℕ}
    (ω : Fin P → Derivation k K K →ₗ[K] K) (ε : Fin P → K) : Prop :=
  (∀ D : Fin n → Derivation k K K, LinearIndependent K D → ∃ α, row_100 (augmented_derivation_rows ω ε D) α ≠ 0) ∧
  ∀ O : ValuationSubring K, (∀ a : k, algebraMap k K a ∈ O) → ∀ b, (∀ i, Y.x i / Y.x b ∈ O) → ∃ z : Fin n → K,
    (∀ i, z i ≠ 0 ∧ (OffBoundary_1 g d Y₀.x O → O.valuation (z i) = 1)) ∧ ∀ α, ∃ c ∈ O, ∀ D : Fin n → Derivation k K K,
      row_100 (augmented_derivation_rows ω ε D) α = c * Y.x b ^ r * dyadic_derivation_condition.complement_jacobian D z

def bombieri_lang_differential_statement : Prop := ∀ (k K : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] (Y₀ Y : ProjectiveImageCriterion k K) (n s d : ℕ)
  (g : Fin s → MvPolynomial (Fin (Y₀.M + 1)) k), HasTrdeg_1 k K n → (∀ l, (g l).IsHomogeneous d) → projective_image_polynomial_condition Y₀ Y g d n →
  ∃ (C : Pair (Y.M + 1) n) (ω : _) (ε : _), derivation_pair_condition Y.x C ω ε ∧ derivation_pairing_condition Y₀ Y g d n ((n + 1) * (C.k + 1)) ω ε ∧
    ∀ y ∈ C.paired_bounds_of_parity_reduction, ∃ (a : Fin (Y₀.M + 1) → MvPolynomial (Fin (Y.M + 1)) k) (e : ℕ) (c : K),
      (∀ i, (a i).IsHomogeneous e ∧ aeval Y.x (a i) = c * Y₀.x i) ∧ (fun i => aeval y (a i)) ≠ 0 ∧
        ∃ l, aeval (fun i => aeval y (a i)) (g l) ≠ 0

def derivation_coefficient_condition {P : ℕ} (x : Fin N → K) (ω : Fin P → Derivation k K K →ₗ[K] K) (ε : Fin P → K) (ξ : Fin n → K)
    (D : Fin n → Derivation k K K) (l : Fin (n + 1) → Fin N → (Fin (n + 1) → Fin P) → k) (ζ : K) : Prop :=
  IsTranscendenceBasis k ξ ∧ (∀ i j, D j (ξ i) = if i = j then 1 else 0) ∧ ζ ≠ 0 ∧
    (∀ i, conjugate_dual_list_criterion (fun a α => algebraMap k K (l i a α)) x (augmented_derivation_rows ω ε D) = (Fin.cons 1 ξ : Fin (n + 1) → K) i * ζ) ∧
      ∀ a α, Dominates_1 k (fun i => (Fin.cons 1 ξ : Fin (n + 1) → K) i * ζ) (x a * row_100 (augmented_derivation_rows ω ε D) α)

def bombieri_lang_uniform_statement : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (Y₀ Y : ProjectiveImageCriterion k K)
  (n s d r P : ℕ) (g : Fin s → MvPolynomial (Fin (Y₀.M + 1)) k) (ω : Fin P → Derivation k K K →ₗ[K] K) (ε : Fin P → K),
  HasTrdeg_1 k K n → derivation_pairing_condition Y₀ Y g d n r ω ε → ∃ (ξ : Fin n → K) (D : Fin n → Derivation k K K) (l : _) (ζ : K),
    derivation_coefficient_condition Y.x ω ε ξ D l ζ ∧ ∀ (m j : ℕ) (w : K), j < m → w ≠ 0 → Wei_100 k Y.x ξ ((r + 1) * m) j w →
      IsLogGeneralType_1 g d Y₀.x n

def cone_specialization_condition [Algebra k ℂ] {M : ℕ} (x : Fin (M + 1) → K) (ξ : Fin n → K) (t : K) (Δ : MvPolynomial (Fin n) k)
    {C : Pair (M + 1) n} {Z : SeparatingFormFamily n} (u : ConePolynomialData C Z) : Prop := invariant_specialization_condition ξ t Δ Z ∧
  ∀ i, ∃ S : Polynomial (MvPolynomial (Fin n) k), u.num i = complexify_polynomial S ∧ eval_section_at_point ξ t S = aeval ξ Δ * x i

def exists_cone_specialization_preserving_nonzero : Prop := ∀ (k K : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] (n : ℕ) (Y : ProjectiveImageCriterion k K)
  (C : Pair (Y.M + 1) n) (ω : _) (ε : _) (ξ : Fin n → K) (D : Fin n → Derivation k K K) (l : _) (ζ : K)
  (h : MvPolynomial (Fin (Y.M + 1)) k), derivation_pair_condition Y.x C ω ε → derivation_coefficient_condition Y.x ω ε ξ D l ζ → aeval Y.x h ≠ 0 →
    ∃ (t : K) (Δ : MvPolynomial (Fin n) k) (Z : SeparatingFormFamily n) (u : ConePolynomialData C Z), cone_specialization_condition Y.x ξ t Δ u ∧
      ∀ p ∈ Z.homogeneous_system_of_integral_extension, aeval (Z.tangent_minor_cross_identity u.num 1 p) h ≠ 0

def exceptional_height_condition : Prop := ∀ (k K : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] (n : ℕ) (Y : ProjectiveImageCriterion k K)
  (C : Pair (Y.M + 1) n) (ξ : Fin n → K) (t : K) (Δ : MvPolynomial (Fin n) k) (Z : SeparatingFormFamily n) (u : ConePolynomialData C Z)
  (m j : ℕ) (w : K) (δ : ℝ), coordinate_locus_condition (k := k) Y.x C.homogeneous_system_of_integral_extension → cone_specialization_condition Y.x ξ t Δ u → 0 < m → (j : ℝ) ≤ (1 + δ) * m →
    w ≠ 0 → Wei_100 k Y.x ξ (((n + 1) * (C.k + 1) + 1) * m) j w →
      ∃ h : MvPolynomial (Fin n) ℂ, h ≠ 0 ∧ ∀ p ∈ Z.homogeneous_system_of_integral_extension, eval p.1 h ≠ 0 → C.integer_parameter_condition δ (Z.tangent_minor_cross_identity u.num 1 p)

def polynomial_relation_condition_1 : Prop := ∀ (k K : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] (n M : ℕ) (x : Fin (M + 1) → K)
  (C : Pair (M + 1) n) (ξ : Fin n → K) (t : K) (Δ : MvPolynomial (Fin n) k) (Z : SeparatingFormFamily n) (u : ConePolynomialData C Z)
  (E j r : ℕ) (S : Fin r → Polynomial (MvPolynomial (Fin n) ℂ)), cone_specialization_condition x ξ t Δ u → LinearIndependent ℂ S →
  (∀ i, (S i).natDegree < Z.eqn.natDegree ∧ ∃ B : ℝ, ∀ p ∈ Z.homogeneous_system_of_integral_extension,
    ‖eval_nested_mv_polynomial (S i) p‖ ^ 2 * exists_bounded_radical_certificate (Z.tangent_minor_cross_identity u.num 1 p) ^ E ≤ B * (1 + exists_bounded_radical_certificate p.1) ^ j) →
  ∃ w : Fin r → K, LinearIndependent k w ∧ ∀ a, Wei_100 k x ξ E j (w a)

def weighted_frame_polynomial_existence : Prop := ∀ (k K : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] (n : ℕ) (Y : ProjectiveImageCriterion k K)
  (C : Pair (Y.M + 1) n) (ω : _) (ε : _) (ξ : Fin n → K) (D : Fin n → Derivation k K K) (l : _) (ζ : K)
  (h : MvPolynomial (Fin (Y.M + 1)) k), 0 < n → derivation_pair_condition Y.x C ω ε → derivation_coefficient_condition Y.x ω ε ξ D l ζ → aeval Y.x h ≠ 0 →
    (∀ y ∈ C.paired_bounds_of_parity_reduction, aeval y h ≠ 0 → ∃ B, ∀ᶠ x in nhds y, C.analytic_growth_at_point x B) →
      ∃ (m j : ℕ) (w : K), j < m ∧ w ≠ 0 ∧ Wei_100 k Y.x ξ (((n + 1) * (C.k + 1) + 1) * m) j w

end w_arith.Hyperbolic_1.Log_1
