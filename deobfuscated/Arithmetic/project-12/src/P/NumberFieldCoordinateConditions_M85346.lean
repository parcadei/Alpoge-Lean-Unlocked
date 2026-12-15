import P.Place_M20165

noncomputable section
namespace w_arith.BaseValGeom
open Classical w_arith.PolyValuations Polynomial IntermediateField Module

section SmoothCenterResolutionWithNormalizedGap
variable (k K : Type) [Field k] [Field K] [Algebra k K]
def IsCurveFunctionField : Prop :=
  (∃ t : K, Transcendental k t ∧ FiniteDimensional k⟮t⟯ K) ∧ ∀ x : K, IsAlgebraic k x → ∃ c : k, algebraMap k K c = x
def joint_arithmetic_bounds : Submodule k Ω[K⁄k] :=
  ⨅ (O : ValuationSubring K) (_ : ∀ c : k, algebraMap k K c ∈ O),
    Submodule.span k {s | ∃ c ∈ O, ∃ u ∈ O, s = c • KaehlerDifferential.D k K u}
def prime_matrix_condition_of_siegel_geometry : ℕ := finrank k (joint_arithmetic_bounds k K)
def poi_100 : Set (ValuationSubring K) :=
  {O | (∀ c : k, algebraMap k K c ∈ O) ∧ ∀ y ∈ O, ∃ c : k, O.valuation (y - algebraMap k K c) < 1}
variable {k K}
def polynomial_point_condition (f : k[X]) (t y : K) : Prop :=
  Transcendental k t ∧ k⟮t, y⟯ = ⊤ ∧ y ^ 2 = aeval t f ∧ finrank k⟮t⟯ K = 2
def Mordell_1 : Prop := ∀ g, 2 ≤ g → ∀ (F : Type) [Field F] [NumberField F], ∃ B : ℕ,
  ∀ (K : Type) [Field K] [Algebra F K], IsCurveFunctionField F K → prime_matrix_condition_of_siegel_geometry F K = g → (poi_100 F K).encard ≤ B
def is_local_equation_pair : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (f : k[X]) (t y : K),
  Squarefree f → 0 < f.natDegree → polynomial_point_condition f t y → prime_matrix_condition_of_siegel_geometry k K = (f.natDegree - 1) / 2
def is_compatible_complex_structure : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K], IsCurveFunctionField k K →
  ∀ t : K, Transcendental k t → ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → ∀ V : Submodule k K,
    (∀ f, f ∈ V ↔ ∀ O : ValuationSubring K, (∀ c : k, algebraMap k K c ∈ O) → f ∈ O ∨ (t ∉ O ∧ f / t ^ n ∈ O)) →
      finrank k V + prime_matrix_condition_of_siegel_geometry k K = n * finrank k⟮t⟯ K + 1
def intermediate_field_hypothesis_5 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n N : ℕ) (F : MvPolynomial (Fin n) K),
  3 ≤ n → n < N → F.IsHomogeneous N →
  (∀ x : Fin n → AlgebraicClosure K, (∀ i, MvPolynomial.aeval x (MvPolynomial.pderiv i F) = 0) → x = 0) →
  ∃ G : MvPolynomial (Fin n) K, ¬ F ∣ G ∧ ∀ x : Fin n → K, MvPolynomial.eval x F = 0 → MvPolynomial.eval x G = 0
end SmoothCenterResolutionWithNormalizedGap

def FiberDegreeBounds (Q : ∀ (k L : Type) [Field k] [Field L] [Algebra k L], Prop) : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (N : ℕ) (c : Fin 4 → k) (S : Set (Fin 4 → k)), 4 < N → (∀ i, c i ≠ 0) →
    S.Infinite → (∀ s ∈ S, s 0 = 1 ∧ ∑ i, c i * s i ^ N = 0) →
    ∃ (L : Type) (_ : Field L) (_ : Algebra k L) (a : Fin 4 → L), IsCurveFunctionField k L ∧ Q k L ∧ a 0 = 1 ∧
      ∑ i, algebraMap k L (c i) * a i ^ N = 0 ∧
      {s ∈ S | ∃ O ∈ poi_100 k L, ∀ i, O.valuation (a i - algebraMap k L (s i)) < 1}.Infinite
def field_algebra_condition_11 (k L : Type) [Field k] [Field L] [Algebra k L] : Prop := (∃ t : L, k⟮t⟯ = ⊤) ∨
  ∃ (f : k[X]) (t y : L), Squarefree f ∧ f.natDegree = 3 ∧ polynomial_point_condition f t y
def fueter_polya_condition : Prop := ∀ (k L : Type) [Field k] [CharZero k] [Field L] [Algebra k L], IsCurveFunctionField k L →
  prime_matrix_condition_of_siegel_geometry k L ≤ 1 → (poi_100 k L).Nonempty → field_algebra_condition_11 k L
def intermediate_field_continuity_1 : Prop := ∀ (k L : Type) [Field k] [CharZero k] [Field L] [Algebra k L], IsCurveFunctionField k L →
  ∀ g : L, g ≠ 0 → {O ∈ poi_100 k L | O.valuation g ≠ 1}.Finite

def Over (P : ∀ (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Algebra (PadicAlgCl p) F],
    Derivation (PadicAlgCl p) F F → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Algebra (PadicAlgCl p) F] (D), P p F D

def ValuativeRankOneBounds : Prop := Over fun _ _ _ _ _ D => ∀ z c η Φ, IsIntegralPlanePresentation z c η Φ → ∃ H : FermionicVacuumRelations D z c, H.AuxiliarySizeBounds η
def integral_plane_presentation_degree_control : Prop := Over fun _ _ _ _ _ D => ∀ z c η Φ, IsIntegralPlanePresentation z c η Φ → ∀ H : FermionicVacuumRelations D z c, H.AuxiliarySizeBounds η → respects_degree_bound z c η
def bombieri_lang_height_hypothesis : Prop := Over fun p _ F _ _ D => ∀ l z c η Φ, valuation_extension_condition_12 p l → IsIntegralPlanePresentation z c η Φ → ∀ H : FermionicVacuumRelations D z c, H.AuxiliarySizeBounds η →
  ∀ a ρ, SmallRangeSequence c a ρ → ∃ δ : F → F, WeightedFiberEstimate p (H.v a ρ) δ ∧ δ (z - algebraMap _ F a) = 0 ∧
    ∀ t, δ (algebraMap _ F t) = algebraMap _ F (t * l t)
def AffineRatioCover : Prop := Over fun p _ _ _ _ D => ∀ l z c η Φ, valuation_extension_condition_12 p l → IsIntegralPlanePresentation z c η Φ → D z ≠ 0 →
  ∃ H : AnalyticLocalSection l D z c, H.toFermionicVacuumRelations.AuxiliarySizeBounds η ∧ respects_degree_bound z c η
def LocalSectionAxioms : Prop := Over fun p _ F _ _ D => ∀ l z c (H : AnalyticLocalSection l D z c) (b : Bool), (b = false → c ≠ 0) →
  ∃ w, H.Germ b w ∧ WeightedFiberEstimate p w (H.δ 0) ∧ (∀ g, ∃ t : PadicAlgCl p, eta_100 (w g) = Real.log ‖t‖ ∧ (t = 0 ↔ g = 0)) ∧
    ∀ g, w g ≤ 1 → ∃ t : PadicAlgCl p, w (g - algebraMap _ F t) < 1
def weighted_fiber_derivation_approximation : Prop := Over fun p _ F _ _ D => ∀ z η Φ (w : Valuation F Γ) δ δ', IsIntegralPlanePresentation z (0 : PadicAlgCl p) η Φ →
  respects_degree_bound z (0 : PadicAlgCl p) η → D z ≠ 0 → (∀ g, sum_109 (w g) = 0) → (∀ t : PadicAlgCl p, eta_100 (w (algebraMap _ F t)) = Real.log ‖t‖) →
  (∀ P : (PadicAlgCl p)[X], w (aeval z P) = P.support.sup fun n => w (algebraMap _ F (P.coeff n))) →
  (∀ g ∈ exists_column_choice_for_det_product z (0 : PadicAlgCl p) η, w g ≤ 1) → WeightedFiberEstimate p w δ → WeightedFiberEstimate p w δ' →
  (∀ t : PadicAlgCl p, δ (algebraMap _ F t) = δ' (algebraMap _ F t)) →
  ∃ φ : F, ∀ g, w (δ' g - δ g - φ * D g) ≤ w p * w g
def valuation_hypothesis_1 : Prop := Over fun _ _ _ _ _ D => ∀ α x y, TateNormalFormCoordinates D α x y → α ^ 3 ≠ 27 → RegularDerivation D
def Num_100 : Prop := Over fun p _ _ _ _ D => ∀ l α x y, valuation_extension_condition_12 p l → TateNormalFormCoordinates D α x y → ‖α‖ ≤ 1 → ‖α ^ 3 - 27‖ = 1 →
  Nonempty (PolynomialReconstructionConditions l D)
def divisor_frame_order_rank_bound : Prop := Over fun p _ _ _ _ D => ∀ l α x y, valuation_extension_condition_12 p l → TateNormalFormCoordinates D α x y → 1 < ‖α‖ → Nonempty (PolynomialReconstructionConditions l D)
def InvariantSpanningFamily (p : ℕ) {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) : Prop :=
  ∀ (base : Set F) (valuation_monomial_lt_comparison : (F → F) → Set F), base.Finite → (∀ δ, (valuation_monomial_lt_comparison δ).Finite) →
    ∃ C : Complex p K F D base valuation_monomial_lt_comparison, Nonempty (Core C)
def bounded_embedding_agreement : Prop := Over fun p _ _ _ _ D => ∀ l, RegularDerivation D → PolynomialReconstructionConditions l D → InvariantSpanningFamily p D
def exists_bounded_padic_cubic_parameter : Prop := ∀ (p : ℕ) [Fact p.Prime] (j : PadicAlgCl p), p ≠ 3 →
  ∃ α, SublatticeShiftAndTailConditions α ∧ j * (α ^ 3 - 27) = α ^ 3 * (α ^ 3 - 24) ^ 3
def ResidueBasisLifts (Q : ∀ (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Algebra (PadicAlgCl p) F],
    Derivation (PadicAlgCl p) F F → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k L : Type) [Field k] [CharZero k] [Field L] [Algebra k L] (e : k →+* PadicAlgCl p)
    (f : k[X]) (t y : L), p ≠ 3 → Squarefree f → f.natDegree = 3 → polynomial_point_condition f t y →
    ∃ (F : Type) (_ : Field F) (_ : Algebra (PadicAlgCl p) F) (D : Derivation (PadicAlgCl p) F F) (j : L →+* F)
      (κ : PadicAlgCl p) (E : Derivation k L L), Q p F D ∧ (∀ c, j (algebraMap k L c) = algebraMap _ F (e c)) ∧
      κ ≠ 0 ∧ (∀ g, D (j g) = algebraMap _ F κ * j (E g)) ∧
      ∀ O ∈ poi_100 k L, ∃ u, Place_1 (PadicAlgCl p) u ∧ ∀ g, u (j g) ≤ 1 ↔ g ∈ O
def ProjectiveImageCriterion : Prop := ResidueBasisLifts fun _ _ _ _ _ D => ∃ α x y, SublatticeShiftAndTailConditions α ∧ TateNormalFormCoordinates D α x y
def is_admissible_scale_sequence : Prop := ResidueBasisLifts fun p _ _ _ _ D => RegularDerivation D ∧ InvariantSpanningFamily p D
def FixedPairDecomposition : Prop := FiberDegreeBounds field_algebra_condition_11

def affine_ratio_cover_of_prime_independence : Prop := ValuativeRankOneBounds → integral_plane_presentation_degree_control → bombieri_lang_height_hypothesis → AffineRatioCover
def valuation_field_hypothesis_1 : Prop := AffineRatioCover → LocalSectionAxioms → weighted_fiber_derivation_approximation → valuation_hypothesis_1 → Num_100
def modular_family_condition_2 : Prop := AffineRatioCover → LocalSectionAxioms → weighted_fiber_derivation_approximation → valuation_hypothesis_1 → divisor_frame_order_rank_bound
def dedekind_place_condition_1 : Prop := exists_bounded_padic_cubic_parameter → ProjectiveImageCriterion
def local_number_field_condition_3 : Prop := padic_approximate_log_existence → ProjectiveImageCriterion → valuation_hypothesis_1 → Num_100 → divisor_frame_order_rank_bound → bounded_embedding_agreement → is_admissible_scale_sequence
def fueter_polya_reduction_condition : Prop := is_compatible_complex_structure → is_local_equation_pair → fueter_polya_condition
def global_number_field_condition : Prop := intermediate_field_hypothesis_5 → FiberDegreeBounds fun _ _ _ _ _ => True
def cone_linearization_iff_exists_derivable_curve : Prop := (FiberDegreeBounds fun _ _ _ _ _ => True) → Mordell_1 → fueter_polya_condition → FixedPairDecomposition

theorem valuation_of_prime_and_dedekind_conditions (h0 : padic_approximate_log_existence) (h1 : ValuativeRankOneBounds) (h2 : integral_plane_presentation_degree_control) (h3 : bombieri_lang_height_hypothesis) (h4 : affine_ratio_cover_of_prime_independence) (h5 : LocalSectionAxioms) (abv_100 : weighted_fiber_derivation_approximation)
    (h7 : valuation_hypothesis_1) (h_loc_9582 : valuation_field_hypothesis_1) (h_loc_102 : modular_family_condition_2) (hlo_156 : bounded_embedding_agreement) (h_loc_5274 : exists_bounded_padic_cubic_parameter) (h12 : dedekind_place_condition_1) (h13 : local_number_field_condition_3) : is_admissible_scale_sequence :=
  h13 h0 (h12 h_loc_5274) h7 (h_loc_9582 (h4 h1 h2 h3) h5 abv_100 h7) (h_loc_102 (h4 h1 h2 h3) h5 abv_100 h7) hlo_156

theorem exists_curve_coordinate_support (ist_101 : intermediate_field_hypothesis_5) (ite_101 : Mordell_1) (ite_102 : is_compatible_complex_structure) (fou_104 : is_local_equation_pair) (h1 : fueter_polya_reduction_condition) (h2 : global_number_field_condition)
    (h3 : cone_linearization_iff_exists_derivable_curve) : FixedPairDecomposition := h3 (h2 ist_101) ite_101 (h1 ite_102 fou_104)

end w_arith.BaseValGeom
