import P.ProjectiveKobayashiChain_M18323
import P.BombieriLangConjecture_M17540
import R.StableUnderBaseChangedEndomorphism_M27649

noncomputable section

open MvPolynomial w_arith.V.SchemeSetting_1 Filter CategoryTheory AlgebraicGeometry

namespace w_arith.Hyperbolic_1

def HyperbolicFinite_1 : Prop := ∀ (k : Type) [Field k] [NumberField k] [Algebra k ℂ] (N : ℕ)
  (G : Set (MvPolynomial (Fin N) k)), (∀ g ∈ G, ∃ e, g.IsHomogeneous e) →
  (∀ f : ℂ → Fin N → ℂ, Differentiable ℂ f → (∀ z, f z ≠ 0 ∧ ∀ g ∈ G, aeval (f z) g = 0) →
    ∀ z w i j, f z i * f w j = f z j * f w i) →
  ∀ (F : Type) [Field F] [NumberField F] [Algebra k F],
    {x : Projectivization F (Fin N → F) | ∀ g ∈ G, aeval x.rep g = 0}.Finite

def bombieri_lang_reduction : Prop := ∀ (k : Type) [Field k] [Algebra k ℂ] (V : HomogeneousPrimeIdeal k) (n : ℕ), 0 < n →
  HasTrdeg_1 k V.coordinate_field_of_two_families n → NoEntireCurve_1 {y : Space_1 (V.M + 1) | V.DifferentialGenericPoint y} →
    field_extension_degree_condition_1 k V.coordinate_field_of_two_families n

def bombieri_lang_height_bound_1 : Prop := ∀ (k : Type) [Field k] [Algebra k ℂ] (V : HomogeneousPrimeIdeal k) (n e : ℕ)
  (G : MvPolynomial (Fin (V.M + 1)) k), 0 < n → HasTrdeg_1 k V.coordinate_field_of_two_families n → G.IsHomogeneous e → G ∉ V.ideal →
    height_exceptional_set_condition {y : Space_1 (V.M + 1) | V.DifferentialGenericPoint y} {y | aeval y G = 0} →
      field_extension_degree_condition_1 k V.coordinate_field_of_two_families n

def bombieri_lang_condition : Prop := ∀ (F : Type) [Field F] (M : ℕ) (P : Set (Projectivization F (Fin (M + 1) → F))), P.Infinite →
  ∃ (V : HomogeneousPrimeIdeal F) (h : V.M = M) (n : ℕ) (Q : Set (Projectivization F (Fin (M + 1) → F))), 0 < n ∧
    HasTrdeg_1 F V.coordinate_field_of_two_families n ∧ Q ⊆ P ∧ ∀ (g : MvPolynomial (Fin (M + 1)) F) (e : ℕ), g.IsHomogeneous e →
      ((∀ x ∈ Q, aeval x.rep g = 0) ↔ rename (Fin.cast (congrArg (· + 1) h.symm)) g ∈ V.ideal) ∧
        ({x ∈ Q | aeval x.rep g = 0}.Infinite → ∀ x ∈ Q, aeval x.rep g = 0) ∧ Q.Infinite

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n : ℕ}

def GaloisRestrictionWitness (Y : ProjectiveImageCriterion k K) {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of k)) : Prop :=
  ∃ (ι : ∀ b, Spec (CommRingCat.of (Y.exists_chart_for_parameter_fiber b)) ⟶ X) (η : Spec (CommRingCat.of K) ⟶ X),
    (∀ b, IsOpenImmersion (ι b) ∧ ι b ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k (Y.exists_chart_for_parameter_fiber b))) ∧
      Spec.map (CommRingCat.ofHom (Y.exists_chart_for_parameter_fiber b).val.toRingHom) ≫ ι b = η) ∧
    (∀ x : X, ∃ b q, (ι b).base q = x) ∧
    ∀ b c (q : PrimeSpectrum (Y.exists_chart_for_parameter_fiber b)), (∃ q', (ι c).base q' = (ι b).base q) ↔
      (⟨Y.x c / Y.x b, Algebra.subset_adjoin ⟨c, rfl⟩⟩ : Y.exists_chart_for_parameter_fiber b) ∉ q.asIdeal

def bombieri_lang_condition_5 : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (Y : ProjectiveImageCriterion k K),
  ∃ (X : Scheme.{0}) (f : X ⟶ Spec (CommRingCat.of k)), GaloisRestrictionWitness Y f

def bombieri_lang_conjecture_9 : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (Y : ProjectiveImageCriterion k K)
  (J : ∀ b, Ideal (Y.exists_chart_for_parameter_fiber b)), (∀ b c (a : Y.exists_chart_for_parameter_fiber b), a ∈ J b → ∃ (e : ℕ) (a' : Y.exists_chart_for_parameter_fiber c), a' ∈ J c ∧
    (a' : K) = a * (Y.x b / Y.x c) ^ e) → ∃ (R e : ℕ) (g : Fin R → K) (a : ∀ b, Fin R → Y.exists_chart_for_parameter_fiber b),
      ∀ b, (∀ l, (a b l : K) = g l / Y.x b ^ e) ∧ J b = Ideal.span (Set.range (a b))

def galois_restriction_witness_of_composition : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (Y : ProjectiveImageCriterion k K) (X X' : Scheme.{0})
  (f : X ⟶ Spec (CommRingCat.of k)) (π : X' ⟶ X) (J : X.IdealSheafData), GaloisRestrictionWitness Y f → SchemeGeometry_7.ideal_morphism_condition π J →
    Nonempty X' → ∃ Y' : ProjectiveImageCriterion k K, GaloisRestrictionWitness Y' (π ≫ f)

def SmoothSeparatedModel : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K], Nonempty (ProjectiveImageCriterion k K) →
  ∃ Y : ProjectiveImageCriterion k K, ∀ b, Algebra.Smooth k (Y.exists_chart_for_parameter_fiber b)

def coordinate_locus_condition [Algebra k ℂ] {N : ℕ} (x : Fin N → K) (S : Set (Space_1 N)) : Prop := ∀ y, y ∈ S ↔ y ≠ 0 ∧
  ∀ (G : MvPolynomial (Fin N) k) (e : ℕ), G.IsHomogeneous e → aeval x G = 0 → aeval y G = 0

def bombieri_lang_conjecture_1 : Prop := ∀ (k K : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] (n : ℕ) (Y : ProjectiveImageCriterion k K),
  HasTrdeg_1 k K n → (∀ b, Algebra.Smooth k (Y.exists_chart_for_parameter_fiber b)) → ∃ C : Cone (Y.M + 1) n, coordinate_locus_condition (k := k) Y.x C.homogeneous_system_of_integral_extension

def Birational_1 : Prop := ∀ (k : Type) [Field k] [Algebra k ℂ] (V : HomogeneousPrimeIdeal k) (Y : ProjectiveImageCriterion k V.coordinate_field_of_two_families)
  (S : Set (Space_1 (Y.M + 1))) (G : MvPolynomial (Fin (V.M + 1)) k) (g : ℕ), coordinate_locus_condition (k := k) Y.x S →
  G.IsHomogeneous g → G ∉ V.ideal → bounded_height_set {y : Space_1 (V.M + 1) | V.DifferentialGenericPoint y} ∧
  ∃ (e e' : ℕ) (a : Fin (V.M + 1) → MvPolynomial (Fin (Y.M + 1)) k) (b : Fin (Y.M + 1) → MvPolynomial (Fin (V.M + 1)) k)
    (h : MvPolynomial (Fin (Y.M + 1)) k), 0 < e ∧ (∀ i, (b i).IsHomogeneous e) ∧ (∀ i, (a i).IsHomogeneous e') ∧
      aeval Y.x (h * aeval a G) ≠ 0 ∧ ∀ y ∈ S,
      (fun i => aeval y (a i)) ∈ insert 0 {y : Space_1 (V.M + 1) | V.DifferentialGenericPoint y} ∧
        ∀ l, aeval (fun i => aeval y (a i)) (b l) = aeval y h * y l

variable (k) in
def Dominates_1 {κ : Type} (g : κ → K) (f : K) : Prop :=
  ∀ O : ValuationSubring K, (∀ a : k, algebraMap k K a ∈ O) → ∃ j, O.valuation f ≤ O.valuation (g j)

variable (k) in
def Wei_100 {N : ℕ} (x : Fin N → K) (ξ : Fin n → K) (E j : ℕ) (s : K) : Prop :=
  ∀ b, Dominates_1 k (fun i => (Fin.cons 1 ξ : Fin (n + 1) → K) i ^ j) (s * x b ^ E)

def augmented_derivation_rows_1 {N : ℕ} (x : Fin N → K) (D : Fin n → Derivation k K K) : Fin (n + 1) → Fin N → K :=
  Fin.cons x fun j i => D j (x i)

def derivation_coefficient_condition {N : ℕ} (x : Fin N → K) (ξ : Fin n → K) (D : Fin n → Derivation k K K)
    (l : Fin (n + 1) → Fin N → (Fin (n + 1) → Fin N) → k) (ζ : K) : Prop :=
  IsTranscendenceBasis k ξ ∧ (∀ i j, D j (ξ i) = if i = j then 1 else 0) ∧ ζ ≠ 0 ∧
    (∀ i, conjugate_dual_list_criterion (fun a α => algebraMap k K (l i a α)) x (augmented_derivation_rows_1 x D) = (Fin.cons 1 ξ : Fin (n + 1) → K) i * ζ) ∧
      ∀ a α, Dominates_1 k (fun i => (Fin.cons 1 ξ : Fin (n + 1) → K) i * ζ) (x a * row_100 (augmented_derivation_rows_1 x D) α)

def dominating_transcendence_basis : Prop := ∀ (k K ι : Type) [Field k] [CharZero k] [Field K] [Algebra k K] [Fintype ι] (n : ℕ)
  (z : ι → K) (a : ι), HasTrdeg_1 k K n → z a ≠ 0 → IntermediateField.adjoin k (Set.range fun i => z i / z a) = ⊤ →
  ∃ ζ : Fin (n + 1) → K, (∀ i, ζ i ∈ Submodule.span k (Set.range z)) ∧ ζ 0 ≠ 0 ∧
    IsTranscendenceBasis k (fun i : Fin n => ζ i.succ / ζ 0) ∧ ∀ i, Dominates_1 k ζ (z i)

def relative_bombieri_lang_conjecture : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (n : ℕ) (Y : ProjectiveImageCriterion k K),
  HasTrdeg_1 k K n → ∃ (ξ : Fin n → K) (D : Fin n → Derivation k K K) (l : _) (ζ : K), derivation_coefficient_condition Y.x ξ D l ζ

def bombieri_lang_conjecture_2 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (n : ℕ)
  (Y : ProjectiveImageCriterion k K) (ξ : Fin n → K) (D : Fin n → Derivation k K K) (l : _) (ζ : K), derivation_coefficient_condition Y.x ξ D l ζ →
    ∀ (m j : ℕ) (s : K), j < m → s ≠ 0 → Wei_100 k Y.x ξ ((n + 2) * m) j s → field_extension_degree_condition_1 k K n

def bombieri_lang_conjecture_5 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (n : ℕ) (Y : ProjectiveImageCriterion k K)
  (ξ : Fin n → K), 0 < n → IsTranscendenceBasis k ξ → (∀ E, ∃ j s, s ≠ 0 ∧ Wei_100 k Y.x ξ E j s) ∧
    ∃ C : ℕ, ∀ (E j i r : ℕ) (s : Fin r → K), (∀ t, Wei_100 k Y.x ξ E j t → t = 0) → LinearIndependent k s →
      (∀ a, Wei_100 k Y.x ξ E (j + i) (s a)) → r ≤ C * i * (j + i + 1) ^ (n - 1)

def eval_section_at_point (ξ : Fin n → K) (t : K) (S : Polynomial (MvPolynomial (Fin n) k)) : K :=
  S.eval₂ (aeval ξ : MvPolynomial (Fin n) k →ₐ[k] K).toRingHom t

def weighted_frame_bombieri_lang_condition : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (n j : ℕ) (ξ : Fin n → K) (w : K),
  AlgebraicIndependent k ξ → (Dominates_1 k (fun i => (Fin.cons 1 ξ : Fin (n + 1) → K) i ^ j) w ↔
    ∃ Q : Polynomial (MvPolynomial (Fin n) k), Q.Monic ∧ Irreducible Q ∧ eval_section_at_point ξ w Q = 0 ∧
      ∀ r, (Q.coeff r).totalDegree ≤ j * (Q.natDegree - r))

def complexify_polynomial [Algebra k ℂ] (S : Polynomial (MvPolynomial (Fin n) k)) : Polynomial (MvPolynomial (Fin n) ℂ) :=
  S.map (MvPolynomial.map (algebraMap k ℂ))

def invariant_specialization_condition [Algebra k ℂ] (ξ : Fin n → K) (t : K) (Δ : MvPolynomial (Fin n) k) (Z : SeparatingFormFamily n) : Prop :=
  Z.scaled_ball_mean_le_integral = map (algebraMap k ℂ) Δ ∧ (∃ P : Polynomial (MvPolynomial (Fin n) k), Z.eqn = complexify_polynomial P ∧
    (∃ a b, a * P + b * P.derivative = Polynomial.C Δ) ∧ ∀ S, eval_section_at_point ξ t S = 0 ↔ P ∣ S) ∧
      ∀ s : K, ∃ (S : Polynomial (MvPolynomial (Fin n) k)) (h : MvPolynomial (Fin n) k), h ≠ 0 ∧
        s * aeval ξ h = eval_section_at_point ξ t S

def binary_growth_bound_condition : Prop := ∀ (k K ι : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] [Finite ι] (n : ℕ)
  (ξ : Fin n → K) (u : ι → K), Nonempty (ProjectiveImageCriterion k K) → IsTranscendenceBasis k ξ →
    ∃ (t : K) (Δ : MvPolynomial (Fin n) k) (Z : SeparatingFormFamily n), invariant_specialization_condition ξ t Δ Z ∧
      ∀ i, ∃ S : Polynomial (MvPolynomial (Fin n) k), eval_section_at_point ξ t S = aeval ξ Δ * u i

def bombieri_lang_condition_6 : Prop := ∀ (k K : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] (n : ℕ) (ξ : Fin n → K)
  (t : K) (Δ : MvPolynomial (Fin n) k) (Z : SeparatingFormFamily n) (D : Derivation k K K) (j : Fin n) (s : K)
  (S S' : Polynomial (MvPolynomial (Fin n) k)), invariant_specialization_condition ξ t Δ Z → (∀ i, D (ξ i) = if i = j then 1 else 0) →
    eval_section_at_point ξ t S = aeval ξ Δ * s → eval_section_at_point ξ t S' = aeval ξ Δ * D s → ∀ U τ, Z.evaluation_chart_condition U τ → ∀ y ∈ U,
      fderiv ℂ (fun z => eval_nested_mv_polynomial (complexify_polynomial S) (z, τ z) / eval z Z.scaled_ball_mean_le_integral) y (drop_nonpos_of_zero_direction j) =
        eval_nested_mv_polynomial (complexify_polynomial S') (y, τ y) / eval y Z.scaled_ball_mean_le_integral

def bombieri_lang_condition_7 : Prop := ∀ (k K κ : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] [Fintype κ] (n : ℕ)
  (ξ : Fin n → K) (t : K) (Δ : MvPolynomial (Fin n) k) (Z : SeparatingFormFamily n) (F : Polynomial (MvPolynomial (Fin n) k))
  (G : κ → Polynomial (MvPolynomial (Fin n) k)), invariant_specialization_condition ξ t Δ Z →
    Dominates_1 k (fun j => eval_section_at_point ξ t (G j)) (eval_section_at_point ξ t F) →
      ∃ B : ℝ, ∀ p ∈ Z.homogeneous_system_of_integral_extension, ‖eval_nested_mv_polynomial (complexify_polynomial F) p‖ ^ 2 ≤ B * exists_bounded_radical_certificate fun j => eval_nested_mv_polynomial (complexify_polynomial (G j)) p

def bombieri_lang_uniformity : Prop := ∀ (k A ι : Type) [Field k] [Algebra k ℂ] [CommRing A] [IsDomain A] [Algebra k A]
  [Algebra.FiniteType k A] [Finite ι] (h : A) (a : ι → A) (z : A →ₐ[k] ℂ), h ≠ 0 → ∀ ε > (0 : ℝ),
    ∃ z' : A →ₐ[k] ℂ, z' h ≠ 0 ∧ ∀ i, ‖z' (a i) - z (a i)‖ < ε

def weighted_frame_bombieri_lang_conjecture : Prop := ∀ (k K κ ι : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] [Fintype κ]
  [Nonempty κ] [Fintype ι] (n : ℕ) (ξ : Fin n → K) (t : K) (Δ : MvPolynomial (Fin n) k) (Z : SeparatingFormFamily n) (c : ι → ℂ)
  (F : ι → Polynomial (MvPolynomial (Fin n) k)) (G : κ → Polynomial (MvPolynomial (Fin n) k)) (B : ℝ),
  invariant_specialization_condition ξ t Δ Z → LinearIndependent k c → (∀ p ∈ Z.homogeneous_system_of_integral_extension, ‖∑ a, c a * eval_nested_mv_polynomial (complexify_polynomial (F a)) p‖ ^ 2 ≤
    B * exists_bounded_radical_certificate fun j => eval_nested_mv_polynomial (complexify_polynomial (G j)) p) → ∀ a, Dominates_1 k (fun j => eval_section_at_point ξ t (G j)) (eval_section_at_point ξ t (F a))

def cone_specialization_condition [Algebra k ℂ] {M : ℕ} (x : Fin (M + 1) → K) (ξ : Fin n → K) (t : K) (Δ : MvPolynomial (Fin n) k)
    {C : Cone (M + 1) n} {Z : SeparatingFormFamily n} (u : ConePolynomialData C Z) : Prop := invariant_specialization_condition ξ t Δ Z ∧ u.e = 1 ∧
  ∀ i, ∃ S : Polynomial (MvPolynomial (Fin n) k), u.num 0 i = complexify_polynomial S ∧ eval_section_at_point ξ t S = aeval ξ Δ * x i

def exists_cone_specialization_preserving_nonzero : Prop := ∀ (k K : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] (n : ℕ) (Y : ProjectiveImageCriterion k K)
  (C : Cone (Y.M + 1) n) (ξ : Fin n → K) (D : Fin n → Derivation k K K) (l : _) (ζ : K)
  (h : MvPolynomial (Fin (Y.M + 1)) k), coordinate_locus_condition (k := k) Y.x C.homogeneous_system_of_integral_extension → derivation_coefficient_condition Y.x ξ D l ζ → aeval Y.x h ≠ 0 →
    ∃ (t : K) (Δ : MvPolynomial (Fin n) k) (Z : SeparatingFormFamily n) (u : ConePolynomialData C Z), cone_specialization_condition Y.x ξ t Δ u ∧
      ∀ p ∈ Z.homogeneous_system_of_integral_extension, aeval (u.exi_109 p) h ≠ 0

def exceptional_height_condition : Prop := ∀ (k K : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] (n : ℕ) (Y : ProjectiveImageCriterion k K)
  (C : Cone (Y.M + 1) n) (ξ : Fin n → K) (t : K) (Δ : MvPolynomial (Fin n) k) (Z : SeparatingFormFamily n) (u : ConePolynomialData C Z)
  (m j : ℕ) (s : K) (δ : ℝ), coordinate_locus_condition (k := k) Y.x C.homogeneous_system_of_integral_extension → cone_specialization_condition Y.x ξ t Δ u → 0 < m → (j : ℝ) ≤ (1 + δ) * m →
    s ≠ 0 → Wei_100 k Y.x ξ ((n + 2) * m) j s →
      ∃ h : MvPolynomial (Fin n) ℂ, h ≠ 0 ∧ ∀ p ∈ Z.homogeneous_system_of_integral_extension, eval p.1 h ≠ 0 → C.integer_parameter_condition δ (u.exi_109 p)

def polynomial_relation_condition_1 : Prop := ∀ (k K : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] (n M : ℕ) (x : Fin (M + 1) → K)
  (C : Cone (M + 1) n) (ξ : Fin n → K) (t : K) (Δ : MvPolynomial (Fin n) k) (Z : SeparatingFormFamily n) (u : ConePolynomialData C Z)
  (E j r : ℕ) (S : Fin r → Polynomial (MvPolynomial (Fin n) ℂ)), cone_specialization_condition x ξ t Δ u → LinearIndependent ℂ S →
  (∀ i, (S i).natDegree < Z.eqn.natDegree ∧ ∃ B : ℝ, ∀ p ∈ Z.homogeneous_system_of_integral_extension,
    ‖eval_nested_mv_polynomial (S i) p‖ ^ 2 * exists_bounded_radical_certificate (u.exi_109 p) ^ E ≤ B * (1 + exists_bounded_radical_certificate p.1) ^ j) →
  ∃ s : Fin r → K, LinearIndependent k s ∧ ∀ a, Wei_100 k x ξ E j (s a)

def extension_degree_of_local_analytic_growth : Prop := ∀ (k K : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] (n : ℕ) (Y : ProjectiveImageCriterion k K)
  (C : Cone (Y.M + 1) n) (h : MvPolynomial (Fin (Y.M + 1)) k), 0 < n → HasTrdeg_1 k K n → coordinate_locus_condition (k := k) Y.x C.homogeneous_system_of_integral_extension →
    aeval Y.x h ≠ 0 → (∀ y ∈ C.homogeneous_system_of_integral_extension, aeval y h ≠ 0 → ∃ D, ∀ᶠ x in nhds y, C.analytic_growth_at_point x D) →
      field_extension_degree_condition_1 k K n

end w_arith.Hyperbolic_1
