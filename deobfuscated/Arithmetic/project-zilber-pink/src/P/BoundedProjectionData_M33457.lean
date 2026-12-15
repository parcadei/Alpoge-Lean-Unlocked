import P.PolynomialAtlasHypotheses_M21856
import P.AnalyticCoordinateData_M41451
import P.ContainsSpecialLinear_M76433
import P.EventualLinearChangeHeightCriterion_M46262

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.Z
open Matrix MvPolynomial Filter Topology Metric
open SiegelGeometry.F (Alg_100 polynomial_relation_ideal)
open is_admissible_matrix (Over ultrafilter_limit_condition)
open is_admissible_matrix.galois_equivariant_correspondence_growth (NumberFieldUltrafilterData complex_vector_height)
variable {s : ℕ} {κ : Type}

abbrev BoundedProjectionData (s : ℕ) := Fin s → ℂ
def iterated_directional_deriv (A : BoundedProjectionData s → Fin s → BoundedProjectionData s) : List (Fin s) → (BoundedProjectionData s → ℂ) → BoundedProjectionData s → ℂ
  | [], f => f
  | a :: l, f => fun p => fderiv ℂ (iterated_directional_deriv A l f) p (A p a)
def projection_growth_bound (A : BoundedProjectionData s → Fin s → BoundedProjectionData s) (i : ℕ) (f : BoundedProjectionData s → ℂ) (p : BoundedProjectionData s) (x : ℝ) : Prop := ∀ l : List (Fin s), l.length ≤ i → ‖iterated_directional_deriv A l f p‖ ≤ x
abbrev LabelledRowArray (s i : ℕ) := {ν : Fin s → Fin (i + 1) // ∑ a, (ν a : ℕ) ≤ i}
def exists_eventual_affine_exponent {i : ℕ} (ν : LabelledRowArray s i) : List (Fin s) := (List.finRange s).flatMap fun a => List.replicate (ν.1 a) a
def exists_auxiliary_polynomial_degree_bound {i : ℕ} (A : BoundedProjectionData s → Fin s → BoundedProjectionData s) (f : LabelledRowArray s i → BoundedProjectionData s → ℂ) (p : BoundedProjectionData s) : ℂ := (of fun ν μ => iterated_directional_deriv A (exists_eventual_affine_exponent ν) (f μ) p).det
def exists_uniformization_lattice (s : ℕ) : BoundedProjectionData s → Fin s → BoundedProjectionData s := fun _ a => Pi.single a 1
abbrev upper_half_plane_quadruple (η : κ → ℂ) : Set (κ → ℂ) := zeroLocus ℂ (polynomial_relation_ideal Alg_100 η)
def GaloisRigidEquations (η : κ → ℂ) (I : Fin s → κ) : Prop :=
  AlgebraicIndependent ℚ (η ∘ I) ∧ ∀ j, IsAlgebraic (Algebra.adjoin ℚ (Set.range (η ∘ I))) (η j)
variable [Fintype κ]
def FilteredRationalSection (η : κ → ℂ) (I : Fin s → κ) (β : BoundedProjectionData s → κ → ℂ) (w : BoundedProjectionData s) : Prop :=
  AnalyticAt ℂ β w ∧ ∀ᶠ w' in 𝓝 w, β w' ∈ upper_half_plane_quadruple η ∧ β w' ∘ I = w'
def weighted_section_coordinate_bound {ι : Type} (η : κ → ℂ) (I : Fin s → κ) (J : ι → κ) : Prop :=
  ∃ (h : MvPolynomial κ ℂ) (Ξ : (BoundedProjectionData s → κ → ℂ) → BoundedProjectionData s → ℂ) (m i e : ℕ) (C : ℝ), eval η h ≠ 0 ∧
    (∀ β w, FilteredRationalSection η I β w → eval (β w) h ≠ 0 → (∀ β', β =ᶠ[𝓝 w] β' → Ξ β' w = Ξ β w) ∧ AnalyticAt ℂ (Ξ β) w ∧
      ∀ A (x : ℝ), AnalyticAt ℂ A w → 1 ≤ x → (∀ j, ‖β w j‖ ≤ 1 → projection_growth_bound A i (fun w => β w j) w x) →
        ∀ c, ‖(of (A w)).det ^ m * Ξ β w * β w (J c)‖ ≤ C * x ^ e) ∧
    ∀ β, FilteredRationalSection η I β (η ∘ I) → β (η ∘ I) = η → Ξ β (η ∘ I) ≠ 0

def intermediate_field_analytic_condition_1 : Prop := ∀ s i, ∃ m : ℕ, ∀ (A : BoundedProjectionData s → Fin s → BoundedProjectionData s) (h : BoundedProjectionData s → ℂ) (f : LabelledRowArray s i → BoundedProjectionData s → ℂ) p, AnalyticAt ℂ A p →
  AnalyticAt ℂ h p → (∀ μ, AnalyticAt ℂ (f μ) p) →
    exists_auxiliary_polynomial_degree_bound A (fun μ w => h w * f μ w) p = (of (A p)).det ^ m * h p ^ Fintype.card (LabelledRowArray s i) * exists_auxiliary_polynomial_degree_bound (exists_uniformization_lattice s) f p
def number_field_valuation_principle_3 : Prop := ∀ i N, ∃ c : ℕ, ∀ s (A : BoundedProjectionData s → Fin s → BoundedProjectionData s) p (z : BoundedProjectionData s → BoundedProjectionData N) (r B x : ℝ), AnalyticAt ℂ A p →
  AnalyticAt ℂ z p → 0 < r → r ≤ 1 → 1 ≤ B → 1 ≤ x →
  (∀ F : BoundedProjectionData N → ℂ, AnalyticOnNhd ℂ F (ball (z p) r) → (∀ v ∈ ball (z p) r, ‖F v‖ ≤ B) →
    (∀ j, projection_growth_bound A i (fun w => z w j - z p j) p x) → projection_growth_bound A i (fun w => F (z w)) p ((2 * B * x / r) ^ c)) ∧
  ∀ U : BoundedProjectionData N → BoundedProjectionData N, AnalyticOnNhd ℂ U (ball (z p) r) → (∀ v ∈ ball (z p) r, ‖U v‖ ≤ B) → r ≤ ‖(fderiv ℂ U (z p)).det‖ →
    (∀ j, projection_growth_bound A i (fun w => U (z w) j) p x) → ∀ j, projection_growth_bound A i (fun w => z w j - z p j) p ((2 * B * x / r) ^ c)
def analytic_mv_polynomial_condition : Prop := ∀ s N ρ (e : Fin ρ → BoundedProjectionData s → ℂ) (z : BoundedProjectionData s → BoundedProjectionData N) p, (∀ a, AnalyticAt ℂ (e a) p) → AnalyticAt ℂ z p →
  Function.Injective (fderiv ℂ z p) → (∀ c : Fin ρ → ℂ, (∀ᶠ w in 𝓝 p, ∑ a, c a * e a w = 0) → c = 0) →
  ∃ (i ρ' : ℕ) (σ : LabelledRowArray s i ≃ Fin ρ ⊕ Fin ρ') (P : Fin ρ' → MvPolynomial (Fin N) ℂ),
    exists_auxiliary_polynomial_degree_bound (exists_uniformization_lattice s) (fun μ => Sum.elim e (fun b w => eval (z w) (P b)) (σ μ)) p ≠ 0
def polynomial_atlas_analytic_regularity : Prop := ∀ s (κ : Type) [Fintype κ] (η : κ → ℂ) (I : Fin s → κ), GaloisRigidEquations η I → ∃ h, eval η h ≠ 0 ∧
  ∀ y ∈ upper_half_plane_quadruple η, eval y h ≠ 0 → ∃ β, FilteredRationalSection η I β (y ∘ I) ∧ (∀ᶠ y' in 𝓝 y, y' ∈ upper_half_plane_quadruple η → y' = β (y' ∘ I)) ∧
    ∀ P, (∀ᶠ w in 𝓝 (y ∘ I), eval (β w) P = 0) → P ∈ polynomial_relation_ideal Alg_100 η
def global_valuation_condition_4 : Prop := ∀ (κ : Type) [Fintype κ] (P : Ideal (MvPolynomial κ ℂ)) h (f : (κ → ℂ) → ℂ) (N : ℕ) (C : ℝ), P.IsPrime →
  h ∉ P → (∀ y ∈ zeroLocus ℂ P, eval y h ≠ 0 → ‖f y‖ ≤ C * (1 + ‖y‖) ^ N ∧
    ∃ F, AnalyticAt ℂ F y ∧ ∀ᶠ y' in 𝓝 y, y' ∈ zeroLocus ℂ P → f y' = F y') →
  ∃ a b, b ∉ P ∧ ∀ y ∈ zeroLocus ℂ P, eval y b ≠ 0 → eval y h ≠ 0 ∧ f y = eval y a / eval y b
def intermediate_field_polynomial_condition_5 : Prop := ∀ (κ : Type) [Fintype κ], (∀ (P : Ideal (MvPolynomial κ ℂ)) h, P.IsPrime → h ∉ P →
    zeroLocus ℂ P ⊆ closure {y ∈ zeroLocus ℂ P | eval y h ≠ 0}) ∧ ∀ E : Set (κ → ℂ), IsClosed E →
  (∀ e ∈ E, ∃ h, eval e h ≠ 0 ∧ ∀ z ∈ zeroLocus ℂ (vanishingIdeal ℂ E), eval z h ≠ 0 → z ∈ E) →
    zeroLocus ℂ (vanishingIdeal ℂ E) ⊆ E
def relation_ideal_of_orbit_vanishing : Prop := ∀ (κ : Type) [Fintype κ] (η : κ → ℂ) P,
  (∀ σ : ℂ ≃+* ℂ, (∀ a ∈ Alg_100, σ a = a) → eval (fun j => σ (η j)) P = 0) → P ∈ polynomial_relation_ideal Alg_100 η
def global_valuation_condition_19 : Prop := ∀ (κ ι : Type) [Fintype κ] [Fintype ι] (E : Set (κ → ℂ)) (f : ι → MvPolynomial κ ℤ),
  (∀ σ : ℂ ≃+* ℂ, (∀ a ∈ Alg_100, σ a = a) → ∀ e ∈ E, (fun j => σ (e j)) ∈ E) →
  (∀ z ∈ zeroLocus ℂ (vanishingIdeal ℂ E), ∃ i, aeval z (f i) ≠ 0) → ∃ N : ℕ, 0 < N ∧ ∀ O : ValuationSubring ℂ,
    O.valuation (N : ℂ) = 1 → ∀ e ∈ E, (∀ j, e j ∈ O) → ∃ i, O.valuation (aeval e (f i)) = 1
def prime_dvd_discr_of_nontrivial_action : Prop := ∀ (k : is_admissible_matrix.galois_equivariant_correspondence_growth.Equ_100) [NumberField k] (p : ℕ) (O : ValuationSubring ℂ) σ, p.Prime → O.valuation (p : ℂ) < 1 →
  SiegelGeometry.weighted_degree_sequence_condition.preserves_tagged_data O σ → (∃ a ∈ k, σ a ≠ a) → (p : ℤ) ∣ NumberField.discr k
def number_field_valuation_hypothesis_1 : Prop := ∀ (κ : Type) [Fintype κ] (P : Ideal (MvPolynomial κ ℂ)) a b (R : Set κ), P.IsPrime → b ∉ P →
  (∀ B : ℝ, ∃ C : ℝ, ∀ y ∈ zeroLocus ℂ P, eval y b ≠ 0 → (∀ j ∈ R, ‖y j‖ ≤ B) → ‖eval y a / eval y b‖ ≤ C) →
  ∃ Q : Polynomial (MvPolynomial R ℂ), Q.Monic ∧ ∀ y ∈ zeroLocus ℂ P, eval y b ≠ 0 →
    Q.eval₂ (eval fun j : R => y j) (eval y a / eval y b) = 0
def scalar_extension_hypothesis : Prop := ∀ (κ τ : Type) [Fintype κ] [Fintype τ] (η : κ → ℂ) a b (g : τ → MvPolynomial κ ℚ) (R : τ → Set κ),
  a ∉ polynomial_relation_ideal Alg_100 η → b ∉ polynomial_relation_ideal Alg_100 η → (∀ t, ∃ Q : Polynomial (MvPolynomial (R t) ℂ), Q.Monic ∧ ∀ y ∈ upper_half_plane_quadruple η, eval y b ≠ 0 →
    Q.eval₂ (eval fun j : R t => y j) (eval y a * aeval y (g t) / eval y b) = 0) →
  ∃ x ∈ Subfield.closure (Set.range η), x ≠ 0 ∧ ∃ r, 0 < r ∧ ∀ t, IsIntegral (Algebra.adjoin ℚ (η '' R t)) (x * aeval η (g t) ^ r)
def projection_valuation_condition : Prop := ∀ (S : NumberFieldUltrafilterData) s (κ ι : Type) [Fintype κ] [Fintype ι] (ξ : κ → ∀ m, S.k m) (η : κ → ℂ) (I : Fin s → κ)
  (J : ι → κ), (∀ a, S.exists_congruent_lift_of_small_coordinates (ξ (I a)) ∈ S.Pol_101) → ultrafilter_limit_condition Alg_100 S.𝒰 (fun m j => (ξ j m : ℂ)) η → GaloisRigidEquations η I → (∃ c, η (J c) = 1) → weighted_section_coordinate_bound η I J →
    ∀ ε > 0, ∀ᶠ m in (S.𝒰 : Filter ℕ), complex_vector_height (fun c => (ξ (J c) m : ℂ)) ≤ ε * S.h m
def number_field_valuation_condition_86 : Prop := is_admissible_matrix.galois_equivariant_correspondence_growth.polynomial_atlas_arithmetic_condition → is_admissible_matrix.galois_equivariant_correspondence_growth.dedekind_valuation_condition_1 → is_admissible_matrix.galois_equivariant_correspondence_growth.integral_differential_tensor_lattice → SiegelGeometry.F.scaled_corrections_mem_valuation_subring → polynomial_atlas_analytic_regularity → global_valuation_condition_4 → number_field_valuation_hypothesis_1 → scalar_extension_hypothesis → projection_valuation_condition
def local_analytic_lojasiewicz_inequality : Prop := ∀ (κ ι : Type) [Fintype κ] [Fintype ι] (f : ι → (κ → ℂ) → ℂ) (h : (κ → ℂ) → ℂ) p,
  (∀ i, AnalyticAt ℂ (f i) p) → AnalyticAt ℂ h p → (∀ᶠ x in 𝓝 p, (∀ i, f i x = 0) → h x = 0) →
    ∃ (N : ℕ) (C : ℝ), ∀ᶠ x in 𝓝 p, ‖h x‖ ^ N ≤ C * ∑ i, ‖f i x‖

end finite_scale_index.Z
