import P.NumberFieldPolynomialCondition_M57034
import P.FieldTuple_M62871
import P.SatisfiesPresentation_M26491

noncomputable section
namespace ExplicitBounds_1.ArithmeticPolynomials

open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 NumberField Module _root_.AbcStatement_1
open Fintype (card)
open PolynomialAlgebra_2 IntegralPolynomialModel height_bound_with_error PolynomialDifferential_3
variable (G : ℕ → ℕ)

section Covers
open Polynomial

def witt_vector_adjoin_bound_of_teichmuller : Prop :=
  ∀ N c n : ℕ, ∃ c' ≤ G (N + c + n),
    ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p]
      (η S : Type) [CommRing S] [Algebra K S] (x : η → WittVector p S)
      (g : (WittVector p S)[X]) (θ : WittVector p S) (u : S),
      g.natDegree ≤ N → (∀ k, witt_vector_size_bound p K n x c (g.coeff k)) → g.eval θ = 0 →
      u * ((derivative g).eval θ).coeff 0 = 1 →
      witt_vector_size_bound p K n x c (WittVector.teichmuller p (θ.coeff 0)) →
      witt_vector_size_bound p K n x c (WittVector.teichmuller p u) → witt_vector_size_bound p K n x c' θ

def scaled_mem_witt_evaluation_submodule : Prop :=
  ∀ N M n k : ℕ, 0 < n → ∃ E k' : ℕ, E + k' ≤ G (N + M + n + k) ∧ 0 < E ∧
    ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (η ζ Ω : Type) [Field Ω]
      [Algebra K Ω] (x : η → WittVector p Ω) (ε : Fin N → WittVector p Ω)
      (Z : Fin N → ζ → WittVector p Ω) (a : ζ → Fin (M + 1) → η) (R : Pol_101 K fun _ : ζ => n)
      (y : Ω),
      (∀ i, (coordinate_factor_1 ε i).coeff 0 ≠ 0) → (∀ j < N, ∃ l, (∏ i, (X - C (ε i))).coeff j = x l) →
      (∀ i w, ε i ^ M * Z i w = ∑ j, x (a w j) * ε i ^ (M - j)) → R ∈ weight_filtration_1 p _ K 1 k →
      (∀ i, y = ev K _ (Z i) R) →
      (∑ i, coordinate_factor_1 ε i ^ E).coeff 0 ^ p ^ (n - 1) * y ∈ witt_evaluation_submodule p K n x k'

def exists_bounded_small_polynomial : Prop :=
  ∀ N E : ℕ, ∃ τ : MvPolynomial (Fin N) ℤ, w_arith.V.EffectiveForm_1.Bounded_1 (G (N + E)) τ ∧ integer_mv_polynomial_size_bound E τ

def bounded_invariant_family_reduction : Prop :=
  ∀ (γ σ ν ζ φ : Type) [Fintype ζ] [Fintype φ] (𝒜 : ParametricPolynomialData γ (σ ⊕ ν) ζ φ) (M g : ℕ)
    (τ : MvPolynomial (Fin 𝒜.W.natDegree) ℤ), M + card ζ + card φ ≤ g →
    parametric_polynomial_condition g 𝒜 → w_arith.V.EffectiveForm_1.Bounded_1 g τ →
    ∃ ℬ, parametric_polynomial_condition (G g) ℬ ∧ TrivialPolynomialSpecialization 𝒜 M τ ℬ

def bounded_weight_etale_chart : Prop :=
  ∀ N M n k : ℕ, 0 < n → ∃ E k' : ℕ, E + k' ≤ G (N + M + n + k) ∧ 0 < E ∧ k ≤ k' ∧
    ∀ (γ σ ν ζ φ : Type) (𝒜 : ParametricPolynomialData γ (σ ⊕ ν) ζ φ) (I : Ideal (MvPolynomial γ ℤ)) τ ℬ,
      𝒜.W.natDegree = N → (∀ f, (𝒜.β f).natDegree ≤ M ∧ ∀ i, (𝒜.z f i).natDegree ≤ M) →
      𝒜.OpenFlagRestriction I → integer_mv_polynomial_size_bound E τ → TrivialPolynomialSpecialization 𝒜 M τ ℬ →
      ∀ (p : ℕ) [Fact p.Prime] (c : γ → WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)) f Q₀,
        vanishes_on_ideal I c →
        witt_polynomial_atlas_condition 𝒜 p n k c f Q₀ →
          ∃ R' ∈ weight_filtration_1 p _ (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 k', ℬ.uniform_atlas_condition p n c f Q₀ R'

def number_field_polynomial_condition_4 : Prop :=
  ∀ (γ σ ν ζ φ : Type) (𝒜 : ParametricPolynomialData γ (σ ⊕ ν) ζ φ) (I : Ideal (MvPolynomial γ ℤ))
    (M E : ℕ) τ ℬ (d e : ℕ) (δ C r ρ : ℝ), 0 < E → 𝒜.OpenFlagRestriction I → integer_mv_polynomial_size_bound E τ →
        TrivialPolynomialSpecialization 𝒜 M τ ℬ →
    invariant_family_estimate_1 ℬ I d e δ C r ρ → invariant_family_estimate_1 𝒜 I d e δ C r ρ

end Covers

open MvPolynomial

def number_field_polynomial_condition_14 : Prop :=
  ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : ParametricPolynomialPresentation γ s Φ B)
    (I : Ideal (MvPolynomial γ ℤ)) (g : ℕ), presentation_ideal_condition_1 𝓜 I → presentation_ideal_condition 𝓜 I →
    effective_presentation_condition g 𝓜 → ∃ N ≤ G g,
    ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n t : ℕ) (c : γ → WittVector p K),
      0 < n → vanishes_on_ideal I c →
      ∃ ρ : WittCoordinateLift p Φ (Pol_101 (polynomial_coordinate_index K n Φ) fun _ : Fin s => n),
      (∀ f, ∀ j < n, ((ρ f).coeff j).coeff 0 = 0 ∧
        ∀ J, ((ρ f).coeff j).coeff J ∈ weight_filtration_1 p _ K 1 (N * finrank_adjoin_le_card_of_galois_labels p 1 J)) ∧
      ∀ (A : Type) [CommRing A] [Algebra K A] (T ε : WittCoordinateLift p (Fin s) A) (Θ : WittVector p A)
        (v : WittCoordinateLift p Φ A),
        satisfies_presentation_1 𝓜 (fun g => WittVector.map (algebraMap K A) (c g)) T Θ v →
        (∀ J : Mat_100 fun _ : Fin s => n, t ≤ finrank_adjoin_le_card_of_galois_labels p 1 J → ev K _ ε (monomial J 1) = 0) →
        ∃ (scale_eq_1 : WittVector p A) (v' : WittCoordinateLift p Φ A),
          satisfies_presentation_1 𝓜 (fun g => WittVector.map (algebraMap K A) (c g)) (T + ε) scale_eq_1 v' ∧
          ∀ f, witt_congruent n (v' f) (v f * (1 + WittVector.map
            (eval₂Hom (ev K _ v).toRingHom fun x => (ε x.1.1).coeff x.1.2) (ρ f)))

def number_field_polynomial_bound_101 : Prop :=
  ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : ParametricPolynomialPresentation γ s Φ B)
    (I : Ideal (MvPolynomial γ ℤ)) (g : ℕ), presentation_ideal_condition_1 𝓜 I → presentation_ideal_condition 𝓜 I →
    effective_presentation_condition g 𝓜 → ∀ n t : ℕ, 0 < n → ∃ D' ≤ G (g + n + t),
    ∀ (p : ℕ) [Fact p.Prime] (c : γ → WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)), vanishes_on_ideal I c →
      ∀ (κ : FramedExponentData Φ B s) (l E k : ℕ) Q R, R ∈ weight_filtration_1 p _ _ 1 k → κ.CommonFormallyEtaleHypersurfaceChart 𝓜 l E p n c Q R →
      ∀ J, finrank_adjoin_le_card_of_galois_labels p 1 J ≤ t →
        ∃ R', R' ∈ weight_filtration_1 p _ _ 1 (k + D' : ℕ) ∧ κ.CommonFormallyEtaleHypersurfaceChart 𝓜 l (E + D') p n c (D p _ J Q) R'

def weighted_derivative_expansion_condition : Prop :=
  ∀ s n k : ℕ, 0 < n → ∃ e ≤ G (s + n + k), ∀ (p : ℕ) [Fact p.Prime], e < p →
    ∀ (K : Type) [Field K] [CharP K p] [Infinite K] (Q : polynomial_coordinate_index K n (Fin s)), Q ≠ 0 →
    Q ∈ weight_filtration_1 p _ K 1 k →
    ∃ (m : ℕ) (J : Fin m → Mat_100 fun _ : Fin s => n) (A : Fin m → polynomial_coordinate_index K n (Fin s))
      (h : MvPolynomial (Fin s) K),
      h ≠ 0 ∧ h.totalDegree ≤ e ∧ disjoint_average_norm_dist_bounds p _ K h = ∑ i, A i * D p K (J i) Q ∧
      ∀ i, finrank_adjoin_le_card_of_galois_labels p 1 (J i) ≤ (2 * (s + 1) * n : ℕ) ∧ A i ∈ weight_filtration_1 p _ K 1 e

def bounded_weight_chart_transfer : Prop :=
  ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : ParametricPolynomialPresentation γ s Φ B)
    (I : Ideal (MvPolynomial γ ℤ)) (g : ℕ), presentation_ideal_condition_1 𝓜 I → presentation_ideal_condition 𝓜 I →
    effective_presentation_condition g 𝓜 → ∀ n : ℕ, 0 < n →
    ∃ D' ≤ G (g + n), ∀ k a : ℕ, ∃ e ≤ G (g + n + k + a), ∀ (p : ℕ) [Fact p.Prime], e < p →
      ∀ c : γ → WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p), vanishes_on_ideal I c →
      ∀ Q₀ : polynomial_coordinate_index (PrimeLocalAnalysis.padic_matrix_set_transform p) n (Fin s), Q₀ ≠ 0 → Q₀ ∈ weight_filtration_1 p _ _ 1 k →
      ∃ (m : ℕ) (Q A : Fin m → polynomial_coordinate_index (PrimeLocalAnalysis.padic_matrix_set_transform p) n (Fin s))
        (h : MvPolynomial (Fin s) (PrimeLocalAnalysis.padic_matrix_set_transform p)),
        h ≠ 0 ∧ h.totalDegree ≤ e ∧ disjoint_average_norm_dist_bounds p _ _ h = ∑ i, A i * Q i ∧
        ∀ i, A i ∈ weight_filtration_1 p _ _ 1 e ∧
          ∀ (κ : FramedExponentData Φ B s) (l E : ℕ) R₀, R₀ ∈ weight_filtration_1 p _ _ 1 k → κ.CommonFormallyEtaleHypersurfaceChart 𝓜 l E p n c Q₀ R₀ →
            ∃ R, R ∈ weight_filtration_1 p _ _ 1 e ∧
              FramedExponentData.CommonFormallyEtaleHypersurfaceChart 𝓜 { κ with N := a * κ.N } (a * l) (a * E + D') p n c (Q i) R

def number_field_polynomial_relation_6 : Prop :=
  ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : ParametricPolynomialPresentation γ s Φ B)
      (g₀ : ℕ),
    effective_presentation_condition g₀ 𝓜 → ∃ g ρ : ℕ, g + ρ ≤ G g₀ ∧
    ∀ I : Ideal (MvPolynomial γ ℤ), presentation_ideal_condition_1 𝓜 I →
    ∀ (Λ : Type) [CommRing Λ] (c : γ → Λ), vanishes_on_ideal I c →
    ∃ (𝒜 : Type) (_ : CommRing 𝒜) (_ : Algebra Λ 𝒜) (M : PairedGeneratorFrames Λ 𝒜 s g ρ Φ B),
      paired_frame_condition 𝓜 c M

def framed_exponent_condition (g : ℕ) {Φ B : Type} {s : ℕ} (κ : FramedExponentData Φ B s) : Prop :=
  (∀ i, (κ.e i).natAbs ≤ g) ∧ κ.ε + κ.N ≤ g

def nested_polynomial_quotient_condition : Prop :=
  ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : ParametricPolynomialPresentation γ s Φ B)
    (φ : Type) [Fintype φ] (κ : φ → FramedExponentData Φ B s) (l D g : ℕ), effective_presentation_condition g 𝓜 →
    l + D + card φ ≤ g → (∀ f, framed_exponent_condition g (κ f)) →
    ∃ 𝒜 : ParametricPolynomialData γ (Fin s ⊕ Bool) (Tow_100 Φ s) φ, parametric_polynomial_condition (G g) 𝒜 ∧
      (∀ I, presentation_ideal_condition_1 𝓜 I → 𝒜.OpenFlagRestriction I) ∧
      (∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (c : γ → WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)) (f : φ) Q R,
        (κ f).CommonFormallyEtaleHypersurfaceChart 𝓜 l D p n c Q R → 𝒜.uniform_atlas_condition p n c f Q R) ∧
      ∀ (F : Type) [Field F] (c : γ → F) (t : Fin s → F) (ϑ : F) (v : Φ → F) (u : Bool → Fˣ),
        eval_sum_vars c t 𝓜.dl ≠ 0 → eval_parameter_polynomial c t ϑ 𝓜.W = 0 →
        (∀ f, eval_sum_vars c t 𝓜.dl * v f = eval_parameter_polynomial c t ϑ (𝓜.el f)) →
        let x : Fin s ⊕ Bool → F := Sum.elim t fun j => u j
        eval_sum_vars c x 𝒜.D ≠ 0 ∧ eval_parameter_polynomial c x ϑ 𝒜.W = 0 ∧
          (∀ f i, eval_parameter_polynomial c x ϑ (𝒜.z f i) / eval_sum_vars c x 𝒜.D =
              (κ f).tower_1 𝓜 v u i) ∧
          ∀ f, eval_parameter_polynomial c x ϑ (𝒜.β f) / eval_sum_vars c x 𝒜.D = (κ f).local_exponent_sum_sub_correction 𝓜 l D v u

def number_field_polynomial_bound_1 : Prop :=
  ∀ (Φ B : Type) [Fintype Φ] [Fintype B] (s g : ℕ), s + card Φ + card B ≤ g →
    {κ : FramedExponentData Φ B s | framed_exponent_condition g κ}.Finite ∧
      {κ : FramedExponentData Φ B s | framed_exponent_condition g κ}.ncard ≤ G g

def arithmetic_vanishing_condition_2 : Prop :=
  ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : ParametricPolynomialPresentation γ s Φ B) (g : ℕ),
    0 < s → effective_presentation_condition g 𝓜 →
    ∃ D c : ℕ, D + c ≤ G g ∧ ∀ l : ℕ, ∃ n W k : ℕ, n + W + k ≤ G (g + l) ∧ 0 < n ∧
      ∀ (A : ℕ) (I : Ideal (MvPolynomial γ ℤ)), presentation_ideal_condition_1 𝓜 I →
        framed_exponent_bounds_1 𝓜 I {κ | κ.BoundedAdjointLattice l c W A} l D n k (max k A)

def arithmetic_polynomial_condition_11 : Prop :=
  ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : ParametricPolynomialPresentation γ s Φ B)
    (I : Ideal (MvPolynomial γ ℤ)) (n k g : ℕ) (C : ℝ), presentation_ideal_condition_1 𝓜 I →
    presentation_ideal_condition 𝓜 I → effective_presentation_condition g 𝓜 → 0 < n → n + k ≤ g → C ≤ g →
    ∃ e ≤ G g, ∀ (𝒞 : Set (FramedExponentData Φ B s)) (l D p₀ d g' : ℕ) (C' r : ℝ),
      g + l + D + p₀ + d ≤ g' → C' ≤ g' → 1 ≤ g' * r → (∀ κ ∈ 𝒞, framed_exponent_condition g' κ) →
      framed_exponent_bounds_1 𝓜 I 𝒞 l D n k p₀ → ∃ ρ : ℝ, 1 ≤ G g' * ρ ∧
      ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
      ∀ (J : ℝ) (c : γ → F) (t : Fin s → F) (ϑ : F) (v : Φ → F) (u : Bool → Fˣ)
        (a : InfinitePlace F → FramedExponentData Φ B s) (b : FinitePlace F → FramedExponentData Φ B s),
        1 + Real.log |(discr F : ℝ)| ≤ ρ * J → vanishes_on_ideal I c → (∀ g, ht (c g) ≤ ρ * J) →
        ht ϑ ≤ C * J → (∀ f, ht (v f) ≤ C * J) → (∀ j, ht (u j : F) ≤ C' * J) →
        eval_sum_vars c t 𝓜.dl ≠ 0 → eval_parameter_polynomial c t ϑ 𝓜.W = 0 →
        (∀ f, eval_sum_vars c t 𝓜.dl * v f = eval_parameter_polynomial c t ϑ (𝓜.el f)) →
        (∀ w, a w ∈ 𝒞 ∧ ∀ i, w ((a w).tower_1 𝓜 v u i) ≤ 1) →
        (∀ w, b w ∈ 𝒞 ∧ ∀ i, w ((b w).tower_1 𝓜 v u i) ≤ 1) →
        d * J ≤ ExplicitBounds_1.place_selection_height
            (fun κ : FramedExponentData Φ B s => κ.local_exponent_sum_sub_correction 𝓜 l D v u) a b → ExplicitBounds_1.tuple_height_bound_1 e (r * J) t

def arithmetic_polynomial_bound_10 : Prop := ∀ G G', w_arith.V.EffectiveForm_1.theta_locus_at 1 G G' → witt_vector_adjoin_bound_of_teichmuller G'

def arithmetic_height_condition_1 : Prop := ∀ G G', w_arith.V.EffectiveForm_1.Lift G G' → witt_vector_adjoin_bound_of_teichmuller G → scaled_mem_witt_evaluation_submodule G'

def arithmetic_degree_condition_17 : Prop := ∀ G G', w_arith.V.EffectiveForm_1.theta_locus_at 1 G G' → exists_bounded_small_polynomial G'

def arithmetic_specialization_condition_15 : Prop := ∀ G G', w_arith.V.EffectiveForm_1.Lift G G' → bounded_invariant_family_reduction G'

def arithmetic_extension_condition_10 : Prop :=
  FieldTuple → ∀ G G', w_arith.V.EffectiveForm_1.Lift G G' → scaled_mem_witt_evaluation_submodule G → bounded_weight_etale_chart G'

def arithmetic_polynomial_estimate_17 : Prop :=
  number_field_polynomial_condition_4 → ∀ G G', w_arith.V.EffectiveForm_1.Lift G G' → exists_bounded_small_polynomial G → bounded_invariant_family_reduction G →
    bounded_weight_etale_chart G → w_arith.V.EffectiveForm_1.FiniteIndexData.arithmetic_predicate_condition G (· = 1) →
      w_arith.V.EffectiveForm_1.FiniteIndexData.arithmetic_predicate_condition G' fun _ => True

def integral_polynomial_condition_65 : Prop :=
  polynomial_filtration_condition_7 → bivariate_height_condition_1 → ∀ G G', w_arith.V.EffectiveForm_1.Lift G G' → number_field_polynomial_condition_14 G'

def number_field_degree_condition_16 : Prop :=
  polynomial_model_principle → ∀ G G', w_arith.V.EffectiveForm_1.Lift G G' → number_field_polynomial_condition_14 G → number_field_polynomial_bound_101 G'

def number_field_height_condition_17 : Prop :=
  polynomial_model_principle → ∀ G G', w_arith.V.EffectiveForm_1.theta_locus_at 1 G G' → weighted_derivative_expansion_condition G'

def number_field_specialization_condition_11 : Prop :=
  ∀ G G', w_arith.V.EffectiveForm_1.Lift G G' → number_field_polynomial_bound_101 G → weighted_derivative_expansion_condition G → bounded_weight_chart_transfer G'

def number_field_extension_condition_134 : Prop := ∀ G G', w_arith.V.EffectiveForm_1.Lift G G' → number_field_polynomial_relation_6 G'

def polynomial_coefficient_bound_1 : Prop := ∀ G G', w_arith.V.EffectiveForm_1.Lift G G' → nested_polynomial_quotient_condition G'

def polynomial_evaluation_bound : Prop := ∀ G G', w_arith.V.EffectiveForm_1.Lift G G' → number_field_polynomial_bound_1 G'

def polynomial_dimension_condition_6 : Prop :=
  exists_filtered_etale_chart_at_succ → (∀ (p : ℕ) [Fact p.Prime], comparison_map_specialization_condition p (PrimeLocalAnalysis.padic_matrix_set_transform p)) →
    ∀ G G', w_arith.V.EffectiveForm_1.Lift G G' → number_field_polynomial_relation_6 G → arithmetic_vanishing_condition_2 G'

def polynomial_growth_condition_29 : Prop :=
  ∀ G G', w_arith.V.EffectiveForm_1.Lift G G' → bounded_weight_chart_transfer G → nested_polynomial_quotient_condition G → number_field_polynomial_bound_1 G →
    (w_arith.V.EffectiveForm_1.FiniteIndexData.arithmetic_predicate_condition G fun _ => True) → arithmetic_polynomial_condition_11 G'

def polynomial_independence_condition_4 : Prop :=
  archimedean_bound_4 → ∀ G G', w_arith.V.EffectiveForm_1.Lift G G' → arithmetic_vanishing_condition_2 G → arithmetic_polynomial_condition_11 G →
      w_arith.V.EffectiveForm_1.field_coordinate_bound_for_projective_data G'

end ExplicitBounds_1.ArithmeticPolynomials
