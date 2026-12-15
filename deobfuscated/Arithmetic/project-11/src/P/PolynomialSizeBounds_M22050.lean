import P.IntegralMatrixWitness_M04338

section

noncomputable section
namespace ExplicitBounds_1.NumberFieldPolynomials_7.FiltrationBreakpoints
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial NumberField Module _root_.AbcStatement_1
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform)
open Fintype (card)

structure LaurentExponentData (Φ η ψ ζ : Type) where
  β : ψ → Φ × (η → ℤ)
  z : ψ → ζ → Option (Φ × (η → ℤ))

def eval_laurent_term_1 {Φ η S : Type} [Fintype η] [CommRing S] (v : Φ → S) (u : η → Sˣ)
    (μ : Φ × (η → ℤ)) : S :=
  v μ.1 * (∏ j, u j ^ μ.2 j : Sˣ)

namespace LaurentExponentData
variable {Φ η ψ ζ : Type} [Fintype η] (𝒞 : LaurentExponentData Φ η ψ ζ)

def local_exponent_sum_sub_correction {S : Type} [CommRing S] (v : Φ → S) (u : η → Sˣ) (f : ψ) : S := eval_laurent_term_1 v u (𝒞.β f)

def eval2_pderiv_sum_smul_map {S : Type} [CommRing S] (v : Φ → S) (u : η → Sˣ) (f : ψ) (i : ζ) : S :=
  (𝒞.z f i).elim 0 (eval_laurent_term_1 v u)

def Pol_100 [Fintype ψ] [Fintype ζ] (g : ℕ) : Prop := card η + card ψ + card ζ ≤ g ∧
  ∀ f j, ((𝒞.β f).2 j).natAbs ≤ g ∧ ∀ i μ, 𝒞.z f i = some μ → (μ.2 j).natAbs ≤ g

def eval_unit_relation {S : Type} [CommRing S] (b D : ℕ) (v : Φ → S) (u : η → Sˣ) (f : ψ × Φ) : S :=
  𝒞.local_exponent_sum_sub_correction v u f.1 ^ b * v f.2 ^ D

def unit_coordinate_assignment {S : Type} [CommRing S] (inv : Φ → Φ) (v : Φ → S) (u : η → Sˣ) (f : ψ × Φ) :
    ζ ⊕ Option Φ → S :=
  Sum.elim (𝒞.eval2_pderiv_sum_smul_map v u f.1) fun o => o.elim 1 v * v (inv f.2)
end LaurentExponentData

section AtPrime
variable {γ Φ η ψ ζ : Type} [Fintype η] {s : ℕ} (𝓜 : IntegralPolynomialModel.ParametricPolynomialPresentation γ s Φ Unit) (𝒞 : LaurentExponentData Φ
    η ψ ζ) (p : ℕ)
  [Fact p.Prime]
  (n : ℕ) (c : γ → WittVector p (padic_matrix_set_transform p))

def WittCoordinatePoint {S : Type} [CommRing S] [Algebra (padic_matrix_set_transform p) S] (T : WittCoordinateLift p (Fin s) S) (Θ : WittVector p S)
    (v : WittCoordinateLift p Φ S) :
    Prop := PolynomialDifferential_3.satisfies_presentation_1 𝓜
        (fun g => WittVector.map (algebraMap (padic_matrix_set_transform p) S) (c g)) T Θ v

def witt_evaluation_witness_condition (k : ℕ) : Prop := ∀ (Ω : Type) [Field Ω] [Algebra (padic_matrix_set_transform p) Ω] T Θ (v : WittCoordinateLift p Φ Ω),
  WittCoordinatePoint 𝓜 p c T Θ v → Function.Injective (ev (padic_matrix_set_transform p) (fun _ : Fin s => n) T) →
    ∃ Q ∈ weight_filtration_1 p (fun _ : Φ => n) (padic_matrix_set_transform p) 1 k, ev (padic_matrix_set_transform p) _ v Q ≠ 0 ∧ ∀ f,
      ∃ R ∈ weight_filtration_1 p (fun _ : ζ => n) (padic_matrix_set_transform p) 1 k,
          ∀ (Ω' : Type) [Field Ω'] [Algebra (padic_matrix_set_transform p) Ω'] [Algebra Ω Ω'] [IsScalarTower (padic_matrix_set_transform p) Ω Ω']
        (u : η → (WittVector p Ω')ˣ), algebraMap Ω Ω' (ev (padic_matrix_set_transform p) _ v Q) =
          padic_coordinate_eval (𝒞.local_exponent_sum_sub_correction (WittCoordinateLift.map (algebraMap Ω Ω') v) u f) R
              (𝒞.eval2_pderiv_sum_smul_map (WittCoordinateLift.map (algebraMap Ω Ω') v) u f)

def Wei_100 (b D k : ℕ) (P : IntegralPolynomialModel.polynomial_coordinate_index (padic_matrix_set_transform p) n Φ) : Prop :=
  ∀ f, ∃ R ∈ weight_filtration_1 p (fun _ : ζ ⊕ Option Φ => n) (padic_matrix_set_transform p) 1 k,
      ∀ (S : Type) [CommRing S] [Algebra (padic_matrix_set_transform p) S] T Θ
    (v : WittCoordinateLift p Φ S) (u : η → (WittVector p S)ˣ), WittCoordinatePoint 𝓜 p c T Θ v →
      ev (padic_matrix_set_transform p) _ v P = padic_coordinate_eval (𝒞.eval_unit_relation b D v u f) R (𝒞.unit_coordinate_assignment 𝓜.inv v u f)

def local_polynomial_condition (P : IntegralPolynomialModel.polynomial_coordinate_index (padic_matrix_set_transform p) n Φ) : Prop :=
  ∀ (Ω : Type) [Field Ω] [Algebra (padic_matrix_set_transform p) Ω] T Θ (v : WittCoordinateLift p Φ Ω),
  WittCoordinatePoint 𝓜 p c T Θ v → Function.Injective (ev (padic_matrix_set_transform p) (fun _ : Fin s => n) T) →
      ev (padic_matrix_set_transform p) _ v P ≠ 0

def degree_parameter_condition (b D e : ℕ) : Prop :=
  ∃ (m : ℕ) (A : Fin m → IntegralPolynomialModel.polynomial_coordinate_index (padic_matrix_set_transform p) n (Fin s)) (P : Fin m →
      IntegralPolynomialModel.polynomial_coordinate_index (padic_matrix_set_transform p) n Φ)
    (h : MvPolynomial (Fin s) (padic_matrix_set_transform p)), h ≠ 0 ∧ h.totalDegree ≤ e ∧
        (∀ i, A i ∈ weight_filtration_1 p _ _ 1 e ∧ Wei_100 𝓜 𝒞 p n c b D e (P i)) ∧
    ∀ (S : Type) [CommRing S] [Algebra (padic_matrix_set_transform p) S] T Θ (v : WittCoordinateLift p Φ S), WittCoordinatePoint 𝓜 p c T Θ v →
      ev (padic_matrix_set_transform p) _ T (disjoint_average_norm_dist_bounds p (fun _ : Fin s => n) _ h) = ∑ i,
          ev (padic_matrix_set_transform p) _ T (A i) * ev (padic_matrix_set_transform p) _ v (P i)
end AtPrime

def theta_value_entry_nonvanishing (g : ℕ) {γ Φ : Type} [Fintype γ] [Fintype Φ] {s : ℕ} (𝓜 : IntegralPolynomialModel.ParametricPolynomialPresentation γ s Φ Unit)
    (I : Ideal (MvPolynomial γ ℤ)) :
    Prop := presentation_ideal_condition_1 𝓜 I ∧ presentation_ideal_condition 𝓜 I ∧ ArithmeticPolynomials.effective_presentation_condition g 𝓜

variable (a : ℕ) (G : ℕ → ℕ)

def size_bounds_number_field_polynomial_condition : Prop := ∀ (γ Φ : Type) [Fintype γ] [Fintype Φ] (s : ℕ) (𝓜 :
    IntegralPolynomialModel.ParametricPolynomialPresentation γ s Φ Unit) I
  (n g : ℕ), theta_value_entry_nonvanishing g 𝓜 I → 0 < n → n ≤ a → ∃ E ≤ G g,
    ∀ (p : ℕ) [Fact p.Prime] (c : γ → WittVector p (padic_matrix_set_transform p)), vanishes_on_ideal I c →
      ∀ P ∈ weight_filtration_1 p
          (fun _ : Φ => n) (padic_matrix_set_transform p) 1 g, ∃ A : Fin 𝓜.W.natDegree →
              IntegralPolynomialModel.polynomial_coordinate_index (padic_matrix_set_transform p) n (Fin s),
          (∀ j, A j ∈ weight_filtration_1 p _ _ 1 (G g)) ∧
              ∀ (S : Type) [CommRing S] [Algebra (padic_matrix_set_transform p) S] T Θ (v : WittCoordinateLift p Φ S),
        WittCoordinatePoint 𝓜 p c T Θ v →
        (eval_sum_vars (fun g => WittVector.map (algebraMap (padic_matrix_set_transform p) S) (c g)) T 𝓜.dl).coeff
          0 ^ (E * p ^ (n - 1)) * ev (padic_matrix_set_transform p) _ v P = ∑ j, ev (padic_matrix_set_transform p) _ T (A j) * Θ.coeff 0 ^ (j : ℕ)

def polynomial_size_number_field_degree_condition : Prop := ∀ (γ Φ η : Type) [Fintype η] (s : ℕ) (𝓜 : IntegralPolynomialModel.ParametricPolynomialPresentation γ s Φ
    Unit) I,
  presentation_ideal_condition_1 𝓜 I → ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (c : γ → WittVector p (padic_matrix_set_transform p))
    (P : IntegralPolynomialModel.polynomial_coordinate_index (padic_matrix_set_transform p) n (Φ ⊕ η ⊕ η)), vanishes_on_ideal I c → 0 < n → (∀ (Ω :
        Type) [Field Ω]
      [Algebra (padic_matrix_set_transform p) Ω] T Θ (v : WittCoordinateLift p Φ Ω) (u : η → (WittVector p Ω)ˣ), WittCoordinatePoint 𝓜 p c T Θ v →
      Function.Injective (ev (padic_matrix_set_transform p) (fun _ : Fin s => n) T) → ev (padic_matrix_set_transform p) _
      (Sum.elim v (Sum.elim (fun j => u j) fun j => ((u j)⁻¹ : (WittVector p Ω)ˣ))) P = 0) →
    ∀ (S : Type) [CommRing S] [Algebra (padic_matrix_set_transform p) S] T Θ (v : WittCoordinateLift p Φ S) (u : η → (WittVector p S)ˣ),
      WittCoordinatePoint 𝓜 p c T Θ v → ev (padic_matrix_set_transform p) _
          (Sum.elim v (Sum.elim (fun j => u j) fun j => ((u j)⁻¹ : (WittVector p S)ˣ))) P = 0

def polynomial_size_arithmetic_bound_1 : Prop := ∀ (γ Φ : Type) [Fintype γ] [Fintype Φ] (s : ℕ) (𝓜 : IntegralPolynomialModel.ParametricPolynomialPresentation γ
    s Φ Unit) I
  (n g : ℕ), theta_value_entry_nonvanishing g 𝓜 I → 0 < n → ∀ (p : ℕ) [Fact p.Prime] (c : γ → WittVector p (padic_matrix_set_transform p)),
    vanishes_on_ideal I c → ∃ (m : ℕ) (Ω : Fin m → Type) (_ : ∀ i, Field (Ω i))
        (_ : ∀ i, Algebra (padic_matrix_set_transform p) (Ω i)) (T : ∀ i, WittCoordinateLift p (Fin s) (Ω i))
      (Θ : ∀ i, WittVector p (Ω i)) (v : ∀ i, WittCoordinateLift p Φ (Ω i)) (Γ : Fin m → MvPolynomial Φ (padic_matrix_set_transform p)),
      (∀ i, WittCoordinatePoint 𝓜 p c (T i) (Θ i) (v i) ∧
        Function.Injective (ev (padic_matrix_set_transform p) (fun _ : Fin s => n) (T i)) ∧ (Γ i).totalDegree ≤ 2 * g ∧ ∀ j,
        aeval (fun f => (v j f).coeff 0) (Γ i) ≠ 0 ↔ i = j) ∧
      ∀ (Ω' : Type) [Field Ω'] [Algebra (padic_matrix_set_transform p) Ω'] T' scale_eq_1 (v' : WittCoordinateLift p Φ Ω'),
        WittCoordinatePoint 𝓜 p c T' scale_eq_1 v' → Function.Injective (ev (padic_matrix_set_transform p) (fun _ : Fin s => n) T') →
        ∃ (i : Fin m) (χ : Ω i →ₐ[padic_matrix_set_transform p] Ω'), ∀ f, ∀ j < n, χ ((v i f).coeff j) = (v' f).coeff j

def number_field_polynomial_bound_3 : Prop := ∀ (γ Φ η ψ ζ : Type) [Fintype γ] [Fintype Φ] [Fintype η] (s : ℕ)
    (𝓜 : IntegralPolynomialModel.ParametricPolynomialPresentation γ s Φ Unit) I
  (𝒞 : LaurentExponentData Φ η ψ ζ) (n g k b : ℕ), theta_value_entry_nonvanishing g 𝓜 I → 0 < n →
    ∀ (p : ℕ) [Fact p.Prime] (c : γ → WittVector p (padic_matrix_set_transform p)), vanishes_on_ideal I c →
      witt_evaluation_witness_condition 𝓜 𝒞 p n c k → ∃ P ∈ weight_filtration_1 p (fun _ : Φ => n) (padic_matrix_set_transform p) 1 (b * k + 2 * g : ℕ),
          local_polynomial_condition 𝓜 p n c P ∧ Wei_100 𝓜 𝒞 p n c b (2 * g) (b * k + 2 * g) P

def arithmetic_polynomial_growth_2 : Prop := ∀ (γ Φ : Type) [Fintype γ] [Fintype Φ] (s : ℕ) (𝓜 : IntegralPolynomialModel.ParametricPolynomialPresentation γ s Φ
    Unit) I
  (n g : ℕ), theta_value_entry_nonvanishing g 𝓜 I → 0 < n → n ≤ a → ∀ (p : ℕ) [Fact p.Prime] (c : γ → WittVector p (padic_matrix_set_transform p)),
    vanishes_on_ideal I c → ∀ P ∈ weight_filtration_1 p (fun _ : Φ => n) (padic_matrix_set_transform p) 1 g, local_polynomial_condition 𝓜 p n c P →
      ∃ N ∈ weight_filtration_1 p (fun _ : Fin s => n) (padic_matrix_set_transform p) 1 (G g),
        ∃ P' ∈ weight_filtration_1 p (fun _ : Φ => n) (padic_matrix_set_transform p) 1 (G g), N ≠ 0 ∧
          ∀ (S : Type) [CommRing S] [Algebra (padic_matrix_set_transform p) S] T Θ (v : WittCoordinateLift p Φ S), WittCoordinatePoint 𝓜 p c T Θ v →
              ev (padic_matrix_set_transform p) _ T N = ev (padic_matrix_set_transform p) _ v P * ev (padic_matrix_set_transform p) _ v P'

def arithmetic_polynomial_evaluation : Prop := ∀ (γ Φ : Type) [Fintype γ] [Fintype Φ] (s : ℕ) (𝓜 : IntegralPolynomialModel.ParametricPolynomialPresentation
    γ s Φ Unit) I
  (n t g : ℕ), theta_value_entry_nonvanishing g 𝓜 I → 0 < n → ∃ D' ≤ G (g + n + t),
    ∀ (p : ℕ) [Fact p.Prime] (c : γ → WittVector p (padic_matrix_set_transform p)), vanishes_on_ideal I c → ∃ Δ :
      (Mat_100 fun _ : Fin s => n) → IntegralPolynomialModel.polynomial_coordinate_index (padic_matrix_set_transform p) n Φ →
          IntegralPolynomialModel.polynomial_coordinate_index (padic_matrix_set_transform p) n Φ, ∀ J, finrank_adjoin_le_card_of_galois_labels p 1 J ≤ t →
          (∀ (k : ℕ) P, P ∈ weight_filtration_1 p _ _ 1 k → Δ J P ∈ weight_filtration_1 p _ _ 1 (k + D' : ℕ)) ∧
      (∀ (η ψ ζ : Type) [Fintype η] [Fintype ζ] (𝒞 : LaurentExponentData Φ η ψ ζ) (b E k : ℕ) P,
        Wei_100 𝓜 𝒞 p n c b E k P → Wei_100 𝓜 𝒞 p n c b (E + D') (k + D') (Δ J P)) ∧
      ∀ (N : IntegralPolynomialModel.polynomial_coordinate_index (padic_matrix_set_transform p) n (Fin s)) P P',
          (∀ (S : Type) [CommRing S] [Algebra (padic_matrix_set_transform p) S] T Θ (v : WittCoordinateLift p Φ S), WittCoordinatePoint 𝓜 p c T Θ v →
              ev (padic_matrix_set_transform p) _ T N = ev (padic_matrix_set_transform p) _ v P * ev (padic_matrix_set_transform p) _ v P') →
        ∀ (S : Type) [CommRing S] [Algebra (padic_matrix_set_transform p) S] T Θ (v : WittCoordinateLift p Φ S), WittCoordinatePoint 𝓜 p c T Θ v →
          ev (padic_matrix_set_transform p) _ T (D p _ J N) =
            ∑ q ∈ Finset.HasAntidiagonal.antidiagonal J,
                ev (padic_matrix_set_transform p) _ v (Δ q.1 P) * ev (padic_matrix_set_transform p) _ v (Δ q.2 P')

def number_field_polynomial_condition_60 : Prop := ∀ (γ Φ η ψ ζ : Type) [Fintype γ] [Fintype Φ] [Fintype η]
    [Fintype ζ] (s : ℕ)
  (𝓜 : IntegralPolynomialModel.ParametricPolynomialPresentation γ s Φ Unit) I (𝒞 : LaurentExponentData Φ η ψ ζ) (n g : ℕ), theta_value_entry_nonvanishing g 𝓜 I → 0 < n → n +
      s ≤ a → ∃ D ≤
    G g, ∀ b : ℕ, ∀ (p : ℕ) [Fact p.Prime], G (g + b) < p → ∀ c : γ → WittVector p (padic_matrix_set_transform p),
      vanishes_on_ideal I c → witt_evaluation_witness_condition 𝓜 𝒞 p n c g → degree_parameter_condition 𝓜 𝒞 p n c b D (G (g + b))

def computability_condition_1 : Prop := ∀ (γ Φ η ψ ζ : Type) [Fintype γ] [Fintype Φ] [Fintype η] [Fintype ψ]
    [Fintype ζ] (s : ℕ)
  (𝓜 : IntegralPolynomialModel.ParametricPolynomialPresentation γ s Φ Unit) (𝒞 : LaurentExponentData Φ η ψ ζ) (b D g : ℕ),
      ArithmeticPolynomials.effective_presentation_condition g 𝓜 → 𝒞.Pol_100 g →
      b + D ≤ g →
  ∃ 𝒜 : ParametricPolynomialData γ (Fin s ⊕ η) (ζ ⊕ Option Φ) (ψ × Φ), ArithmeticPolynomials.parametric_polynomial_condition
      (G g) 𝒜 ∧
    (∀ I, presentation_ideal_condition_1 𝓜 I → 𝒜.OpenFlagRestriction I) ∧ (∀ (p : ℕ) [Fact p.Prime] (n e : ℕ)
      (c : γ → WittVector p (padic_matrix_set_transform p)), degree_parameter_condition 𝓜 𝒞 p n c b D e → witt_family_condition 𝒜 p n e e c) ∧
    ∀ (F : Type) [Field F] (c : γ → F) (t : Fin s → F) (ϑ : F) (v : Φ → F) (u : η → Fˣ),
      PolynomialDifferential_3.satisfies_presentation_1 𝓜 c t ϑ v → let x : Fin s ⊕ η → F := Sum.elim t fun j => u j
      eval_sum_vars c x 𝒜.D ≠ 0 ∧ eval_parameter_polynomial c x ϑ 𝒜.W = 0 ∧
        (∀ f i, eval_parameter_polynomial c x ϑ (𝒜.z f i) / eval_sum_vars c x 𝒜.D = 𝒞.unit_coordinate_assignment 𝓜.inv v u f
            i) ∧
        ∀ f, eval_parameter_polynomial c x ϑ (𝒜.β f) / eval_sum_vars c x 𝒜.D = 𝒞.eval_unit_relation b D v u f

def number_field_polynomial_size_condition_2 : Prop := ∀ (γ Φ η ψ ζ : Type) [Fintype γ] [Fintype Φ] [Fintype η] [Fintype ψ]
    [Fintype ζ] (s : ℕ)
  (𝓜 : IntegralPolynomialModel.ParametricPolynomialPresentation γ s Φ Unit) I (𝒞 : LaurentExponentData Φ η ψ ζ) (n g Q : ℕ), theta_value_entry_nonvanishing g 𝓜 I → 𝒞.Pol_100 g
      →
      0 < s → 0 < n →
  (∀ (p : ℕ) [Fact p.Prime], g < p → ∀ c, vanishes_on_ideal I c → witt_evaluation_witness_condition 𝓜 𝒞 p n c g) →
  ∀ (F : Type) [Field F] [NumberField F], n + s + finrank ℚ F ≤ a →
      ∀ (J : ℝ) (c : γ → F) (t : Fin s → F) (ϑ : F)
    (v : Φ → F) (u : η → Fˣ) (f₀ : InfinitePlace F → ψ) (f₁ : FinitePlace F → ψ),
    (Q + 2) ^ G g * (1 + Real.log |(discr F : ℝ)|) ≤ J → (∀ j, (Q + 2) ^ G g * ht (c j) ≤ J) →
        vanishes_on_ideal I c →
    PolynomialDifferential_3.satisfies_presentation_1 𝓜 c t ϑ v → (∀ f, ht (v f) ≤ g * J) → (∀ j, ht (u j : F) ≤ g *
        J) →
    (∀ (w : InfinitePlace F) i, w (𝒞.eval2_pderiv_sum_smul_map v u (f₀ w) i) ≤ 1) →
    (∀ (w : FinitePlace F) i, w (𝒞.eval2_pderiv_sum_smul_map v u (f₁ w) i) ≤ 1) →
    J ≤ g * ExplicitBounds_1.place_selection_height (𝒞.local_exponent_sum_sub_correction v u) f₀ f₁ → tuple_height_bound_1 (G g) (J / (Q + 1)) t

def arithmetic_polynomial_condition_3 : Prop := ∀ a G G', SiegelGeneratorStep a G G' → integral_matrix_number_field_height_condition a G → size_bounds_number_field_polynomial_condition a G'
def arithmetic_polynomial_integrality : Prop := polynomial_size_arithmetic_bound_1 → polynomial_size_number_field_degree_condition → number_field_polynomial_bound_3
def arithmetic_polynomial_bound_11 : Prop := ∀ a G G', SiegelGeneratorStep a G G' → size_bounds_number_field_polynomial_condition a G → arithmetic_polynomial_growth_2 a G'
def arithmetic_polynomial_height : Prop := PolynomialDifferential_3.polynomial_model_principle → ∀ a G G', SiegelGeneratorStep a G G' →
    ArithmeticPolynomials.number_field_polynomial_condition_14 G →
    arithmetic_polynomial_evaluation G'
def arithmetic_polynomial_vanishing : Prop := number_field_polynomial_bound_3 → ∀ a G G', SiegelGeneratorStep a G G' → size_bounds_number_field_polynomial_condition a G →
  arithmetic_polynomial_growth_2 a G → arithmetic_polynomial_evaluation G → number_field_relation_condition_2 a G → number_field_polynomial_condition_60 a G'
def arithmetic_polynomial_condition_2 : Prop := ∀ a G G', SiegelGeneratorStep a G G' → number_field_polynomial_condition_60 a G →
  computability_condition_1 G → (number_field_predicate_condition a G fun _ => True) → number_field_polynomial_size_condition_2 a G'

end ExplicitBounds_1.NumberFieldPolynomials_7.FiltrationBreakpoints
