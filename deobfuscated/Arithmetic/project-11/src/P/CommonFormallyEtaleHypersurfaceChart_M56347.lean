import P.PairedGeneratorFrames_M93603
import P.ParametricPolynomialData_M30371

section

noncomputable section

namespace ExplicitBounds_1.height_bound_with_error

open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 NumberField Module _root_.AbcStatement_1 Height

structure FramedExponentData (Φ B : Type) (s : ℕ) where
  frame : B
  top : Φ
  side : Bool
  e : Fin s → ℤ
  ε : ℕ
  N : ℕ

abbrev Tow_100 (Φ : Type) (s : ℕ) : Type := Option Φ ⊕ Option (Fin s) ⊕ Fin s

namespace FramedExponentData

variable {γ Φ B : Type} {s : ℕ} (𝓜 : IntegralPolynomialModel.ParametricPolynomialPresentation γ s Φ B) (κ : FramedExponentData Φ B s)

def tower_1 {S : Type} [CommRing S] (v : Φ → S) (u : Bool → Sˣ) : Tow_100 Φ s → S :=
  Sum.elim (fun o => o.elim 1 v * v (𝓜.inv κ.top))
    (Sum.elim (fun o => o.elim (u κ.side : S) fun i =>
        v (𝓜.fr κ.frame i) * (u κ.side ^ (-κ.e i) : Sˣ))
      fun i => v (𝓜.inv (𝓜.fr κ.frame i)) * (u κ.side ^ (κ.e i + κ.ε) : Sˣ))

def local_exponent_sum_sub_correction (l D : ℕ) {S : Type} [CommRing S] (v : Φ → S) (u : Bool → Sˣ) : S :=
  v (𝓜.normalized_coordinate_ratio κ.frame) ^ l * v κ.top ^ D * ((u κ.side)⁻¹ ^ κ.N : Sˣ)

def BoundedAdjointLattice (l c W A : ℕ) : Prop := (∀ i, (κ.e i).natAbs ≤ A) ∧
  ((κ.e = 0 ∧ κ.ε = 0 ∧ κ.N = 0) ∨
  (κ.e ≠ 0 ∧ κ.ε = 0 ∧ κ.N = min (l + c + ∑ i, (κ.e i).natAbs) W) ∨ (κ.ε = 1 ∧ κ.N = W))

def CommonFormallyEtaleHypersurfaceChart (l D : ℕ) (p : ℕ) [Fact p.Prime] (n : ℕ) (c : γ → WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p))
    (Q : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : Fin s => n) (R : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : Tow_100 Φ s => n) :
    Prop :=
  ∀ (S : Type) [CommRing S] [Algebra (PrimeLocalAnalysis.padic_matrix_set_transform p) S] (T : WittCoordinateLift p (Fin s) S) (Θ : WittVector p S)
    (v : WittCoordinateLift p Φ S) (u : Bool → (WittVector p S)ˣ),
    let c' := fun g => WittVector.map (algebraMap (PrimeLocalAnalysis.padic_matrix_set_transform p) S) (c g)
    IsUnit (eval_sum_vars c' T 𝓜.dl) → eval_parameter_polynomial c' T Θ 𝓜.W = 0 →
    (∀ f, eval_sum_vars c' T 𝓜.dl * v f = eval_parameter_polynomial c' T Θ (𝓜.el f)) →
    ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ T Q =
      (κ.local_exponent_sum_sub_correction 𝓜 l D v u).coeff 0 ^ p ^ (n - 1) * ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ (κ.tower_1 𝓜 v u) R

theorem finite_bounded_framed_exponents (Φ B : Type) [Finite Φ] [Finite B] (s l c W A : ℕ) :
    {κ : FramedExponentData Φ B s | κ.BoundedAdjointLattice l c W A}.Finite := by
  let g : FramedExponentData Φ B s → B × Φ × Bool × (Fin s → ℤ) × ℕ × ℕ :=
    fun κ => (κ.frame, κ.top, κ.side, κ.e, κ.ε, κ.N)
  have hg : Function.Injective g := by
    rintro ⟨_, _, _, _, _, _⟩ ⟨_, _, _, _, _, _⟩ h
    simp_all [g]
  refine Set.Finite.of_finite_image (f := g) ?_ hg.injOn
  refine (Set.finite_univ.prod <| Set.finite_univ.prod <| Set.finite_univ.prod <|
    (Set.Finite.pi' fun _ => Set.finite_Icc (-(A : ℤ)) A).prod <|
      (Set.finite_Iic 1).prod (Set.finite_Iic W)).subset ?_
  rintro _ ⟨κ, ⟨he, hk⟩, rfl⟩
  refine ⟨trivial, trivial, trivial, fun i => abs_le.mp ?_, ?_, ?_⟩
  · exact Int.abs_eq_natAbs (κ.e i) ▸ Int.ofNat_le.mpr (he i)
  · rcases hk with ⟨-, h, -⟩ | ⟨-, h, -⟩ | ⟨h, -⟩ <;> simp [g, h]
  · rcases hk with ⟨-, -, h⟩ | ⟨-, -, h⟩ | ⟨-, h⟩ <;> simp [g, h]

end FramedExponentData

def paired_frame_condition {γ Φ B Λ 𝒜 : Type} {s g ρ : ℕ} [CommRing Λ] [CommRing 𝒜] [Algebra Λ 𝒜]
    (𝓜 : IntegralPolynomialModel.ParametricPolynomialPresentation γ s Φ B) (c : γ → Λ)
    (M : IntegralPolynomialModel.PairedGeneratorFrames Λ 𝒜 s g ρ Φ B) : Prop :=
  M.fr = 𝓜.fr ∧ M.root = 𝓜.root ∧ (∀ β, M.paired_frame_element β = M.gen (𝓜.normalized_coordinate_ratio β)) ∧
    ∀ (S : Type) [CommRing S] (τ : Λ →+* S) (T : Fin s → S) (Θ : S) (v : Φ → S),
      IsUnit (eval_sum_vars (τ ∘ c) T 𝓜.dl) → eval_parameter_polynomial (τ ∘ c) T Θ 𝓜.W = 0 →
      (∀ f, eval_sum_vars (τ ∘ c) T 𝓜.dl * v f = eval_parameter_polynomial (τ ∘ c) T Θ (𝓜.el f)) →
      ∃ χ : 𝒜 →+* S, (∀ a, χ (algebraMap Λ 𝒜 a) = τ a) ∧ ∀ f, χ (M.gen f) = v f

def framed_exponent_bounds_1 {γ Φ B : Type} {s : ℕ} (𝓜 : IntegralPolynomialModel.ParametricPolynomialPresentation γ s Φ B)
    (I : Ideal (MvPolynomial γ ℤ)) (𝒞 : Set (FramedExponentData Φ B s)) (l D n k p₀ : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p₀ < p → ∀ c : γ → WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p),
    vanishes_on_ideal I c →
    ∃ Q : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : Fin s => n, Q ≠ 0 ∧ Q ∈ weight_filtration_1 p _ _ 1 k ∧
      ∀ κ ∈ 𝒞, ∃ R, R ∈ weight_filtration_1 p _ _ 1 k ∧ κ.CommonFormallyEtaleHypersurfaceChart 𝓜 l D p n c Q R

def exists_filtered_etale_chart_at_succ : Prop := ∀ (γ Φ B : Type) [Fintype Φ] (s : ℕ) (𝓜 : IntegralPolynomialModel.ParametricPolynomialPresentation γ s Φ B)
  (I : Ideal (MvPolynomial γ ℤ)), presentation_ideal_condition_1 𝓜 I → ∀ (p : ℕ) [Fact p.Prime]
  (c : γ → WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)), vanishes_on_ideal I c →
  ∀ (𝒜 : Type) [CommRing 𝒜] [Algebra (WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)) 𝒜] (g ρ : ℕ)
    (M : IntegralPolynomialModel.PairedGeneratorFrames (WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)) 𝒜 s g ρ Φ B), paired_frame_condition 𝓜 c M →
  ∀ (l m D k : ℕ) (Q : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : Fin s => m + 1) (κ : FramedExponentData Φ B s),
    M.atlas_exponent_condition p (PrimeLocalAnalysis.padic_matrix_set_transform p) (RingHom.id _) l m (D * p ^ m) (k * p ^ m) Q κ.frame κ.e
      κ.ε (κ.N * p ^ m) →
    ∃ R, R ∈ weight_filtration_1 p _ _ 1 (D + k : ℕ) ∧ κ.CommonFormallyEtaleHypersurfaceChart 𝓜 l D p (m + 1) c Q R

def archimedean_bound_4 : Prop := ∀ (γ Φ B : Type) [Fintype Φ] [Fintype B] (s : ℕ)
    (𝓜 : IntegralPolynomialModel.ParametricPolynomialPresentation γ s Φ B) (l D c W A : ℕ),
  0 < A → ∀ (F : Type) [Field F] [NumberField F] (v : Φ → F) (a : InfinitePlace F → B)
  (b : FinitePlace F → B),
    (∀ g, v g * v (𝓜.inv g) = 1) →
    ∃ (u : Bool → Fˣ) (a' : InfinitePlace F → FramedExponentData Φ B s)
      (b' : FinitePlace F → FramedExponentData Φ B s),
      (∀ j, ht (u j : F) ≤ 2 * ∑ f, logHeight₁ (v f) + 1) ∧
      (∀ w, (a' w).BoundedAdjointLattice l c W A ∧ ∀ i, w ((a' w).tower_1 𝓜 v u i) ≤ 1) ∧
      (∀ w, (b' w).BoundedAdjointLattice l c W A ∧ ∀ i, w ((b' w).tower_1 𝓜 v u i) ≤ 1) ∧
      l * w_arith.V.adelic_height (fun β => (v (𝓜.normalized_coordinate_ratio β))⁻¹) (fun β i => v (𝓜.fr β i)) a b -
          (D + c + s) * ∑ f, logHeight₁ (v f) -
        W * finrank ℚ F * (3 * (∑ f, logHeight₁ (v f)) / A + (1 + Real.log |(discr F : ℝ)|)) ≤
        place_selection_height (fun κ : FramedExponentData Φ B s => κ.local_exponent_sum_sub_correction 𝓜 l D v u) a' b'

end ExplicitBounds_1.height_bound_with_error
