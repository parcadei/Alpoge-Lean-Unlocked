import Mathlib
import P.SmallParameterValuation_M38332

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace EllipticFunctionArithmetic

open UpperHalfPlane Metric

noncomputable section

def eval_product_coeff_relation (u : ℂ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * u)

def matrix_point_compatibility : Set ℂ := {u | 0 < u.im}

def R : Set ℂ := {u | 0 ≤ u.re ∧ u.re ≤ 1 ∧ 1 ≤ u.im}

def complex_differential_factor (z : ℂ) : ℂ := modular_function (UpperHalfPlane.ofComplex z)

def complex_coordinate_transform_1 {n : ℕ} (z : Fin n → ℂ) : Fin n → ℂ := fun k => complex_differential_factor (z k)

def complex_structure_intertwine {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] (l : ℕ) (f : ℂ → F) (ζ : ℂ) : F :=
  ((l.factorial : ℂ)⁻¹) • iteratedDeriv l f ζ

structure FinitePadicDifferentialData (n : ℕ) where
  e : Fin n → ℕ
  φ : Fin n → ℂ → ℂ
  B : ℝ
  frame_residual : ℝ
  diff : ∀ k, DifferentiableOn ℂ (φ k) (ball 0 1)
  bound : ∀ k, ∀ q ∈ ball (0 : ℂ) 1, ‖φ k q‖ ≤ B
  frame_residual_pos : 0 < frame_residual
  residual_le_im : ∀ k, ∀ q ∈ ball (0 : ℂ) 1, frame_residual ≤ (φ k q).im

def FinitePadicDifferentialData.β {n : ℕ} (P : FinitePadicDifferentialData n) (u : ℂ) : Fin n → ℂ :=
  fun k => (P.e k : ℂ) * u + P.φ k (eval_product_coeff_relation u)

def complex_polynomial_locus {n : ℕ} (G : Finset (MvPolynomial (Fin n) ℂ)) : Set (Fin n → ℂ) :=
  {x | ∀ F ∈ G, MvPolynomial.eval x F = 0}

structure FixedPairDecomposition (n : ℕ) where
  G : Finset (MvPolynomial (Fin n) ℂ)
  S : Finset (Fin n)
  c : Fin n → ℂ
  complex_polynomial_family_eq : Fin n → Fin n → Polynomial (Polynomial ℂ)
  const : ∀ k, k ∉ S → ∀ x ∈ complex_polynomial_locus G, x k = c k
  integral_polynomial_identity_1 : ∀ i ∈ S, ∀ k ∈ S, complex_polynomial_family_eq i k ≠ 0
  integral_polynomial_compatibility : ∀ i ∈ S, ∀ k ∈ S, ∀ x ∈ complex_polynomial_locus G, Polynomial.evalEval (x i) (x k) (complex_polynomial_family_eq i k) = 0
  fibre : ∀ i ∈ S, ∀ a : ℂ, {x | x ∈ complex_polynomial_locus G ∧ x i = a}.Finite

def FixedPairDecomposition.V {n : ℕ} (C : FixedPairDecomposition n) : Set (Fin n → ℂ) := complex_polynomial_locus C.G

def Over {n : ℕ} (P : FinitePadicDifferentialData n) (C : FixedPairDecomposition n) : Prop :=
  (∀ u ∈ matrix_point_compatibility, complex_coordinate_transform_1 (P.β u) ∈ C.V) ∧
    (∀ k, k ∉ C.S → P.e k = 0 ∧ ∃ z : ℂ, ∀ u ∈ matrix_point_compatibility, P.β u k = z) ∧
      ∀ k ∈ C.S, ¬ ∃ z : ℂ, ∀ u ∈ matrix_point_compatibility, P.β u k = z

def coordinate_family_independent {n : ℕ} (f : ℂ → Fin n → ℂ) (S : Finset (Fin n)) : Prop :=
  ∀ Q : MvPolynomial S ℂ, (∀ u ∈ matrix_point_compatibility, MvPolynomial.eval (fun k : S => f u k) Q = 0) → Q = 0

def Indep {n : ℕ} (P : FinitePadicDifferentialData n) (S : Finset (Fin n)) : Prop := coordinate_family_independent P.β S

def mobius_relation (g : Matrix (Fin 2) (Fin 2) ℤ) (z w : ℂ) : Prop :=
  0 < g.det ∧ (g 0 0 : ℂ) * z + (g 0 1 : ℂ) = w * ((g 1 0 : ℂ) * z + (g 1 1 : ℂ))

def AdmissiblePolynomialFamily {ι : Type} [Fintype ι] {κ : ι → Type} [∀ a, Fintype (κ a)]
    (c : (a : ι) → ℂ → κ a → ℂ) (r η : ℝ) (U : Set ℂ) : Prop :=
  ∃ (t : ℂ → ℂ) (ch : (a : ι) → ℂ → κ a → ℂ),
    (∀ u ∈ U, ‖t u‖ ≤ r) ∧
      (∀ a, DifferentiableOn ℂ (ch a) (ball 0 1)) ∧
        (∀ a, ∀ q ∈ ball (0 : ℂ) 1, ‖ch a q‖ ≤ 2) ∧
          (∀ a, ‖ch a 0‖ = 1) ∧
            ∀ u ∈ U, ∀ a, ∃ l : ℂ, ‖l • c a u - ch a (t u)‖ ≤ η

def AuxiliaryPolynomialBounds {ι : Type} [Fintype ι] {κ : ι → Type} [∀ a, Fintype (κ a)]
    (c : (a : ι) → ℂ → κ a → ℂ) (r η : ℝ) (U : Set ℂ) (N : ℝ) : Prop :=
  ∃ (m : ℕ) (W : Fin m → Set ℂ), (m : ℝ) ≤ N ∧ U ⊆ ⋃ j, W j ∧
    ∀ j, AdmissiblePolynomialFamily c r η (W j) ∨ (W j).Subsingleton

def differential_extension_condition_1 : Prop :=
  ∀ (ι : Type) [Fintype ι] (κ : ι → Type) [∀ a, Fintype (κ a)] (c : (a : ι) → ℂ → κ a → ℂ)
    (r r' η η' : ℝ) (U U' : Set ℂ), r ≤ r' → η ≤ η' → U' ⊆ U → AdmissiblePolynomialFamily c r η U → AdmissiblePolynomialFamily c r' η' U'

def intermediate_field_derivation_condition_1 : Prop :=
  ∀ (ι : Type) [Fintype ι] (κ : ι → Type) [∀ a, Fintype (κ a)] (c : (a : ι) → ℂ → κ a → ℂ)
    (r r' η η' : ℝ) (U U' : Set ℂ) (N N' : ℝ), r ≤ r' → η ≤ η' → U' ⊆ U → N ≤ N' →
      AuxiliaryPolynomialBounds c r η U N → AuxiliaryPolynomialBounds c r' η' U' N'

def intermediate_field_derivative_condition : Prop :=
  ∀ (ι : Type) [Fintype ι] (κ : ι → Type) [∀ a, Fintype (κ a)] (c : (a : ι) → ℂ → κ a → ℂ)
    (r η : ℝ) (U U' : Set ℂ) (N N' : ℝ), AuxiliaryPolynomialBounds c r η U N → AuxiliaryPolynomialBounds c r η U' N' →
      AuxiliaryPolynomialBounds c r η (U ∪ U') (N + N')

def auxiliary_polynomial_bounds_finite_union : Prop :=
  ∀ (ι : Type) [Fintype ι] (κ : ι → Type) [∀ a, Fintype (κ a)] (c : (a : ι) → ℂ → κ a → ℂ)
    (r η : ℝ) (m : ℕ) (U : Fin m → Set ℂ) (N : Fin m → ℝ), (∀ j, AuxiliaryPolynomialBounds c r η (U j) (N j)) →
      AuxiliaryPolynomialBounds c r η (⋃ j, U j) (∑ j, N j)

def exists_polynomial_mobius_transform (g : Matrix.SpecialLinearGroup (Fin 2) ℤ) (z : ℂ) : ℂ :=
  ((g 0 0 : ℂ) * z + (g 0 1 : ℂ)) / ((g 1 0 : ℂ) * z + (g 1 1 : ℂ))

def arithmeticAction_1 {n : ℕ} (γ : Fin n → Matrix.SpecialLinearGroup (Fin 2) ℤ) (z : Fin n → ℂ) : Fin n → ℂ :=
  fun k => exists_polynomial_mobius_transform (γ k) (z k)

def Bou_100 {n : ℕ} (N : ℕ) (x : Fin n → ℂ) (i k : Fin n) : Prop :=
  complex_polynomial_relation N (x i) (x k) ∧ (i = k → 2 ≤ N)

def bounded_coordinate_locus {K : Type} [Field K] [Algebra K ℂ] {n : ℕ} (p : Ideal (MvPolynomial (Fin n) K))
    (i k i' k' : Fin n) (X : ℝ) : Set (Fin n → ℂ) :=
  {x | x ∈ complex_zero_locus_of_ideal p ∧ ∃ N N' : ℕ, (N : ℝ) ≤ X ∧ (N' : ℝ) ≤ X ∧ Bou_100 N x i k ∧ Bou_100 N' x i' k'}

def coordinate_ideal_condition_1 {K : Type} [Field K] [Algebra K ℂ] {n : ℕ} (T : Finset (Fin n))
    (p : Ideal (MvPolynomial (Fin n) K)) : Prop :=
  (∀ i ∈ T, ∀ c : ℂ, IsCM_1 c → ∃ x ∈ ideal_zero_locus p, algebraMap K ℂ (x i) ≠ c) ∧
    ∀ i ∈ T, ∀ k ∈ T, ∀ N : ℕ, i ≠ k →
      ∃ x ∈ ideal_zero_locus p, ¬ complex_polynomial_relation N (algebraMap K ℂ (x i)) (algebraMap K ℂ (x k))

def differential_field_condition_15 : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] [Algebra K ℂ] (n : ℕ) (p : Ideal (MvPolynomial (Fin n) K)),
    p.IsPrime → ringKrullDim (MvPolynomial (Fin n) K ⧸ p) ≤ 1 →
      ∀ i k i' k' : Fin n, s(i, k) ≠ s(i', k') → coordinate_ideal_condition_1 {i, k, i', k'} p → ∀ ε : ℝ, 0 < ε →
        ∃ C : ℝ, ∀ X : ℝ, 1 ≤ X →
          (bounded_coordinate_locus p i k i' k' X).Finite ∧ ((bounded_coordinate_locus p i k i' k' X).ncard : ℝ) ≤ C * X ^ ε

def galois_integral_coordinate : Prop :=
  ∀ B : ℕ, ∃ κ : ℝ, 1 ≤ κ ∧ ∀ A : ℝ, 1 ≤ A → residue_matrix_condition_6.witt_lift_weierstrass_height_condition A B → ∃ c : ℝ, 1 ≤ c ∧
    ∀ F : IntermediateField ℚ ℂ, FiniteDimensional ℚ F →
      (∀ (x y : ℂ) (N : ℕ), x ∈ F → y ∈ F → ¬ IsCM_1 x → complex_polynomial_relation N x y →
          (N : ℝ) ≤ c * (Module.finrank ℚ F : ℝ) ^ κ) ∧
        ∀ x : ℂ, x ∈ F → IsCM_1 x →
          ∃ N : ℕ, 2 ≤ N ∧ (N : ℝ) ≤ c * (Module.finrank ℚ F : ℝ) ^ κ ∧ complex_polynomial_relation N x x

theorem norm_q_param_1 (u : ℂ) : ‖eval_product_coeff_relation u‖ = Real.exp (-2 * Real.pi * u.im) := by
  unfold eval_product_coeff_relation
  rw [Complex.norm_exp]
  congr 1
  simp [Complex.mul_re, Complex.mul_im]

theorem product_relation_period_one (u : ℂ) : eval_product_coeff_relation (u + 1) = eval_product_coeff_relation u := by
  unfold eval_product_coeff_relation
  rw [mul_add, Complex.exp_add, mul_one, Complex.exp_two_pi_mul_I, mul_one]

theorem eval_product_eq_q_param (u : ℂ) : eval_product_coeff_relation u = Function.Periodic.qParam 1 u := by
  unfold eval_product_coeff_relation Function.Periodic.qParam
  congr 1
  push_cast
  ring

theorem complex_i_mem : Complex.I ∈ R := by
  simp [R]

theorem subset_matrix_point_compatibility : R ⊆ matrix_point_compatibility := fun u hu => by
  have h : 1 ≤ u.im := hu.2.2
  show 0 < u.im
  linarith

theorem complex_restrict_upper_half_plane (τ : ℍ) : complex_differential_factor (τ : ℂ) = modular_function τ := by
  unfold complex_differential_factor
  rw [UpperHalfPlane.ofComplex_apply]

theorem norm_le_iff_forall_coordinate {ι : Type} [Fintype ι] (v : ι → ℂ) {C : ℝ} (hC : 0 ≤ C) :
    ‖v‖ ≤ C ↔ ∀ k, ‖v k‖ ≤ C :=
  pi_norm_le_iff_of_nonneg hC

theorem FinitePadicDifferentialData.beta_add_one {n : ℕ} (P : FinitePadicDifferentialData n) (u : ℂ) (k : Fin n) :
    P.β (u + 1) k = P.β u k + P.e k := by
  simp only [FinitePadicDifferentialData.β, product_relation_period_one]
  ring

def FinitePadicDifferentialData.finite_padic_differential_data (n : ℕ) : FinitePadicDifferentialData n where
  e := fun _ => 0
  φ := fun _ _ => Complex.I
  B := 1
  frame_residual := 1
  diff := fun _ => differentiableOn_const _
  bound := fun _ _ _ => by simp
  frame_residual_pos := one_pos
  residual_le_im := fun _ _ _ => by simp

instance (n : ℕ) : Inhabited (FinitePadicDifferentialData n) := ⟨FinitePadicDifferentialData.finite_padic_differential_data n⟩

theorem mobius_relation_one (z : ℂ) : mobius_relation 1 z z := by
  refine ⟨by simp, ?_⟩
  simp

theorem Bou_100.one_le_log_norm_discr_sum {n : ℕ} {N : ℕ} {x : Fin n → ℂ} {i k : Fin n} (h : Bou_100 N x i k) : 1 ≤ N := by
  rcases Nat.eq_zero_or_pos N with h0 | h0
  · subst h0
    exact absurd h.1 (not_complex_relation_zero _ _)
  · exact h0

theorem auxiliary_bounds_of_subsingleton {ι : Type} [Fintype ι] {κ : ι → Type} [∀ a, Fintype (κ a)]
    (c : (a : ι) → ℂ → κ a → ℂ) (r η : ℝ) {U : Set ℂ} (hU : U.Subsingleton) : AuxiliaryPolynomialBounds c r η U 1 :=
  ⟨1, fun _ => U, by simp, fun u hu => Set.mem_iUnion.2 ⟨0, hu⟩, fun _ => Or.inr hU⟩

theorem auxiliary_polynomial_bounds_empty {ι : Type} [Fintype ι] {κ : ι → Type} [∀ a, Fintype (κ a)]
    (c : (a : ι) → ℂ → κ a → ℂ) (r η : ℝ) : AuxiliaryPolynomialBounds c r η ∅ 0 :=
  ⟨0, Fin.elim0, by simp, Set.empty_subset _, fun j => Fin.elim0 j⟩

theorem map_mem_complex_zero_locus {K : Type} [Field K] [Algebra K ℂ] {n : ℕ} (p : Ideal (MvPolynomial (Fin n) K))
    (x : Fin n → K) (hx : x ∈ ideal_zero_locus p) : (fun k => algebraMap K ℂ (x k)) ∈ complex_zero_locus_of_ideal p := by
  intro F hF
  have h := hx F hF
  have : MvPolynomial.aeval (fun k => algebraMap K ℂ (x k)) F = algebraMap K ℂ (MvPolynomial.eval x F) := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_comp_left]
    rfl
  rw [this, h, map_zero]

end

end EllipticFunctionArithmetic
