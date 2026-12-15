import P.AevalSmulOfHomogeneous_M39331
import P.EffectiveFormBoundMono_M24576

noncomputable section

namespace w_arith.ExtensionMatrices.PolynomialHeight

open MvPolynomial w_arith.V.EffectiveForm_1

abbrev SmoothCoordinateFrame (ι κ μ ν : Type) : Type := (ι × ι) ⊕ ((κ × μ) × ι) ⊕ ν

structure Data_1 (ι κ μ ν F : Type) [Field F] where
  p : κ → μ → MvPolynomial ι ℤ
  e : κ → ℕ
  f : ν → MvPolynomial ι ℤ × MvPolynomial ι ℤ
  n : ν → ℕ
  y : ι → F
  b₀ : ι
  hb₀ : y b₀ ≠ 0

namespace Data_1

variable {ι κ μ ν F : Type} [Field F] (D : Data_1 ι κ μ ν F)

def exists_exponential_counting_parameters : SmoothCoordinateFrame ι κ μ ν → MvPolynomial ι ℤ :=
  Sum.elim (fun c => X c.1) (Sum.elim (fun c => D.p c.1.1 c.1.2) fun i => (D.f i).1)

def den : SmoothCoordinateFrame ι κ μ ν → MvPolynomial ι ℤ :=
  Sum.elim (fun c => X c.2) (Sum.elim (fun c => X c.2 ^ D.e c.1.1) fun i => (D.f i).2)

def finrank_adjoin_le_card_of_galois_labels : SmoothCoordinateFrame ι κ μ ν → ℕ := Sum.elim (fun _ => 1) (Sum.elim (fun c => D.e c.1.1) D.n)

def T : Type := {c : SmoothCoordinateFrame ι κ μ ν // aeval D.y (D.exists_exponential_counting_parameters c) ≠ 0 ∧ aeval D.y (D.den c) ≠ 0}

open Classical in
instance [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν] : Fintype D.T := Subtype.fintype _

def x (l : D.T) : F := aeval D.y (D.exists_exponential_counting_parameters l.1) / aeval D.y (D.den l.1)

theorem frame_coordinate_ne_zero (l : D.T) : D.x l ≠ 0 := div_ne_zero l.2.1 l.2.2

theorem coordinate_mul_den_eq_numerator (l : D.T) : D.x l * aeval D.y (D.den l.1) = aeval D.y (D.exists_exponential_counting_parameters l.1) :=
  div_mul_cancel₀ _ l.2.2

def t : ι → F := (D.y D.b₀)⁻¹ • D.y

theorem pivot_smul_normalized_eq : D.y D.b₀ • D.t = D.y := smul_inv_smul₀ D.hb₀ D.y

theorem normalized_coordinate_eq_div_1 (a : ι) : D.t a = D.y a / D.y D.b₀ := by
  simp [t, div_eq_inv_mul]

def tangent_minor_cross_identity (a : ι) (h : D.y a ≠ 0) : D.T := ⟨.inl (a, D.b₀), by simp [exists_exponential_counting_parameters, den, h, D.hb₀]⟩

theorem tangent_coordinate_eq_target (a : ι) (h : D.y a ≠ 0) : D.x (D.tangent_minor_cross_identity a h) = D.t a := by
  simp [x, tangent_minor_cross_identity, exists_exponential_counting_parameters, den, normalized_coordinate_eq_div_1]

open Classical in
def φ (a : ι) : MvPolynomial D.T ℤ := if h : D.y a ≠ 0 then X (D.tangent_minor_cross_identity a h) else 0

theorem substitution_eq_zero_or_variable (a : ι) : D.φ a = 0 ∨ ∃ l, D.φ a = X l := by
  unfold φ
  split_ifs with h
  · exact Or.inr ⟨_, rfl⟩
  · exact Or.inl rfl

theorem aeval_eq_target (a : ι) : aeval D.x (D.φ a) = D.t a := by
  unfold φ
  split_ifs with h
  · rw [aeval_X, tangent_coordinate_eq_target]
  · rw [map_zero, normalized_coordinate_eq_div_1, not_not.mp h, zero_div]

def coordinate_weight [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν] (V : D.T → F) (a : ι) : F := differentiable_on_fderiv_apply D.x V (D.φ a)

def v [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν] (V : D.T → F) : ι → F := D.y D.b₀ • D.coordinate_weight V

def rel (l : D.T) : MvPolynomial D.T ℤ := X l * bind₁ D.φ (D.den l.1) - bind₁ D.φ (D.exists_exponential_counting_parameters l.1)

section Fin

variable [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν]

theorem coordinate_weight_eq_minor (V : D.T → F) (a : ι) (h : D.y a ≠ 0) : D.coordinate_weight V a = V (D.tangent_minor_cross_identity a h) := by
  unfold coordinate_weight φ
  rw [dif_pos h, differentiable_on_fderiv_apply_X]

theorem coordinate_weight_eq_zero_of_vanishing (V : D.T → F) (a : ι) (h : D.y a = 0) : D.coordinate_weight V a = 0 := by
  unfold coordinate_weight φ
  rw [dif_neg (not_not.mpr h), ← C_0, directional_derivative_constant]

theorem aeval_bind_coordinates (P : MvPolynomial ι ℤ) : aeval D.x (bind₁ D.φ P) = aeval D.t P := by
  rw [aeval_bind₁, show (fun a => aeval D.x (D.φ a)) = D.t from funext D.aeval_eq_target]

theorem weighted_eval_bind (V : D.T → F) (P : MvPolynomial ι ℤ) : differentiable_on_fderiv_apply D.x V (bind₁ D.φ P) = differentiable_on_fderiv_apply D.t (D.coordinate_weight V) P := by
  rw [directional_deriv_aeval, show (fun a => aeval D.x (D.φ a)) = D.t from funext D.aeval_eq_target]
  rfl

theorem aeval_homogeneous_normalization {m : ℕ} {P : MvPolynomial ι ℤ} (hP : P.IsHomogeneous m) :
    aeval D.y P = D.y D.b₀ ^ m * aeval D.t P := by
  have h := aeval_smul_of_homogeneous_3 hP (D.y D.b₀) D.t
  rw [D.pivot_smul_normalized_eq] at h
  exact h

theorem weighted_eval_homogeneous (V : D.T → F) {m : ℕ} {P : MvPolynomial ι ℤ} (hP : P.IsHomogeneous m) :
    differentiable_on_fderiv_apply D.y (D.v V) P = D.y D.b₀ ^ m * differentiable_on_fderiv_apply D.t (D.coordinate_weight V) P := by
  have h := directional_deriv_smul_of_homogeneous hP (D.y D.b₀) D.t (D.coordinate_weight V)
  rw [D.pivot_smul_normalized_eq] at h
  exact h

theorem numerator_denominator_homogeneous (hp : ∀ j k, (D.p j k).IsHomogeneous (D.e j))
    (hf : ∀ i, (D.f i).1.IsHomogeneous (D.n i) ∧ (D.f i).2.IsHomogeneous (D.n i)) (c : SmoothCoordinateFrame ι κ μ ν) :
    (D.exists_exponential_counting_parameters c).IsHomogeneous (D.finrank_adjoin_le_card_of_galois_labels c) ∧ (D.den c).IsHomogeneous (D.finrank_adjoin_le_card_of_galois_labels c) := by
  rcases c with ⟨a, b⟩ | ⟨⟨j, k⟩, b⟩ | i
  · exact ⟨isHomogeneous_X ℤ a, isHomogeneous_X ℤ b⟩
  · have h := (isHomogeneous_X ℤ b).pow (D.e j)
    rw [one_mul] at h
    exact ⟨hp j k, h⟩
  · exact hf i

theorem coordinate_bounded_of_ne_zero {g : ℕ} (hg : 1 ≤ g) (hp : ∀ j k, (D.p j k).IsHomogeneous (D.e j) ∧ Bounded_1 g (D.p j k))
    (hf : ∀ i, Bounded_1 g (D.f i).1 ∧ Bounded_1 g (D.f i).2) (c : SmoothCoordinateFrame ι κ μ ν) (hc : D.exists_exponential_counting_parameters c ≠ 0) :
    Bounded_1 g (D.exists_exponential_counting_parameters c) ∧ Bounded_1 g (D.den c) := by
  rcases c with ⟨a, b⟩ | ⟨⟨j, k⟩, b⟩ | i
  · exact ⟨degree_coeff_bound_variable a hg, degree_coeff_bound_variable b hg⟩
  · refine ⟨(hp j k).2, bounded_var_pow b ?_⟩
    have h := (hp j k).1.totalDegree hc
    rw [← h]
    exact (hp j k).2.1
  · exact hf i

theorem indexed_coordinate_ne_zero (l : D.T) : D.exists_exponential_counting_parameters l.1 ≠ 0 := fun h => l.2.1 (by rw [h, map_zero])

theorem bounded_relation_of_bounded_pair {g : ℕ} (hg : 1 ≤ g) (hp : ∀ j k, (D.p j k).IsHomogeneous (D.e j) ∧ Bounded_1 g (D.p j k))
    (hf : ∀ i, Bounded_1 g (D.f i).1 ∧ Bounded_1 g (D.f i).2) (l : D.T) : Bounded_1 (g + 1) (D.rel l) :=
  have h := D.coordinate_bounded_of_ne_zero hg hp hf l.1 (D.indexed_coordinate_ne_zero l)
  bounded_rational_shadow (bounded_bind_zero_or_variable h.1 D.φ D.substitution_eq_zero_or_variable) (bounded_bind_zero_or_variable h.2 D.φ D.substitution_eq_zero_or_variable) l

theorem aeval_tower_apply (hom : ∀ c, (D.exists_exponential_counting_parameters c).IsHomogeneous (D.finrank_adjoin_le_card_of_galois_labels c) ∧ (D.den c).IsHomogeneous (D.finrank_adjoin_le_card_of_galois_labels c)) (l : D.T) :
    aeval D.x (D.rel l) = 0 := by
  obtain ⟨hN, hD⟩ := hom l.1
  unfold rel
  rw [map_sub, map_mul, aeval_X, D.aeval_bind_coordinates, D.aeval_bind_coordinates]
  have h : D.y D.b₀ ^ D.finrank_adjoin_le_card_of_galois_labels l.1 * (D.x l * aeval D.t (D.den l.1) - aeval D.t (D.exists_exponential_counting_parameters l.1)) = 0 := by
    have hx := D.coordinate_mul_den_eq_numerator l
    rw [D.aeval_homogeneous_normalization hD, D.aeval_homogeneous_normalization hN] at hx
    linear_combination hx
  exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ D.hb₀)

theorem tangent_1 (hom : ∀ c, (D.exists_exponential_counting_parameters c).IsHomogeneous (D.finrank_adjoin_le_card_of_galois_labels c) ∧ (D.den c).IsHomogeneous (D.finrank_adjoin_le_card_of_galois_labels c)) {g : ℕ}
    (V : D.T → F) (hV : augmented_coordinate_pair_condition g D.x V) (hrel : ∀ l, Bounded_1 g (D.rel l)) (l : D.T) :
    V l = (differentiable_on_fderiv_apply D.y (D.v V) (D.exists_exponential_counting_parameters l.1) * aeval D.y (D.den l.1) -
      aeval D.y (D.exists_exponential_counting_parameters l.1) * differentiable_on_fderiv_apply D.y (D.v V) (D.den l.1)) / aeval D.y (D.den l.1) ^ 2 := by
  obtain ⟨hN, hD⟩ := hom l.1
  have h0 := hV _ (hrel l) (D.aeval_tower_apply hom l)
  unfold rel at h0
  rw [directional_deriv_sub, polynomial_directional_derivative_mul, differentiable_on_fderiv_apply_X, aeval_X, D.aeval_bind_coordinates, D.weighted_eval_bind, D.weighted_eval_bind] at h0
  have h1 : V l * aeval D.y (D.den l.1) + D.x l * differentiable_on_fderiv_apply D.y (D.v V) (D.den l.1) -
      differentiable_on_fderiv_apply D.y (D.v V) (D.exists_exponential_counting_parameters l.1) = 0 := by
    rw [D.aeval_homogeneous_normalization hD, D.weighted_eval_homogeneous V hD, D.weighted_eval_homogeneous V hN]
    linear_combination D.y D.b₀ ^ D.finrank_adjoin_le_card_of_galois_labels l.1 * h0
  rw [eq_div_iff (pow_ne_zero 2 l.2.2)]
  linear_combination aeval D.y (D.den l.1) * h1 - differentiable_on_fderiv_apply D.y (D.v V) (D.den l.1) * D.coordinate_mul_den_eq_numerator l

theorem directional_derivative_eq_zero {g : ℕ} (V : D.T → F) (hV : augmented_coordinate_pair_condition g D.x V) {r : MvPolynomial ι ℤ} {m : ℕ}
    (hr : r.IsHomogeneous m) (hb : Bounded_1 g r) (h0 : aeval D.y r = 0) : differentiable_on_fderiv_apply D.y (D.v V) r = 0 := by
  have h1 : aeval D.x (bind₁ D.φ r) = 0 := by
    rw [D.aeval_bind_coordinates]
    have h := D.aeval_homogeneous_normalization hr
    rw [h0] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ D.hb₀)
  have h2 := hV _ (bounded_bind_zero_or_variable hb D.φ D.substitution_eq_zero_or_variable) h1
  rw [D.weighted_eval_bind] at h2
  rw [D.weighted_eval_homogeneous V hr, h2, mul_zero]

end Fin

end Data_1

end w_arith.ExtensionMatrices.PolynomialHeight
