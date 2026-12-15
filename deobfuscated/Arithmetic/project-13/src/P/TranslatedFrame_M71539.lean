import P.SubmodulePreorder_M60356

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.ExactFibreBounds.Fra_100
open Ari_102 Ari_102.number_field_zeta_condition MetricCone w_arith.AllDegreesForm_1
open Ari_102.Pri_101 (RelatedMatrixImages SquareCornerBounds induced_element_map)

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : PrimeLocalAnalysis.prime_measure_space_2 p} {n : ℕ}

def local_index_admissible (ξ : local_measure_index W n) : Prop :=
  ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → characteristic_locus → ZMod (p ^ n))
      (w : Matrix σ A (witt_vector_ring p)) a b,
    siegel_uniformization_1 (fun ω α => Z α ω) → IntegralDifferentialBasis w → ξ Z w (a + b) = ξ Z w a ⊞₂ ξ Z w b

def local_residue_condition_1 (ξ : local_measure_index W n) : Prop :=
  ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → characteristic_locus → ZMod (p ^ n))
      (w : Matrix σ A (witt_vector_ring p))
    (t : ℝ≥0) a, siegel_uniformization_1 (fun ω α => Z α ω) → IntegralDifferentialBasis w → ξ Z w (t • a) = t • ξ Z w a

def local_measure_index_real_condition (ξ : local_measure_index W n) (κ : ℝ) : Prop :=
  ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] (Z : A → characteristic_locus → ZMod (p ^ n))
    (w : Matrix σ A (witt_vector_ring p)) a b, siegel_uniformization_1 (fun ω α => Z α ω) → IntegralDifferentialBasis w →
    matrix_family_bilinear_form (ξ Z w a) (ξ Z w b) = ∑ x, ∑ y, (a x : ℝ) * number_field_zeta_condition.sum_100 σ n κ x y * b y

def local_prime_condition_1 (ξ : local_measure_index W n) : Prop :=
  ∀ {A σ τ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [Fintype τ] (Z : A → characteristic_locus → ZMod (p ^ n))
    (w : Matrix σ A (witt_vector_ring p)) (i : τ ↪ σ) a, siegel_uniformization_1 (fun ω α => Z α ω) → IntegralDifferentialBasis w →
        (∀ q, q.1 ∉ Set.range i → a q = 0) →
    ξ Z w a = ξ Z (w.submatrix i id) fun q => a (i q.1, q.2)

def is_admissible_residue_matrix (ξ : local_measure_index W n) : Prop :=
  ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → characteristic_locus → ZMod (p ^ n))
      (w : Matrix σ A (witt_vector_ring p)) a,
    siegel_uniformization_1 (fun ω α => Z α ω) → IntegralDifferentialBasis w → RelatedMatrixImages (ξ Z w a)

def indexed_prime_residue_condition (ξ : local_measure_index W n) : Prop :=
  ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → characteristic_locus → ZMod (p ^ n))
      (w : Matrix σ A (witt_vector_ring p)) a
    (u : σ → witt_vector_ring p), siegel_uniformization_1 (fun ω α => Z α ω) → IntegralDifferentialBasis w → (∀ α, IsUnit (u α)) →
    ξ Z (Matrix.of fun α l => u α * w α l) a = ξ Z w a

def row_add_invariant (ξ : local_measure_index W n) : Prop :=
  ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] (Z : A → characteristic_locus → ZMod (p ^ n))
    (w : Matrix σ A (witt_vector_ring p)) a (α γ : σ) (i : ℕ) (χ : witt_vector_ring p), α ≠ γ → siegel_uniformization_1 (fun ω α => Z α ω) →
        IntegralDifferentialBasis w →
    (∀ m, norm_kronecker_eq_mul (fun j => a (α, j)) (m + i) ≤ norm_kronecker_eq_mul (fun j => a (γ, j)) m) →
    ξ Z (w.updateRow α (w α + ((p : witt_vector_ring p) ^ i * χ) • w γ)) a = ξ Z w a

def local_index_bounded (ξ : local_measure_index W n) (l : ℝ≥0) : Prop :=
  ∀ {A : Type} [Fintype A] [DecidableEq A] (Z Z' : A → characteristic_locus → ZMod (p ^ n))
      (v : Matrix Unit A (witt_vector_ring p)) (j : Fin n),
    siegel_uniformization_1 (fun ω α => Z α ω) → siegel_uniformization_1 (fun ω α => Z' α ω) → IntegralDifferentialBasis v →
    dist (ξ Z v (Pi.single ((), j) 1)) (ξ Z' v (Pi.single ((), j) 1)) ≤
      4 * (l * n) * ∑ α, √(PrimeLocalAnalysis.H fun ω => Z α ω - Z' α ω)

def witt_coordinate_row_1 {A B : Type} [DecidableEq A] [DecidableEq B] (b : B) (l : A) (c : ℕ)
    (t : PrimeLocalAnalysis.padic_matrix_set_transform p) :
    Matrix Unit (A ⊕ B) (witt_vector_ring p) :=
  Matrix.of fun _ x => if x = Sum.inr b then 1 else if x =
      Sum.inl l then (p : witt_vector_ring p) ^ c * WittVector.teichmuller p t else 0

def TranslatedFrame (ξ : local_measure_index W n) {B : Type} [Fintype B] [DecidableEq B]
    (g : Matrix B B (witt_vector_ring p)) : Prop :=
  IsUnit g.det ∧ ∀ (Z : B → characteristic_locus → ZMod (p ^ n)) {I : Type} {τ : I → Type} [∀ i, Fintype (τ i)]
      [Finite I]
    (L : ∀ i, Matrix (τ i) B (witt_vector_ring p)) (a : ∀ i, τ i × Fin n → ℝ≥0), siegel_uniformization_1 (fun ω α => Z α ω) →
        (∀ i, IntegralDifferentialBasis (L i)) →
    ∃ E : B → characteristic_locus → ZMod (p ^ n), siegel_uniformization_1 (fun ω α => E α ω) ∧ ∀ ε > 0,
      ∃ (Φ Ψ : W.M.toint_102.Hom W.M.toint_102) (hΦ : Fin_101.is_measure_preserving Φ) (hΨ : Fin_101.is_measure_preserving Ψ),
        (∀ y, induced_element_map hΦ (induced_element_map hΨ y) = y) ∧ ∀ i,
            SquareCornerBounds (induced_element_map hΦ (ξ E (L i) (a i))) (ξ Z (L i * g) (a i)) ε

end w_arith.AllDegreesForm_1.ExactFibreBounds.Fra_100

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.ExactFibreBounds.Fra_100
open Ari_102 Ari_102.number_field_zeta_condition MetricCone w_arith.AllDegreesForm_1
open Ari_102.Pri_101 (RelatedMatrixImages SquareCornerBounds induced_element_map)

def translated_frame_mul_1 : Prop := independent_sum_bound fun _ ξ _ => ∀ {B : Type} [Fintype B] [DecidableEq B],
  TranslatedFrame ξ (1 : Matrix B B (witt_vector_ring _)) ∧ ∀ g h : Matrix B B (witt_vector_ring _), TranslatedFrame ξ g → TranslatedFrame ξ h →
      TranslatedFrame ξ (g * h)

def translated_frame_of_entrywise_congruence : Prop := independent_sum_bound fun {p} _ _ {_} {n} _ ξ _ =>
    ∀ {B : Type} [Fintype B] [DecidableEq B]
  (g h : Matrix B B (witt_vector_ring p)), (∀ a b, (p : witt_vector_ring p) ^ n ∣ g a b - h a b) → TranslatedFrame ξ g → TranslatedFrame ξ h

def translated_frame_transvection_condition : Prop := independent_sum_bound fun {p} _ _ _ _ _ ξ _ =>
    ∀ {B : Type} [Fintype B] [DecidableEq B]
  (a b : B) (c : ℤ), a ≠ b → TranslatedFrame ξ (Matrix.transvection a b (c : witt_vector_ring p))

def finite_matrix_condition : Prop := independent_sum_bound fun {p} _ _ _ _ _ ξ _ =>
    ∀ {B : Type} [Fintype B] [DecidableEq B]
  (a : B) (t : (PrimeLocalAnalysis.padic_matrix_set_transform p)ˣ), TranslatedFrame ξ
      (Matrix.diagonal (Function.update 1 a (WittVector.teichmuller p (t : PrimeLocalAnalysis.padic_matrix_set_transform p))))

def residue_independence_of_det_one_frames : Prop := prime_residue_condition_4 → independent_sum_bound fun {p} _ _ _ _ _ ξ _ =>
  (∀ {B : Type} [Fintype B] [DecidableEq B] (g : Matrix B B (witt_vector_ring p)), g.det = 1 → TranslatedFrame ξ g) →
      residue_independence_condition ξ

end w_arith.AllDegreesForm_1.ExactFibreBounds.Fra_100

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.ExactFibreBounds.Fra_100
open Ari_102 Ari_102.number_field_zeta_condition MetricCone w_arith.AllDegreesForm_1
open Ari_102.Pri_101 (RelatedMatrixImages SquareCornerBounds induced_element_map)

def local_residue_of_independence : Prop := prime_measure_square_corner_bounds → independent_sum_bound fun _ ξ _ => residue_independence_condition ξ → local_index_admissible ξ ∧ local_residue_condition_1 ξ

def residue_matrix_bound_2 : Prop := prime_measure_square_corner_bounds → independent_sum_bound fun _ ξ κ => residue_independence_condition ξ → local_measure_index_real_condition ξ κ

def residue_matrix_relation : Prop := prime_measure_square_corner_bounds → independent_sum_bound fun _ ξ _ => residue_independence_condition ξ → local_prime_condition_1 ξ

def arithmetic_elimination_condition_1 : Prop := prime_measure_square_corner_bounds → independent_sum_bound fun _ ξ _ => residue_independence_condition ξ → is_admissible_residue_matrix ξ

def residue_ring_matrix_condition_1 : Prop := prime_measure_square_corner_bounds → independent_sum_bound fun {p} _ _ _ {n} ζ ξ _ => residue_independence_condition ξ →
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (M : Matrix σ σ (witt_vector_ring p)) (a : σ × Fin n → ℝ≥0),
      IsUnit M.det →
    (∀ E : σ → characteristic_locus → ZMod (p ^ n), siegel_uniformization_1 (fun ω α => E α ω) → ξ E M a = ζ E a) →
    ∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → characteristic_locus → ZMod (p ^ n)) (w : Matrix σ A (witt_vector_ring p)),
      siegel_uniformization_1 (fun ω α => Z α ω) → IntegralDifferentialBasis w → ξ Z (M * w) a = ξ Z w a

def teichmuller_diagonal_identity_1 : Prop := prime_measure_square_corner_bounds → independent_sum_bound fun {p} _ _ _ {n} ζ ξ _ => residue_independence_condition ξ →
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → characteristic_locus → ZMod (p ^ n)) a
      (t : σ → (PrimeLocalAnalysis.padic_matrix_set_transform p)ˣ),
    siegel_uniformization_1 (fun ω α => E α ω) → ξ E (Matrix.diagonal fun α =>
        WittVector.teichmuller p (t α : PrimeLocalAnalysis.padic_matrix_set_transform p)) a = ζ E a

def residue_matrix_condition_5 : Prop := prime_measure_square_corner_bounds → independent_sum_bound fun {p} _ _ _ {n} ζ ξ _ => residue_independence_condition ξ →
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → characteristic_locus → ZMod (p ^ n)) a (u : σ → witt_vector_ring p),
    siegel_uniformization_1 (fun ω α => E α ω) → (∀ α, (p : witt_vector_ring p) ∣ u α - 1) → ξ E (Matrix.diagonal u) a = ζ E a

def residue_matrix_condition_2 : Prop := prime_measure_square_corner_bounds → residue_ring_matrix_condition_1 → teichmuller_diagonal_identity_1 → residue_matrix_condition_5 →
  independent_sum_bound fun _ ξ _ => residue_independence_condition ξ → indexed_prime_residue_condition ξ

def residue_matrix_condition_7 : Prop := prime_measure_square_corner_bounds → independent_sum_bound fun {p} _ _ _ {n} ζ ξ _ => residue_independence_condition ξ →
    indexed_prime_residue_condition ξ →
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → characteristic_locus → ZMod (p ^ n)) a (α γ : σ) (i : ℕ)
      (χ : witt_vector_ring p), α ≠ γ →
    siegel_uniformization_1 (fun ω α => E α ω) → (∀ m, norm_kronecker_eq_mul (fun j => a (α, j)) (m + i) ≤ norm_kronecker_eq_mul (fun j => a (γ, j)) m) →
    ξ E ((1 : Matrix σ σ (witt_vector_ring p)).updateRow α (Pi.single α (1 : witt_vector_ring p) + ((p : witt_vector_ring p) ^ i * χ) •
        (Pi.single γ (1 : witt_vector_ring p) : σ → witt_vector_ring p))) a = ζ E a

def row_add_invariance_criterion : Prop := prime_measure_square_corner_bounds → residue_ring_matrix_condition_1 → residue_matrix_condition_7 → independent_sum_bound fun _ ξ _ =>
    residue_independence_condition ξ → indexed_prime_residue_condition ξ →
  row_add_invariant ξ

end w_arith.AllDegreesForm_1.ExactFibreBounds.Fra_100

end

end

noncomputable section
namespace w_arith.AllDegreesForm_1.ExactFibreBounds.Fra_100
open w_arith.AllDegreesForm_1

theorem prime_residue_of_matrix_bounds (mul : translated_frame_mul_1) (congr : translated_frame_of_entrywise_congruence) (valuation_bound_weighted_family : translated_frame_transvection_condition)
    (sc : finite_matrix_condition)
    (fin : residue_independence_of_det_one_frames) : prime_congruence_condition_2 := by
  intro differential_membership_iff frame p _ _ W n ζ ξ κ hn hp ex rule
  refine fin frame p W n ζ ξ κ hn hp ex rule ?_
  intro B _ _ g hg
  have hm := mul p W n ζ ξ κ hn hp ex rule (B := B)
  exact (differential_membership_iff p n B (fun g => TranslatedFrame ξ g) (fun a b c hab => valuation_bound_weighted_family p W n ζ ξ κ hn hp ex rule a b c hab)
    (fun a t => sc p W n ζ ξ κ hn hp ex rule a t) hm.1 hm.2
    (fun g h hgh hg => congr p W n ζ ξ κ hn hp ex rule g h hgh hg)).2 g hg

theorem modular_compatibility_of_matrix (h_arg_1706 : local_residue_of_independence) (gram : residue_matrix_bound_2) (sub : residue_matrix_relation) (normal : arithmetic_elimination_condition_1)
    (h_arg_9615 : residue_ring_matrix_condition_1)
    (witt_weight_bound_teichmuller : teichmuller_diagonal_identity_1) (one : residue_matrix_condition_5) (unit : residue_matrix_condition_2) (h_arg_8899 : residue_matrix_condition_7)
    (finite_polynomial_system_estimate : row_add_invariance_criterion) :
    modular_compatibility := by
  intro lim p _ _ W n ζ ξ κ hn hp ex rule tr
  have u : indexed_prime_residue_condition ξ := unit lim h_arg_9615 witt_weight_bound_teichmuller one p W n ζ ξ κ hn hp ex rule tr
  have as : local_index_admissible ξ ∧ local_residue_condition_1 ξ := h_arg_1706 lim p W n ζ ξ κ hn hp ex rule tr
  exact ⟨rule.base, rule.pull, rule.modular_action_equivariance, as.1, as.2, gram lim p W n ζ ξ κ hn hp ex rule tr,
    sub lim p W n ζ ξ κ hn hp ex rule tr, normal lim p W n ζ ξ κ hn hp ex rule tr, u,
    finite_polynomial_system_estimate lim h_arg_9615 h_arg_8899 p W n ζ ξ κ hn hp ex rule tr u⟩

end w_arith.AllDegreesForm_1.ExactFibreBounds.Fra_100

end

section

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.ExactFibreBounds.Fra_100
open Ari_102 Ari_102.number_field_zeta_condition MetricCone w_arith.AllDegreesForm_1
open Ari_102.Pri_101 (RelatedMatrixImages SquareCornerBounds induced_element_map)

namespace translated_frame_mul_1

variable {p : ℕ} [Fact p.Prime] {W : PrimeLocalAnalysis.prime_measure_space_2 p} {n : ℕ}

theorem lifted_basis_mul_unit_det {σ B : Type} [Fintype B] [DecidableEq B] {L : Matrix σ B (witt_vector_ring p)}
    {g : Matrix B B (witt_vector_ring p)}
    (hL : IntegralDifferentialBasis L) (hg : IsUnit g.det) : IntegralDifferentialBasis (L * g) := by
  set r : witt_vector_ring p →+* PrimeLocalAnalysis.padic_matrix_set_transform p := WittVector.constantCoeff with hr
  have hu : IsUnit (g.map r) := by
    rw [Matrix.isUnit_iff_isUnit_det]
    simpa [RingHom.map_det] using hg.map r
  have hinj : LinearMap.ker (Matrix.vecMulLinear (g.map r)) = ⊥ :=
    LinearMap.ker_eq_bot.2 (Matrix.vecMul_injective_of_isUnit hu)
  have key := hL.map' _ hinj
  unfold IntegralDifferentialBasis
  convert key using 1
  ext α l
  simp only [Matrix.mul_apply, Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct,
      Function.comp_apply, Matrix.map_apply]
  simp only [hr, ← WittVector.constantCoeff_apply, map_sum, map_mul]

theorem measure_projection_identity (x : W.M.F) : induced_element_map (Fin_101.is_measure_preserving.analytic_at_matrix_of W.M) x = x := Mri_100.ext (funext fun _ => rfl)

theorem induced_map_comp {φ ψ : W.M.toint_102.Hom W.M.toint_102} (hφ : Fin_101.is_measure_preserving φ) (hψ : Fin_101.is_measure_preserving ψ)
    (x : W.M.F) :
    induced_element_map (hφ.comp hψ) x = induced_element_map hψ (induced_element_map hφ x) := Mri_100.ext (funext fun _ => rfl)

theorem square_corner_bounds_self (x : W.M.F) {c : ℝ} (hc : 0 ≤ c) : SquareCornerBounds x x c :=
  ⟨fun _ => x.anti (sub_le_self _ hc), fun _ => x.anti (sub_le_self _ hc)⟩

theorem valuation_sub_mul_lt_of_close {x y z : W.M.F} {c c' : ℝ} (h : SquareCornerBounds x y c) (h' : SquareCornerBounds y z c') :
    SquareCornerBounds x z (c + c') :=
  ⟨fun a => (h.1 a).trans ((h'.1 (a - c)).trans_eq (congrArg z.step (by ring))),
    fun a => (h'.2 a).trans ((h.2 (a - c')).trans_eq (congrArg x.step (by ring)))⟩

theorem translated_frame_one (ξ : local_measure_index W n) {B : Type} [Fintype B] [DecidableEq B] :
    TranslatedFrame ξ (1 : Matrix B B (witt_vector_ring p)) := by
  refine ⟨by simp, fun Z I τ _ _ L a int_109 _ => ⟨Z, int_109, fun ε hε => ?_⟩⟩
  refine ⟨int_102.Hom.analytic_at_matrix_of _, int_102.Hom.analytic_at_matrix_of _, Fin_101.is_measure_preserving.analytic_at_matrix_of W.M, Fin_101.is_measure_preserving.analytic_at_matrix_of W.M,
      fun y => by rw [measure_projection_identity, measure_projection_identity],
    fun i => ?_⟩
  rw [measure_projection_identity, Matrix.mul_one]
  exact square_corner_bounds_self _ hε.le

theorem translated_frame_mul (ξ : local_measure_index W n) {B : Type} [Fintype B] [DecidableEq B]
    {g h : Matrix B B (witt_vector_ring p)}
    (hg : TranslatedFrame ξ g) (hh : TranslatedFrame ξ h) : TranslatedFrame ξ (g * h) := by
  refine ⟨by rw [Matrix.det_mul]; exact hg.1.mul hh.1, fun Z I τ _ _ L a int_109 hL => ?_⟩
  obtain ⟨h_loc_18442, h_loc_13119, arithmetic_lie_lift⟩ := hh.2 Z (fun i => L i * g) a int_109 (fun i => lifted_basis_mul_unit_det (hL i) hg.1)
  obtain ⟨period_growth_condition_1, h_le_943, polynomial_family_relation_of_det_bound⟩ := hg.2 h_loc_18442 L a h_loc_13119 hL
  refine ⟨period_growth_condition_1, h_le_943, fun ε hε => ?_⟩
  obtain ⟨h_arg_368, h_arg_11143, h_loc_8411, h_arg_1562, h_arg_7801, h_arg_11337⟩ := arithmetic_lie_lift (ε / 2) (half_pos hε)
  obtain ⟨h_arg_2156, h_loc_9646, h_le_4314, h_arg_11744, h_arg_4733, h_arg_9704⟩ := polynomial_family_relation_of_det_bound (ε / 2) (half_pos hε)
  refine ⟨h_arg_368.comp h_arg_2156, h_loc_9646.comp h_arg_11143, h_le_4314.comp h_loc_8411, h_arg_1562.comp h_arg_11744, fun y => ?_, fun i => ?_⟩
  · rw [induced_map_comp h_arg_1562 h_arg_11744, induced_map_comp h_le_4314 h_loc_8411, h_arg_4733, h_arg_7801]
  · have step := valuation_sub_mul_lt_of_close ((Pri_101.square_corner_bounds_map_iff h_loc_8411).2 (h_arg_9704 i)) (h_arg_11337 i)
    rw [add_halves, ← induced_map_comp h_le_4314 h_loc_8411, Matrix.mul_assoc] at step
    exact step

end translated_frame_mul_1

theorem translated_frame_mul_holds : translated_frame_mul_1 := by
  intro p _ _ W n ζ ξ κ _ _ _ _ B _ _
  exact ⟨translated_frame_mul_1.translated_frame_one ξ, fun _ _ hg hh => translated_frame_mul_1.translated_frame_mul ξ hg hh⟩

end w_arith.AllDegreesForm_1.ExactFibreBounds.Fra_100

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.ExactFibreBounds.Fra_100
open Ari_102 Ari_102.number_field_zeta_condition MetricCone w_arith.AllDegreesForm_1
open Ari_102.Pri_101 (RelatedMatrixImages SquareCornerBounds induced_element_map)

namespace translated_frame_of_entrywise_congruence

variable {p : ℕ} [Fact p.Prime]

theorem constant_coeff_eq_of_prime_power_dvd {n : ℕ} (hn : 0 < n) {x y : witt_vector_ring p}
    (hxy : (p : witt_vector_ring p) ^ n ∣ x - y) :
    WittVector.constantCoeff x = WittVector.constantCoeff y := by
  obtain ⟨c, hc⟩ := hxy
  have hp : WittVector.constantCoeff (p : witt_vector_ring p) = 0 := by
    rw [map_natCast]; exact CharP.cast_eq_zero _ p
  have h := congrArg (WittVector.constantCoeff (p := p) (R := PrimeLocalAnalysis.padic_matrix_set_transform p)) hc
  rw [map_sub, map_mul, map_pow, hp, zero_pow hn.ne', zero_mul] at h
  exact sub_eq_zero.mp h

theorem matrix_constant_coeff_eq_of_congruent {B : Type} {n : ℕ} (hn : 0 < n) {g h : Matrix B B (witt_vector_ring p)}
    (hgh : ∀ a b, (p : witt_vector_ring p) ^ n ∣ g a b - h a b) :
    g.map WittVector.constantCoeff = h.map WittVector.constantCoeff :=
  Matrix.ext fun a b => constant_coeff_eq_of_prime_power_dvd hn (hgh a b)

theorem constant_coeff_of_vanishing_coordinates {B : Type} [Fintype B] [DecidableEq B] (g : Matrix B B (witt_vector_ring p)) :
    WittVector.constantCoeff g.det = (g.map WittVector.constantCoeff).det := by
  rw [RingHom.map_det]; rfl

theorem lifted_basis_mul_unit_det {B σ : Type} [Fintype B] [DecidableEq B] {L : Matrix σ B (witt_vector_ring p)}
    {g : Matrix B B (witt_vector_ring p)}
    (hL : IntegralDifferentialBasis L) (hg : IsUnit g.det) : IntegralDifferentialBasis (L * g) := by
  set g' := g.map (WittVector.constantCoeff (p := p) (R := PrimeLocalAnalysis.padic_matrix_set_transform p))
  have hg' : IsUnit g' := by
    rw [Matrix.isUnit_iff_isUnit_det, ← constant_coeff_of_vanishing_coordinates]; exact hg.map _
  have hrows : (fun α l => ((L * g) α l).coeff 0) =
      fun α => Matrix.vecMulLinear g' (fun l => (L α l).coeff 0) := by
    funext α l
    simp only [Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct, Matrix.mul_apply, g',
        Matrix.map_apply,
      ← WittVector.constantCoeff_apply, map_sum, map_mul]
  unfold IntegralDifferentialBasis
  rw [hrows]
  refine LinearIndependent.map' hL _ (LinearMap.ker_eq_bot.mpr ?_)
  exact Matrix.vecMul_injective_iff_isUnit.mpr hg'

theorem prime_power_dvd_left_mul_sub {B σ : Type} [Fintype B] {n : ℕ} (L : Matrix σ B (witt_vector_ring p))
    {g h : Matrix B B (witt_vector_ring p)}
    (hgh : ∀ a b, (p : witt_vector_ring p) ^ n ∣ g a b - h a b) (α : σ) (l : B) :
    (p : witt_vector_ring p) ^ n ∣ (L * g) α l - (L * h) α l := by
  rw [Matrix.mul_apply, Matrix.mul_apply, ← Finset.sum_sub_distrib]
  exact Finset.dvd_sum fun k _ => by rw [← mul_sub]; exact dvd_mul_of_dvd_right (hgh k l) _

end translated_frame_of_entrywise_congruence

open translated_frame_of_entrywise_congruence in
theorem finite_matrix_condition_valid : translated_frame_of_entrywise_congruence := by
  intro p _ _ W n ζ ξ κ hn _ _ hξ B _ _ g h hgh hg
  obtain ⟨dif_105, homogeneous_component_mem_move⟩ := hg
  refine ⟨?_, fun Z I τ _ _ L a int_109 hL => ?_⟩
  · refine WittVector.isUnit_of_coeff_zero_ne_zero _ ?_
    rw [← WittVector.constantCoeff_apply, constant_coeff_of_vanishing_coordinates, ← matrix_constant_coeff_eq_of_congruent hn hgh,
        ← constant_coeff_of_vanishing_coordinates]
    exact (dif_105.map WittVector.constantCoeff).ne_zero
  · obtain ⟨E, hE, h_loc_19040⟩ := homogeneous_component_mem_move Z L a int_109 hL
    refine ⟨E, hE, fun ε hε => ?_⟩
    obtain ⟨Φ, Ψ, hΦ, hΨ, hinv, h_mem_1423⟩ := h_loc_19040 ε hε
    refine ⟨Φ, Ψ, hΦ, hΨ, hinv, fun i => ?_⟩
    have hc := hξ.congr Z (L i * g) (L i * h) (a i) int_109 (lifted_basis_mul_unit_det (hL i) dif_105)
        (prime_power_dvd_left_mul_sub (L i) hgh)
    have hi : SquareCornerBounds (induced_element_map hΦ (ξ E (L i) (a i))) (ξ Z (L i * g) (a i)) ε := h_mem_1423 i
    rw [hc] at hi
    exact hi

end w_arith.AllDegreesForm_1.ExactFibreBounds.Fra_100

end

end

section

open scoped BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.ExactFibreBounds.Fra_100
open Ari_102 Ari_102.PrimeLocalAnalysis w_arith.AllDegreesForm_1

private theorem map_int_transvection {B R : Type} [Fintype B] [DecidableEq B] [CommRing R]
    (a b : B) (c : ℤ) :
    (Matrix.transvection a b c).map (Int.cast : ℤ → R) = Matrix.transvection a b (c : R) := by
  ext i j
  simp only [Matrix.transvection, Matrix.map_apply, Matrix.add_apply, Matrix.one_apply,
      Matrix.single_apply]
  split_ifs <;> simp

private def coordinate_shear_equiv {B R : Type} [Fintype B] [DecidableEq B] [CommRing R] {a b : B}
    (hab : a ≠ b) (c : R) :
    (B → R) ≃ (B → R) where
  toFun v := (Matrix.transvection a b c).mulVec v
  invFun v := (Matrix.transvection a b (-c)).mulVec v
  left_inv v := by
    dsimp only
    rw [Matrix.mulVec_mulVec, Matrix.transvection_mul_transvection_same a b hab, neg_add_cancel,
      Matrix.transvection_zero, Matrix.one_mulVec]
  right_inv v := by
    dsimp only
    rw [Matrix.mulVec_mulVec, Matrix.transvection_mul_transvection_same a b hab, add_neg_cancel,
      Matrix.transvection_zero, Matrix.one_mulVec]

theorem modular_matrix_estimate : translated_frame_transvection_condition := by
  intro p _ _ W n ζ ξ κ _ _ _ hξ B _ _ a b c hab
  refine ⟨by rw [Matrix.det_transvection_of_ne a b hab]; exact isUnit_one, ?_⟩
  intro Z I τ _ _ L x int_109 hL
  have hE : siegel_uniformization_1 (fun ω α => ∑ β, ((Matrix.transvection a b c : Matrix B B ℤ) α β : ZMod (p ^ n)) *
      Z β ω) := by
    have key : (fun ω α => ∑ β, ((Matrix.transvection a b c : Matrix B B ℤ) α β : ZMod (p ^ n)) *
        Z β ω) =
        fun ω => coordinate_shear_equiv hab (c : ZMod (p ^ n)) fun α => Z α ω := by
      funext ω α
      show _ = (Matrix.transvection a b (c : ZMod (p ^ n))).mulVec _ α
      rw [← map_int_transvection]
      rfl
    rw [key]
    exact FiniteMeasureModels.siegel_uniformization_comp_equiv int_109 _
  have local_valuation_transfer_of_variable_family : ∀ y, Pri_101.induced_element_map (Fin_101.is_measure_preserving.analytic_at_matrix_of W.M) y = y := fun y => rfl
  refine ⟨_, hE, fun ε hε => ⟨int_102.Hom.analytic_at_matrix_of _, int_102.Hom.analytic_at_matrix_of _, Fin_101.is_measure_preserving.analytic_at_matrix_of _, Fin_101.is_measure_preserving.analytic_at_matrix_of _,
    fun y => by rw [local_valuation_transfer_of_variable_family, local_valuation_transfer_of_variable_family], fun i => ?_⟩⟩
  have hp := hξ.pull Z _ (L i) (x i) int_109 hE (hL i)
  rw [map_int_transvection] at hp
  rw [local_valuation_transfer_of_variable_family]
  convert Pri_101.SquareCornerBounds.exists_root_reflection_matrix (ξ Z (L i * Matrix.transvection a b (c : witt_vector_ring p)) (x i)) hε.le using 2

end w_arith.AllDegreesForm_1.ExactFibreBounds.Fra_100

end

end
