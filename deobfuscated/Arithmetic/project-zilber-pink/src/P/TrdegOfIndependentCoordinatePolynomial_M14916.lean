import P.InvariantSiegelFamily_M20259
set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.galois_equivariant_correspondence_growth
open Matrix Complex Filter Topology Metric SiegelGeometry SiegelGeometry.weighted_degree_sequence_condition
open SiegelGeometry.holds_for_admissible_forms (coordinate_linear_map_2 invariant_forms_submodule sym scalar_tower_polynomial_comparison weight_submonoid act_on_analytic_coordinates lift_paired_indices integral_matrix_over_ring period_relation_action EquivariantFiltrationFamily conjugate_point_condition exists_rational_matrix_polynomials InvariantPrincipalOpenData matrix_point_compatibility)
open MvPolynomial (eval)

def weighted_norm_bound {ι E : Type} [Norm E] (B : ι → ℝ) (f : ι → E) : Prop := ∃ c : ℕ, ∀ i, ‖f i‖ ≤ B i ^ c
def theta_conjugation_relation {ι m n E : Type} [Norm E] (B : ι → ℝ) (F : ι → Matrix m n E) : Prop := ∀ p q, weighted_norm_bound B fun i => F i p q
section
variable {ι E E' m n l k : Type} {B : ι → ℝ} [NormedRing E] [NormedRing E'] {f f' : ι → E}
theorem weighted_norm_bound.hei_100 {f' : ι → E'} (h : weighted_norm_bound B f) (e : ∀ i, ‖f' i‖ ≤ ‖f i‖) : weighted_norm_bound B f' :=
  let ⟨c, h⟩ := h; ⟨c, fun i => (e i).trans (h i)⟩
theorem weighted_norm_bound.self (h : ∀ i, ‖f i‖ ≤ B i) : weighted_norm_bound B f := ⟨1, fun i => by simpa using h i⟩
theorem weighted_norm_bound.mul (h : weighted_norm_bound B f) (h' : weighted_norm_bound B f') : weighted_norm_bound B fun i => f i * f' i :=
  let ⟨c, h⟩ := h; let ⟨c', h'⟩ := h'
  ⟨c + c', fun i => (norm_mul_le _ _).trans (by
    rw [pow_add]; exact mul_le_mul (h i) (h' i) (norm_nonneg _) ((norm_nonneg _).trans (h i)))⟩
theorem theta_conjugation_relation.congr {F F' : ι → Matrix m n E} (h : theta_conjugation_relation B F) (e : ∀ i, F' i = F i) : theta_conjugation_relation B F' := by rwa [funext e]
theorem theta_conjugation_relation.exi_106 {F : ι → Matrix m n E} (h : theta_conjugation_relation B F) : theta_conjugation_relation B fun i => -F i := fun p q =>
  (h p q).hei_100 fun _ => (norm_neg _).le
theorem theta_conjugation_relation.trdeg_of_independent_coordinate_polynomials {F : ι → Matrix m n E} (h : theta_conjugation_relation B F) : theta_conjugation_relation B fun i => (F i)ᵀ := fun p q => h q p
theorem theta_conjugation_relation.sub' {F : ι → Matrix m n E} (h : theta_conjugation_relation B F) (a : l → m) (b : k → n) : theta_conjugation_relation B fun i => (F i).submatrix a b :=
  fun _ _ => h _ _
theorem theta_conjugation_relation.map {F : ι → Matrix m n E} (h : theta_conjugation_relation B F) {φ : E → E'} (e : ∀ x, ‖φ x‖ ≤ ‖x‖) : theta_conjugation_relation B fun i => (F i).map φ :=
  fun p q => (h p q).hei_100 fun _ => e _
theorem theta_conjugation_relation.auxiliary_polynomial_bounds_pow {F₁ : ι → Matrix m n E} {F₂ : ι → Matrix m k E} {F₃ : ι → Matrix l n E} {F₄ : ι → Matrix l k E}
    (h₁ : theta_conjugation_relation B F₁) (h₂ : theta_conjugation_relation B F₂) (h₃ : theta_conjugation_relation B F₃) (h₄ : theta_conjugation_relation B F₄) : theta_conjugation_relation B fun i => fromBlocks (F₁ i) (F₂ i) (F₃ i) (F₄ i) := by
  rintro (p | p) (q | q)
  exacts [h₁ p q, h₂ p q, h₃ p q, h₄ p q]
theorem theta_conjugation_relation.exists_independent_test_columns {F₁ : ι → Matrix m n E} {F₂ : ι → Matrix m k E} (h₁ : theta_conjugation_relation B F₁) (h₂ : theta_conjugation_relation B F₂) :
    theta_conjugation_relation B fun i => fromCols (F₁ i) (F₂ i) := by
  rintro p (q | q)
  exacts [h₁ p q, h₂ p q]
variable (hB : ∀ i, 2 ≤ B i)
include hB
theorem weighted_norm_bound.const (x : E) : weighted_norm_bound B fun _ => x :=
  let ⟨c, h⟩ := pow_unbounded_of_one_lt ‖x‖ (one_lt_two (α := ℝ))
  ⟨c, fun i => h.le.trans (pow_le_pow_left₀ zero_le_two (hB i) c)⟩
theorem weighted_norm_bound.add (h : weighted_norm_bound B f) (h' : weighted_norm_bound B f') : weighted_norm_bound B fun i => f i + f' i := by
  obtain ⟨c, h⟩ := h
  obtain ⟨c', h'⟩ := h'
  refine ⟨c + c' + 1, fun i => (norm_add_le _ _).trans ?_⟩
  have evr_100 : 1 ≤ B i := one_le_two.trans (hB i)
  have a1 := (h i).trans (pow_le_pow_right₀ evr_100 (Nat.le_add_right c c'))
  have a2 := (h' i).trans (pow_le_pow_right₀ evr_100 (Nat.le_add_left c' c))
  rw [pow_succ]
  nlinarith [hB i, (norm_nonneg _).trans a1]
theorem weighted_norm_bound.pow (h : weighted_norm_bound B f) (c : ℕ) : weighted_norm_bound B fun i => f i ^ c := by
  induction c with
  | zero => simpa using weighted_norm_bound.const hB (1 : E)
  | succ c ih => simpa only [pow_succ] using ih.mul h
theorem weighted_norm_bound.pol_100 (s : Finset m) {F : m → ι → E} (h : ∀ a, weighted_norm_bound B (F a)) : weighted_norm_bound B fun i => ∑ a ∈ s, F a i := by
  induction s using Finset.cons_induction with
  | empty => simpa using weighted_norm_bound.const hB (0 : E)
  | cons a s ha ih => simpa only [Finset.sum_cons] using weighted_norm_bound.add hB (h a) ih
theorem theta_conjugation_relation.const (A : Matrix m n E) : theta_conjugation_relation B fun _ => A := fun _ _ => weighted_norm_bound.const hB _
theorem theta_conjugation_relation.add {F F' : ι → Matrix m n E} (h : theta_conjugation_relation B F) (h' : theta_conjugation_relation B F') : theta_conjugation_relation B fun i => F i + F' i := fun p q =>
  weighted_norm_bound.add hB (h p q) (h' p q)
theorem theta_conjugation_relation.fg_adjoin_and_is_transcendence_basis {F F' : ι → Matrix m n E} (h : theta_conjugation_relation B F) (h' : theta_conjugation_relation B F') : theta_conjugation_relation B fun i => F i - F' i :=
  (theta_conjugation_relation.add hB h h'.exi_106).congr fun _ => sub_eq_add_neg _ _
theorem theta_conjugation_relation.smul (x : E) {F : ι → Matrix m n E} (h : theta_conjugation_relation B F) : theta_conjugation_relation B fun i => x • F i := fun p q =>
  (weighted_norm_bound.const hB x).mul (h p q)
theorem theta_conjugation_relation.mul [Fintype n] {F : ι → Matrix m n E} {F' : ι → Matrix n k E} (h : theta_conjugation_relation B F) (h' : theta_conjugation_relation B F') :
    theta_conjugation_relation B fun i => F i * F' i := fun p q =>
  weighted_norm_bound.pol_100 hB Finset.univ (F := fun a i => F i p a * F' i a q) fun a => (h p a).mul (h' a q)
theorem theta_conjugation_relation.norm_sq_mul_pow_le_sum_of_squares [Fintype m] [Fintype n] {F : ι → Matrix m n E} (h : theta_conjugation_relation B F) : ∃ c : ℕ, ∀ i, has_normalized_inverse_data (B i ^ c) (F i) := by
  choose c hc using h
  exact ⟨∑ x : m × n, c x.1 x.2, fun i p q => (hc p q i).trans (pow_le_pow_right₀ (one_le_two.trans (hB i))
    (Finset.single_le_sum (f := fun x : m × n => c x.1 x.2) (fun _ _ => Nat.zero_le _) (Finset.mem_univ (p, q))))⟩
end

theorem exists_bounded_inverse_1 {n : Type} [Fintype n] [DecidableEq n] {Q : Matrix n n ℝ} (hQ : Q.PosDef) {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ x a, x a ^ 2 ≤ K * (x ⬝ᵥ Q *ᵥ x)) : has_normalized_inverse_data K Q⁻¹ := by
  intro a j
  have e : (fun a => Q⁻¹ a j) ⬝ᵥ Q *ᵥ (fun a => Q⁻¹ a j) = Q⁻¹ j j := by
    have : (Q *ᵥ fun a => Q⁻¹ a j) = Pi.single j 1 := by
      funext b
      have := congrFun (congrFun (mul_nonsing_inv Q ((isUnit_iff_isUnit_det _).1 hQ.isUnit)) b) j
      rw [Pi.single_apply, ← one_apply, ← this]; rfl
    rw [this, dotProduct_single, mul_one]
  have h1 := h (fun a => Q⁻¹ a j) a
  have h2 := h (fun a => Q⁻¹ a j) j
  rw [e] at h1 h2
  have h3 : Q⁻¹ j j ≤ K := by
    by_contra hc
    push Not at hc
    nlinarith
  exact abs_le_of_sq_le_sq (by nlinarith) hK

theorem gram_form_of_unit_bounds {n : Type} [Fintype n] {Q : Matrix n n ℝ} {M t : ℝ} (hQ : has_normalized_inverse_data M Q) {x : n → ℝ} (h : ∀ a, x a ^ 2 ≤ t) :
    x ⬝ᵥ Q *ᵥ x ≤ Fintype.card n * (Fintype.card n * (M * t)) := by
  rw [← nsmul_eq_mul, ← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun a _ => ?_
  rw [mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_le_card_nsmul _ _ _ fun b _ => ?_
  have h1 : |x a * x b| ≤ t := abs_le.2 ⟨by nlinarith [h a, h b, sq_nonneg (x a + x b)],
    by nlinarith [h a, h b, sq_nonneg (x a - x b)]⟩
  calc x a * (Q a b * x b) = Q a b * (x a * x b) := by ring
    _ ≤ |Q a b| * |x a * x b| := by rw [← abs_mul]; exact le_abs_self _
    _ ≤ M * t := mul_le_mul (hQ a b) h1 (abs_nonneg _) ((norm_nonneg _).trans (hQ a b))
end is_admissible_matrix.galois_equivariant_correspondence_growth
