import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Int.Star
import Mathlib.Topology.Separation.CompletelyRegular
import P.ComplexPhaseAdd_M71555

section

section
open ExplicitBounds_1.torsion_conjecture
open Module Matrix
noncomputable section
namespace ExplicitBounds_1.ArithmeticLinearAlgebra.operator_compatibility

variable {n : Type} [Fintype n] [DecidableEq n] {k : Type} [Field k] {g r : ℕ}

structure QuarticThetaRelations (E : ℚ → k) (θ : matrix_parameter_space n → k) : Prop where
  affine_map_intertwines : EvenMatrixThetaRelations 2 E θ
  exists_shift_norm_prod_ge : ∀ a : Fin 4 → matrix_parameter_space n, 2 ^ Fintype.card n * ∏ i, θ (a i - (2 : ℚ)⁻¹ • ∑ j, a j) =
    ∑ b : paired_residue_indices n 2, E (matrix_parameter_pairing (matrix_parameter_of_residues b) (∑ j, a j)) * ∏ i,
      θ (a i + matrix_parameter_of_residues b)

def matrix_parameter_condition (a : matrix_parameter_space n) : Prop := ∃ j : ℕ, 2 ^ j • a ∈ prime_matrix_lattice n

def quartic_theta_relations (θ : matrix_parameter_space n → k) : Prop :=
  ∀ a, matrix_parameter_condition a → ∃ b, 2 • b ∈ prime_matrix_lattice n ∧ θ (a + b) ≠ 0

def paired_residue_criterion (P : paired_residue_indices n r → Prop) : Prop :=
  ∀ b : paired_residue_indices n r, ∃ b', 4 • (matrix_parameter_of_residues b' - matrix_parameter_of_residues b) ∈ prime_matrix_lattice n ∧
  P b'

def paired_residue_condition {R : Type} [CommRing R] (e : R →+* ℂ) (y : paired_residue_indices n r → R) : Prop :=
  ∃ (c : ℂ) (Ω : Matrix n n ℂ), c ≠ 0 ∧ is_period_matrix Ω ∧ ∀ b,
    theta_value_1 Ω (geometric_differential (matrix_parameter_of_residues b)) = c * e (y b)

def padic_residue_pair_condition {p : ℕ} [Fact p.Prime] (ε : rational_alg_closure →+* PadicAlgCl p) (y : paired_residue_indices n r →
    rational_alg_closure) : Prop :=
  paired_residue_criterion fun b => y b ≠ 0 ∧ ∀ b', ‖ε (y b')‖ ≤ ‖ε (y b)‖

section
variable {l : ℕ} (m : Fin l → paired_residue_indices (Fin g) r) (f : Fin l → Fin g → ℤ)

def integer_matrix_entry_1 (i i' : Fin g) : ℤ := ∑ j, (r * f j i + (m j).1 i) * (r * f j i' + (m j).1 i')

def root_of_unity_matrix_sum (ζ : k) (M : Fin g → Fin g → ℤ) : k :=
  ∑ f ∈ Fintype.piFinset fun _ : Fin l => Fintype.piFinset fun _ : Fin g =>
    Finset.Icc (-∑ i, M i i) (∑ i, M i i) with integer_matrix_entry_1 m f = M,
      ζ ^ ∑ j, ∑ i, ((m j).1 i + 2 * r * f j i) * (m j).2 i

end

def paired_residue_relation (ζ : k) (D : ℕ) (N : ℕ∞) (y : paired_residue_indices (Fin g) r → k) : Prop :=
  ∀ l ≤ D, ∀ x : (Fin l → paired_residue_indices (Fin g) r) → k,
    (∀ M, ((∑ i, M i i).toNat : ℕ∞) ≤ N → ∑ m, x m * root_of_unity_matrix_sum m ζ M = 0) → ∑ m, x m * ∏ j,
      y (m j) = 0

def ideal_basis_index_equiv (g r : ℕ) : paired_residue_indices (Fin g) r ≃ Fin (r ^ g * r ^ g) :=
  (finFunctionFinEquiv.prodCongr finFunctionFinEquiv).trans finProdFinEquiv

end ExplicitBounds_1.ArithmeticLinearAlgebra.operator_compatibility

end

end

section
open Module Matrix
noncomputable section
namespace ExplicitBounds_1.ArithmeticLinearAlgebra.operator_compatibility

variable {n : Type} [Fintype n] [DecidableEq n] {k : Type} [Field k] {g r : ℕ} {E : ℚ → k}
  {θ θ' : matrix_parameter_space n → k} {a a' b b' : matrix_parameter_space n}

theorem theta_translate_eq_phase_mul (E : ℚ →
    k) {β : matrix_parameter_space n} (h : 4 • β ∈ prime_matrix_lattice n) : ∃ (i : paired_residue_indices n 4) (t : ℚ),
    ∀ θ, EvenMatrixThetaRelations 2 E θ → ∀ A, matrix_parameter_pairing_1 E θ A β = E t * matrix_parameter_pairing_1 E θ A
      (matrix_parameter_of_residues i) := by
  obtain ⟨z, hz⟩ := mem_matrix_lattice_iff_2.1 h
  obtain ⟨i, hl, -⟩ := exists_lattice_residue_representative four_ne_zero hz
  obtain ⟨l, rfl⟩ : ∃ l, β = matrix_parameter_of_residues i + l := ⟨β - matrix_parameter_of_residues i, by abel⟩
  rw [add_sub_cancel_left] at hl
  refine ⟨i, l.1 ⬝ᵥ l.2 + matrix_parameter_pairing (matrix_parameter_of_residues i) l, fun θ h A => ?_⟩
  rw [matrix_parameter_pairing_1, matrix_parameter_pairing_1, ← add_assoc, h.eve_101 _ l hl, ← mul_assoc, ← mul_assoc, ← h.add,
    ← h.add]
  simp only [matrix_pairing_eq_sum, map_add, LinearMap.add_apply, matrix_pairing_skew l A]
  congr 2
  ring

theorem four_smul_mem_of_two_smul {β : matrix_parameter_space n} (h : 2 • β ∈ prime_matrix_lattice n) :
    4 • β ∈ prime_matrix_lattice n := sq_smul_mem_lattice h

end ExplicitBounds_1.ArithmeticLinearAlgebra.operator_compatibility

end

end

section
open Matrix Polynomial
noncomputable section
namespace ExplicitBounds_1.ArithmeticLinearAlgebra.operator_compatibility

variable {n : Type} [Fintype n] [DecidableEq n] {k : Type} [Field k] {E : ℚ → k} {θ : matrix_parameter_space n →
    k}
  {u u' φ : AddMonoid.End (matrix_parameter_space n ⧸ prime_matrix_lattice n)} {m m' q : ℕ}
variable (h : QuarticThetaRelations E θ) (t : (2 : k) ≠ 0) (s : matrix_parameter_function_condition 2 θ)
include h
include s

theorem exists_residue_matrix_weight_ne_zero (a : matrix_parameter_space n) : ∃ i, residue_matrix_weight 4 E θ a i ≠ 0 := by
  obtain ⟨b, m, o⟩ := s (4 • a)
  obtain ⟨i, w, e⟩ := theta_translate_eq_phase_mul E (four_smul_mem_of_two_smul m)
  exact ⟨i, right_ne_zero_of_mul ((e θ h.affine_map_intertwines (4 • a)).symm.trans_ne
    (mul_ne_zero (rational_character_ne_zero h.affine_map_intertwines _) o))⟩

end ExplicitBounds_1.ArithmeticLinearAlgebra.operator_compatibility

end

end

section
open Module Matrix
noncomputable section
namespace ExplicitBounds_1.ArithmeticLinearAlgebra.operator_compatibility

variable {n : Type} [Fintype n] [DecidableEq n] {k : Type} [Field k] {g r : ℕ} {E : ℚ → k}
  {θ θ' : matrix_parameter_space n → k} {a a' b b' : matrix_parameter_space n}

theorem matrix_parameter_condition.exi_106 (h : matrix_parameter_condition a) : matrix_parameter_condition (-a) :=
  h.imp fun _ u => by rw [smul_neg]; exact neg_mem u

end ExplicitBounds_1.ArithmeticLinearAlgebra.operator_compatibility

end

end

end

section

section
open Module Matrix
noncomputable section
namespace ExplicitBounds_1.ArithmeticLinearAlgebra.operator_compatibility.Cone

variable {g r : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

def period_residue_value (r : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ) (b : paired_residue_indices (Fin g) r) : ℂ :=
  theta_value_1 Ω (geometric_differential (matrix_parameter_of_residues b))

def residue_function_set (g r : ℕ) : Set (paired_residue_indices (Fin g) r → ℂ) :=
  {y | ∃ (Ω : _) (c : ℂ), is_period_matrix Ω ∧ c ≠ 0 ∧ y = c • period_residue_value r Ω}

structure CyclotomicMonomialOperator (M : End ℂ (paired_residue_indices (Fin g) r → ℂ)) : Prop where
  mon : ∃ (π : Equiv.Perm (paired_residue_indices (Fin g) r)) (ε : paired_residue_indices (Fin g) r → ℂ),
    (∀ b, ε b ^ (2 * r ^ 2) = 1) ∧
    (∀ b b', 4 • (matrix_parameter_of_residues b' - matrix_parameter_of_residues b) ∈ prime_matrix_lattice _ →
      4 • (matrix_parameter_of_residues (π b') - matrix_parameter_of_residues (π b)) ∈ prime_matrix_lattice _) ∧
    ∀ y b, M y b = ε b * y (π b)
  map : ∀ y ∈ residue_function_set g r, M y ∈ residue_function_set g r

def period_matrix_level_condition (K : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ) : Prop :=
  is_period_matrix Ω ∧ ∀ x : Fin g → ℝ, x ⬝ᵥ x ≤ K * x ⬝ᵥ Ω.map Complex.im *ᵥ x

def quadratic_atlas_bound (Ω : Matrix (Fin g) (Fin g) ℂ) : Prop :=
  period_matrix_level_condition (2 * (g + 1) ^ g) Ω ∧ ∀ i j, |(Ω i j).re| ≤ 1

def complex_square_matrix_function_condition (r N : ℕ) (h : Matrix (Fin g) (Fin g) ℂ → ℂ) : Prop :=
  ∀ Ω, is_period_matrix Ω → ∃ φ : ℂ → ℂ, DiffContOnCl ℂ φ (Metric.ball 0 1) ∧ ∀ t : ℂ, 0 ≤ t.im →
    h (Ω + t • 1) = complex_phase (t / r ^ 2) ^ N * φ (complex_phase (t / r ^ 2))

abbrev has_bounded_algebraic_relation (g : ℕ) : Type := ℂ × (Sym2 (Fin g) → ℂ)

def complex_parameter_matrix_1 (u : has_bounded_algebraic_relation g) : Matrix (Fin g) (Fin g) ℂ := .of fun i j => u.2 s(i, j)

def frame_rank_coordinates (r : ℕ) (u : has_bounded_algebraic_relation g) : paired_residue_indices (Fin g) r → ℂ :=
  Complex.exp u.1 • period_residue_value r (complex_parameter_matrix_1 u)

end ExplicitBounds_1.ArithmeticLinearAlgebra.operator_compatibility.Cone

end

end

section
open Module Matrix
noncomputable section
namespace ExplicitBounds_1.ArithmeticLinearAlgebra.operator_compatibility.Cone

variable {g r : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem has_sum_prod_fin {α : Type} {l : ℕ} {a : Fin l → α → ℝ} {s : Fin l → ℝ} (h : ∀ j,
    HasSum (a j) (s j)) :
    HasSum (fun f : Fin l → α => ∏ j, a j (f j)) (∏ j, s j) := by
  induction l with
  | zero => simp
  | succ l ih =>
    have k := ih fun j => h j.succ
    rw [← (Fin.consEquiv fun _ => α).hasSum_iff, Fin.prod_univ_succ]
    have u := summable_mul_of_summable_norm (h 0).summable.norm k.summable.norm
    have := (h 0).mul k u
    have e : ((fun f : Fin (l + 1) → α => ∏ j, a j (f j)) ∘ Fin.consEquiv fun _ => α) =
        fun p => a 0 p.1 * ∏ j : Fin l, a j.succ (p.2 j) := funext fun p => by
      simp [Fin.prod_univ_succ, Fin.consEquiv]
    rw [e]
    exact this

theorem has_sum_shifted_geometric (K : ℕ) (c : ℤ) :
    HasSum (fun k : ℤ => 3 * ((K : ℝ) / (K + 1)) ^ (k + c).natAbs) (3 * (2 * K + 1)) := by
  have k₀ : (0 : ℝ) < K + 1 := by positivity
  have a := hasSum_geometric_of_lt_one (r := (K : ℝ) / (K + 1)) (by positivity) (by
    rw [div_lt_one k₀]; linarith)
  have b : HasSum (fun k : ℤ => ((K : ℝ) / (K + 1)) ^ k.natAbs)
      ((1 - (K : ℝ) / (K + 1))⁻¹ + (1 - (K : ℝ) / (K + 1))⁻¹ * (K / (K + 1))) :=
    HasSum.of_nat_of_neg_add_one (f := fun k : ℤ => ((K : ℝ) / (K + 1)) ^ k.natAbs)
      (by simpa only [Int.natAbs_natCast] using a) (by
      have e : ∀ n : ℕ, (-((n : ℤ) + 1)).natAbs = n + 1 := fun n => by omega
      simpa only [e, pow_succ] using a.mul_right ((K : ℝ) / (K + 1)))
  refine HasSum.mul_left _ ?_
  have e : (1 - (K : ℝ) / (K + 1))⁻¹ = K + 1 := by
    field_simp
    ring
  rw [e, mul_div_cancel₀ _ k₀.ne', show (K : ℝ) + 1 + K = 2 * K + 1 by ring] at b
  have := (Equiv.addRight c).hasSum_iff.2 b
  simpa only [Function.comp_def, Equiv.coe_addRight] using this

theorem gaussian_le_geometric {K : ℕ} (z : K ≠ 0) (k : ℤ) (a : ℝ) :
    Real.exp (-((k + a) * (k + a) / K)) ≤ 3 * ((K : ℝ) / (K + 1)) ^ (k + round a).natAbs := by
  have k₁ : (1 : ℝ) ≤ K := by exact_mod_cast Nat.one_le_iff_ne_zero.2 z
  have k₀ : (0 : ℝ) < K := by linarith
  have b : Real.exp (-(1 / K)) ≤ (K : ℝ) / (K + 1) := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity)]
    refine le_trans (le_of_eq ?_) (Real.add_one_le_exp _)
    field_simp
    ring
  have c : (((k + round a).natAbs : ℕ) : ℝ) - 1 ≤ (k + a) * (k + a) := by
    rw [Nat.cast_natAbs, Int.cast_abs, Int.cast_add, ← abs_mul_abs_self (k + a)]
    have u := abs_sub_round a
    have v := abs_sub (k + a) (a - round a)
    rw [show k + a - (a - round a) = (k : ℝ) + round a by ring] at v
    nlinarith [sq_nonneg (|k + a| - 1 / 2)]
  generalize (k + round a).natAbs = N at c ⊢
  calc _ ≤ Real.exp (1 + N * -(1 / K)) := by
        rw [Real.exp_le_exp]
        have := div_le_div_of_nonneg_right c k₀.le
        have d : 1 / (K : ℝ) ≤ 1 := by rwa [div_le_one k₀]
        rw [sub_div] at this
        rw [mul_neg, mul_one_div]
        linarith
    _ ≤ _ := by
        rw [Real.exp_add, Real.exp_nat_mul]
        gcongr
        exact Real.exp_one_lt_three.le

theorem theta_norm_le_exp_mul_pow {K : ℕ} (h : period_matrix_level_condition K Ω) (a : period_coordinate_space (Fin g))
    {μ : ℝ} (m : ∀ l : Fin g → ℤ,
    μ ≤ ((fun i => (l i : ℝ)) + a.1) ⬝ᵥ Ω.map Complex.im *ᵥ ((fun i => (l i : ℝ)) + a.1)) :
    ‖theta_value_1 Ω a‖ ≤ Real.exp (-μ) * (8 * K + 8) ^ g := by
  have z : Fin g → K ≠ 0 := fun i e => by
    have := h.2 (Pi.single i 1)
    simp [e] at this
    linarith
  rw [theta_value_1, riemann_theta, ← tsum_mul_left]
  refine (tsum_of_norm_bounded ((has_sum_prod_fin fun j =>
    has_sum_shifted_geometric K (round (a.1 j))).mul_left (Real.exp (-μ)))
    fun l => ?_).trans ?_
  · set x : Fin g → ℝ := fun i => l i with hx
    have e : (fun i => (l i : ℂ)) = complexify_vector_1 x := by funext i; simp [complexify_vector_1, hx]
    have e₂ : (complexify_vector_1 a.1 ⬝ᵥ period_vector Ω a + complexify_vector_1 x ⬝ᵥ
      (Ω *ᵥ complexify_vector_1 x + 2 • period_vector Ω a)).im =
        (x + a.1) ⬝ᵥ Ω.map Complex.im *ᵥ (x + a.1) := by
      rw [← im_mul_vec_complexify, ← complexify_dot_im, complexify_add_1]
      simp only [period_vector, two_smul, mulVec_add, dotProduct_add, add_dotProduct,
        dot_mul_vec_comm_of_symm h.1.1 (complexify_vector_1 a.1) (complexify_vector_1 x),
        complexify_dot_product_2, Complex.add_im, Complex.ofReal_im]
      ring
    rw [e, ← complex_phase_add, norm_complex_phase_eq_exp, e₂]
    have m₁ := m l
    rw [← hx] at m₁
    have m₂ := h.2 (x + a.1)
    have m₃ : 0 ≤ (x + a.1) ⬝ᵥ Ω.map Complex.im *ᵥ (x + a.1) := by
      simpa using h.1.2.posSemidef.dotProduct_mulVec_nonneg (x + a.1)
    have m₄ : (x + a.1) ⬝ᵥ (x + a.1) / K ≤ (x + a.1) ⬝ᵥ Ω.map Complex.im *ᵥ (x + a.1) :=
      div_le_of_le_mul₀ (by positivity) m₃ (by rwa [mul_comm])
    calc _ ≤ Real.exp (-μ + -((x + a.1) ⬝ᵥ (x + a.1) / K)) := by
          rw [Real.exp_le_exp]
          nlinarith [Real.two_le_pi]
      _ ≤ _ := by
          rw [Real.exp_add, dotProduct, Finset.sum_div, ← Finset.sum_neg_distrib, Real.exp_sum]
          gcongr with i
          exact gaussian_le_geometric (z i) (l i) (a.1 i)
  · rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    gcongr
    linarith [K.cast_nonneg (α := ℝ)]

theorem norm_period_residue_value_le {K : ℕ} (h : period_matrix_level_condition K Ω) :
    ‖period_residue_value r Ω‖ ≤ (8 * K + 8) ^ g := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun b => ?_
  simpa [period_residue_value] using theta_norm_le_exp_mul_pow h (geometric_differential (matrix_parameter_of_residues b))
    (μ := 0) fun l => h.1.2.posSemidef.dotProduct_mulVec_nonneg _

end ExplicitBounds_1.ArithmeticLinearAlgebra.operator_compatibility.Cone

end

end

section
open Module Matrix
noncomputable section
namespace ExplicitBounds_1.ArithmeticLinearAlgebra.operator_compatibility.Cone

variable {g r : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

def real_matrix_of_int_2 (l : Fin g → Fin g → ℤ) : Matrix (Fin g) (Fin g) ℝ :=
  .of fun i j => 2 * (l i j : ℝ) + if j = i then 1 else 0

theorem is_unit_det_real_of_int (l : Fin g → Fin g → ℤ) : IsUnit (real_matrix_of_int_2 l).det := by
  let Z : Matrix (Fin g) (Fin g) ℤ := .of fun i j => 2 * l i j + if j = i then 1 else 0
  have h1 : real_matrix_of_int_2 l = (Int.castRingHom ℝ).mapMatrix Z := by
    ext i j
    simp [real_matrix_of_int_2, Z]
  have h2 : (Int.castRingHom (ZMod 2)).mapMatrix Z = 1 := by
    ext i j
    have : (2 : ZMod 2) = 0 := rfl
    simp [Z, Matrix.one_apply, this, eq_comm]
  have h3 : Z.det ≠ 0 := by
    intro h
    have := (Int.castRingHom (ZMod 2)).map_det Z
    rw [h2, h] at this
    simp at this
  rw [h1, ← RingHom.map_det, isUnit_iff_ne_zero]
  simpa using h3

theorem abs_bilinear_le_of_quadratic_le {Y : Matrix (Fin g) (Fin g) ℝ} (s : Y.IsSymm) (p : ∀ x,
    0 ≤ x ⬝ᵥ Y *ᵥ x) {u v : Fin g → ℝ} {B : ℝ}
    (hu : u ⬝ᵥ Y *ᵥ u ≤ B) (wed_100 : v ⬝ᵥ Y *ᵥ v ≤ B) : |u ⬝ᵥ Y *ᵥ v| ≤ B := by
  have c : v ⬝ᵥ Y *ᵥ u = u ⬝ᵥ Y *ᵥ v := by
    rw [dotProduct_mulVec, ← mulVec_transpose, s.eq, dotProduct_comm]
  have a := p (u + v)
  have b := p (u - v)
  simp only [mulVec_add, mulVec_sub, add_dotProduct, dotProduct_add, sub_dotProduct, dotProduct_sub,
    c] at a b
  rw [abs_le]
  constructor <;> linarith

theorem period_im_symmetric (s : is_period_matrix Ω) : (Ω.map Complex.im).IsSymm := s.1.map _

theorem period_im_quadratic_nonneg (s : is_period_matrix Ω) (x : Fin g → ℝ) :
    0 ≤ x ⬝ᵥ Ω.map Complex.im *ᵥ x := by
  simpa using s.2.posSemidef.dotProduct_mulVec_nonneg x

theorem shifted_lattice_quadratic_bound (g K : ℕ) (B : ℝ) :
    ∃ C : ℝ, ∀ Ω : Matrix (Fin g) (Fin g) ℂ, period_matrix_level_condition K Ω →
    (∀ i, ∃ l : Fin g → ℤ, (fun j => 2 * (l j : ℝ) + if j = i then 1 else 0) ⬝ᵥ Ω.map Complex.im *ᵥ
      (fun j => 2 * (l j : ℝ) + if j = i then 1 else 0) ≤ B) → ∀ i j, |(Ω i j).im| ≤ C := by
  obtain ⟨N, hN⟩ := exists_nat_ge (K * B)
  let S : Finset (Fin g → Fin g → ℤ) :=
    Fintype.piFinset fun _ => Fintype.piFinset fun _ => Finset.Icc (-(N : ℤ)) N
  let f : (Fin g → Fin g → ℤ) × Fin g × Fin g → ℝ := fun p =>
    ∑ b, (∑ a, |(real_matrix_of_int_2 p.1)⁻¹ p.2.1 a| * B) * |(real_matrix_of_int_2 p.1)⁻¹ p.2.2 b|
  obtain ⟨C, hC⟩ := ((S ×ˢ Finset.univ).finite_toSet.image f).bddAbove
  refine ⟨C, fun Ω h H i j => ?_⟩
  choose l hl using H
  have hl' : ∀ i, real_matrix_of_int_2 l i ⬝ᵥ Ω.map Complex.im *ᵥ real_matrix_of_int_2 l i ≤ B := hl
  have hS : l ∈ S := by
    simp only [S, Fintype.mem_piFinset, Finset.mem_Icc]
    intro a b
    have h1 := (h.2 (real_matrix_of_int_2 l a)).trans (mul_le_mul_of_nonneg_left (hl' a) (Nat.cast_nonneg K))
    have h2 : real_matrix_of_int_2 l a b * real_matrix_of_int_2 l a b ≤ real_matrix_of_int_2 l a ⬝ᵥ real_matrix_of_int_2 l a :=
      Finset.single_le_sum (f := fun b => real_matrix_of_int_2 l a b * real_matrix_of_int_2 l a b) (fun _ _ =>
        mul_self_nonneg _)
        (Finset.mem_univ b)
    have h3 : real_matrix_of_int_2 l a b * real_matrix_of_int_2 l a b ≤ N := h2.trans (h1.trans hN)
    simp only [real_matrix_of_int_2, of_apply] at h3
    split_ifs at h3
    · have : (2 * l a b + 1) * (2 * l a b + 1) ≤ N := by exact_mod_cast h3
      constructor <;> nlinarith
    · have : (2 * l a b + 0) * (2 * l a b + 0) ≤ N := by exact_mod_cast h3
      constructor <;> nlinarith
  refine le_trans ?_ (hC ⟨(l, i, j), by simp [hS], rfl⟩)
  set Y := Ω.map Complex.im with hY
  have e : Y = (real_matrix_of_int_2 l)⁻¹ * (real_matrix_of_int_2 l * Y * (real_matrix_of_int_2 l)ᵀ) * ((real_matrix_of_int_2 l)⁻¹)ᵀ := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, nonsing_inv_mul _ (is_unit_det_real_of_int l),
      Matrix.one_mul, Matrix.mul_assoc,
      ← transpose_mul, nonsing_inv_mul _ (is_unit_det_real_of_int l), transpose_one, Matrix.mul_one]
  have q : ∀ a b, |(real_matrix_of_int_2 l * Y * (real_matrix_of_int_2 l)ᵀ) a b| ≤ B := fun a b => by
    have : (real_matrix_of_int_2 l * Y * (real_matrix_of_int_2 l)ᵀ) a b = real_matrix_of_int_2 l a ⬝ᵥ Y *ᵥ real_matrix_of_int_2 l b := by
      rw [Matrix.mul_assoc]; rfl
    rw [this]
    exact abs_bilinear_le_of_quadratic_le (period_im_symmetric h.1) (period_im_quadratic_nonneg h.1) (hl' a)
      (hl' b)
  have : (Ω i j).im = Y i j := rfl
  rw [this, e, Matrix.mul_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  rw [abs_mul, transpose_apply]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  rw [Matrix.mul_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (q a b) (abs_nonneg _)

theorem exists_short_shifted_lattice_vector (d : 8 ∣ r) (z : r ≠ 0) {K : ℕ}
    (h : period_matrix_level_condition K Ω) {η μ : ℝ}
    (m : Real.exp (-μ) * (8 * K + 8) ^ g < η) (k : paired_residue_criterion fun b =>
      η ≤ ‖period_residue_value r Ω b‖) (i : Fin g) :
    ∃ l : Fin g → ℤ, (fun j => 2 * (l j : ℝ) + if j = i then 1 else 0) ⬝ᵥ Ω.map Complex.im *ᵥ
      (fun j => 2 * (l j : ℝ) + if j = i then 1 else 0) ≤ 64 * μ := by
  obtain ⟨t, rfl⟩ := d
  have t0 : 0 < t := by omega
  obtain ⟨b, hb, hη⟩ :=
    k (fun j => if j = i then ⟨t, by omega⟩ else ⟨0, by omega⟩, fun _ => ⟨0, by omega⟩)
  have h1 : ∀ j, ∃ n : ℤ, 8 * (geometric_differential (matrix_parameter_of_residues b)).1 j = 2 *
    (n : ℝ) + if j = i then 1 else 0 := fun j => by
    obtain ⟨n, hn⟩ := hb.1 j (Set.mem_univ _)
    refine ⟨n, ?_⟩
    have exists_uniform_fixed_space_bounds : (t : ℚ) ≠ 0 := by positivity
    have : 8 * (matrix_parameter_of_residues b).1 j = 2 * (n : ℚ) + if j = i then 1 else 0 := by
      simp only [zsmul_eq_mul, mul_one, Prod.smul_fst, Prod.fst_sub, Pi.smul_apply,
        Pi.sub_apply] at hn
      rw [hn]
      generalize (matrix_parameter_of_residues b).1 j = x
      simp only [matrix_parameter_of_residues]
      split_ifs
      · simp; field_simp; ring
      · simp; ring
    have h2 := congrArg (Rat.cast : ℚ → ℝ) this
    simp only [geometric_differential]
    split_ifs at h2 ⊢ <;> exact_mod_cast h2
  choose n hn using h1
  by_contra H
  push Not at H
  refine absurd (hη.trans (theta_norm_le_exp_mul_pow h (geometric_differential (matrix_parameter_of_residues b))
    (μ := μ) fun l => ?_)) (not_le.2 m)
  have := (H fun j => 4 * l j + n j).le
  have e : (fun j => 2 * ((4 * l j + n j : ℤ) : ℝ) + if j = i then 1 else 0) =
      (8 : ℝ) • ((fun i => (l i : ℝ)) + (geometric_differential (matrix_parameter_of_residues b)).1) := by
    ext j
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, mul_add, hn]
    push_cast
    ring
  rw [e, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul] at this
  linarith

theorem exists_compact_of_residue_lower_bound (g : ℕ) (d : 8 ∣ r) (z : r ≠ 0) {η : ℝ} (e : 0 < η) :
    ∃ C : Set (Matrix (Fin g) (Fin g) ℂ),
    IsCompact C ∧ (∀ Ω ∈ C, is_period_matrix Ω) ∧ ∀ Ω, quadratic_atlas_bound Ω → (paired_residue_criterion fun b =>
      η ≤ ‖period_residue_value r Ω b‖) → Ω ∈ C := by
  set K := 2 * (g + 1) ^ g
  obtain ⟨μ, m⟩ : ∃ μ : ℝ, Real.exp (-μ) * (8 * K + 8) ^ g < η := by
    have := (Real.tendsto_exp_neg_atTop_nhds_zero.mul_const ((8 * K + 8 : ℝ) ^ g)).eventually
      (gt_mem_nhds (by simpa using e))
    exact this.exists
  obtain ⟨C, hC⟩ := shifted_lattice_quadratic_bound g K (64 * μ)
  refine ⟨{Ω | (∀ i j, Ω i j ∈ Metric.closedBall (0 : ℂ) (1 + C)) ∧ Ωᵀ = Ω ∧
    ∀ x : Fin g → ℝ, x ⬝ᵥ x ≤ K * x ⬝ᵥ Ω.map Complex.im *ᵥ x}, ?_, ?_, ?_⟩
  · have c : IsCompact {Ω : Matrix (Fin g) (Fin g) ℂ | ∀ i j,
      Ω i j ∈ Metric.closedBall (0 : ℂ) (1 + C)} :=
      isCompact_pi_infinite fun i => isCompact_pi_infinite fun j =>
        isCompact_closedBall (0 : ℂ) (1 + C)
    refine c.inter_right (IsClosed.inter (isClosed_eq (by fun_prop) continuous_id) ?_)
    have : IsClosed (⋂ x : Fin g → ℝ,
        {Ω : Matrix (Fin g) (Fin g) ℂ | x ⬝ᵥ x ≤ K * x ⬝ᵥ Ω.map Complex.im *ᵥ x}) :=
      isClosed_iInter fun x => isClosed_le continuous_const (by
        simp only [dotProduct, mulVec, map_apply]
        fun_prop)
    rw [← Set.ofPred_forall] at this
    exact this
  · rintro Ω ⟨-, s, p⟩
    have s' : Ω.IsSymm := s
    refine ⟨s', Matrix.posDef_iff_dotProduct_mulVec.2 ⟨?_, fun x hx => ?_⟩⟩
    · rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
      exact s'.map _
    · have h1 : 0 < x ⬝ᵥ x := by simpa using Matrix.dotProduct_star_self_pos_iff.2 hx
      simp only [star_trivial]
      exact pos_of_mul_pos_left (h1.trans_le ((p x).trans_eq (mul_comm _ _))) (Nat.cast_nonneg K)
  · intro Ω h k
    refine ⟨fun i j => ?_, h.1.1.1, h.1.2⟩
    rw [mem_closedBall_zero_iff]
    exact (Complex.norm_le_abs_re_add_abs_im _).trans
      (add_le_add (h.2 i j) (hC Ω h.1 (exists_short_shifted_lattice_vector d z h.1 m k) i j))

end ExplicitBounds_1.ArithmeticLinearAlgebra.operator_compatibility.Cone

end

end

end
