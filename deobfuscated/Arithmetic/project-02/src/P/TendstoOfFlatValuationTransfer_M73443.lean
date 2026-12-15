import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable
import P.MemPrimeMatrixLatticeIff_M39482
import P.ExistsBoundedCounterexampleCondition_M82821

section
open Module Matrix
noncomputable section
namespace ExplicitBounds_1.ArithmeticLinearAlgebra.operator_compatibility.Cone

variable {g r : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}
variable {M M' : End ℂ (paired_residue_indices (Fin g) r → ℂ)}

theorem CyclotomicMonomialOperator.tendsto_of_flat_valuation_transfer : CyclotomicMonomialOperator (1 : End ℂ (paired_residue_indices (Fin g) r → ℂ)) :=
  ⟨⟨1, fun _ => 1, fun _ => one_pow _, fun _ _ h => h, fun _ _ => (one_mul _).symm⟩, fun _ h => h⟩

theorem CyclotomicMonomialOperator.mul (h : CyclotomicMonomialOperator M) (h' : CyclotomicMonomialOperator M') :
    CyclotomicMonomialOperator (M * M') := by
  obtain ⟨⟨π, ε, a, b, c⟩, d⟩ := h
  obtain ⟨⟨π', ε', a', b', c'⟩, d'⟩ := h'
  refine ⟨⟨π.trans π', fun x => ε x * ε' (π x), fun x => by rw [mul_pow, a, a', one_mul],
    fun x y k => b' _ _ (b _ _ k), fun y x => ?_⟩, fun y k => d _ (d' _ k)⟩
  rw [End.mul_apply, c, c', mul_assoc, Equiv.trans_apply]

theorem CyclotomicMonomialOperator.norm_cyclotomic_monomial (z : r ≠ 0) (h : CyclotomicMonomialOperator M) (y) : ‖M y‖ = ‖y‖ := by
  obtain ⟨⟨π, ε, a, -, c⟩, -⟩ := h
  have k : ∀ b, ‖M y b‖ = ‖y (π b)‖ := fun b => by
    rw [c, norm_mul, Complex.norm_eq_one_of_pow_eq_one (a b) (by positivity), one_mul]
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun b => ?_)
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun b => ?_)
  · rw [k]; exact norm_le_pi_norm y _
  · rw [← π.apply_symm_apply b, ← k]; exact norm_le_pi_norm _ _

theorem CyclotomicMonomialOperator.support_condition_of_monomial_operator (h : CyclotomicMonomialOperator M) {y}
    (k : paired_residue_criterion (M y · ≠ 0)) : paired_residue_criterion (y · ≠ 0) := by
  obtain ⟨⟨π, ε, -, a, c⟩, -⟩ := h
  intro b
  obtain ⟨b', h1, h2⟩ := k (π.symm b)
  refine ⟨π b', by simpa only [Equiv.apply_symm_apply] using a _ _ h1, ?_⟩
  rw [c] at h2
  exact right_ne_zero_of_mul h2

theorem ncard_cyclotomic_operators_le (z : r ≠ 0) :
    {M : End ℂ (paired_residue_indices (Fin g) r → ℂ) | CyclotomicMonomialOperator M}.Finite ∧
    {M : End ℂ (paired_residue_indices (Fin g) r → ℂ) | CyclotomicMonomialOperator M}.ncard ≤
      (r ^ g * r ^ g * (2 * r ^ 2)) ^ (r ^ g * r ^ g) := by
  have n0 : 2 * r ^ 2 ≠ 0 := by positivity
  have : NeZero (2 * r ^ 2) := ⟨n0⟩
  have hζ := Complex.isPrimitiveRoot_exp _ n0
  set ζ := Complex.exp (2 * Real.pi * Complex.I / (2 * r ^ 2 : ℕ))
  let F : (paired_residue_indices (Fin g) r → paired_residue_indices (Fin g) r × Fin (2 * r ^ 2)) →
    End ℂ (paired_residue_indices (Fin g) r → ℂ) := fun p =>
    LinearMap.pi fun b => ζ ^ ((p b).2 : ℕ) • LinearMap.proj (p b).1
  have s : {M : End ℂ (paired_residue_indices (Fin g) r → ℂ) | CyclotomicMonomialOperator M} ⊆ F '' Set.univ := by
    rintro M ⟨⟨π, ε, a, -, c⟩, -⟩
    choose i h1 h2 using fun b => hζ.eq_pow_of_pow_eq_one (a b)
    refine ⟨fun b => (π b, ⟨i b, h1 b⟩), trivial, LinearMap.ext fun y => funext fun b => ?_⟩
    simp [F, c, h2]
  refine ⟨(Set.finite_univ.image F).subset s, (Set.ncard_le_ncard s (Set.finite_univ.image F)).trans
    ((Set.ncard_image_le Set.finite_univ).trans_eq ?_)⟩
  simp [Set.ncard_univ]

theorem CyclotomicMonomialOperator.transcendence_basis_comparison (z : r ≠ 0) (h : CyclotomicMonomialOperator M) :
    ∃ M', CyclotomicMonomialOperator M' ∧ M' * M = 1 := by
  have p : ∀ n : ℕ, CyclotomicMonomialOperator (M ^ n) := fun n => by
    induction n with
    | zero => exact pow_zero M ▸ CyclotomicMonomialOperator.tendsto_of_flat_valuation_transfer
    | succ n k => exact pow_succ M n ▸ k.mul h
  obtain ⟨i, j, e, k⟩ := Set.Finite.exists_lt_map_eq_of_forall_mem (f := fun n : ℕ => M ^ n)
    p (ncard_cyclotomic_operators_le z).1
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_lt e
  refine ⟨M ^ t, p t, LinearMap.ext fun y => ?_⟩
  have e1 : (M ^ i) ((M ^ t * M) y - y) = 0 := by
    rw [map_sub, ← End.mul_apply, ← pow_succ, ← pow_add, ← add_assoc, ← k, sub_self]
  have e2 := (p i).norm_cyclotomic_monomial z ((M ^ t * M) y - y)
  rw [e1, norm_zero] at e2
  exact sub_eq_zero.1 (norm_eq_zero.1 e2.symm)

theorem residue_matrix_eq_of_sub_mem_lattice (z : r ≠ 0) {b b' : paired_residue_indices (Fin g) r}
    (h : matrix_parameter_of_residues b' - matrix_parameter_of_residues b ∈ prime_matrix_lattice (Fin g)) : b = b' := by
  obtain ⟨l, hl⟩ := mem_prime_matrix_lattice_iff.1 h
  have tendsto_inv_pow_at_top_zero : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.2 z
  have key : ∀ (x y : Fin r) (m : ℤ), (y : ℚ) / r - (x : ℚ) / r = m → x = y := fun x y m e => by
    have e1 : ((y : ℕ) : ℤ) - (x : ℕ) = r * m := by
      have : ((y : ℕ) : ℚ) - (x : ℕ) = r * m := by rw [← e]; field_simp
      exact_mod_cast this
    have a := x.2
    have b := y.2
    have : m = 0 := by
      rcases lt_trichotomy m 0 with k | k | k
      · nlinarith
      · exact k
      · nlinarith
    rw [this] at e1
    exact Fin.ext (by omega)
  exact Prod.ext (funext fun i => key _ _ (l.1 i) (congrFun (congrArg Prod.fst hl) i))
    (funext fun i => key _ _ (l.2 i) (congrFun (congrArg Prod.snd hl) i))

theorem smul_residue_parameter_mem_lattice (b : paired_residue_indices (Fin g) r) (z : r ≠ 0) :
    r • matrix_parameter_of_residues b ∈ prime_matrix_lattice (Fin g) := by
  have tendsto_inv_pow_at_top_zero : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.2 z
  refine mem_prime_matrix_lattice_iff.2 ⟨(fun i => (b.1 i : ℕ), fun i => (b.2 i : ℕ)), ?_⟩
  ext i <;> simp [integer_pair_parameter, matrix_parameter_of_residues] <;> field_simp

theorem complex_phase_pow_two_mul_eq_one (q : ℚ) (m : ℕ) (k : ℤ) (h : m * q = k) :
    complex_phase q ^ (2 * m) = 1 := by
  rw [← complex_phase_even k, complex_phase, complex_phase, ← Complex.exp_nat_mul]
  congr 1
  have : (k : ℂ) = m * q := by exact_mod_cast h.symm
  rw [this]; push_cast; ring

theorem matrix_lattice_congruence (d : 2 ∣ r) (z : r ≠ 0) (T : matrix_parameter_space (Fin g) →
    matrix_parameter_space (Fin g)) (φ : matrix_parameter_space (Fin g) → ℚ)
    (h₁ : ∀ a a' (m : ℕ), m • (a' - a) ∈ prime_matrix_lattice _ ↔ m • (T a' - T a) ∈ prime_matrix_lattice _)
      (h₂ : 2 • T 0 ∈ prime_matrix_lattice _)
    (h₃ : ∀ a, r • a ∈ prime_matrix_lattice _ → ∃ k : ℤ, r ^ 2 * φ a = k)
    (h₄ : ∀ Ω, is_period_matrix Ω → ∃ (Ω' : _) (c : ℂ), is_period_matrix Ω' ∧ c ≠ 0 ∧ ∀ a,
      theta_value_1 Ω' (geometric_differential a) = c * complex_phase (φ a) * theta_value_1 Ω (geometric_differential (T a))) :
    ∃ M : End ℂ (paired_residue_indices (Fin g) r → ℂ), CyclotomicMonomialOperator M ∧ ∀ Ω Ω' (c : ℂ),
      is_period_matrix Ω →
      (∀ a, theta_value_1 Ω' (geometric_differential a) = c * complex_phase (φ a) * theta_value_1 Ω (geometric_differential (T a))) →
        period_residue_value r Ω' = c • M (period_residue_value r Ω) := by
  have t : ∀ b : paired_residue_indices (Fin g) r, r • T (matrix_parameter_of_residues b) ∈ prime_matrix_lattice (Fin g) :=
    fun b => by
    have e1 := (h₁ 0 (matrix_parameter_of_residues b) r).1 (by
      rw [sub_zero]; exact smul_residue_parameter_mem_lattice b z)
    obtain ⟨s, hs⟩ := d
    have e2 : r • T 0 ∈ prime_matrix_lattice (Fin g) := by
      rw [hs, mul_comm, mul_smul]; exact nsmul_mem h₂ _
    simpa only [smul_sub, sub_add_cancel] using add_mem e1 e2
  choose π l hl using fun b => exists_residue_add_lattice z (t b)
  have k : ∀ b b' (m : ℕ), m • (matrix_parameter_of_residues b' - matrix_parameter_of_residues b) ∈ prime_matrix_lattice _ ↔
    m • (matrix_parameter_of_residues (π b') - matrix_parameter_of_residues (π b)) ∈ prime_matrix_lattice _ :=
    fun b b' m => by
      rw [h₁, hl, hl, add_sub_add_comm, smul_add]
      exact add_mem_cancel_right (nsmul_mem (sub_mem (mem_prime_matrix_lattice_iff.2 ⟨_,
        rfl⟩) (mem_prime_matrix_lattice_iff.2 ⟨_, rfl⟩)) _)
  have inj : Function.Injective π := fun b b' e => residue_matrix_eq_of_sub_mem_lattice z (by
    simpa only [one_smul] using (k b b' 1).2 (by rw [e, sub_self, smul_zero]; exact zero_mem _))
  let ψ : paired_residue_indices (Fin g) r → ℚ := fun b =>
    φ (matrix_parameter_of_residues b) + (((l b).1 ⬝ᵥ (l b).2 : ℤ) - matrix_parameter_pairing (integer_pair_parameter (l b))
      (matrix_parameter_of_residues (π b)))
  let M : End ℂ (paired_residue_indices (Fin g) r → ℂ) :=
    LinearMap.pi fun b => complex_phase (ψ b) • LinearMap.proj (π b)
  have e : ∀ Ω Ω' (c : ℂ), is_period_matrix Ω →
    (∀ a, theta_value_1 Ω' (geometric_differential a) = c * complex_phase (φ a) * theta_value_1 Ω (geometric_differential (T a))) →
      period_residue_value r Ω' = c • M (period_residue_value r Ω) := fun Ω Ω' c s h => funext fun b => by
    have : M (period_residue_value r Ω) b = complex_phase (ψ b) * period_residue_value r Ω (π b) := rfl
    rw [Pi.smul_apply, this, period_residue_value, period_residue_value, h, hl, geometric_differential_add,
      geometric_differential_eq_period, theta_lattice_translate s, ← geometric_differential_eq_period, geometric_differential_pairing]
    simp only [ψ, smul_eq_mul]
    rw [Rat.cast_add, complex_phase_add]
    push_cast
    ring
  refine ⟨M, ⟨⟨Equiv.ofBijective π (Finite.injective_iff_bijective.1 inj), fun b => complex_phase (ψ b),
    fun b => ?_, fun b b' h => (k b b' 4).1 h, fun y b => rfl⟩, ?_⟩, e⟩
  · obtain ⟨u, hu⟩ := h₃ _ (smul_residue_parameter_mem_lattice b z)
    obtain ⟨v, wed_100⟩ :=
      mem_prime_matrix_lattice_iff.1 (smul_residue_parameter_mem_lattice (π b) z)
    have : r * matrix_parameter_pairing (integer_pair_parameter (l b)) (matrix_parameter_of_residues (π b)) =
      ((l b).1 ⬝ᵥ v.2 - (l b).2 ⬝ᵥ v.1 : ℤ) := by
      have : r * matrix_parameter_pairing (integer_pair_parameter (l b)) (matrix_parameter_of_residues (π b)) = matrix_parameter_pairing
        (integer_pair_parameter (l b)) (r • matrix_parameter_of_residues (π b)) := by
        rw [matrix_parameter_pairing, matrix_parameter_pairing, Prod.smul_fst, Prod.smul_snd, dotProduct_smul,
          dotProduct_smul, nsmul_eq_mul,
          nsmul_eq_mul, mul_sub]
      rw [this, wed_100]
      simp [matrix_parameter_pairing, integer_pair_parameter, dotProduct]
    refine complex_phase_pow_two_mul_eq_one _ _ (u + r ^ 2 * ((l b).1 ⬝ᵥ (l b).2) - r *
      ((l b).1 ⬝ᵥ v.2 - (l b).2 ⬝ᵥ v.1)) ?_
    simp only [ψ]
    rw [Int.cast_sub, Int.cast_mul (r : ℤ), ← this, Int.cast_add, ← hu, Int.cast_mul]
    generalize (((l b).1 ⬝ᵥ (l b).2 : ℤ) : ℚ) = w
    push_cast
    ring
  · rintro _ ⟨Ω, c, s, c0, rfl⟩
    obtain ⟨Ω', c', s', c1, h⟩ := h₄ Ω s
    refine ⟨Ω', c * c'⁻¹, s', mul_ne_zero c0 (inv_ne_zero c1), ?_⟩
    rw [e Ω Ω' c' s h, map_smul, smul_smul, inv_mul_cancel_right₀ c1]

end ExplicitBounds_1.ArithmeticLinearAlgebra.operator_compatibility.Cone

end

end

section
open Module Matrix
noncomputable section
namespace ExplicitBounds_1.ArithmeticLinearAlgebra.operator_compatibility.Cone

variable {g r : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem summable_theta_series_1 (h : is_period_matrix Ω) (z : Fin g → ℂ) :
    Summable fun l : Fin g → ℤ =>
      complex_phase ((fun i => (l i : ℂ)) ⬝ᵥ (Ω *ᵥ (fun i => (l i : ℂ)) + 2 • z)) := by
  obtain ⟨c, c₀, hc⟩ := pos_def_lower_bound h.2
  exact Summable.of_norm_bounded (summable_exp_neg_sum_abs_1.mul_left _) fun l =>
    norm_theta_term_le_prod (Ω := Ω)
    (Y := Ω.map Complex.im) (half_pos c₀) (fun x => by
      rw [mul_div_cancel₀ _ two_ne_zero]; exact hc x)
    (fun i j => by simpa using (half_pos c₀).le) (z := z)
    (fun i => (Complex.abs_im_le_norm _).trans (norm_le_pi_norm _ i)) l

def split_integer_coordinate (i : Fin g) : {m : Fin g → ℤ // m i = 0} × ℤ ≃ (Fin g → ℤ) where
  toFun p := p.1.1 + Pi.single i p.2
  invFun l := (⟨l - Pi.single i (l i), by simp⟩, l i)
  left_inv p := by ext <;> simp [p.1.2]
  right_inv l := by simp

theorem dot_mul_single_eq_mul_vec (h : Ω.IsSymm) (i : Fin g) (x : Fin g → ℂ) :
    x ⬝ᵥ Ω *ᵥ Pi.single i 1 = (Ω *ᵥ x) i := by
  rw [dot_mul_vec_comm_of_symm h, single_one_dotProduct]

theorem theta_coordinate_expansion (h : is_period_matrix Ω) (z : Fin g → ℂ) (i : Fin g) :
    riemann_theta Ω z = ∑' m : {m : Fin g → ℤ // m i = 0},
    complex_phase ((fun j => (m.1 j : ℂ)) ⬝ᵥ (Ω *ᵥ (fun j => (m.1 j : ℂ)) + 2 • z)) *
      jacobiTheta₂ (z i + (Ω *ᵥ fun j => (m.1 j : ℂ)) i) (Ω i i) := by
  rw [riemann_theta, ← (split_integer_coordinate i).tsum_eq]
  refine ((split_integer_coordinate i).summable_iff.2 (summable_theta_series_1 h z)).tsum_prod.trans
    (tsum_congr fun m => ?_)
  rw [jacobiTheta₂, ← tsum_mul_left]
  refine tsum_congr fun k => ?_
  have e : (fun j => (split_integer_coordinate i (m, k) j : ℂ)) = (fun j =>
    (m.1 j : ℂ)) + (k : ℂ) • Pi.single i 1 := by
    ext j
    by_cases e : j = i <;> simp [split_integer_coordinate, e]
  rw [Function.comp_apply, e, jacobiTheta₂_term, complex_phase, complex_phase, ← Complex.exp_add]
  simp only [mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul,
    smul_dotProduct,
    dot_mul_single_eq_mul_vec h.1, single_one_dotProduct, smul_eq_mul, two_nsmul, Pi.add_apply,
      Pi.smul_apply]
  simp only [mulVec_single_one, col_apply]
  congr 1
  push_cast
  ring

theorem theta_value_partial_inversion (s : is_period_matrix Ω) (i : Fin g) :
    ∃ (Ω' : _) (c : ℂ), is_period_matrix Ω' ∧ ‖c‖ ^ 2 = ‖Ω i i‖ ∧ c ≠ 0 ∧ ∀ a : period_coordinate_space (Fin g),
    theta_value_1 Ω' a = c * theta_value_1 Ω (Function.update a.1 i (a.2 i),
      Function.update a.2 i (-a.1 i)) := by
  obtain ⟨τ, t⟩ : ∃ τ, τ = Ω i i := ⟨_, rfl⟩
  have τ₁ : 0 < τ.im := t ▸ s.2.diag_pos (i := i)
  have τ₀ : τ ≠ 0 := by
    rintro rfl
    simp at τ₁
  obtain ⟨e, he⟩ : ∃ e : Fin g → ℂ, e = Pi.single i 1 := ⟨_, rfl⟩
  have e₁ : ∀ x, x ⬝ᵥ e = x i := fun x => by rw [he, dotProduct_single_one]
  have e₁' : ∀ x, e ⬝ᵥ x = x i := fun x => by rw [he, single_one_dotProduct]
  have e₂ : ∀ x, x ⬝ᵥ Ω *ᵥ e = (Ω *ᵥ x) i := fun x => by rw [he, dot_mul_single_eq_mul_vec s.1]
  have e₃ : e i = 1 := by simp [he]
  have e₄ : (Ω *ᵥ e) i = τ := by simp [he, t]
  obtain ⟨W, w⟩ :
    ∃ W, W = Ω - τ⁻¹ • vecMulVec (Ω *ᵥ e - e) (Ω *ᵥ e - e) - (2 : ℂ) • vecMulVec e e := ⟨_, rfl⟩
  have w₁ : ∀ x, W *ᵥ x = Ω *ᵥ x - (((Ω *ᵥ x) i - x i) / τ) • (Ω *ᵥ e - e) - (2 * x i) • e :=
    fun x => by
    rw [w, sub_mulVec, sub_mulVec, smul_mulVec, smul_mulVec, vecMulVec_mulVec, vecMulVec_mulVec,
      dotProduct_comm _ x, dotProduct_sub, e₂, e₁, e₁']
    ext j
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, MulOpposite.smul_eq_mul_unop,
      MulOpposite.unop_op]
    ring
  have w₂ : W i i = -1 / τ := by
    simp only [w, Matrix.sub_apply, Matrix.smul_apply, vecMulVec_apply, Pi.sub_apply, e₃, e₄, ← t,
      smul_eq_mul]
    field_simp
    ring
  have y : W.IsSymm := by
    rw [IsSymm, w]
    simp only [transpose_sub, transpose_smul, transpose_vecMulVec, s.1.eq]
  have S : is_period_matrix W := by
    refine ⟨y, PosDef.of_dotProduct_mulVec_pos (IsHermitian.ext fun j k =>
      congrArg Complex.im (y.apply j k))
      fun x x₀ => ?_⟩
    have q : ∀ (A : Matrix (Fin g) (Fin g) ℂ) x,
      star x ⬝ᵥ A.map Complex.im *ᵥ x = (complexify_vector_1 x ⬝ᵥ A *ᵥ complexify_vector_1 x).im :=
      fun A x => by rw [complexify_dot_im, im_mul_vec_complexify, star_trivial]
    obtain ⟨l, hl⟩ : ∃ l, (Ω *ᵥ complexify_vector_1 x) i = x i - l * τ :=
      ⟨(x i - (Ω *ᵥ complexify_vector_1 x) i) / τ, by field_simp; ring⟩
    have c : complexify_vector_1 (x + l.re • Pi.single i 1) = complexify_vector_1 x + (l.re : ℂ) • e := by
      ext j
      by_cases e : j = i <;> simp [complexify_vector_1, he, e]
    have k : star x ⬝ᵥ W.map Complex.im *ᵥ x = star (x + l.re • Pi.single i 1) ⬝ᵥ Ω.map Complex.im
      *ᵥ
        (x + l.re • Pi.single i 1) + l.im ^ 2 * τ.im := by
      rw [q, q, c, w₁]
      simp only [mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul,
        smul_dotProduct,
        dotProduct_sub, e₁, e₁', e₂, e₄, hl, smul_eq_mul, show complexify_vector_1 x i = x i from rfl,
          sub_sub_cancel_left, neg_div,
        mul_div_cancel_right₀ _ τ₀, Pi.add_apply, Pi.smul_apply]
      simp
      ring
    rw [k]
    by_cases b : l.im = 0
    · rw [b, sq, mul_zero, zero_mul, add_zero]
      refine s.2.dotProduct_mulVec_pos fun z => x₀ ?_
      rw [z, complexify_zero_2, eq_comm, add_eq_zero_iff_eq_neg] at c
      have : l = l.re := Complex.ext rfl (by simpa using b)
      rw [c, ← this, mulVec_neg, mulVec_smul, Pi.neg_apply, Pi.smul_apply, e₄, smul_eq_mul,
        eq_sub_iff_add_eq,
        neg_add_cancel, eq_comm, Complex.ofReal_eq_zero] at hl
      have := congrFun z i
      simp only [Pi.add_apply, hl, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one, zero_add,
        Pi.zero_apply] at this
      simpa [this] using z
    · have := s.2.posSemidef.dotProduct_mulVec_nonneg (x + l.re • Pi.single i 1)
      positivity
  have c₀ : (-Complex.I * τ) ^ (1 / 2 : ℂ) ≠ 0 := by simp [τ₀]
  have exists_rational_intertwiner_of_weight_vanishing : ∀ z, riemann_theta W (z - (z i / τ) • (Ω *ᵥ e - e)) =
      (-Complex.I * τ) ^ (1 / 2 : ℂ) * complex_phase (z i ^ 2 / τ) * riemann_theta Ω z := fun z => by
    rw [theta_coordinate_expansion S _ i, theta_coordinate_expansion s _ i, ← tsum_mul_left]
    refine tsum_congr fun m => ?_
    have m₀ : (fun j => (m.1 j : ℂ)) i = 0 := by simp [m.2]
    generalize (fun j => (m.1 j : ℂ)) = m at m₀
    rw [w₂, ← t, jacobiTheta₂_functional_equation _ τ, w₁]
    simp only [dotProduct_add, dotProduct_smul, dotProduct_sub, e₁, e₂, e₃, e₄, m₀, smul_eq_mul,
      two_nsmul,
      Pi.sub_apply, Pi.smul_apply, complex_phase]
    generalize (-Complex.I * τ) ^ (1 / 2 : ℂ) = c at c₀
    have : ∀ a b d j : ℂ, c * a * (b * (1 / c * d * j)) = a * b * d * j :=
      fun _ _ _ _ => by field_simp
    rw [this, ← Complex.exp_add, ← Complex.exp_add]
    congr 2 <;> push_cast <;> field_simp <;> ring
  refine ⟨W, _, S, ?_, c₀, fun a => ?_⟩
  · rw [← norm_pow, ← Complex.cpow_nat_mul, ← t]
    simp
  have p₁ : complexify_vector_1 (Function.update a.1 i (a.2 i)) = complexify_vector_1 a.1 +
    (complexify_vector_1 a.2 i - complexify_vector_1 a.1 i) • e := by
    ext j
    by_cases e : j = i <;> simp [complexify_vector_1, he, e]
  have p₂ : complexify_vector_1 (Function.update a.2 i (-a.1 i)) = complexify_vector_1 a.2 -
    (complexify_vector_1 a.2 i + complexify_vector_1 a.1 i) • e := by
    ext j
    by_cases e : j = i <;> simp [complexify_vector_1, he, e]
  simp only [theta_value_1, period_vector, p₁, p₂]
  generalize complexify_vector_1 a.1 = p
  generalize complexify_vector_1 a.2 = q
  obtain ⟨z, hz⟩ : ∃ z, z = Ω *ᵥ (p + (q i - p i) • e) + (q - (q i + p i) • e) := ⟨_, rfl⟩
  have z₁ : z i = (Ω *ᵥ p) i - p i + (q i - p i) * τ := by
    simp only [hz, mulVec_add, mulVec_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, e₃, e₄,
      smul_eq_mul]
    ring
  have z₂ : W *ᵥ p + q = z - (z i / τ) • (Ω *ᵥ e - e) := by
    rw [z₁, add_div, mul_div_cancel_right₀ _ τ₀, w₁, hz, mulVec_add, mulVec_smul]
    module
  rw [← hz, z₂, exists_rational_intertwiner_of_weight_vanishing, mul_assoc, mul_left_comm, ← mul_assoc (complex_phase _), ← complex_phase_add]
  congr 3
  simp only [add_dotProduct, dotProduct_sub, dotProduct_smul, smul_dotProduct, e₁, e₁', e₂,
    smul_eq_mul, z₁]
  field_simp
  ring

end ExplicitBounds_1.ArithmeticLinearAlgebra.operator_compatibility.Cone

end

end
