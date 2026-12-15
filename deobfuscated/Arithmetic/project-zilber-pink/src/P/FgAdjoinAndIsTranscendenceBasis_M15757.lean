import P.PolynomialExpressionBoundMapOfMonomial_M54694

set_option autoImplicit false

noncomputable section
namespace SiegelGeometry.Count_1.is_dependent_over_set
open Matrix

section ring
variable {𝒜 : Type} [Ring 𝒜] [Algebra ℂ 𝒜]

def preserves_product_and_polynomial (φ : 𝒜 →ₗ[ℂ] 𝒜) (U : 𝒜) : Prop := ∀ Y,
  (U * Y * (1 - U) = 0 → U * φ Y * (1 - U) = 0) ∧
  (U * Y = 0 ∧ Y * (1 - U) = 0 → U * φ Y = 0 ∧ φ Y * (1 - U) = 0)

def adjoint_commutator_estimate (φ : 𝒜 →ₗ[ℂ] 𝒜) : 𝒜 →ₗ[ℂ] 𝒜 →ₗ[ℂ] 𝒜 :=
  LinearMap.mk₂ ℂ (fun N Y => φ (N * Y - Y * N) - (N * φ Y - φ Y * N))
    (fun N N' Y => by simp only [add_mul, mul_add, map_sub, map_add]; abel)
    (fun a N Y => by simp only [smul_mul_assoc, mul_smul_comm, map_sub, map_smul, smul_sub])
    (fun N Y Y' => by simp only [add_mul, mul_add, map_sub, map_add]; abel)
    (fun a N Y => by simp only [smul_mul_assoc, mul_smul_comm, map_sub, map_smul, smul_sub])

theorem adjoint_commutator_estimate_eq (φ : 𝒜 →ₗ[ℂ] 𝒜) (N Y : 𝒜) :
    adjoint_commutator_estimate φ N Y = φ (N * Y - Y * N) - (N * φ Y - φ Y * N) := rfl

theorem mat_110 {x : 𝒜} (h : x + x = 0) : x = 0 := by
  have : x = (2⁻¹ : ℂ) • (x + x) := by
    rw [← two_smul ℂ x, smul_smul]
    norm_num
  rw [this, h, smul_zero]

theorem preserves_product_and_polynomial_sub (φ : 𝒜 →ₗ[ℂ] 𝒜) (U E : 𝒜) (hE : E * E = 0) (h_mem_1709 : U * E = E) (h_le_374 : E * U = 0)
    (hc : ∀ Y, adjoint_commutator_estimate φ E Y = 0) (h : preserves_product_and_polynomial φ U) : preserves_product_and_polynomial φ (U - E) := by
  have hb : ∀ Y, φ (E * Y - Y * E) = E * φ Y - φ Y * E := fun Y => sub_eq_zero.1 (hc Y)
  have h1 : ∀ Y, φ (E * Y * E) = E * φ Y * E := by
    intro Y
    have a := hb (E * Y - Y * E)
    have e : E * (E * Y - Y * E) - (E * Y - Y * E) * E = -(E * Y * E + E * Y * E) := by
      linear_combination (norm := noncomm_ring) hE * Y + Y * hE
    rw [e, map_neg, map_add, hb] at a
    refine sub_eq_zero.1 (mat_110 ?_)
    linear_combination (norm := noncomm_ring) -a - hE * φ Y - φ Y * hE
  have h2 : ∀ Y, φ ((1 - E) * Y * (1 + E)) = (1 - E) * φ Y * (1 + E) := by
    intro Y
    have e : (1 - E) * Y * (1 + E) = Y - (E * Y - Y * E) - E * Y * E := by noncomm_ring
    rw [e, map_sub, map_sub, hb, h1]
    noncomm_ring
  have e1 : U - E = U * (1 - E) := by linear_combination (norm := noncomm_ring) h_mem_1709
  have e2 : 1 - (U - E) = (1 + E) * (1 - U) := by linear_combination (norm := noncomm_ring) h_le_374
  intro Y
  obtain ⟨a, b⟩ := h ((1 - E) * Y * (1 + E))
  rw [h2] at a b
  rw [e2, e1]
  refine ⟨fun k => ?_, fun k => ?_⟩
  · have := a (by linear_combination (norm := noncomm_ring) k)
    linear_combination (norm := noncomm_ring) this
  · obtain ⟨evr_100, blm_100⟩ := b ⟨by linear_combination (norm := noncomm_ring) k.1 * (1 + E),
      by linear_combination (norm := noncomm_ring) (1 - E) * k.2⟩
    exact ⟨by linear_combination (norm := noncomm_ring) evr_100 * (1 - E) + U * (1 - E) * φ Y * hE,
      by linear_combination (norm := noncomm_ring) (1 + E) * blm_100 + hE * (φ Y * (1 + E) * (1 - U))⟩

theorem preserves_product_and_polynomial_map (φ : 𝒜 →ₗ[ℂ] 𝒜) (σ : 𝒜 →+* 𝒜) (hσ : ∀ Y, σ (σ Y) = Y) (hφ : ∀ Y, φ (σ Y) = σ (φ Y))
    (U : 𝒜) (h : preserves_product_and_polynomial φ U) : preserves_product_and_polynomial φ (σ U) := by
  intro Y
  obtain ⟨a, b⟩ := h (σ Y)
  refine ⟨fun k => ?_, fun k => ?_⟩
  · have := congrArg σ (a (by simpa [hσ] using congrArg σ k))
    simpa [hσ, hφ] using this
  · obtain ⟨evr_100, blm_100⟩ := b ⟨by simpa [hσ] using congrArg σ k.1, by simpa [hσ] using congrArg σ k.2⟩
    exact ⟨by simpa [hσ, hφ] using congrArg σ evr_100, by simpa [hσ, hφ] using congrArg σ blm_100⟩

theorem adjoint_commutator_estimate_eq_zero (φ : 𝒜 →ₗ[ℂ] 𝒜) (U U' G N : 𝒜) (hU : U * U = U) (hU' : U' * U' = U')
    (ha : 1 + N = (1 - U) * G * U') (hb : 1 - N = -((1 - U') * G * U)) (h : preserves_product_and_polynomial φ U) (h' : preserves_product_and_polynomial φ U')
    (Y : 𝒜) : adjoint_commutator_estimate φ N Y = 0 := by
  have u1 : U * (1 + N) = 0 := by
    rw [ha]; linear_combination (norm := noncomm_ring) -(hU * (G * U'))
  have mem_subfield_of_algebraic_sequence : (1 - N) * (1 - U) = 0 := by
    rw [hb]; linear_combination (norm := noncomm_ring) ((1 - U') * G) * hU
  have triple_sub_one_mul_eq_zero : U' * (1 - N) = 0 := by
    rw [hb]; linear_combination (norm := noncomm_ring) hU' * (G * U)
  have u4 : (1 + N) * (1 - U') = 0 := by
    rw [ha]; linear_combination (norm := noncomm_ring) -(((1 - U) * G) * hU')
  obtain ⟨p1, p2⟩ := (h ((1 + N) * Y * (1 - N))).2
    ⟨by linear_combination (norm := noncomm_ring) u1 * (Y * (1 - N)),
      by linear_combination (norm := noncomm_ring) ((1 + N) * Y) * mem_subfield_of_algebraic_sequence⟩
  obtain ⟨bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := (h' ((1 - N) * Y * (1 + N))).2
    ⟨by linear_combination (norm := noncomm_ring) triple_sub_one_mul_eq_zero * (Y * (1 + N)),
      by linear_combination (norm := noncomm_ring) ((1 - N) * Y) * u4⟩
  have r1 := (h ((1 + N) * Y * (1 + N) + (1 - N) * Y * (1 - N))).1 (by
    linear_combination (norm := noncomm_ring) u1 * (Y * (1 + N) * (1 - U)) + (U * (1 - N) * Y) * mem_subfield_of_algebraic_sequence)
  have r2 := (h' ((1 + N) * Y * (1 + N) + (1 - N) * Y * (1 - N))).1 (by
    linear_combination (norm := noncomm_ring) triple_sub_one_mul_eq_zero * (Y * (1 - N) * (1 - U')) + (U' * (1 + N) * Y) * u4)
  have e1 : φ Y + φ Y + φ Y + φ Y = φ ((1 + N) * Y * (1 - N)) + φ ((1 - N) * Y * (1 + N)) +
      φ ((1 + N) * Y * (1 + N) + (1 - N) * Y * (1 - N)) := by
    simp only [← map_add]
    congr 1
    noncomm_ring
  have e2 : φ (N * Y - Y * N) + φ (N * Y - Y * N) =
      φ ((1 + N) * Y * (1 - N)) - φ ((1 - N) * Y * (1 + N)) := by
    rw [← map_add, ← map_sub]
    congr 1
    noncomm_ring
  generalize φ ((1 + N) * Y * (1 - N)) = rational_matrix_subspace_power_bounds at *
  generalize φ ((1 - N) * Y * (1 + N)) = polynomial_identity_property_1 at *
  generalize φ ((1 + N) * Y * (1 + N) + (1 - N) * Y * (1 - N)) = ScaledDerivationConditions at *
  have a1 : (1 - N) * rational_matrix_subspace_power_bounds = 0 := by
    rw [hb]; linear_combination (norm := noncomm_ring) -(((1 - U') * G) * p1)
  have a2 : rational_matrix_subspace_power_bounds * (1 + N) = 0 := by
    rw [ha]; linear_combination (norm := noncomm_ring) p2 * (G * U')
  have evr_100 : (1 + N) * polynomial_identity_property_1 = 0 := by
    rw [ha]; linear_combination (norm := noncomm_ring) ((1 - U) * G) * bracket_quadratic_form_le
  have blm_100 : polynomial_identity_property_1 * (1 - N) = 0 := by
    rw [hb]; linear_combination (norm := noncomm_ring) -(definable_formula_exists_arrays * (G * U))
  have c1 : (1 - N) * ScaledDerivationConditions * (1 + N) = 0 := by
    rw [ha, hb]; linear_combination (norm := noncomm_ring) -(((1 - U') * G) * r1 * (G * U'))
  have c2 : (1 + N) * ScaledDerivationConditions * (1 - N) = 0 := by
    rw [ha, hb]; linear_combination (norm := noncomm_ring) -(((1 - U) * G) * r2 * (G * U))
  have curve_point_vanishing_of_fiber_hypotheses : N * ScaledDerivationConditions - ScaledDerivationConditions * N = 0 := mat_110 (by linear_combination (norm := noncomm_ring) c2 - c1)
  refine mat_110 (mat_110 ?_)
  rw [adjoint_commutator_estimate_eq]
  linear_combination (norm := noncomm_ring) e2 + e2 - N * e1 + e1 * N + a1 + a2 - evr_100 - blm_100 - curve_point_vanishing_of_fiber_hypotheses

theorem off_diagonal_corner_vanishing (φ : 𝒜 →ₗ[ℂ] 𝒜) (U : 𝒜) (hU : U * U = U) : preserves_product_and_polynomial φ U ↔
    ∀ Y, U * φ (Y - U * Y * (1 - U)) * (1 - U) = 0 ∧ U * φ ((1 - U) * Y * U) = 0 ∧
      φ ((1 - U) * Y * U) * (1 - U) = 0 := by
  refine ⟨fun h Y => ⟨(h _).1 ?_, (h _).2 ⟨?_, ?_⟩⟩, fun h Y => ⟨fun k => ?_, fun k => ?_⟩⟩
  · linear_combination (norm := noncomm_ring) -(hU * (Y * (1 - U) * (1 - U))) - (U * Y) * hU
  · linear_combination (norm := noncomm_ring) -(hU * (Y * U))
  · linear_combination (norm := noncomm_ring) -(((1 - U) * Y) * hU)
  · have := (h Y).1
    rwa [k, sub_zero] at this
  · have e : (1 - U) * Y * U = Y := by linear_combination (norm := noncomm_ring) -(k.1 * U) - k.2
    have := (h Y).2
    rwa [e] at this

end ring

section mat
variable {n : Type} [Fintype n] [DecidableEq n]

def congruent_twisted_action_condition (d : (n × n) × (n × n) → ℂ) : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ where
  toFun Y := Matrix.of fun i j => ∑ q : n × n, d ((i, j), q) * Y q.1 q.2
  map_add' Y Y' := by
    ext i j
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' a Y := by
    ext i j
    simp [Finset.mul_sum, mul_left_comm]

theorem transfer_of_finite_expansion (P : Matrix n n ℂ → Prop) (log_height_add_le_of_finrank_le : ∀ Y Y', P Y → P Y' → P (Y + Y'))
    (eval2_smul_of_is_homogeneous : ∀ (a : ℂ) Y, P Y → P (a • Y)) (h0 : P 0) (h : ∀ q : n × n, P (single q.1 q.2 1))
    (Y : Matrix n n ℂ) : P Y := by
  refine Matrix.induction_on' Y h0 log_height_add_le_of_finrank_le fun i j x => ?_
  have := eval2_smul_of_is_homogeneous x _ (h (i, j))
  rwa [Matrix.smul_single, smul_eq_mul, mul_one] at this

def has_normalized_inverse_data (A : Matrix n n ℂ) (x : ℝ) : Prop := 0 ≤ x ∧ ∀ i j, ‖A i j‖ ≤ x

omit [DecidableEq n] in
theorem has_normalized_inverse_data.mul {A B : Matrix n n ℂ} {x y : ℝ} (h : has_normalized_inverse_data A x) (h' : has_normalized_inverse_data B y) :
    has_normalized_inverse_data (A * B) (Fintype.card n * (x * y)) := by
  refine ⟨mul_nonneg (Nat.cast_nonneg _) (mul_nonneg h.1 h'.1), fun i j => ?_⟩
  rw [Matrix.mul_apply]
  calc _ ≤ ∑ k, ‖A i k * B k j‖ := norm_sum_le _ _
    _ ≤ ∑ _k : n, x * y := Finset.sum_le_sum fun k _ => by
        rw [norm_mul]
        exact mul_le_mul (h.2 i k) (h'.2 k j) (norm_nonneg _) h.1
    _ = _ := by simp

omit [Fintype n] [DecidableEq n] in
theorem has_normalized_inverse_data.fg_adjoin_and_is_transcendence_basis {A B : Matrix n n ℂ} {x y : ℝ} (h : has_normalized_inverse_data A x) (h' : has_normalized_inverse_data B y) : has_normalized_inverse_data (A - B) (x + y) :=
  ⟨add_nonneg h.1 h'.1, fun i j => (norm_sub_le _ _).trans (add_le_add (h.2 i j) (h'.2 i j))⟩

omit [DecidableEq n] in
theorem has_normalized_inverse_data.cont_diff_at_complex_linear_apply {d : (n × n) × (n × n) → ℂ} {Y : Matrix n n ℂ} {T y : ℝ} (hT : 0 ≤ T)
    (hd : ∀ e, ‖d e‖ ≤ T) (h : has_normalized_inverse_data Y y) : has_normalized_inverse_data (congruent_twisted_action_condition d Y) (Fintype.card (n × n) * (T * y)) := by
  refine ⟨mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hT h.1), fun i j => ?_⟩
  calc _ ≤ ∑ q : n × n, ‖d ((i, j), q) * Y q.1 q.2‖ := norm_sum_le _ _
    _ ≤ ∑ _q : n × n, T * y := Finset.sum_le_sum fun q _ => by
        rw [norm_mul]
        exact mul_le_mul (hd _) (h.2 _ _) (norm_nonneg _) hT
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]

omit [Fintype n] [DecidableEq n] in
theorem normalized_inverse_of_binary_entries {A : Matrix n n ℂ} (h : ∀ i j, A i j = 0 ∨ A i j = 1) : has_normalized_inverse_data A 1 :=
  ⟨zero_le_one, fun i j => by rcases h i j with e | e <;> simp [e]⟩

omit [Fintype n] in
theorem single_matrix_entry_zero_or_one (q : n × n) (i j : n) :
    (single q.1 q.2 1 : Matrix n n ℂ) i j = 0 ∨ (single q.1 q.2 1 : Matrix n n ℂ) i j = 1 := by
  rw [Matrix.single_apply]
  split_ifs <;> simp

omit [Fintype n] in
theorem identity_matrix_entry_zero_or_one (i j : n) : (1 : Matrix n n ℂ) i j = 0 ∨ (1 : Matrix n n ℂ) i j = 1 := by
  rw [Matrix.one_apply]
  split_ifs <;> simp

theorem norm_twisted_matrix_entry_le {d : (n × n) × (n × n) → ℂ} {N : Matrix n n ℂ} {T b : ℝ} (hT : 0 ≤ T)
    (hd : ∀ e, ‖d e‖ ≤ T) (h : has_normalized_inverse_data N b) (q : n × n) (i j : n) :
    ‖adjoint_commutator_estimate (congruent_twisted_action_condition d) N (single q.1 q.2 1) i j‖ ≤ 4 * Fintype.card (n × n) * Fintype.card n * b * T := by
  have hY := normalized_inverse_of_binary_entries (single_matrix_entry_zero_or_one q)
  have := (((h.mul hY).fg_adjoin_and_is_transcendence_basis (hY.mul h)).cont_diff_at_complex_linear_apply hT hd).fg_adjoin_and_is_transcendence_basis
    ((h.mul (hY.cont_diff_at_complex_linear_apply hT hd)).fg_adjoin_and_is_transcendence_basis ((hY.cont_diff_at_complex_linear_apply hT hd).mul h))
  exact (this.2 i j).trans_eq (by ring)

variable {X : Type} (𝓡 : Subring (X → ℂ))

def theta_conjugation_relation (A : X → Matrix n n ℂ) : Prop := ∀ i j, (fun x => A x i j) ∈ 𝓡

variable {𝓡}

omit [DecidableEq n] in
theorem theta_conjugation_relation.mul {A B : X → Matrix n n ℂ} (h : theta_conjugation_relation 𝓡 A) (h' : theta_conjugation_relation 𝓡 B) : theta_conjugation_relation 𝓡 fun x => A x * B x := by
  intro i j
  have := sum_mem (S := 𝓡) (t := Finset.univ) fun k _ => mul_mem (h i k) (h' k j)
  convert this using 1
  funext x
  simp [Matrix.mul_apply]

omit [Fintype n] [DecidableEq n] in
theorem theta_conjugation_relation.fg_adjoin_and_is_transcendence_basis {A B : X → Matrix n n ℂ} (h : theta_conjugation_relation 𝓡 A) (h' : theta_conjugation_relation 𝓡 B) : theta_conjugation_relation 𝓡 fun x => A x - B x :=
  fun i j => sub_mem (h i j) (h' i j)

omit [DecidableEq n] in
theorem theta_conjugation_relation.cont_diff_at_complex_linear_apply {d : X → (n × n) × (n × n) → ℂ} {Y : X → Matrix n n ℂ}
    (hd : ∀ e, (fun x => d x e) ∈ 𝓡) (h : theta_conjugation_relation 𝓡 Y) : theta_conjugation_relation 𝓡 fun x => congruent_twisted_action_condition (d x) (Y x) := by
  intro i j
  have := sum_mem (S := 𝓡) (t := Finset.univ) fun (q : n × n) _ => mul_mem (hd ((i, j), q)) (h q.1 q.2)
  convert this using 1
  funext x
  simp [congruent_twisted_action_condition]

omit [Fintype n] [DecidableEq n] in
theorem theta_relation_of_binary_matrix {A : Matrix n n ℂ} (h : ∀ i j, A i j = 0 ∨ A i j = 1) : theta_conjugation_relation 𝓡 fun _ => A := by
  intro i j
  rcases h i j with e | e <;> simp only [e]
  · exact zero_mem 𝓡
  · exact one_mem 𝓡

end mat

variable {g K : ℕ}

abbrev two_mul_I_ne_zero (g : ℕ) := Fin g ⊕ Fin g
abbrev genus_index (g : ℕ) := (two_mul_I_ne_zero g × two_mul_I_ne_zero g) × (two_mul_I_ne_zero g × two_mul_I_ne_zero g)

def block_sum_equiv : Matrix (Fin g) (Fin g) ℂ →ₗ[ℂ] Matrix (two_mul_I_ne_zero g) (two_mul_I_ne_zero g) ℂ where
  toFun s := fromBlocks 0 s 0 0
  map_add' s t := by simp [fromBlocks_add]
  map_smul' a s := by simp [fromBlocks_smul]

def period_block_projection (τ : Matrix (Fin g) (Fin g) ℂ) : Matrix (two_mul_I_ne_zero g) (two_mul_I_ne_zero g) ℂ := fromBlocks 1 (-τ) 0 0

theorem block_sum_eq_upper_right (s : Matrix (Fin g) (Fin g) ℂ) : block_sum_equiv s = fromBlocks 0 s 0 0 := rfl

theorem period_projection_add (τ s : Matrix (Fin g) (Fin g) ℂ) : period_block_projection (τ + s) = period_block_projection τ - block_sum_equiv s := by
  rw [eq_sub_iff_add_eq, period_block_projection, period_block_projection, block_sum_eq_upper_right, fromBlocks_add]
  simp

theorem period_projection_mul (τ σ : Matrix (Fin g) (Fin g) ℂ) : period_block_projection τ * period_block_projection σ = period_block_projection σ := by
  simp [period_block_projection, fromBlocks_multiply]

theorem period_projection_mul_block_sum (τ s : Matrix (Fin g) (Fin g) ℂ) : period_block_projection τ * block_sum_equiv s = block_sum_equiv s := by
  simp [period_block_projection, block_sum_eq_upper_right, fromBlocks_multiply]

theorem block_sum_mul_period_projection_eq_zero (τ s : Matrix (Fin g) (Fin g) ℂ) : block_sum_equiv s * period_block_projection τ = 0 := by
  simp [period_block_projection, block_sum_eq_upper_right, fromBlocks_multiply]

theorem block_sum_mul_eq_zero (s t : Matrix (Fin g) (Fin g) ℂ) : block_sum_equiv s * block_sum_equiv t = 0 := by
  simp [block_sum_eq_upper_right, fromBlocks_multiply]

theorem period_projection_zero_entry_zero_or_one (i j : two_mul_I_ne_zero g) : period_block_projection (0 : Matrix (Fin g) (Fin g) ℂ) i j = 0 ∨
    period_block_projection (0 : Matrix (Fin g) (Fin g) ℂ) i j = 1 := by
  rcases i with i | i <;> rcases j with j | j
  · exact identity_matrix_entry_zero_or_one i j
  all_goals simp [period_block_projection]

theorem normalized_inverse_data_block_sum {s : Matrix (Fin g) (Fin g) ℂ} {x : ℝ} (h : has_normalized_inverse_data s x) : has_normalized_inverse_data (block_sum_equiv s) x := by
  refine ⟨h.1, ?_⟩
  rintro (i | i) (j | j) <;> simp [block_sum_eq_upper_right, h.1, h.2]

theorem theta_conjugation_block_sum {X : Type} {𝓡 : Subring (X → ℂ)} {s : X → Matrix (Fin g) (Fin g) ℂ} (h : theta_conjugation_relation 𝓡 s) :
    theta_conjugation_relation 𝓡 fun x => block_sum_equiv (s x) := by
  rintro (i | i) (j | j)
  · exact zero_mem 𝓡
  · exact h i j
  · exact zero_mem 𝓡
  · exact zero_mem 𝓡

theorem exists_bounded_inverse_1 (y : Matrix (Fin g) (Fin g) ℝ) (c : ℝ) (hc : 0 < c)
    (h : ∀ m : Fin g → ℝ, c * ∑ a, m a ^ 2 ≤ m ⬝ᵥ y *ᵥ m) :
    ∃ y' : Matrix (Fin g) (Fin g) ℝ, y * y' = 1 ∧ y' * y = 1 ∧ ∀ a b, |y' a b| ≤ 1 / c := by
  have hs : ∀ (m : Fin g → ℝ) a, c * m a ^ 2 ≤ m ⬝ᵥ y *ᵥ m := fun m a =>
    (mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun a => m a ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ a)) hc.le).trans (h m)
  have dif_105 : IsUnit y.det := by
    refine Ne.isUnit fun h0 => ?_
    obtain ⟨m, hm, hz⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    apply hm
    funext a
    have := hs m a
    rw [hz, dotProduct_zero] at this
    have h2 : m a ^ 2 ≤ 0 := by
      by_contra h3
      nlinarith
    exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h2 (sq_nonneg _))
  refine ⟨y⁻¹, mul_nonsing_inv y dif_105, nonsing_inv_mul y dif_105, fun a b => ?_⟩
  have e : (y⁻¹ *ᵥ Pi.single b 1) ⬝ᵥ y *ᵥ (y⁻¹ *ᵥ Pi.single b 1) = y⁻¹ b b := by
    rw [mulVec_mulVec, mul_nonsing_inv y dif_105, one_mulVec, dotProduct_single]
    simp
  have h1 := hs (y⁻¹ *ᵥ Pi.single b 1) a
  have h2 := hs (y⁻¹ *ᵥ Pi.single b 1) b
  rw [e] at h1 h2
  simp only [mulVec_single_one, col_apply] at h1 h2
  have h3 : c * y⁻¹ b b ≤ 1 := by
    by_contra h4
    have : 0 < y⁻¹ b b := by
      by_contra h5
      nlinarith
    nlinarith
  rw [le_div_iff₀ hc, ← abs_of_pos hc, ← abs_mul, ← sq_le_one_iff_abs_le_one]
  nlinarith

theorem twisted_action_preserves_polynomial (d : genus_index g → ℤ) (τ : Matrix (Fin g) (Fin g) ℂ) (c : ℝ) (hc : 0 < c)
    (twisted_real_part_cosine_bound : ∀ a b, |(τ a b).re| ≤ 1)
    (has_fderiv_at_im_of_has_deriv_at : ∀ m : Fin g → ℝ, c * ∑ a, m a ^ 2 ≤ m ⬝ᵥ τ.map Complex.im *ᵥ m)
    (h : preserves_product_and_polynomial (congruent_twisted_action_condition fun e => (d e : ℂ)) (period_block_projection τ)) :
    ∃ N, has_normalized_inverse_data N (1 + Fintype.card (two_mul_I_ne_zero g) * (Fintype.card (two_mul_I_ne_zero g) * (3 * (1 / c)) * 2)) ∧
      ∀ Y, adjoint_commutator_estimate (congruent_twisted_action_condition fun e => (d e : ℂ)) (block_sum_equiv τ) Y = adjoint_commutator_estimate (congruent_twisted_action_condition fun e => (d e : ℂ)) N Y := by
  obtain ⟨y', h1, h2, h3⟩ := exists_bounded_inverse_1 _ c hc has_fderiv_at_im_of_has_deriv_at
  let x : Matrix (Fin g) (Fin g) ℂ := (τ.map Complex.re).map Complex.ofRealHom
  let H : Matrix (Fin g) (Fin g) ℂ := Complex.I • (τ.map Complex.im).map Complex.ofRealHom
  let H' : Matrix (Fin g) (Fin g) ℂ := (-Complex.I) • y'.map Complex.ofRealHom
  have hH : H * H' = 1 := by
    simp only [H, H', smul_mul_assoc, mul_smul_comm, smul_smul, ← Matrix.map_mul, h1]
    simp
  have h_le_7456 : H' * H = 1 := by
    simp only [H, H', smul_mul_assoc, mul_smul_comm, smul_smul, ← Matrix.map_mul, h2]
    simp
  have e1 : τ = x + H := by
    ext a b
    simp [x, H, mul_comm Complex.I]
  have e2 : (starRingEnd ℂ).mapMatrix (period_block_projection τ) = period_block_projection (x + -H) := by
    ext (a | a) (b | b)
    · simp [period_block_projection, one_apply, apply_ite]
    · apply Complex.ext <;> simp [period_block_projection, x, H]
    · simp [period_block_projection]
    · simp [period_block_projection]
  have h' := preserves_product_and_polynomial_map _ (starRingEnd ℂ).mapMatrix (fun Y => by ext a b; simp)
    (fun Y => by ext a b; simp [congruent_twisted_action_condition]) _ h
  rw [e2] at h'
  let G : Matrix (two_mul_I_ne_zero g) (two_mul_I_ne_zero g) ℂ := fromBlocks 0 0 H' 0
  have g1 : block_sum_equiv H * G = period_block_projection 0 := by simp [G, period_block_projection, block_sum_eq_upper_right, fromBlocks_multiply, hH]
  have g2 : G * block_sum_equiv H = 1 - period_block_projection 0 := by
    rw [eq_sub_iff_add_eq, ← fromBlocks_one]
    simp [G, period_block_projection, block_sum_eq_upper_right, fromBlocks_multiply, h_le_7456, fromBlocks_add]
  have shifted_commutator_sandwich_eq_zero := period_projection_mul 0 x
  have mul_106 := period_projection_mul x 0
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection := period_projection_mul_block_sum 0 H
  have hz := adjoint_commutator_estimate_eq_zero _ (period_block_projection τ) (period_block_projection (x + -H)) G ((1 - period_block_projection x) * G * period_block_projection x + block_sum_equiv H) (period_projection_mul _ _) (period_projection_mul _ _)
    (by
      rw [e1, period_projection_add, period_projection_add, map_neg]
      linear_combination (norm := noncomm_ring)
        -((1 - period_block_projection x) * g2) - g1 * (period_block_projection x + block_sum_equiv H) - shifted_commutator_sandwich_eq_zero - mul_106 - ad_mul_vec_eq_inclusion_mul_ad_mul_projection)
    (by
      rw [e1, period_projection_add, period_projection_add, map_neg]
      linear_combination (norm := noncomm_ring)
        -((1 - period_block_projection x) * g2) - g1 * (period_block_projection x - block_sum_equiv H) - shifted_commutator_sandwich_eq_zero - mul_106 + ad_mul_vec_eq_inclusion_mul_ad_mul_projection) h h'
  have uniform_arithmetic_bounds : has_normalized_inverse_data (block_sum_equiv x) 1 := normalized_inverse_data_block_sum ⟨zero_le_one, fun a b => by simpa [x] using twisted_real_part_cosine_bound a b⟩
  have h_loc_2271 : has_normalized_inverse_data (period_block_projection x) (1 + 1) := by
    rw [← zero_add x, period_projection_add]
    exact (normalized_inverse_of_binary_entries period_projection_zero_entry_zero_or_one).fg_adjoin_and_is_transcendence_basis uniform_arithmetic_bounds
  have bG : has_normalized_inverse_data G (1 / c) := by
    refine ⟨by positivity, ?_⟩
    rintro (a | a) (b | b)
    · simp [G, hc.le]
    · simp [G, hc.le]
    · simpa [G, H'] using h3 a b
    · simp [G, hc.le]
  refine ⟨block_sum_equiv x - (1 - period_block_projection x) * G * period_block_projection x, ?_, fun Y => ?_⟩
  · have := uniform_arithmetic_bounds.fg_adjoin_and_is_transcendence_basis (((((normalized_inverse_of_binary_entries identity_matrix_entry_zero_or_one).fg_adjoin_and_is_transcendence_basis h_loc_2271)).mul bG).mul h_loc_2271)
    convert this using 1
    ring
  · have : block_sum_equiv τ = (block_sum_equiv x - (1 - period_block_projection x) * G * period_block_projection x) + ((1 - period_block_projection x) * G * period_block_projection x + block_sum_equiv H) := by
      rw [e1, map_add]
      abel
    rw [this, map_add, LinearMap.add_apply, hz, add_zero]

theorem lift_eq_sum_outer_products (w : Fin K → Fin g → ℤ) (s : Fin K → ℂ) :
    local_component_lifting w s = ∑ j, s j • Matrix.of fun a b => (w j a : ℂ) * (w j b : ℂ) := by
  ext a b
  simp [local_component_lifting, Matrix.sum_apply]

theorem local_lifting_add (w : Fin K → Fin g → ℤ) (s t : Fin K → ℂ) : local_component_lifting w (s + t) = local_component_lifting w s + local_component_lifting w t := by
  simp only [lift_eq_sum_outer_products, Pi.add_apply, add_smul, Finset.sum_add_distrib]

theorem exists_linear_fraction_lifting (w : Fin K → Fin g → ℤ) (c : ℝ) (hc : 0 < c) : ∃ c₁ : ℝ, 1 ≤ c₁ ∧
    ∀ (d : genus_index g → ℤ) (T : ℝ), 1 ≤ T → (∀ e, |(d e : ℝ)| ≤ T) → ∃ A : genus_index g → Fin K → ℤ,
      (∀ k j, |(A k j : ℝ)| ≤ c₁ * T) ∧
      (∀ s ζ, polynomial_expression_bound_map_of_monomials A s = 0 → preserves_product_and_polynomial (congruent_twisted_action_condition fun e => (d e : ℂ)) (period_block_projection (local_component_lifting w ζ)) →
        preserves_product_and_polynomial (congruent_twisted_action_condition fun e => (d e : ℂ)) (period_block_projection (local_component_lifting w (ζ + s)))) ∧
      ∀ ζ, (∀ a b, |(local_component_lifting w ζ a b).re| ≤ 1) →
        (∀ m : Fin g → ℝ, c * ∑ a, m a ^ 2 ≤ m ⬝ᵥ (local_component_lifting w ζ).map Complex.im *ᵥ m) →
        preserves_product_and_polynomial (congruent_twisted_action_condition fun e => (d e : ℂ)) (period_block_projection (local_component_lifting w ζ)) → ‖polynomial_expression_bound_map_of_monomials A ζ‖ ≤ c₁ * T := by
  let W : Fin K → Matrix (Fin g) (Fin g) ℂ := fun j => Matrix.of fun a b => (w j a : ℂ) * (w j b : ℂ)
  obtain ⟨b₁, hb₁, hW⟩ : ∃ b₁ : ℝ, 0 ≤ b₁ ∧ ∀ j a b, ‖W j a b‖ ≤ b₁ :=
    ⟨‖fun p : Fin K × Fin g × Fin g => W p.1 p.2.1 p.2.2‖, norm_nonneg _, fun j a b =>
      norm_le_pi_norm (fun p : Fin K × Fin g × Fin g => W p.1 p.2.1 p.2.2) (j, a, b)⟩
  obtain ⟨b₂, hb₂, antilinear_part_eq⟩ : ∃ b₂ : ℝ, 0 ≤ b₂ ∧
    1 + Fintype.card (two_mul_I_ne_zero g) * (Fintype.card (two_mul_I_ne_zero g) * (3 * (1 / c)) * 2) = b₂ := ⟨_, by positivity, rfl⟩
  obtain ⟨n₀, hn₀, en⟩ : ∃ n₀ : ℝ, 0 ≤ n₀ ∧
    4 * Fintype.card (two_mul_I_ne_zero g × two_mul_I_ne_zero g) * Fintype.card (two_mul_I_ne_zero g) = n₀ := ⟨_, by positivity, rfl⟩
  have p1 : 0 ≤ n₀ * b₁ := by positivity
  have p2 : 0 ≤ n₀ * b₂ := by positivity
  refine ⟨1 + n₀ * b₁ + n₀ * b₂, by linarith, fun d T hT hd => ?_⟩
  have adj_101 : 0 ≤ T := by linarith
  have hd' : ∀ e, ‖(d e : ℂ)‖ ≤ T := fun e => by simpa [Complex.norm_intCast] using hd e
  have hint : ∀ (k : genus_index g) j, ∃ z : ℤ, (z : ℂ) =
      adjoint_commutator_estimate (congruent_twisted_action_condition fun e => (d e : ℂ)) (block_sum_equiv (W j)) (single k.1.1 k.1.2 1) k.2.1 k.2.2 := by
    intro k j
    let 𝓡 : Subring (Unit → ℂ) := (Int.castRingHom (Unit → ℂ)).range
    have a1 : theta_conjugation_relation 𝓡 fun _ => block_sum_equiv (W j) := theta_conjugation_block_sum fun a b => ⟨w j a * w j b, by funext u; simp [W]⟩
    have a2 : theta_conjugation_relation 𝓡 fun _ => (single k.1.1 k.1.2 1 : Matrix (two_mul_I_ne_zero g) (two_mul_I_ne_zero g) ℂ) := theta_relation_of_binary_matrix (single_matrix_entry_zero_or_one k.1)
    have a3 : ∀ e, (fun _ : Unit => (d e : ℂ)) ∈ 𝓡 := fun e => ⟨d e, rfl⟩
    obtain ⟨z, hz⟩ := (theta_conjugation_relation.cont_diff_at_complex_linear_apply a3 ((a1.mul a2).fg_adjoin_and_is_transcendence_basis (a2.mul a1))).fg_adjoin_and_is_transcendence_basis
      ((a1.mul (theta_conjugation_relation.cont_diff_at_complex_linear_apply a3 a2)).fg_adjoin_and_is_transcendence_basis ((theta_conjugation_relation.cont_diff_at_complex_linear_apply a3 a2).mul a1)) k.2.1 k.2.2
    exact ⟨z, congrFun hz ()⟩
  choose A hA using hint
  have hl : ∀ s k, polynomial_expression_bound_map_of_monomials A s k =
      adjoint_commutator_estimate (congruent_twisted_action_condition fun e => (d e : ℂ)) (block_sum_equiv (local_component_lifting w s)) (single k.1.1 k.1.2 1) k.2.1 k.2.2 := by
    intro s k
    simp only [polynomial_expression_bound_map_of_monomials, hA, lift_eq_sum_outer_products, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
      Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  refine ⟨A, fun k j => ?_, fun s ζ hs h => ?_, fun ζ h1 h2 h3 => ?_⟩
  · have := norm_twisted_matrix_entry_le adj_101 hd' (normalized_inverse_data_block_sum (s := W j) ⟨hb₁, hW j⟩) k.1 k.2.1 k.2.2
    rw [← hA, Complex.norm_intCast, en] at this
    exact this.trans (mul_le_mul_of_nonneg_right (by linarith) adj_101)
  · rw [local_lifting_add, period_projection_add]
    refine preserves_product_and_polynomial_sub _ _ _ (block_sum_mul_eq_zero _ _) (period_projection_mul_block_sum _ _) (block_sum_mul_period_projection_eq_zero _ _) ?_ h
    refine transfer_of_finite_expansion _ (fun Y Y' a b => by rw [map_add, a, b, add_zero])
      (fun a Y b => by rw [map_smul, b, smul_zero]) (map_zero _) fun q => ?_
    ext i j
    exact (hl s (q, (i, j))).symm.trans (congrFun hs _)
  · obtain ⟨N, hN, e⟩ := twisted_action_preserves_polynomial d _ c hc h1 h2 h3
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun k => ?_
    rw [hl, e]
    have := norm_twisted_matrix_entry_le adj_101 hd' hN k.1 k.2.1 k.2.2
    rw [en, antilinear_part_eq] at this
    exact this.trans (mul_le_mul_of_nonneg_right (by linarith) adj_101)

theorem local_lifting_period_projection (w : Fin K → Fin g → ℤ) :
    ∃ R : Fin 3 × genus_index g → MvPolynomial (genus_index g ⊕ Fin K) ℂ,
      ∀ d ζ, Bou_100 R d ζ ↔ preserves_product_and_polynomial (congruent_twisted_action_condition d) (period_block_projection (local_component_lifting w ζ)) := by
  let ev : MvPolynomial (genus_index g ⊕ Fin K) ℂ →+* ((genus_index g → ℂ) × (Fin K → ℂ) → ℂ) :=
    RingHom.pi fun x => MvPolynomial.eval (Sum.elim x.1 x.2)
  have a0 : ∀ e, (fun x : (genus_index g → ℂ) × (Fin K → ℂ) => x.1 e) ∈ ev.range := fun e =>
    ⟨MvPolynomial.X (Sum.inl e), by funext x; simp [ev]⟩
  have a1 : theta_conjugation_relation ev.range fun x => period_block_projection (local_component_lifting w x.2) := by
    have : theta_conjugation_relation ev.range fun x => period_block_projection 0 - block_sum_equiv (local_component_lifting w x.2) := (theta_relation_of_binary_matrix period_projection_zero_entry_zero_or_one).fg_adjoin_and_is_transcendence_basis (theta_conjugation_block_sum fun a b =>
      ⟨∑ j, MvPolynomial.X (Sum.inr j) * MvPolynomial.C ((w j a : ℂ) * (w j b : ℂ)), by
        funext x
        simp [ev, local_component_lifting]⟩)
    simpa only [← period_projection_add, zero_add] using this
  have a2 := (theta_relation_of_binary_matrix identity_matrix_entry_zero_or_one).fg_adjoin_and_is_transcendence_basis a1
  have a3 : ∀ q : two_mul_I_ne_zero g × two_mul_I_ne_zero g, theta_conjugation_relation ev.range fun _ => (single q.1 q.2 1 : Matrix (two_mul_I_ne_zero g) (two_mul_I_ne_zero g) ℂ) :=
    fun q => theta_relation_of_binary_matrix (single_matrix_entry_zero_or_one q)
  choose local_pair_relation h0 using fun k : genus_index g =>
    (a1.mul (theta_conjugation_relation.cont_diff_at_complex_linear_apply a0 ((a3 k.1).fg_adjoin_and_is_transcendence_basis ((a1.mul (a3 k.1)).mul a2)))).mul a2 k.2.1 k.2.2
  choose maximal_valuation_difference h1 using fun k : genus_index g => a1.mul (theta_conjugation_relation.cont_diff_at_complex_linear_apply a0 ((a2.mul (a3 k.1)).mul a1)) k.2.1 k.2.2
  choose has_prescribed_valuation_weights_1 h2 using fun k : genus_index g => (theta_conjugation_relation.cont_diff_at_complex_linear_apply a0 ((a2.mul (a3 k.1)).mul a1)).mul a2 k.2.1 k.2.2
  refine ⟨fun l => ![local_pair_relation l.2, maximal_valuation_difference l.2, has_prescribed_valuation_weights_1 l.2] l.1, fun d ζ => ?_⟩
  rw [off_diagonal_corner_vanishing _ _ (period_projection_mul _ _)]
  constructor
  · intro h
    refine transfer_of_finite_expansion _ (fun Y Y' a b => ?_) (fun a Y b => ?_) (by simp) fun q => ⟨?_, ?_, ?_⟩
    · have e : Y + Y' - period_block_projection (local_component_lifting w ζ) * (Y + Y') * (1 - period_block_projection (local_component_lifting w ζ)) =
          (Y - period_block_projection (local_component_lifting w ζ) * Y * (1 - period_block_projection (local_component_lifting w ζ))) +
            (Y' - period_block_projection (local_component_lifting w ζ) * Y' * (1 - period_block_projection (local_component_lifting w ζ))) := by noncomm_ring
      rw [e]
      simp only [map_add, mul_add, add_mul, a.1, a.2.1, a.2.2, b.1, b.2.1, b.2.2, add_zero, and_self]
    · simp only [mul_smul_comm, smul_mul_assoc, ← smul_sub, map_smul, b.1, b.2.1, b.2.2, smul_zero,
        and_self]
    · ext i j
      exact (congrFun (h0 (q, (i, j))) (d, ζ)).symm.trans (h (0, (q, (i, j))))
    · ext i j
      exact (congrFun (h1 (q, (i, j))) (d, ζ)).symm.trans (h (1, (q, (i, j))))
    · ext i j
      exact (congrFun (h2 (q, (i, j))) (d, ζ)).symm.trans (h (2, (q, (i, j))))
  · rintro h ⟨l, k⟩
    have := h (single k.1.1 k.1.2 1)
    fin_cases l
    · exact (congrFun (h0 k) (d, ζ)).trans (congrFun (congrFun this.1 _) _)
    · exact (congrFun (h1 k) (d, ζ)).trans (congrFun (congrFun this.2.1 _) _)
    · exact (congrFun (h2 k) (d, ζ)).trans (congrFun (congrFun this.2.2 _) _)

end SiegelGeometry.Count_1.is_dependent_over_set
