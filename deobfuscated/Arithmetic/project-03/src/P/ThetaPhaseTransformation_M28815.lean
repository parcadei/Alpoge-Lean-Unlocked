module

public import P.PrimeResidueCondition_M38174
import P.ComplexOfMulVec_M65156
import P.MatrixGroupConditionHolds_M48801
import P.DifferentialSubmoduleCriterion_M08474
import P.PolynomialElimination_M37705
import P.ContinuousMatrixSpec_M50149
import P.SymmetricMatrixOfUpperEntries_M99317

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Matrix Complex

variable {g : ℕ}

private lemma dot_mul_vec_transpose (Z : Matrix (Fin g) (Fin g) ℤ) (x y : Fin g → ℤ) :
    (Z *ᵥ x) ⬝ᵥ y = x ⬝ᵥ Zᵀ *ᵥ y := by
  rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm]

private lemma symplectic_block_congruence {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) {t : ℤ} (ht : t ≠ 0) {α β κ δ : Matrix (Fin g) (Fin g) ℤ}
    (hA : γ.toBlocks₁₁ = 1 + (2 * t) • α) (hB : γ.toBlocks₁₂ = (2 * t) • β)
    (hC : γ.toBlocks₂₁ = (2 * t) • κ) (hD : γ.toBlocks₂₂ = 1 + (2 * t) • δ) :
    βᵀ = β + (2 : ℤ) • (t • (β * αᵀ - α * βᵀ)) ∧ κᵀ = κ + (2 : ℤ) • (t • (κ * δᵀ - δ * κᵀ)) ∧
      δᵀ = α + (2 : ℤ) • (-α - t • (α * δᵀ - β * κᵀ)) := by
  obtain ⟨-, -, -, hAB, hCD, hAD⟩ :=
    symplectic_block_transpose_eq (from_blocks_mem_symplectic_group hγ)
  rw [hA, hB] at hAB
  rw [hC, hD] at hCD
  rw [hA, hB, hC, hD] at hAD
  simp only [transpose_add, transpose_one, transpose_smul, Matrix.add_mul, Matrix.mul_add,
    Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul] at hAB hCD hAD
  have h2t : (2 * t : ℤ) ≠ 0 := by positivity
  refine ⟨smul_right_injective _ h2t ?_, smul_right_injective _ h2t ?_,
    smul_right_injective _ h2t ?_⟩
  · linear_combination (norm := module) hAB
  · linear_combination (norm := module) -hCD
  · linear_combination (norm := module) hAD

private def integral_block_pairing (α β κ δ : Matrix (Fin g) (Fin g) ℤ) (N M : ℤ) (a b : Fin g → ℤ) : ℤ :=
  (N • (δ *ᵥ a - κ *ᵥ b)) ⬝ᵥ b - a ⬝ᵥ (N • (α *ᵥ b - β *ᵥ a)) +
    M * ((N • (δ *ᵥ a - κ *ᵥ b)) ⬝ᵥ (N • (α *ᵥ b - β *ᵥ a)))

private lemma twice_modulus_dvd_block_expression {α β κ δ X₁ X₂ X₃ : Matrix (Fin g) (Fin g) ℤ}
    (h₁ : βᵀ = β + (2 : ℤ) • X₁) (h₂ : κᵀ = κ + (2 : ℤ) • X₂) (h₃ : δᵀ = α + (2 : ℤ) • X₃) (N t : ℤ)
    (a b u v : Fin g → ℤ) :
    2 * (N * (2 * t)) ∣ integral_block_pairing α β κ δ N (N * (2 * t)) (a + (2 * t) • u) (b + (2 * t) • v) -
      integral_block_pairing α β κ δ N (N * (2 * t)) a b := by
  have extend_with_witnesses : (δ *ᵥ u) ⬝ᵥ b = u ⬝ᵥ α *ᵥ b + 2 * (u ⬝ᵥ X₃ *ᵥ b) := by
    rw [dot_mul_vec_transpose, h₃, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul,
      smul_eq_mul]
  have G2 : (δ *ᵥ a) ⬝ᵥ v = a ⬝ᵥ α *ᵥ v + 2 * (a ⬝ᵥ X₃ *ᵥ v) := by
    rw [dot_mul_vec_transpose, h₃, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul,
      smul_eq_mul]
  have assemble_complex_blocks : (κ *ᵥ v) ⬝ᵥ b = b ⬝ᵥ κ *ᵥ v := dotProduct_comm _ _
  have level_subgroup : (κ *ᵥ b) ⬝ᵥ v = b ⬝ᵥ κ *ᵥ v + 2 * (b ⬝ᵥ X₂ *ᵥ v) := by
    rw [dot_mul_vec_transpose, h₂, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul,
      smul_eq_mul]
  have bounded_integral_relation_of_rational : a ⬝ᵥ β *ᵥ u = u ⬝ᵥ β *ᵥ a + 2 * (u ⬝ᵥ X₁ *ᵥ a) := by
    rw [dotProduct_comm, dot_mul_vec_transpose, h₁, add_mulVec, smul_mulVec, dotProduct_add,
      dotProduct_smul, smul_eq_mul]
  refine ⟨(u ⬝ᵥ X₃ *ᵥ b + a ⬝ᵥ X₃ *ᵥ v - b ⬝ᵥ κ *ᵥ v - b ⬝ᵥ X₂ *ᵥ v + u ⬝ᵥ β *ᵥ a +
      u ⬝ᵥ X₁ *ᵥ a) +
    t * ((δ *ᵥ u) ⬝ᵥ v - (κ *ᵥ v) ⬝ᵥ v - u ⬝ᵥ α *ᵥ v + u ⬝ᵥ β *ᵥ u) +
    N * N * t * ((δ *ᵥ u - κ *ᵥ v) ⬝ᵥ (α *ᵥ b - β *ᵥ a) + (δ *ᵥ a - κ *ᵥ b) ⬝ᵥ (α *ᵥ v - β *ᵥ u)) +
    N * N * t * (2 * t) * ((δ *ᵥ u - κ *ᵥ v) ⬝ᵥ (α *ᵥ v - β *ᵥ u)), ?_⟩
  simp only [integral_block_pairing, mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct,
    dotProduct_sub, sub_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_sub,
    smul_add]
  linear_combination (N * (2 * t)) * (extend_with_witnesses + G2 - assemble_complex_blocks - level_subgroup + bounded_integral_relation_of_rational)

private lemma eq_exp_neg_mul {a b X : ℂ} (h : a = exp X * b) : b = exp (-X) * a := by
  rw [h, ← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]

private theorem theta_phase_transformation {τ τ' P N : Matrix (Fin g) (Fin g) ℂ}
    (hτ : τ.IsSymm) (hτ' : τ'.IsSymm) (hN : N.IsSymm) (d₁ d₂ : Fin g → ℂ) (s : ℂ)
    (hs : ∀ w, exp (-(Real.pi * I * (w ⬝ᵥ N *ᵥ w))) * theta_phase_2 τ' d₁ d₂ (P *ᵥ w) =
      s * theta_phase_2 τ 0 0 w)
    (m₁ m₂ x y z : Fin g → ℂ) (hx : τ' *ᵥ x + y = P *ᵥ (τ *ᵥ m₁ + m₂))
    (hy : Pᵀ *ᵥ x = m₁ - N *ᵥ (τ *ᵥ m₁ + m₂)) :
    theta_phase_2 τ' (x + d₁) (y + d₂) (P *ᵥ z) =
      s * exp (2 * Real.pi * I * (x ⬝ᵥ y / 2 - m₁ ⬝ᵥ m₂ / 2 + x ⬝ᵥ d₂)) *
        exp (Real.pi * I * (z ⬝ᵥ N *ᵥ z)) * theta_phase_2 τ m₁ m₂ z := by
  obtain ⟨v, wed_100⟩ : ∃ v, v = τ *ᵥ m₁ + m₂ := ⟨_, rfl⟩
  rw [← wed_100] at hx hy
  have hw : P *ᵥ (z + v) + τ' *ᵥ d₁ + d₂ = P *ᵥ z + τ' *ᵥ (x + d₁) + (y + d₂) := by
    rw [mulVec_add, ← hx, mulVec_add]; abel
  have bounded_specialize_integer_variables : z + τ *ᵥ m₁ + m₂ = z + v := by rw [wed_100]; abel
  have shifted_commutator_sandwich_eq_zero := theta_phase_translate hτ' (x + d₁) (y + d₂) (P *ᵥ z)
  have mul_106 := theta_phase_translate hτ' d₁ d₂ (P *ᵥ (z + v))
  have scaled_product_le_scaled_sq := theta_phase_translate hτ m₁ m₂ z
  rw [hw] at mul_106
  rw [bounded_specialize_integer_variables] at scaled_product_le_scaled_sq
  have e2 := eq_exp_neg_mul mul_106
  have finite_prime_condition_of_max_valuation_diff := eq_exp_neg_mul scaled_product_le_scaled_sq
  have spe_100 : theta_phase_2 τ' d₁ d₂ (P *ᵥ (z + v)) =
      exp (Real.pi * I * ((z + v) ⬝ᵥ N *ᵥ (z + v))) * (s * theta_phase_2 τ 0 0 (z + v)) := by
    rw [← hs, ← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
  rw [shifted_commutator_sandwich_eq_zero, e2, spe_100, finite_prime_condition_of_max_valuation_diff]
  have hP : ∀ u, x ⬝ᵥ P *ᵥ u = m₁ ⬝ᵥ u - u ⬝ᵥ N *ᵥ v := by
    intro u
    rw [dotProduct_mulVec, ← mulVec_transpose, hy, sub_dotProduct, dotProduct_comm (N *ᵥ v) u]
  have S1 : x ⬝ᵥ τ' *ᵥ x = x ⬝ᵥ P *ᵥ v - x ⬝ᵥ y := by
    have := congrArg (x ⬝ᵥ ·) hx
    simp only [dotProduct_add] at this
    linear_combination this
  have DominatesAckermann : d₁ ⬝ᵥ P *ᵥ v = d₁ ⬝ᵥ τ' *ᵥ x + d₁ ⬝ᵥ y := by
    have := congrArg (d₁ ⬝ᵥ ·) hx
    simp only [dotProduct_add] at this
    linear_combination -this
  have paired_coordinate_locus_1 : x ⬝ᵥ P *ᵥ v = m₁ ⬝ᵥ v - v ⬝ᵥ N *ᵥ v := hP v
  have TypeARootRelations : x ⬝ᵥ P *ᵥ z = m₁ ⬝ᵥ z - z ⬝ᵥ N *ᵥ v := hP z
  have binary_relation_polynomials : x ⬝ᵥ τ' *ᵥ d₁ = d₁ ⬝ᵥ τ' *ᵥ x := dot_mul_vec_comm_of_symm hτ' _ _
  have LieComparisonWitness : v ⬝ᵥ N *ᵥ z = z ⬝ᵥ N *ᵥ v := dot_mul_vec_comm_of_symm hN _ _
  have obs_100 : m₁ ⬝ᵥ v = m₁ ⬝ᵥ τ *ᵥ m₁ + m₁ ⬝ᵥ m₂ := by rw [wed_100, dotProduct_add]
  have key : Real.pi * I * ((x + d₁) ⬝ᵥ τ' *ᵥ (x + d₁)) +
        2 * Real.pi * I * ((x + d₁) ⬝ᵥ (P *ᵥ z + (y + d₂))) +
      -(Real.pi * I * (d₁ ⬝ᵥ τ' *ᵥ d₁) + 2 * Real.pi * I * (d₁ ⬝ᵥ (P *ᵥ (z + v) + d₂))) +
      Real.pi * I * ((z + v) ⬝ᵥ N *ᵥ (z + v)) +
      -(Real.pi * I * (m₁ ⬝ᵥ τ *ᵥ m₁) + 2 * Real.pi * I * (m₁ ⬝ᵥ (z + m₂))) =
      2 * Real.pi * I * (x ⬝ᵥ y / 2 - m₁ ⬝ᵥ m₂ / 2 + x ⬝ᵥ d₂) +
        Real.pi * I * (z ⬝ᵥ N *ᵥ z) := by
    simp only [dotProduct_add, add_dotProduct, mulVec_add]
    linear_combination (-2 * Real.pi * I) * DominatesAckermann + (Real.pi * I) * binary_relation_polynomials + (Real.pi * I) * S1 +
      (Real.pi * I) * paired_coordinate_locus_1 + (2 * Real.pi * I) * TypeARootRelations + (Real.pi * I) * LieComparisonWitness + (Real.pi * I) * obs_100
  calc _ = s * exp (Real.pi * I * ((x + d₁) ⬝ᵥ τ' *ᵥ (x + d₁)) +
        2 * Real.pi * I * ((x + d₁) ⬝ᵥ (P *ᵥ z + (y + d₂))) +
      -(Real.pi * I * (d₁ ⬝ᵥ τ' *ᵥ d₁) + 2 * Real.pi * I * (d₁ ⬝ᵥ (P *ᵥ (z + v) + d₂))) +
      Real.pi * I * ((z + v) ⬝ᵥ N *ᵥ (z + v)) +
      -(Real.pi * I * (m₁ ⬝ᵥ τ *ᵥ m₁) + 2 * Real.pi * I * (m₁ ⬝ᵥ (z + m₂)))) *
        theta_phase_2 τ m₁ m₂ z := by
          simp only [Complex.exp_add]; ring
    _ = _ := by rw [key, Complex.exp_add]; ring

private lemma cast_matrix_mul_vec_div_1 {M : ℕ} (X : Matrix (Fin g) (Fin g) ℤ)
    (a : Fin g → Fin M) :
    X.map (Int.cast : ℤ → ℂ) *ᵥ grid_point M a =
      fun j => ((X *ᵥ fun i => ((a i : ℕ) : ℤ)) j : ℂ) / M := by
  ext j
  simp only [mulVec, dotProduct, grid_point, Matrix.map_apply]
  push_cast
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => by ring

private lemma complex_of_integer_vector_add (u v : Fin g → ℤ) : complex_of_integer_vector (u + v) = complex_of_integer_vector u + complex_of_integer_vector v := by
  ext j; simp [complex_of_integer_vector]

private lemma cast_int_dot_product (u v : Fin g → ℤ) :
    ((u ⬝ᵥ v : ℤ) : ℂ) = complex_of_integer_vector u ⬝ᵥ complex_of_integer_vector v := by
  simp [dotProduct, complex_of_integer_vector]

private lemma torsion_point_eq_inv_smul {M : ℕ} (a : Fin g → Fin M) :
    grid_point M a = (M : ℂ)⁻¹ • complex_of_integer_vector (fun j => ((a j : ℕ) : ℤ)) := by
  ext j; simp [grid_point, complex_of_integer_vector, div_eq_inv_mul]

private lemma scaled_integer_vector_identity {M : ℕ} (hM : 0 < M) (a b p q e : Fin g → ℤ) :
    ((M : ℂ)⁻¹ • complex_of_integer_vector a + complex_of_integer_vector p) ⬝ᵥ ((M : ℂ)⁻¹ • complex_of_integer_vector b + complex_of_integer_vector q) / 2 -
        ((M : ℂ)⁻¹ • complex_of_integer_vector a) ⬝ᵥ ((M : ℂ)⁻¹ • complex_of_integer_vector b) / 2 +
        ((M : ℂ)⁻¹ • complex_of_integer_vector a + complex_of_integer_vector p) ⬝ᵥ complex_of_integer_vector e =
      ((M : ℂ)⁻¹ • complex_of_integer_vector a) ⬝ᵥ complex_of_integer_vector (q + e) +
        ((p ⬝ᵥ b - a ⬝ᵥ q + (M : ℤ) * (p ⬝ᵥ q) : ℤ) : ℂ) / (2 * M) + ((p ⬝ᵥ e : ℤ) : ℂ) := by
  have h_loc_10337 : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  simp only [complex_of_integer_vector_add, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_natCast, cast_int_dot_product]
  field_simp
  ring

private theorem exists_theta_congruence_level (g N : ℕ) (hN : 2 ≤ N) :
    ∃ K : ℕ, 0 < K ∧ ∀ M : ℕ, 0 < M → K ∣ M → N ∣ M →
      ∀ γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ, γ ∈ symplecticGroup (Fin g) ℤ →
        matrix_congruence_condition_2 (M * N) γ → ∃ ε : Der_100 g M → ℂ, (∀ c, ε c ≠ 0) ∧
          (∀ c c', chart_compatible M N c c' → ε c = ε c') ∧
          ∀ τ, Siegel_1 τ → ∃ s : ℂ, s ≠ 0 ∧ ∀ z c,
            the_102 M (siegel_action γ τ) ((period_matrix_action γ τ)⁻¹ᵀ *ᵥ z) c =
              s * exp (Real.pi * I * (z ⬝ᵥ ((γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ))ᵀ *
                (period_matrix_action γ τ)⁻¹ᵀ) *ᵥ z)) * ε c * the_102 M τ z c := by
  refine ⟨2 * N, by omega, fun M hM hKM _ γ hγ hcong => ?_⟩
  obtain ⟨t, h_loc_6215⟩ : ∃ t : ℕ, M = N * (2 * t) := by
    obtain ⟨k, hk⟩ := hKM
    exact ⟨k, by rw [hk]; ring⟩
  have ht : 0 < t := by
    rcases Nat.eq_zero_or_pos t with h | h
    · rw [h] at h_loc_6215; omega
    · exact h
  have h_loc_17102 : (M : ℤ) = N * (2 * t) := by rw [h_loc_6215]; push_cast; ring
  set r : ℤ := N * N * t with hr
  have hr0 : r ≠ 0 := by positivity
  have hT : ((M * N : ℕ) : ℤ) = 2 * r := by push_cast; rw [h_loc_17102, hr]; ring
  have hc : ∀ i j, ∃ k : ℤ, (γ - 1) i j = 2 * r * k := fun i j => by
    obtain ⟨k, hk⟩ := hcong i j
    exact ⟨k, by rw [hk, hT]⟩
  obtain ⟨Γ, hΓ⟩ : ∃ Γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ,
      ∀ i j, (γ - 1) i j = 2 * r * Γ i j :=
    ⟨fun i j => (hc i j).choose, fun i j => (hc i j).choose_spec⟩
  set α := Γ.toBlocks₁₁ with hα
  set β := Γ.toBlocks₁₂ with hβ
  set κ := Γ.toBlocks₂₁ with hκ
  set δ := Γ.toBlocks₂₂ with hδ
  have hA₁ : γ.toBlocks₁₁ = 1 + (2 * r) • α := by
    ext i j
    have := hΓ (Sum.inl i) (Sum.inl j)
    simp only [Matrix.sub_apply, Matrix.one_apply, Sum.inl.injEq] at this
    simp only [hα, toBlocks₁₁, of_apply, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply,
      smul_eq_mul]
    linear_combination this
  have hB₁ : γ.toBlocks₁₂ = (2 * r) • β := by
    ext i j
    have := hΓ (Sum.inl i) (Sum.inr j)
    simp only [Matrix.sub_apply, Matrix.one_apply, reduceCtorEq, ↓reduceIte, sub_zero] at this
    simp only [hβ, toBlocks₁₂, of_apply, Matrix.smul_apply, smul_eq_mul]
    linear_combination this
  have hC₁ : γ.toBlocks₂₁ = (2 * r) • κ := by
    ext i j
    have := hΓ (Sum.inr i) (Sum.inl j)
    simp only [Matrix.sub_apply, Matrix.one_apply, reduceCtorEq, ↓reduceIte, sub_zero] at this
    simp only [hκ, toBlocks₂₁, of_apply, Matrix.smul_apply, smul_eq_mul]
    linear_combination this
  have h_le_6526 : γ.toBlocks₂₂ = 1 + (2 * r) • δ := by
    ext i j
    have := hΓ (Sum.inr i) (Sum.inr j)
    simp only [Matrix.sub_apply, Matrix.one_apply, Sum.inr.injEq] at this
    simp only [hδ, toBlocks₂₂, of_apply, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply,
      smul_eq_mul]
    linear_combination this
  obtain ⟨h₁, h₂, h₃⟩ := symplectic_block_congruence hγ hr0 hA₁ hB₁ hC₁ h_le_6526
  obtain ⟨W, hW⟩ : ∃ W : Der_100 g M → ℤ, ∀ c, W c = integral_block_pairing α β κ δ N M
      (fun j => ((c.1 j : ℕ) : ℤ)) (fun j => ((c.2 j : ℕ) : ℤ)) := ⟨_, fun _ => rfl⟩
  have h_loc_10337 : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  refine ⟨fun c => exp (2 * Real.pi * I * ((W c : ℂ) / (2 * M))),
    fun _ => Complex.exp_ne_zero _, fun c c' hcc => ?_,
    fun τ hτ => ?_⟩
  ·
    have hMN : ((M / N : ℕ) : ℤ) = 2 * t := by
      rw [h_loc_6215, Nat.mul_div_cancel_left _ (by omega)]; push_cast; ring
    choose u hu using fun j => (hcc j).1
    choose v wed_100 using fun j => (hcc j).2
    have ha : (fun j => ((c.1 j : ℕ) : ℤ)) = (fun j => ((c'.1 j : ℕ) : ℤ)) + (2 * (t : ℤ)) • u := by
      ext j; have := hu j; rw [hMN] at this
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linear_combination this
    have hb : (fun j => ((c.2 j : ℕ) : ℤ)) = (fun j => ((c'.2 j : ℕ) : ℤ)) + (2 * (t : ℤ)) • v := by
      ext j; have := wed_100 j; rw [hMN] at this
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linear_combination this
    obtain ⟨k, hk⟩ := twice_modulus_dvd_block_expression h₁ h₂ h₃ N t (fun j => ((c'.1 j : ℕ) : ℤ))
      (fun j => ((c'.2 j : ℕ) : ℤ)) u v
    have h_le_2487 : W c = W c' + 2 * M * k := by
      rw [hW, hW, ha, hb, h_loc_17102]; linear_combination hk
    have val_151 : exp (2 * Real.pi * I * (k : ℂ)) = 1 := by
      rw [Complex.exp_eq_one_iff]; exact ⟨k, by ring⟩
    have hsplit : 2 * Real.pi * I * (((W c' + 2 * M * k : ℤ) : ℂ) / (2 * M)) =
        2 * Real.pi * I * ((W c' : ℂ) / (2 * M)) + 2 * Real.pi * I * (k : ℂ) := by
      push_cast
      field_simp
    simp only
    rw [h_le_2487, hsplit, Complex.exp_add, val_151, mul_one]
  have hact := matrix_group_condition_holds
  set MultiplicativeBifiltration := γ.toBlocks₁₁.map (Int.cast : ℤ → ℂ) with h_loc_13737
  set Int_101 := γ.toBlocks₁₂.map (Int.cast : ℤ → ℂ) with hBc
  set has_scaled_derivative_denominators := γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ) with h_loc_4856
  set Dc := γ.toBlocks₂₂.map (Int.cast : ℤ → ℂ) with h_loc_1476
  set d₁ : Fin g → ℂ := fun i => (((γ.toBlocks₂₁ * γ.toBlocks₂₂ᵀ) i i : ℤ) : ℂ) / 2 with hd₁
  set d₂ : Fin g → ℂ := fun i => (((γ.toBlocks₁₁ * γ.toBlocks₁₂ᵀ) i i : ℤ) : ℂ) / 2 with hd₂
  obtain ⟨hTs, h_loc_13682, h_loc_6093, h_loc_6642, hPQ, h_mem_1729⟩ := period_action_inverse_transpose_unit hact hγ hτ
  obtain ⟨s, hs0, hs⟩ := exists_nonzero_theta_multiplier hact differential_submodule_criterion
    continuous_matrix_spec hγ hτ
  simp only [complex_of_int_matrix, ← h_loc_13737, ← hBc, ← h_loc_4856, ← h_loc_1476, ← hd₁, ← hd₂] at h_loc_6093 h_loc_6642 hPQ h_mem_1729 hs h_loc_13682
  set P := (period_matrix_action γ τ)⁻¹ᵀ with hP
  set NormalizedWeightCoordinates := has_scaled_derivative_denominatorsᵀ * P with h_loc_4948
  refine ⟨s, hs0, fun z c => ?_⟩
  set a : Fin g → ℤ := fun j => ((c.1 j : ℕ) : ℤ) with ha
  set b : Fin g → ℤ := fun j => ((c.2 j : ℕ) : ℤ) with hb
  set complex_coordinate_components : Fin g → ℤ := (N : ℤ) • (δ *ᵥ a - κ *ᵥ b) with h_loc_17970
  set coordinate_lift_mul_vec : Fin g → ℤ := (N : ℤ) • (α *ᵥ b - β *ᵥ a) with hqv
  set e₁ : Fin g → ℤ := fun i => r * (κ * γ.toBlocks₂₂ᵀ) i i with he₁
  set e₂ : Fin g → ℤ := fun i => r * (γ.toBlocks₁₁ * βᵀ) i i with he₂
  have h_loc_962 : d₁ = complex_of_integer_vector e₁ := by
    ext i
    simp only [hd₁, he₁, complex_of_integer_vector]
    rw [hC₁, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
    push_cast
    ring
  have h_loc_20354 : d₂ = complex_of_integer_vector e₂ := by
    ext i
    simp only [hd₂, he₂, complex_of_integer_vector]
    rw [hB₁, transpose_smul, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul]
    push_cast
    ring
  have h_loc_24338 : Dc *ᵥ grid_point M c.1 - has_scaled_derivative_denominators *ᵥ grid_point M c.2 =
      grid_point M c.1 + complex_of_integer_vector complex_coordinate_components := by
    rw [h_loc_1476, h_loc_4856, cast_matrix_mul_vec_div_1, cast_matrix_mul_vec_div_1]
    ext j
    have hI : (γ.toBlocks₂₂ *ᵥ a) j - (γ.toBlocks₂₁ *ᵥ b) j = a j + M * complex_coordinate_components j := by
      rw [h_le_6526, hC₁]
      simp only [add_mulVec, one_mulVec, smul_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        h_loc_17970, Pi.sub_apply]
      rw [h_loc_17102, hr]
      ring
    have hIc := congrArg (Int.cast : ℤ → ℂ) hI
    push_cast at hIc
    simp only [Pi.sub_apply, Pi.add_apply, grid_point, complex_of_integer_vector]
    field_simp
    simp only [ha] at hIc
    linear_combination hIc
  have h_loc_19086 : MultiplicativeBifiltration *ᵥ grid_point M c.2 - Int_101 *ᵥ grid_point M c.1 =
      grid_point M c.2 + complex_of_integer_vector coordinate_lift_mul_vec := by
    rw [h_loc_13737, hBc, cast_matrix_mul_vec_div_1, cast_matrix_mul_vec_div_1]
    ext j
    have hI : (γ.toBlocks₁₁ *ᵥ b) j - (γ.toBlocks₁₂ *ᵥ a) j = b j + M * coordinate_lift_mul_vec j := by
      rw [hA₁, hB₁]
      simp only [add_mulVec, one_mulVec, smul_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        hqv, Pi.sub_apply]
      rw [h_loc_17102, hr]
      ring
    have hIc := congrArg (Int.cast : ℤ → ℂ) hI
    push_cast at hIc
    simp only [Pi.sub_apply, Pi.add_apply, grid_point, complex_of_integer_vector]
    field_simp
    simp only [hb] at hIc
    linear_combination hIc
  have hx : siegel_transform γ τ *ᵥ (Dc *ᵥ grid_point M c.1 - has_scaled_derivative_denominators *ᵥ grid_point M c.2) +
      (MultiplicativeBifiltration *ᵥ grid_point M c.2 - Int_101 *ᵥ grid_point M c.1) =
      P *ᵥ (τ *ᵥ grid_point M c.1 + grid_point M c.2) := by
    rw [mulVec_add, mulVec_mulVec, h_loc_6642, h_loc_6093, sub_mulVec, sub_mulVec, mulVec_sub, mulVec_mulVec,
      mulVec_mulVec]
    abel
  have e2 : Pᵀ * has_scaled_derivative_denominators = NormalizedWeightCoordinates := by
    have h := h_mem_1729.eq
    simp only [h_loc_4948, transpose_mul, transpose_transpose] at h
    exact h
  have e1 : Pᵀ * Dc + NormalizedWeightCoordinates * τ = 1 := by
    have h := congrArg Matrix.transpose hPQ
    simp only [transpose_mul, transpose_add, transpose_transpose, transpose_one, hτ.1.eq] at h
    rw [Matrix.mul_add, ← Matrix.mul_assoc, e2] at h
    exact h
  have hy : Pᵀ *ᵥ (Dc *ᵥ grid_point M c.1 - has_scaled_derivative_denominators *ᵥ grid_point M c.2) =
      grid_point M c.1 - NormalizedWeightCoordinates *ᵥ (τ *ᵥ grid_point M c.1 + grid_point M c.2) := by
    have h_loc_19995 : Pᵀ * Dc = 1 - NormalizedWeightCoordinates * τ := eq_sub_of_add_eq e1
    rw [mulVec_sub, mulVec_mulVec, mulVec_mulVec, h_loc_19995, e2, sub_mulVec, one_mulVec, mulVec_add,
      ← mulVec_mulVec]
    abel
  rw [h_loc_24338, h_loc_19086] at hx
  rw [h_loc_24338] at hy
  have hs' : ∀ w, exp (-(Real.pi * I * (w ⬝ᵥ NormalizedWeightCoordinates *ᵥ w))) *
      theta_phase_2 (siegel_transform γ τ) d₁ d₂ (P *ᵥ w) = s * theta_phase_2 τ 0 0 w := by
    intro w; rw [mul_comm]; exact hs w
  have hgen := theta_phase_transformation hτ.1 hTs.1 h_mem_1729 d₁ d₂ s hs'
    (grid_point M c.1) (grid_point M c.2) _ _ z hx hy
  have hx1 : grid_point M c.1 + complex_of_integer_vector complex_coordinate_components + complex_of_integer_vector e₁ =
      grid_point M c.1 + complex_of_integer_vector (complex_coordinate_components + e₁) := by rw [complex_of_integer_vector_add, add_assoc]
  have hy1 : grid_point M c.2 + complex_of_integer_vector coordinate_lift_mul_vec + complex_of_integer_vector e₂ =
      grid_point M c.2 + complex_of_integer_vector (coordinate_lift_mul_vec + e₂) := by rw [complex_of_integer_vector_add, add_assoc]
  rw [h_loc_962, h_loc_20354, hx1, hy1, theta_phase_add_integer_left, theta_phase_integer_translation,
    torsion_point_eq_inv_smul c.1, torsion_point_eq_inv_smul c.2, scaled_integer_vector_identity hM] at hgen
  rw [show siegel_action γ τ = siegel_transform γ τ from rfl, theta_value_eq_phase,
    theta_value_eq_phase, torsion_point_eq_inv_smul c.1, torsion_point_eq_inv_smul c.2]
  have h_cont_42 : W c = complex_coordinate_components ⬝ᵥ b - a ⬝ᵥ coordinate_lift_mul_vec + (M : ℤ) * (complex_coordinate_components ⬝ᵥ coordinate_lift_mul_vec) := by rw [hW]; rfl
  have hpe : exp (2 * Real.pi * I * ((complex_coordinate_components ⬝ᵥ e₂ : ℤ) : ℂ)) = 1 := by
    rw [Complex.exp_eq_one_iff]; exact ⟨complex_coordinate_components ⬝ᵥ e₂, by ring⟩
  apply mul_left_cancel₀ (Complex.exp_ne_zero (2 * Real.pi * I *
    (((M : ℂ)⁻¹ • complex_of_integer_vector a) ⬝ᵥ complex_of_integer_vector (coordinate_lift_mul_vec + e₂))))
  rw [hgen]
  simp only [h_cont_42, ha, hb, mul_add, Complex.exp_add, hpe]
  ring


private lemma deformation_upper_entries {τ τ₀ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm)
    (h_loc_6163 : τ₀.IsSymm) : upper_triangular_deformation τ₀ (upper_triangular_entries (τ - τ₀)) = τ := by
  change τ₀ + symmetric_matrix_of_upper (upper_triangular_entries (τ - τ₀)) = τ
  rw [symmetric_matrix_of_upper_entries (hτ.sub h_loc_6163)]
  abel

private lemma continuous_upper_triangular_entries : Continuous (upper_triangular_entries (g := g)) := by
  refine continuous_pi fun p => ?_
  unfold upper_triangular_entries
  split_ifs <;> fun_prop

private theorem theta_value_regular_on_siegel (M : ℕ) (c : Der_100 g M) :
    ContinuousOn (fun x : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) => the_102 M x.1 x.2 c)
      {x | Siegel_1 x.1} := by
  intro x₀ hx₀
  have h_loc_5980 : Siegel_1 x₀.1 := hx₀
  obtain ⟨ε, hε, -, hsmooth⟩ := polynomial_elimination g M x₀.1 h_loc_5980
  let φ : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) → (upper_triangular_indices g → ℂ) × (Fin g → ℂ) :=
    fun x => (upper_triangular_entries (x.1 - x₀.1), x.2)
  have hφ : Continuous φ :=
    (continuous_upper_triangular_entries.comp (continuous_fst.sub continuous_const)).prodMk continuous_snd
  have h0 : upper_triangular_entries (0 : Matrix (Fin g) (Fin g) ℂ) = 0 := by
    funext p
    simp [upper_triangular_entries]
  have hmem : φ x₀ ∈ Metric.ball (0 : upper_triangular_indices g → ℂ) ε ×ˢ (Set.univ : Set (Fin g → ℂ)) := by
    refine ⟨?_, Set.mem_univ _⟩
    simpa [φ, h0] using hε
  have hG := ((hsmooth c).continuousOn.continuousAt
    ((Metric.isOpen_ball.prod isOpen_univ).mem_nhds hmem)).comp hφ.continuousAt
  refine hG.continuousWithinAt.congr (fun x hx => ?_) ?_
  · have hx' : Siegel_1 x.1 := hx
    simp only [Function.comp_apply, φ, deformation_upper_entries hx'.1 h_loc_5980.1]
  · simp only [Function.comp_apply, φ, deformation_upper_entries h_loc_5980.1 h_loc_5980.1]

private lemma continuous_at_period_action_inv {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) {τ₀ : Matrix (Fin g) (Fin g) ℂ} (h_loc_6163 : Siegel_1 τ₀) :
    ContinuousAt (fun τ => (period_matrix_action γ τ)⁻¹) τ₀ := by
  have hu := (matrix_group_condition_holds g γ hγ τ₀ h_loc_6163).1
  have hd : Continuous (period_matrix_action γ) := by
    unfold period_matrix_action
    exact (continuous_const.matrix_mul continuous_id).add continuous_const
  refine (continuousAt_matrix_inv _ ?_).comp hd.continuousAt
  simpa using NormedRing.inverse_continuousAt hu.unit

private lemma continuous_at_period_inverse_transpose
    {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ} (hγ : γ ∈ symplecticGroup (Fin g) ℤ)
    {τ₀ : Matrix (Fin g) (Fin g) ℂ} (h_loc_6163 : Siegel_1 τ₀) :
    ContinuousAt (fun τ => (period_matrix_action γ τ)⁻¹ᵀ) τ₀ :=
  continuous_id.matrix_transpose.continuousAt.comp (continuous_at_period_action_inv hγ h_loc_6163)

private lemma continuous_at_siegel_action {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) {τ₀ : Matrix (Fin g) (Fin g) ℂ} (h_loc_6163 : Siegel_1 τ₀) :
    ContinuousAt (siegel_action γ) τ₀ := by
  have hn : Continuous (siegel_matrix_transform γ) := by
    unfold siegel_matrix_transform
    exact (continuous_const.matrix_mul continuous_id).add continuous_const
  have hm : Continuous fun p : Matrix (Fin g) (Fin g) ℂ × Matrix (Fin g) (Fin g) ℂ => p.1 * p.2 :=
    continuous_fst.matrix_mul continuous_snd
  exact hm.continuousAt.comp (hn.continuousAt.prodMk (continuous_at_period_action_inv hγ h_loc_6163))

private theorem theta_transformation_symplectic {M : ℕ} (hM : 0 < M)
    {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ} (hγ : γ ∈ symplecticGroup (Fin g) ℤ)
    {ε : Der_100 g M → ℂ} (hε : ∀ c, ε c ≠ 0) {S : Matrix (Fin g) (Fin g) ℂ → ℂ}
    (hS : ∀ τ, Siegel_1 τ → ∀ z c,
      the_102 M (siegel_action γ τ) ((period_matrix_action γ τ)⁻¹ᵀ *ᵥ z) c =
        S τ * exp (Real.pi * I * (z ⬝ᵥ ((γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ))ᵀ *
          (period_matrix_action γ τ)⁻¹ᵀ) *ᵥ z)) * ε c * the_102 M τ z c) :
    ContinuousOn S {τ | Siegel_1 τ} := by
  intro τ₀ h_loc_6163
  have h_loc_24040 : Siegel_1 τ₀ := h_loc_6163
  let c₀ : Der_100 g M := (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩)
  obtain ⟨z₀, hz₀⟩ := continuous_matrix_spec g M τ₀ h_loc_24040 c₀
  have hθ := theta_value_regular_on_siegel M c₀
  have hP := continuous_at_period_inverse_transpose hγ h_loc_24040
  have hden : ContinuousWithinAt (fun τ => the_102 M τ z₀ c₀) {τ | Siegel_1 τ} τ₀ :=
    ContinuousWithinAt.comp
      (g := fun x : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) => the_102 M x.1 x.2 c₀)
      (f := fun τ => (τ, z₀)) (hθ (τ₀, z₀) h_loc_24040)
      (continuous_id.prodMk continuous_const).continuousWithinAt (fun τ hτ => hτ)
  have h_cont_63 : Continuous fun X : Matrix (Fin g) (Fin g) ℂ => X *ᵥ z₀ :=
    continuous_id.matrix_mulVec continuous_const
  have is_unit_of_matrix_base_change : ContinuousAt (fun τ => (siegel_action γ τ, (period_matrix_action γ τ)⁻¹ᵀ *ᵥ z₀))
      τ₀ :=
    (continuous_at_siegel_action hγ h_loc_24040).prodMk (h_cont_63.continuousAt.comp hP)
  have hnum : ContinuousWithinAt
      (fun τ => the_102 M (siegel_action γ τ) ((period_matrix_action γ τ)⁻¹ᵀ *ᵥ z₀) c₀)
      {τ | Siegel_1 τ} τ₀ :=
    ContinuousWithinAt.comp
      (g := fun x : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) => the_102 M x.1 x.2 c₀)
      (f := fun τ => (siegel_action γ τ, (period_matrix_action γ τ)⁻¹ᵀ *ᵥ z₀))
      (hθ _ (matrix_group_condition_holds g γ hγ τ₀ h_loc_24040).2.1) is_unit_of_matrix_base_change.continuousWithinAt
      (fun τ (hτ : Siegel_1 τ) => (matrix_group_condition_holds g γ hγ τ hτ).2.1)
  have hq : Continuous fun X : Matrix (Fin g) (Fin g) ℂ => exp (Real.pi * I *
      (z₀ ⬝ᵥ ((γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ))ᵀ * X) *ᵥ z₀)) :=
    Complex.continuous_exp.comp (continuous_const.mul (continuous_const.dotProduct
      ((continuous_const.matrix_mul continuous_id).matrix_mulVec continuous_const)))
  have parabolic_lie_automorphism_exp_of_nilpotent_ad := (hq.continuousAt.comp hP).continuousWithinAt (s := {τ | Siegel_1 τ})
  have eva_108 : ∀ᶠ τ in nhdsWithin τ₀ {τ | Siegel_1 τ}, the_102 M τ z₀ c₀ ≠ 0 :=
    hden.tendsto.eventually_ne hz₀
  have hR := hnum.div ((parabolic_lie_automorphism_exp_of_nilpotent_ad.mul continuousWithinAt_const).mul hden)
    (mul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) (hε c₀)) hz₀)
  refine hR.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [eva_108, self_mem_nhdsWithin] with τ hτ h_mem_1138
    simp only [Pi.div_apply, Pi.mul_apply, Function.comp_apply]
    rw [hS τ h_mem_1138 z₀ c₀, eq_div_iff (mul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) (hε c₀)) hτ)]
    ring
  · simp only [Pi.div_apply, Pi.mul_apply, Function.comp_apply]
    rw [hS τ₀ h_loc_24040 z₀ c₀,
      eq_div_iff (mul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) (hε c₀)) hz₀)]
    ring

theorem matrix_continuity_criterion : prime_residue_condition_15 := by
  intro g N hN
  obtain ⟨K, hK, hT⟩ := exists_theta_congruence_level g N hN
  refine ⟨K, hK, fun M hM hKM hNM γ hγ hcong => ?_⟩
  obtain ⟨ε, hε0, hε, hτ⟩ := hT M hM hKM hNM γ hγ hcong
  classical
  let S : Matrix (Fin g) (Fin g) ℂ → ℂ := fun τ => if h : Siegel_1 τ then (hτ τ h).choose else 0
  have hS : ∀ τ, Siegel_1 τ → S τ ≠ 0 ∧ ∀ z c,
      the_102 M (siegel_action γ τ) ((period_matrix_action γ τ)⁻¹ᵀ *ᵥ z) c =
        S τ * exp (Real.pi * I * (z ⬝ᵥ ((γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ))ᵀ *
          (period_matrix_action γ τ)⁻¹ᵀ) *ᵥ z)) * ε c * the_102 M τ z c := by
    intro τ h
    simp only [S, h, ↓reduceDIte]
    exact (hτ τ h).choose_spec
  have hSc := theta_transformation_symplectic hM hγ hε0 (fun τ h => (hS τ h).2)
  have hq : Continuous fun p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) =>
      exp (Real.pi * I * (p.2 ⬝ᵥ ((γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ))ᵀ * p.1) *ᵥ p.2)) :=
    Complex.continuous_exp.comp (continuous_const.mul (continuous_snd.dotProduct
      ((continuous_const.matrix_mul continuous_fst).matrix_mulVec continuous_snd)))
  refine ⟨ε, fun τ => (period_matrix_action γ τ)⁻¹ᵀ,
    fun x => S x.1 * exp (Real.pi * I * (x.2 ⬝ᵥ ((γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ))ᵀ *
      (period_matrix_action γ x.1)⁻¹ᵀ) *ᵥ x.2)),
    hε, fun τ h => (continuous_at_period_inverse_transpose hγ h).continuousWithinAt,
    fun x hx => ?_, fun τ hτ' z => ⟨mul_ne_zero (hS τ hτ').1 (Complex.exp_ne_zero _), fun c => ?_⟩⟩
  · have hE := hq.continuousAt.comp
      (((continuous_at_period_inverse_transpose hγ hx).comp continuousAt_fst).prodMk
        continuousAt_snd)
    exact ((hSc x.1 hx).comp continuousWithinAt_fst (fun y hy => hy)).mul hE.continuousWithinAt
  · exact (hS τ hτ').2 z c

end w_arith.AbelianHeights_1
