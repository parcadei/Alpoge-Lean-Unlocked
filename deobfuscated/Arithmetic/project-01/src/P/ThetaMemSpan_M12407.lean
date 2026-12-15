module
public import P.DifferentialSubmoduleCriterion_M08474
public import P.ThetaValueEqPhase_M04194

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Matrix Complex

variable {g : ℕ}

private def lift_fin_vector {M : ℕ} (q : Fin g → Fin M) : Fin g → ℤ := fun j => ((q j : ℕ) : ℤ)

private lemma complex_of_integer_vector_add (u v : Fin g → ℤ) : complex_of_integer_vector (u + v) = complex_of_integer_vector u + complex_of_integer_vector v := by
  ext j; simp [complex_of_integer_vector]

private lemma complex_of_integer_vector_sub (u v : Fin g → ℤ) : complex_of_integer_vector (u - v) = complex_of_integer_vector u - complex_of_integer_vector v := by
  ext j; simp [complex_of_integer_vector]

private lemma complex_integer_vector_smul (m : ℤ) (u : Fin g → ℤ) :
    complex_of_integer_vector (m • u) = (m : ℂ) • complex_of_integer_vector u := by
  ext j; simp [complex_of_integer_vector]

private lemma complex_of_integer_vector_neg_1 (u : Fin g → ℤ) : complex_of_integer_vector (-u) = -complex_of_integer_vector u := by
  ext j; simp [complex_of_integer_vector]

private lemma complex_of_integer_vector_zero : complex_of_integer_vector (0 : Fin g → ℤ) = 0 := by
  ext j; simp [complex_of_integer_vector]

private lemma complex_of_integer_vector_dot_product (u v : Fin g → ℤ) :
    complex_of_integer_vector u ⬝ᵥ complex_of_integer_vector v = ((u ⬝ᵥ v : ℤ) : ℂ) := by
  simp [complex_of_integer_vector, dotProduct]

private lemma grid_point_eq_inv_smul {M : ℕ} (a : Fin g → Fin M) :
    grid_point M a = (M : ℂ)⁻¹ • complex_of_integer_vector (lift_fin_vector a) := by
  ext j; simp [grid_point, complex_of_integer_vector, lift_fin_vector, div_eq_inv_mul]

private lemma grid_dot_add_period {M : ℕ} [NeZero M] (a : Fin g → Fin M)
    (u m : Fin g → ℤ) :
    grid_point M a ⬝ᵥ complex_of_integer_vector (u + (M : ℤ) • m) =
      grid_point M a ⬝ᵥ complex_of_integer_vector u + ((lift_fin_vector a ⬝ᵥ m : ℤ) : ℂ) := by
  have hM : (M : ℂ) ≠ 0 := NeZero.ne _
  rw [complex_of_integer_vector_add, complex_integer_vector_smul, dotProduct_add, dotProduct_smul]
  congr 1
  rw [grid_point_eq_inv_smul, smul_dotProduct, complex_of_integer_vector_dot_product]
  simp only [smul_eq_mul, Int.cast_natCast]
  field_simp

private lemma exp_add_int_mul_two_pi_i_1 (x : ℂ) (k : ℤ) : exp (x + k * (2 * Real.pi * I)) = exp x := by
  rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma sum_cyclic_character {M : ℕ} [NeZero M] (t : ℤ) :
    ∑ k : Fin M, exp (2 * Real.pi * I * (((k : ℕ) : ℂ) / M * t)) =
      if (M : ℤ) ∣ t then (M : ℂ) else 0 := by
  have hM : (M : ℂ) ≠ 0 := NeZero.ne _
  set ζ : ℂ := exp (2 * Real.pi * I * t / M) with hζ
  have h_loc_5629 : ∀ k : Fin M, exp (2 * Real.pi * I * (((k : ℕ) : ℂ) / M * t)) = ζ ^ (k : ℕ) := by
    intro k
    rw [hζ, ← Complex.exp_nat_mul]
    congr 1
    ring
  simp_rw [h_loc_5629]
  rw [Fin.sum_univ_eq_sum_range (fun k => ζ ^ k)]
  have hpi : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  split_ifs with hdvd
  · obtain ⟨s, hs⟩ := hdvd
    have h1 : ζ = 1 := by
      rw [hζ, show (2 * Real.pi * I * t / M : ℂ) = s * (2 * Real.pi * I) by
        rw [hs, div_eq_iff hM]; push_cast; ring]
      exact Complex.exp_int_mul_two_pi_mul_I s
    simp [h1]
  · have eva_108 : ζ ≠ 1 := by
      intro h1
      rw [hζ, Complex.exp_eq_one_iff] at h1
      obtain ⟨n, hn⟩ := h1
      apply hdvd
      refine ⟨n, ?_⟩
      have h2 : (2 * Real.pi * I) * (t : ℂ) = (2 * Real.pi * I) * ((M : ℂ) * n) := by
        rw [div_eq_iff hM] at hn
        rw [hn]
        ring
      exact_mod_cast mul_left_cancel₀ hpi h2
    have h_loc_22117 : ζ ^ M = 1 := by
      rw [hζ, ← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
      exact ⟨t, by field_simp⟩
    rw [geom_sum_eq eva_108, h_loc_22117, sub_self, zero_div]

private lemma grid_character_sum {M : ℕ} [NeZero M] (t : Fin g → ℤ) :
    ∑ a : Fin g → Fin M, exp (2 * Real.pi * I * (grid_point M a ⬝ᵥ complex_of_integer_vector t)) =
      if ∀ j, (M : ℤ) ∣ t j then (M : ℂ) ^ g else 0 := by
  have height_bound_prod : ∀ a : Fin g → Fin M, exp (2 * Real.pi * I * (grid_point M a ⬝ᵥ complex_of_integer_vector t)) =
      ∏ j, exp (2 * Real.pi * I * (((a j : ℕ) : ℂ) / M * t j)) := by
    intro a
    rw [← Complex.exp_sum, ← Finset.mul_sum]
    rfl
  simp_rw [height_bound_prod]
  rw [← Fintype.prod_sum (fun j (k : Fin M) => exp (2 * Real.pi * I * (((k : ℕ) : ℂ) / M * t j)))]
  simp_rw [sum_cyclic_character]
  split_ifs with h
  · simp [h]
  · push Not at h
    obtain ⟨j, hj⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])

private lemma dvd_lift_iff_zero {M : ℕ} [NeZero M] (q : Fin g → Fin M) :
    (∀ j, (M : ℤ) ∣ lift_fin_vector q j) ↔ q = 0 := by
  constructor
  · intro h
    funext j
    have hlt : |lift_fin_vector q j| < M := by
      rw [abs_of_nonneg (by simp [lift_fin_vector])]
      simp [lift_fin_vector]
    have h0 := Int.eq_zero_of_abs_lt_dvd (h j) hlt
    apply Fin.ext
    simp only [lift_fin_vector] at h0
    simp only [Pi.zero_apply, Fin.val_zero]
    exact_mod_cast h0
  · rintro rfl j
    simp [lift_fin_vector]

private lemma lift_projector_eq_mod {M : ℕ} (hM : 0 < M) (u : Fin g → ℤ) (j : Fin g) :
    lift_fin_vector (prime_local_projector M hM u) j = u j % (M : ℤ) := by
  simp only [lift_fin_vector, prime_local_projector]
  exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hM.ne'))

private lemma periodic_sum_translate {M : ℕ} [NeZero M] (φ : (Fin g → ℤ) → ℂ)
    (hφ : ∀ u m, φ (u + (M : ℤ) • m) = φ u) (t : Fin g → ℤ) :
    ∑ q : Fin g → Fin M, φ (lift_fin_vector q + t) = ∑ q : Fin g → Fin M, φ (lift_fin_vector q) := by
  have hM : 0 < M := NeZero.pos M
  have key : ∀ u, φ u = φ (lift_fin_vector (prime_local_projector M hM u)) := by
    intro u
    have hu : u = lift_fin_vector (prime_local_projector M hM u) + (M : ℤ) • (fun j => u j / (M : ℤ)) := by
      ext j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, lift_projector_eq_mod]
      exact (Int.emod_add_mul_ediv (u j) M).symm
    conv_lhs => rw [hu]
    exact hφ _ _
  refine Fintype.sum_bijective (fun q => prime_local_projector M hM (lift_fin_vector q + t)) ?_ _ _
    (fun q => key _)
  refine (Finite.injective_iff_bijective).mp fun q q' h => ?_
  funext j
  have h1 := congrArg (fun r : Fin g → Fin M => lift_fin_vector r j) h
  simp only [lift_projector_eq_mod, Pi.add_apply] at h1
  have h2 : lift_fin_vector q j % (M : ℤ) = lift_fin_vector q' j % (M : ℤ) :=
    Int.ModEq.add_right_cancel' (t j) h1
  have hq : ∀ r : Fin g → Fin M, 0 ≤ lift_fin_vector r j ∧ lift_fin_vector r j < M := fun r => by
    simp [lift_fin_vector]
  rw [Int.emod_eq_of_lt (hq q).1 (hq q).2, Int.emod_eq_of_lt (hq q').1 (hq q').2] at h2
  apply Fin.ext
  simp only [lift_fin_vector] at h2
  exact_mod_cast h2


private def theta_translate (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (f : (Fin g → ℂ) → ℂ)
    (q p : Fin g → ℤ) (z : Fin g → ℂ) : ℂ :=
  exp (Real.pi * I * (complex_of_integer_vector p ⬝ᵥ τ *ᵥ complex_of_integer_vector p) + 2 * Real.pi * I * M * (complex_of_integer_vector p ⬝ᵥ z)) *
    f (z + (M : ℂ)⁻¹ • (complex_of_integer_vector q + τ *ᵥ complex_of_integer_vector p))

private lemma theta_translate_period_left {M : ℕ} [NeZero M] {τ : Matrix (Fin g) (Fin g) ℂ}
    {f : (Fin g → ℂ) → ℂ} (hf : theta_transformation_law_2 (M ^ 2) τ f) (q p n : Fin g → ℤ) (z : Fin g → ℂ) :
    theta_translate M τ f (q + (M : ℤ) • n) p z = theta_translate M τ f q p z := by
  have hM : (M : ℂ) ≠ 0 := NeZero.ne _
  unfold theta_translate
  have hz : z + (M : ℂ)⁻¹ • (complex_of_integer_vector (q + (M : ℤ) • n) + τ *ᵥ complex_of_integer_vector p) =
      (z + (M : ℂ)⁻¹ • (complex_of_integer_vector q + τ *ᵥ complex_of_integer_vector p)) + complex_of_integer_vector n := by
    rw [complex_of_integer_vector_add, complex_integer_vector_smul]
    ext j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_natCast]
    field_simp
    ring
  rw [hz, ((hf.2 n _).1)]

private lemma theta_translate_period_right {M : ℕ} [NeZero M] {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : τ.IsSymm) {f : (Fin g → ℂ) → ℂ} (hf : theta_transformation_law_2 (M ^ 2) τ f) (q p n : Fin g → ℤ)
    (z : Fin g → ℂ) :
    theta_translate M τ f q (p + (M : ℤ) • n) z = theta_translate M τ f q p z := by
  have hM : (M : ℂ) ≠ 0 := NeZero.ne _
  unfold theta_translate
  have hz : z + (M : ℂ)⁻¹ • (complex_of_integer_vector q + τ *ᵥ complex_of_integer_vector (p + (M : ℤ) • n)) =
      (z + (M : ℂ)⁻¹ • (complex_of_integer_vector q + τ *ᵥ complex_of_integer_vector p)) + τ *ᵥ complex_of_integer_vector n := by
    rw [complex_of_integer_vector_add, complex_integer_vector_smul, mulVec_add, mulVec_smul]
    ext j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_natCast]
    field_simp
    ring
  rw [hz, ((hf.2 n _).2), ← mul_assoc, ← Complex.exp_add]
  congr 1
  rw [← exp_add_int_mul_two_pi_i_1 _ ((M : ℤ) * (n ⬝ᵥ q))]
  congr 1
  have hs := dot_mul_vec_comm_of_symm hτ (complex_of_integer_vector p) (complex_of_integer_vector n)
  rw [complex_of_integer_vector_add, complex_integer_vector_smul]
  simp only [dotProduct_add, add_dotProduct, mulVec_add, mulVec_smul, dotProduct_smul,
    smul_dotProduct, smul_eq_mul, Int.cast_natCast, Int.cast_mul,
    ← complex_of_integer_vector_dot_product, Nat.cast_pow]
  rw [hs]
  field_simp
  ring

private lemma theta_translate_add_grid {M : ℕ} [NeZero M] (τ : Matrix (Fin g) (Fin g) ℂ)
    (f : (Fin g → ℂ) → ℂ) (q p q₀ : Fin g → ℤ) (z : Fin g → ℂ) :
    theta_translate M τ f q p (z + (M : ℂ)⁻¹ • complex_of_integer_vector q₀) = theta_translate M τ f (q + q₀) p z := by
  have hM : (M : ℂ) ≠ 0 := NeZero.ne _
  unfold theta_translate
  have hz : z + (M : ℂ)⁻¹ • complex_of_integer_vector q₀ + (M : ℂ)⁻¹ • (complex_of_integer_vector q + τ *ᵥ complex_of_integer_vector p) =
      z + (M : ℂ)⁻¹ • (complex_of_integer_vector (q + q₀) + τ *ᵥ complex_of_integer_vector p) := by
    rw [complex_of_integer_vector_add]
    ext j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hz]
  congr 1
  rw [← exp_add_int_mul_two_pi_i_1 _ (-(p ⬝ᵥ q₀))]
  congr 1
  simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, complex_of_integer_vector_dot_product, Int.cast_neg]
  field_simp
  ring

private lemma theta_translate_add_matrix_period {M : ℕ} [NeZero M] {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : τ.IsSymm) (f : (Fin g → ℂ) → ℂ) (q p n : Fin g → ℤ) (z : Fin g → ℂ) :
    theta_translate M τ f q p (z + (M : ℂ)⁻¹ • (τ *ᵥ complex_of_integer_vector n)) =
      exp (-(Real.pi * I * (complex_of_integer_vector n ⬝ᵥ τ *ᵥ complex_of_integer_vector n) +
        2 * Real.pi * I * M * (complex_of_integer_vector n ⬝ᵥ z))) * theta_translate M τ f q (p + n) z := by
  have hM : (M : ℂ) ≠ 0 := NeZero.ne _
  unfold theta_translate
  have hz : z + (M : ℂ)⁻¹ • (τ *ᵥ complex_of_integer_vector n) + (M : ℂ)⁻¹ • (complex_of_integer_vector q + τ *ᵥ complex_of_integer_vector p) =
      z + (M : ℂ)⁻¹ • (complex_of_integer_vector q + τ *ᵥ complex_of_integer_vector (p + n)) := by
    rw [complex_of_integer_vector_add, mulVec_add]
    ext j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hz, ← mul_assoc, ← Complex.exp_add]
  congr 2
  have hs := dot_mul_vec_comm_of_symm hτ (complex_of_integer_vector p) (complex_of_integer_vector n)
  rw [complex_of_integer_vector_add]
  simp only [dotProduct_add, add_dotProduct, mulVec_add, dotProduct_smul, smul_eq_mul]
  rw [hs]
  field_simp
  ring

private lemma differentiable_theta_translate (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ)
    {f : (Fin g → ℂ) → ℂ} (hf : Differentiable ℂ f) (q p : Fin g → ℤ) :
    Differentiable ℂ (theta_translate M τ f q p) := by
  have coefficient_linear_map_3 : Differentiable ℂ fun z : Fin g → ℂ => complex_of_integer_vector p ⬝ᵥ z := by
    unfold dotProduct; fun_prop
  unfold theta_translate
  exact (((coefficient_linear_map_3.const_mul _).const_add _).cexp).mul (hf.comp (differentiable_id.add_const _))

private def character_phase {M : ℕ} (a : Fin g → Fin M) (q : Fin g → ℤ) : ℂ :=
  exp (-(2 * Real.pi * I * (grid_point M a ⬝ᵥ complex_of_integer_vector q)))

private lemma character_phase_periodic {M : ℕ} [NeZero M] (a : Fin g → Fin M)
    (u m : Fin g → ℤ) : character_phase a (u + (M : ℤ) • m) = character_phase a u := by
  unfold character_phase
  rw [grid_dot_add_period, ← exp_add_int_mul_two_pi_i_1 _ (lift_fin_vector a ⬝ᵥ m)]
  congr 1
  ring

private lemma character_phase_add {M : ℕ} (a : Fin g → Fin M) (u n : Fin g → ℤ) :
    character_phase a (u - n) =
      exp (2 * Real.pi * I * (grid_point M a ⬝ᵥ complex_of_integer_vector n)) * character_phase a u := by
  unfold character_phase
  rw [← Complex.exp_add, complex_of_integer_vector_sub, dotProduct_sub]
  congr 1
  ring

private def theta_function_transform (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (f : (Fin g → ℂ) → ℂ)
    (a b : Fin g → Fin M) (z : Fin g → ℂ) : ℂ :=
  ∑ q : Fin g → Fin M, ∑ p : Fin g → Fin M,
    character_phase a (lift_fin_vector q) * character_phase b (-lift_fin_vector p) *
      theta_translate M τ f (lift_fin_vector q) (lift_fin_vector p) z

private lemma theta_transform_eq_smul_theta_value {M : ℕ} [NeZero M] {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel_1 τ)
    {f : (Fin g → ℂ) → ℂ} (hf : theta_transformation_law_2 (M ^ 2) τ f) (a b : Fin g → Fin M) :
    ∃ s : ℂ, ∀ z, theta_function_transform M τ f a b z = s * the_102 M τ ((M : ℂ) • z) (a, b) := by
  have hM : (M : ℂ) ≠ 0 := NeZero.ne _
  set H : (Fin g → ℂ) → ℂ := fun w => theta_function_transform M τ f a b ((M : ℂ)⁻¹ • w) with hH
  have hdiff : Differentiable ℂ H := by
    have hS := fun q p => (differentiable_theta_translate M τ hf.1 q p).comp
      (differentiable_id.const_smul ((M : ℂ)⁻¹))
    simp only [hH, theta_function_transform]
    refine Differentiable.fun_sum fun q _ => Differentiable.fun_sum fun p _ => ?_
    exact (hS _ _).const_mul _
  have h₁ : ∀ (n : Fin g → ℤ) (w : Fin g → ℂ), H (w + complex_of_integer_vector n) =
      exp (2 * Real.pi * I * (grid_point M a ⬝ᵥ complex_of_integer_vector n)) * H w := by
    intro n w
    simp only [hH, theta_function_transform, smul_add, theta_translate_add_grid, Finset.mul_sum]
    have := periodic_sum_translate (M := M) (fun u => ∑ p : Fin g → Fin M,
      character_phase a (u - n) * character_phase b (-lift_fin_vector p) *
        theta_translate M τ f u (lift_fin_vector p) ((M : ℂ)⁻¹ • w)) (fun u m => by
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [theta_translate_period_left hf, add_sub_right_comm, character_phase_periodic]) n
    simp only [add_sub_cancel_right] at this
    rw [this]
    refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => ?_
    rw [character_phase_add]
    ring
  have h₂ : ∀ (n : Fin g → ℤ) (w : Fin g → ℂ), H (w + τ *ᵥ complex_of_integer_vector n) =
      exp (-(Real.pi * I * (complex_of_integer_vector n ⬝ᵥ τ *ᵥ complex_of_integer_vector n)) -
        2 * Real.pi * I * (complex_of_integer_vector n ⬝ᵥ (w + grid_point M b))) * H w := by
    intro n w
    simp only [hH, theta_function_transform, smul_add, theta_translate_add_matrix_period hτ.1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    have := periodic_sum_translate (M := M) (fun u =>
      character_phase a (lift_fin_vector q) * character_phase b (-(u - n)) *
        theta_translate M τ f (lift_fin_vector q) u ((M : ℂ)⁻¹ • w)) (fun u m => by
          rw [theta_translate_period_right hτ.1 hf, add_sub_right_comm, neg_add, ← smul_neg,
            character_phase_periodic]) n
    simp only [add_sub_cancel_right] at this
    have parabolic_lie_automorphism_exp_of_nilpotent_ad : exp (-(Real.pi * I * (complex_of_integer_vector n ⬝ᵥ τ *ᵥ complex_of_integer_vector n)) -
        2 * Real.pi * I * (complex_of_integer_vector n ⬝ᵥ (w + grid_point M b))) =
        exp (-(Real.pi * I * (complex_of_integer_vector n ⬝ᵥ τ *ᵥ complex_of_integer_vector n) +
          2 * Real.pi * I * M * (complex_of_integer_vector n ⬝ᵥ (M : ℂ)⁻¹ • w))) *
        exp (2 * Real.pi * I * (grid_point M b ⬝ᵥ complex_of_integer_vector (-n))) := by
      rw [← Complex.exp_add]
      congr 1
      rw [complex_of_integer_vector_neg_1, dotProduct_neg, dotProduct_add, dotProduct_smul, dotProduct_comm
        (grid_point M b)]
      simp only [smul_eq_mul]
      field_simp
      ring
    set E := exp (-(Real.pi * I * (complex_of_integer_vector n ⬝ᵥ τ *ᵥ complex_of_integer_vector n) +
      2 * Real.pi * I * M * (complex_of_integer_vector n ⬝ᵥ (M : ℂ)⁻¹ • w))) with hE
    calc _ = E * ∑ p : Fin g → Fin M, character_phase a (lift_fin_vector q) *
          character_phase b (-lift_fin_vector p) *
            theta_translate M τ f (lift_fin_vector q) (lift_fin_vector p + n) ((M : ℂ)⁻¹ • w) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => ?_
          ring
      _ = _ := by
          rw [this, Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [show -(lift_fin_vector p - n) = -lift_fin_vector p - -n by abel, character_phase_add]
          rw [parabolic_lie_automorphism_exp_of_nilpotent_ad]
          ring
  obtain ⟨s, hs⟩ := quasiperiodic_integer_translation differential_submodule_criterion hτ (grid_point M a)
    (grid_point M b) hdiff h₁ h₂
  refine ⟨s, fun z => ?_⟩
  have hz := hs ((M : ℂ) • z)
  simp only [hH, smul_smul, inv_mul_cancel₀ hM, one_smul] at hz
  rw [hz, theta_value_eq_phase]


private lemma sum_theta_transform_eq_scaled {M : ℕ} [NeZero M] (τ : Matrix (Fin g) (Fin g) ℂ)
    (f : (Fin g → ℂ) → ℂ) (z : Fin g → ℂ) :
    ∑ a : Fin g → Fin M, ∑ b : Fin g → Fin M, theta_function_transform M τ f a b z =
      (M : ℂ) ^ g * (M : ℂ) ^ g * f z := by
  have hχ : ∀ q : Fin g → Fin M, ∑ a : Fin g → Fin M, character_phase a (lift_fin_vector q) =
      if q = 0 then (M : ℂ) ^ g else 0 := by
    intro q
    have h : ∀ a : Fin g → Fin M, character_phase a (lift_fin_vector q) =
        exp (2 * Real.pi * I * (grid_point M a ⬝ᵥ complex_of_integer_vector (-lift_fin_vector q))) := by
      intro a
      unfold character_phase
      rw [complex_of_integer_vector_neg_1, dotProduct_neg, mul_neg]
    simp_rw [h, grid_character_sum]
    simp only [Pi.neg_apply, Int.dvd_neg, dvd_lift_iff_zero]
  have hψ : ∀ p : Fin g → Fin M, ∑ b : Fin g → Fin M, character_phase b (-lift_fin_vector p) =
      if p = 0 then (M : ℂ) ^ g else 0 := by
    intro p
    have h : ∀ b : Fin g → Fin M, character_phase b (-lift_fin_vector p) =
        exp (2 * Real.pi * I * (grid_point M b ⬝ᵥ complex_of_integer_vector (lift_fin_vector p))) := by
      intro b
      unfold character_phase
      rw [complex_of_integer_vector_neg_1, dotProduct_neg, mul_neg, neg_neg]
    simp_rw [h, grid_character_sum, dvd_lift_iff_zero]
  have h0 : theta_translate M τ f (lift_fin_vector (0 : Fin g → Fin M)) (lift_fin_vector (0 : Fin g → Fin M)) z =
      f z := by
    have hr : lift_fin_vector (0 : Fin g → Fin M) = 0 := by
      funext j
      simp [lift_fin_vector]
    simp [theta_translate, hr, complex_of_integer_vector_zero]
  calc _ = ∑ a : Fin g → Fin M, ∑ q : Fin g → Fin M, ∑ b : Fin g → Fin M,
        ∑ p : Fin g → Fin M,
          character_phase a (lift_fin_vector q) * character_phase b (-lift_fin_vector p) *
          theta_translate M τ f (lift_fin_vector q) (lift_fin_vector p) z :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ q : Fin g → Fin M, ∑ a : Fin g → Fin M, ∑ b : Fin g → Fin M,
        ∑ p : Fin g → Fin M,
          character_phase a (lift_fin_vector q) * character_phase b (-lift_fin_vector p) *
          theta_translate M τ f (lift_fin_vector q) (lift_fin_vector p) z := Finset.sum_comm
    _ = ∑ q : Fin g → Fin M, ∑ a : Fin g → Fin M, ∑ p : Fin g → Fin M,
        ∑ b : Fin g → Fin M,
          character_phase a (lift_fin_vector q) * character_phase b (-lift_fin_vector p) *
          theta_translate M τ f (lift_fin_vector q) (lift_fin_vector p) z :=
        Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ q : Fin g → Fin M, ∑ p : Fin g → Fin M,
        (∑ a : Fin g → Fin M, character_phase a (lift_fin_vector q)) *
          (∑ b : Fin g → Fin M, character_phase b (-lift_fin_vector p)) *
            theta_translate M τ f (lift_fin_vector q) (lift_fin_vector p) z := by
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
    _ = _ := by
        simp only [hχ, hψ]
        rw [Fintype.sum_eq_single 0 fun q hq => by simp [hq]]
        rw [Fintype.sum_eq_single 0 fun p hp => by simp [hp]]
        simp only [↓reduceIte, h0]

theorem theta_mem_span {M : ℕ} [NeZero M]
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel_1 τ) {f : (Fin g → ℂ) → ℂ}
    (hf : theta_transformation_law_2 (M ^ 2) τ f) :
    f ∈ Submodule.span ℂ
      (Set.range fun c : Der_100 g M => fun z => the_102 M τ ((M : ℂ) • z) c) := by
  have hM : (M : ℂ) ≠ 0 := NeZero.ne _
  have ten_101 : (M : ℂ) ^ g * (M : ℂ) ^ g ≠ 0 := mul_ne_zero (pow_ne_zero _ hM) (pow_ne_zero _ hM)
  choose s hs using theta_transform_eq_smul_theta_value hτ hf
  have hf' : f = ∑ a : Fin g → Fin M, ∑ b : Fin g → Fin M,
      (((M : ℂ) ^ g * (M : ℂ) ^ g)⁻¹ * s a b) •
        fun z => the_102 M τ ((M : ℂ) • z) (a, b) := by
    funext z
    have h := sum_theta_transform_eq_scaled (M := M) τ f z
    simp only [hs] at h
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    calc f z = (((M : ℂ) ^ g * (M : ℂ) ^ g)⁻¹ * ((M : ℂ) ^ g * (M : ℂ) ^ g)) * f z := by
          rw [inv_mul_cancel₀ ten_101, one_mul]
      _ = ((M : ℂ) ^ g * (M : ℂ) ^ g)⁻¹ * ∑ a : Fin g → Fin M, ∑ b : Fin g → Fin M,
          s a b * the_102 M τ ((M : ℂ) • z) (a, b) := by rw [mul_assoc, ← h]
      _ = _ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          ring
  rw [hf']
  exact Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun b _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨(a, b), rfl⟩)


end w_arith.AbelianHeights_1
