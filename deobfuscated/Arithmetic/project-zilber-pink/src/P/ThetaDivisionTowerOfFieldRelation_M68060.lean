import P.NormSqMulPowLeSumOfSquares_M43680

set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.NumberFieldSubfields_1
open Matrix Complex NumberField is_admissible_matrix.galois_equivariant_correspondence_growth is_admissible_matrix.complex_span_of_rational_vectors
open MatrixSubmoduleGeometry (exists_integral_adjoint_separator exists_bounded_radical_certificate mixed_monomial_coordinate exists_fraction_of_adjoin_eq PeriodUniformization EvenAutomorphicFunctionConditions GeneratedDegreeBound Std theta_transformation_law_3 mat_110 IsRat pairing_condition_of_abs_det_le exists_positive_trace_ratio period_endomorphism_algebra projective_point_field_condition)

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma one_le_pow_of_one_le_1 {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {a : Γ} (h : 1 ≤ a) (k : ℕ) : 1 ≤ a ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ]; simpa using mul_le_mul' ih h

lemma valuation_root_of_unity_le_one {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (ν : ℂ →*₀ Γ) {ζ : ℂ} {n : ℕ} (hn : 0 < n)
    (h : ζ ^ n = 1) : ν ζ ≤ 1 := by
  by_contra hc
  push_neg at hc
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have h2 : ν ζ ≤ ν ζ ^ (k + 1) := by
    rw [pow_succ]; simpa using mul_le_mul' (one_le_pow_of_one_le_1 hc.le k) (le_refl (ν ζ))
  have h3 : ν ζ ^ (k + 1) = 1 := by rw [← map_pow, h, map_one]
  exact absurd (hc.trans_le (h2.trans h3.le)) (lt_irrefl _)

lemma valuation_sum_le_pow_card_mul {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (ν : ℂ →*₀ Γ) (t : Γ) (ht : Pad_200 ν t) {β : Type}
    [DecidableEq β] (s : Finset β) (f : β → ℂ) (B : Γ) (hB : ∀ b ∈ s, ν (f b) ≤ B) :
    ν (∑ b ∈ s, f b) ≤ t ^ s.card * B := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have hc : (insert a s).card = s.card + 1 := by simp [ha]
    rw [hc]
    have h3 := ih (fun b hb => hB b (Finset.mem_insert_of_mem hb))
    have h2 : ν (f a) ≤ t ^ s.card * B :=
      (hB a (Finset.mem_insert_self a s)).trans (by simpa using mul_le_mul' (one_le_pow_of_one_le_1 ht.1 s.card) (le_refl B))
    calc ν (f a + ∑ b ∈ s, f b) ≤ t * max (ν (f a)) (ν (∑ b ∈ s, f b)) := ht.2 _ _
      _ ≤ t * (t ^ s.card * B) := mul_le_mul' (le_refl t) (max_le h2 h3)
      _ = t ^ (s.card + 1) * B := by rw [pow_succ, mul_assoc]; exact mul_left_comm _ _ _

lemma exists_common_projective_scale (k : IntermediateField ℚ ℂ) {κ : Type} (v : κ → ℂ) (h : ArithmeticProjectorData k v) :
    ∃ R : ℂ, ∀ i, ∃ c ∈ k, v i = c * R := by
  by_cases h0 : ∃ i0, v i0 ≠ 0
  · obtain ⟨i0, mul_vec_mem_kernel⟩ := h0
    exact ⟨v i0, fun i => ⟨v i / v i0, h i i0, (div_mul_cancel₀ _ mul_vec_mem_kernel).symm⟩⟩
  · push_neg at h0
    exact ⟨0, fun i => ⟨0, zero_mem k, by simp [h0 i]⟩⟩

lemma projector_data_of_common_factor (k : IntermediateField ℚ ℂ) {κ : Type} (v : κ → ℂ) (R : ℂ) (h : ∀ i, ∃ c ∈ k, v i = c * R) :
    ArithmeticProjectorData k v := by
  intro i j
  obtain ⟨ci, hci, hi⟩ := h i
  obtain ⟨exists_alg_equiv_of_fixed_values, hcj, hj⟩ := h j
  rw [hi, hj]
  by_cases hR : R = 0
  · simp [hR, zero_mem]
  · rw [mul_div_mul_right _ _ hR]; exact div_mem hci hcj

lemma phase_add (a b : ℝ) : MatrixSubmoduleGeometry.eval_product_coeff_relation (a + b) = MatrixSubmoduleGeometry.eval_product_coeff_relation a * MatrixSubmoduleGeometry.eval_product_coeff_relation b := by
  unfold MatrixSubmoduleGeometry.eval_product_coeff_relation; rw [← Complex.exp_add]; congr 1; push_cast; ring

lemma product_coefficient_pow (a : ℝ) (n : ℕ) : MatrixSubmoduleGeometry.eval_product_coeff_relation a ^ n = MatrixSubmoduleGeometry.eval_product_coeff_relation (n * a) := by
  unfold MatrixSubmoduleGeometry.eval_product_coeff_relation; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring

lemma product_coefficient_int_eq_one (z : ℤ) : MatrixSubmoduleGeometry.eval_product_coeff_relation z = 1 := by
  unfold MatrixSubmoduleGeometry.eval_product_coeff_relation
  rw [← Complex.exp_int_mul_two_pi_mul_I z]; congr 1; push_cast; ring

lemma phase_ne_zero (a : ℝ) : MatrixSubmoduleGeometry.eval_product_coeff_relation a ≠ 0 := Complex.exp_ne_zero _

lemma adjoint_separator_add_left_1 (E : Matrix ι ι ℤ) (x x' y : ι → ℝ) : exists_integral_adjoint_separator E (x + x') y = exists_integral_adjoint_separator E x y + exists_integral_adjoint_separator E x' y := by
  unfold MatrixSubmoduleGeometry.exists_integral_adjoint_separator; rw [add_dotProduct]

lemma adjoint_separator_add_right_1 (E : Matrix ι ι ℤ) (x y y' : ι → ℝ) : exists_integral_adjoint_separator E x (y + y') = exists_integral_adjoint_separator E x y + exists_integral_adjoint_separator E x y' := by
  unfold MatrixSubmoduleGeometry.exists_integral_adjoint_separator; rw [mulVec_add, dotProduct_add]

lemma exists_root_of_unity_period_factor (E : Matrix ι ι ℤ) (J : Matrix ι ι ℝ) (θ : (ι → ℝ) → ℂ) (h_loc_2794 : EvenAutomorphicFunctionConditions E J θ) (N : ℕ) (hN : 0 < N)
    (x : ι → ℤ) : ∃ (r : ι → Fin N) (u : ℂ), u ^ (2 * N) = 1 ∧ ∀ P, PeriodUniformization E (exists_fraction_of_adjoin_eq N x) θ P = u * is_algebraic_of_mem_adjoin_1 E θ N P r := by
  have h_loc_25007 : (N : ℤ) ≠ 0 := by exact_mod_cast hN.ne'
  have h_le_1119 : (0 : ℤ) < N := by exact_mod_cast hN
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  let r : ι → Fin N := fun i => ⟨(x i % N).toNat, by
      have h1 := Int.emod_nonneg (x i) h_loc_25007
      have h2 := Int.emod_lt_of_pos (x i) h_le_1119
      omega⟩
  let t : ι → ℤ := fun i => x i / N
  have hR : ∀ i, (((r i : ℕ)) : ℤ) = x i % N := fun i => Int.toNat_of_nonneg (Int.emod_nonneg _ h_loc_25007)
  have hx : exists_fraction_of_adjoin_eq N x = exists_fraction_of_adjoin_eq N (fun i => ((r i : ℕ) : ℤ)) + mixed_monomial_coordinate t := by
    funext i
    show (x i : ℝ) / N = ((((r i : ℕ)) : ℤ) : ℝ) / N + ((x i / N : ℤ) : ℝ)
    rw [hR]
    have hxi : (x i : ℝ) = ((x i % N : ℤ) : ℝ) + N * ((x i / N : ℤ) : ℝ) := by
      exact_mod_cast (Int.emod_add_mul_ediv (x i) N).symm
    rw [hxi]
    field_simp
  obtain ⟨ε, hε2, hper⟩ : ∃ ε : ℂ, ε ^ 2 = 1 ∧ ∀ Q, MatrixSubmoduleGeometry.eval_product_coeff_relation (exists_integral_adjoint_separator E (mixed_monomial_coordinate t) Q / 2) * θ (Q + mixed_monomial_coordinate t) = ε * θ Q := by
    rcases h_loc_2794.eve_101 t with hp | hp
    · exact ⟨1, by norm_num, fun Q => by simpa [MatrixSubmoduleGeometry.PeriodUniformization] using congrFun hp Q⟩
    · exact ⟨-1, by norm_num, fun Q => by simpa [MatrixSubmoduleGeometry.PeriodUniformization] using congrFun hp Q⟩
  set R : ι → ℤ := fun i => ((r i : ℕ) : ℤ) with h_loc_18331
  refine ⟨r, ε * MatrixSubmoduleGeometry.eval_product_coeff_relation (-(exists_integral_adjoint_separator E (mixed_monomial_coordinate t) (exists_fraction_of_adjoin_eq N R)) / 2), ?_, ?_⟩
  · obtain ⟨z0, h_loc_8439⟩ : ∃ z0 : ℤ, exists_integral_adjoint_separator E (mixed_monomial_coordinate t) (exists_fraction_of_adjoin_eq N R) * N = z0 := by
      refine ⟨t ⬝ᵥ E *ᵥ R, ?_⟩
      simp only [MatrixSubmoduleGeometry.exists_integral_adjoint_separator, MatrixSubmoduleGeometry.exists_fraction_of_adjoin_eq, MatrixSubmoduleGeometry.mixed_monomial_coordinate, dotProduct, mulVec, Matrix.map_apply]
      push_cast
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_assoc, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      field_simp
    rw [mul_pow, pow_mul, hε2, one_pow, one_mul, product_coefficient_pow]
    have : ((2 * N : ℕ) : ℝ) * (-(exists_integral_adjoint_separator E (mixed_monomial_coordinate t) (exists_fraction_of_adjoin_eq N R)) / 2) = ((-z0 : ℤ) : ℝ) := by
      push_cast; rw [← h_loc_8439]; ring
    rw [this, product_coefficient_int_eq_one]
  · intro P
    have h_loc_5859 := hper (P + exists_fraction_of_adjoin_eq N R)
    show MatrixSubmoduleGeometry.eval_product_coeff_relation (exists_integral_adjoint_separator E (exists_fraction_of_adjoin_eq N x) P / 2) * θ (P + exists_fraction_of_adjoin_eq N x) = _ * (MatrixSubmoduleGeometry.eval_product_coeff_relation (exists_integral_adjoint_separator E (exists_fraction_of_adjoin_eq N R) P / 2) * θ (P + exists_fraction_of_adjoin_eq N R))
    rw [hx, ← add_assoc]
    have key : MatrixSubmoduleGeometry.eval_product_coeff_relation (exists_integral_adjoint_separator E (exists_fraction_of_adjoin_eq N R + mixed_monomial_coordinate t) P / 2) =
        MatrixSubmoduleGeometry.eval_product_coeff_relation (exists_integral_adjoint_separator E (mixed_monomial_coordinate t) (P + exists_fraction_of_adjoin_eq N R) / 2) * MatrixSubmoduleGeometry.eval_product_coeff_relation ((exists_integral_adjoint_separator E (exists_fraction_of_adjoin_eq N R) P - exists_integral_adjoint_separator E (mixed_monomial_coordinate t) (exists_fraction_of_adjoin_eq N R)) / 2) := by
      rw [← phase_add, adjoint_separator_add_left_1, adjoint_separator_add_right_1]; congr 1; ring
    have grading_compatibility_of_conjugation : MatrixSubmoduleGeometry.eval_product_coeff_relation (-(exists_integral_adjoint_separator E (mixed_monomial_coordinate t) (exists_fraction_of_adjoin_eq N R)) / 2) * MatrixSubmoduleGeometry.eval_product_coeff_relation (exists_integral_adjoint_separator E (exists_fraction_of_adjoin_eq N R) P / 2) =
        MatrixSubmoduleGeometry.eval_product_coeff_relation ((exists_integral_adjoint_separator E (exists_fraction_of_adjoin_eq N R) P - exists_integral_adjoint_separator E (mixed_monomial_coordinate t) (exists_fraction_of_adjoin_eq N R)) / 2) := by
      rw [← phase_add]; congr 1; ring
    rw [key, mul_comm (MatrixSubmoduleGeometry.eval_product_coeff_relation (exists_integral_adjoint_separator E (mixed_monomial_coordinate t) (P + exists_fraction_of_adjoin_eq N R) / 2)), mul_assoc, h_loc_5859, ← grading_compatibility_of_conjugation]
    ring

lemma half_period_eq_scaled_characteristic (h_loc_14912 : ℕ) (h_loc_13404 : 0 < h_loc_14912) (c : ι → Fin 2) :
    exists_fraction_of_adjoin_eq (2 * h_loc_14912) (fun i => (h_loc_14912 : ℤ) * ((c i : ℕ) : ℤ)) = mat_110 c := by
  funext i
  have : (h_loc_14912 : ℝ) ≠ 0 := by exact_mod_cast h_loc_13404.ne'
  simp only [MatrixSubmoduleGeometry.exists_fraction_of_adjoin_eq, MatrixSubmoduleGeometry.mat_110]
  push_cast
  field_simp

theorem theta_division_tower_of_field_relation (hle_101 : intermediate_field_relation_hypothesis) : ThetaDivisionTower := by
  intro ι _ _ E J θ A D M p k h_loc_2794 h_loc_11407 h_le_3523 h_loc_16911 first_period_eq hM2
  obtain ⟨h_loc_14912, rfl⟩ := hM2
  intro N p'
  have h_loc_13404 : 0 < h_loc_14912 := by omega
  have hD : 0 < D := h_loc_16911.1
  have hN : 0 < N := by positivity
  obtain ⟨s, hs0, hsK⟩ := h_le_3523 (Fin 2) A D h_loc_16911
  obtain ⟨y, hy⟩ : ∃ y : ι × Fin 2 → ℝ, ∀ i, y (i, 0) = 0 ∧ y (i, 1) = p i :=
    ⟨fun q => if q.2 = 1 then p q.1 else 0, fun i => by simp⟩
  have hp' : (fun i => ((D : ℝ)⁻¹ • exists_positive_trace_ratio (pairing_condition_of_abs_det_le A) *ᵥ y) (i, 0)) = p' := by
    funext i
    simp only [p', Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, hy, Matrix.smul_apply,
      Pi.smul_apply, smul_eq_mul, MatrixSubmoduleGeometry.exists_positive_trace_ratio, MatrixSubmoduleGeometry.pairing_condition_of_abs_det_le, is_admissible_matrix.exists_positive_trace_ratio, extract_matrix_block, Matrix.map_apply, Matrix.of_apply, mul_zero,
      zero_add, Finset.mul_sum]
  obtain ⟨cc, hcc⟩ := h_loc_11407 (fun i => ((D : ℝ)⁻¹ • exists_positive_trace_ratio (pairing_condition_of_abs_det_le A) *ᵥ y) (i, 1))
  let c1 : ι → ℤ := fun i => (h_loc_14912 : ℤ) * ((cc i : ℕ) : ℤ)
  set F := PeriodUniformization E (exists_fraction_of_adjoin_eq (2 * h_loc_14912) c1) θ (fun i => ((D : ℝ)⁻¹ • exists_positive_trace_ratio (pairing_condition_of_abs_det_le A) *ᵥ y) (i, 1)) with h_loc_13165
  have hF : F ≠ 0 := by
    rw [h_loc_13165, half_period_eq_scaled_characteristic h_loc_14912 h_loc_13404 cc]
    exact mul_ne_zero (phase_ne_zero _) hcc
  have hsF : s * F ≠ 0 := mul_ne_zero hs0 hF
  obtain ⟨cc', h_loc_15872⟩ := h_loc_11407 p'
  let h_loc_1798 : ι → Fin (2 * h_loc_14912) := fun i => ⟨h_loc_14912 * (cc' i : ℕ), by
    have h1 : (cc' i : ℕ) < 2 := (cc' i).2
    have h2 : h_loc_14912 * (cc' i : ℕ) ≤ h_loc_14912 * 1 := Nat.mul_le_mul_left _ (by omega)
    omega⟩
  have h_lt_482 : is_algebraic_of_mem_adjoin_1 E θ (2 * h_loc_14912) p' h_loc_1798 ≠ 0 := by
    have : exists_fraction_of_adjoin_eq (2 * h_loc_14912) (fun i => ((h_loc_1798 i : ℕ) : ℤ)) = mat_110 cc' := by
      rw [← half_period_eq_scaled_characteristic h_loc_14912 h_loc_13404 cc']
      funext i
      simp [h_loc_1798]
    show PeriodUniformization E (exists_fraction_of_adjoin_eq (2 * h_loc_14912) (fun i => ((h_loc_1798 i : ℕ) : ℤ))) θ p' ≠ 0
    rw [this]
    exact mul_ne_zero (phase_ne_zero _) h_loc_15872
  obtain ⟨coeff_add_2, hca⟩ : ∃ f : (ι → Fin (2 * h_loc_14912)) → ι × Fin 2 → ℤ, ∀ a i, f a (i, 0) = ((a i : ℕ) : ℤ) ∧ f a (i, 1) = c1 i :=
    ⟨fun a q => if q.2 = 1 then c1 q.1 else ((a q.1 : ℕ) : ℤ), fun a i => by simp⟩
  choose ζ X hζ hX using fun a => hsK (2 * h_loc_14912) first_period_eq (coeff_add_2 a)
  have h_loc_5482 : ∀ a, s * (is_algebraic_of_mem_adjoin_1 E θ (2 * h_loc_14912) p' a * F) = ∑ m, ζ a m *
      (PeriodUniformization E (exists_fraction_of_adjoin_eq N (fun i => X a m (i, 0))) θ 0 * PeriodUniformization E (exists_fraction_of_adjoin_eq N (fun i => X a m (i, 1))) θ p) := by
    intro a
    have h := hX a y
    simp only [Fin.prod_univ_two] at h
    have e0 : (fun i => coeff_add_2 a (i, 0)) = fun i => ((a i : ℕ) : ℤ) := funext fun i => (hca a i).1
    have e1 : (fun i => coeff_add_2 a (i, 1)) = c1 := funext fun i => (hca a i).2
    have frame_residual : (fun i => y (i, 0)) = 0 := funext fun i => (hy i).1
    have mixed_anticommutator_eq_scaled_delta : (fun i => y (i, 1)) = p := funext fun i => (hy i).2
    rw [e0, e1, hp'] at h
    simp only [frame_residual, mixed_anticommutator_eq_scaled_delta] at h
    exact h
  let w : (ι → Fin N) × (ι → Fin N) → ℂ := fun q => is_algebraic_of_mem_adjoin_1 E θ N p q.1 * is_algebraic_of_mem_adjoin_1 E θ N 0 q.2
  have h_loc_5629 : ∀ a m, ∃ (ρ : ℂ) (q : (ι → Fin N) × (ι → Fin N)), ρ ^ (2 * N ^ 2) = 1 ∧
      ζ a m * (PeriodUniformization E (exists_fraction_of_adjoin_eq N (fun i => X a m (i, 0))) θ 0 * PeriodUniformization E (exists_fraction_of_adjoin_eq N (fun i => X a m (i, 1))) θ p) = ρ * w q := by
    intro a m
    obtain ⟨tendsto_inv_pow_at_top_zero, u0, hu0, h0⟩ := exists_root_of_unity_period_factor E J θ h_loc_2794 N hN (fun i => X a m (i, 0))
    obtain ⟨r1, u1, hu1, h1⟩ := exists_root_of_unity_period_factor E J θ h_loc_2794 N hN (fun i => X a m (i, 1))
    have hz : ζ a m ^ (2 * N ^ 2) = 1 := hζ a m
    have sq : ∀ u : ℂ, u ^ (2 * N) = 1 → u ^ (2 * N ^ 2) = 1 := by
      intro u hu; rw [show 2 * N ^ 2 = 2 * N * N by ring, pow_mul, hu, one_pow]
    refine ⟨ζ a m * u0 * u1, (r1, tendsto_inv_pow_at_top_zero), ?_, ?_⟩
    · rw [mul_pow, mul_pow, hz, sq u0 hu0, sq u1 hu1]; simp
    · rw [h0, h1]; simp only [w]; ring
  choose ρ q hρ hq using h_loc_5629
  have h_loc_17490 : ∀ a, ((s * F) • is_algebraic_of_mem_adjoin_1 E θ (2 * h_loc_14912) p') a = ∑ m, ρ a m * w (q a m) := by
    intro a
    rw [Pi.smul_apply, smul_eq_mul, show s * F * is_algebraic_of_mem_adjoin_1 E θ (2 * h_loc_14912) p' a = s * (is_algebraic_of_mem_adjoin_1 E θ (2 * h_loc_14912) p' a * F) by ring,
      h_loc_5482 a]
    exact Finset.sum_congr rfl fun m _ => hq a m
  have hcard : Fintype.card (ι × Fin 2 → Fin (2 * D)) = (2 * D) ^ (2 * Fintype.card ι) := by
    simp [Fintype.card_fun, Fintype.card_prod, mul_comm]
  have h_loc_16413 : Le ((2 * D) ^ (2 * Fintype.card ι)) ((s * F) • is_algebraic_of_mem_adjoin_1 E θ (2 * h_loc_14912) p') w := by
    intro Γ _ ν t ht
    apply Finset.sup_le
    intro a _
    rw [h_loc_17490 a, ← hcard, ← Finset.card_univ]
    refine valuation_sum_le_pow_card_mul ν t ht _ _ _ fun m _ => ?_
    rw [map_mul]
    calc ν (ρ a m) * ν (w (q a m)) ≤ 1 * sum_sq_norm_inner_matrix_mul_vec_eq ν w :=
          mul_le_mul' (valuation_root_of_unity_le_one ν (by positivity) (hρ a m))
            (Finset.le_sup (f := fun i => ν (w i)) (Finset.mem_univ (q a m)))
      _ = sum_sq_norm_inner_matrix_mul_vec_eq ν w := one_mul _
  constructor
  · intro h_loc_15843 h_ne_zero_861
    obtain ⟨h_loc_2200, hlo_148⟩ := hle_101.2.2 _ _ (is_algebraic_of_mem_adjoin_1 E θ N p) (is_algebraic_of_mem_adjoin_1 E θ N 0) h_loc_15843 h_ne_zero_861
    have hx0 : (s * F) • is_algebraic_of_mem_adjoin_1 E θ (2 * h_loc_14912) p' ≠ 0 := by
      intro h
      have := congrFun h h_loc_1798
      rw [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
      exact mul_ne_zero hsF h_lt_482 this
    obtain ⟨hAx, hpx⟩ := (hle_101.1 _ _ ((s * F) • is_algebraic_of_mem_adjoin_1 E θ (2 * h_loc_14912) p') w _ h_loc_16413).2 h_loc_2200 hx0
    obtain ⟨h_loc_1218, h_loc_776⟩ := (hle_101.2.1 _ _ hAx).1 (s * F)⁻¹ (inv_ne_zero hsF)
    rw [inv_smul_smul₀ hsF] at h_loc_1218 h_loc_776
    refine ⟨h_loc_1218, ?_⟩
    rw [h_loc_776]
    have h_loc_101 : complex_vector_height w = complex_vector_height (is_algebraic_of_mem_adjoin_1 E θ N p) + complex_vector_height (is_algebraic_of_mem_adjoin_1 E θ N 0) := hlo_148
    rw [h_loc_101] at hpx
    push_cast at hpx ⊢
    linarith
  · intro hex h_le_4187 hlo_118
    have hprim : IsPrimitiveRoot (SiegelGeometry.ex (1 / ((2 * N ^ 2 : ℕ) : ℂ))) (2 * N ^ 2) := by
      have := Complex.isPrimitiveRoot_exp (2 * N ^ 2) (by positivity)
      convert this using 1
      unfold SiegelGeometry.ex
      congr 1
      ring
    haveI : NeZero (2 * N ^ 2) := ⟨by positivity⟩
    have h_loc_12735 : ∀ a m, ρ a m ∈ k := by
      intro a m
      obtain ⟨i, -, hi⟩ := hprim.eq_pow_of_pow_eq_one (hρ a m)
      rw [← hi]
      exact pow_mem hex i
    obtain ⟨maximal_valuation_difference, hR1⟩ := exists_common_projective_scale k _ h_le_4187
    obtain ⟨local_pair_relation, h_loc_22411⟩ := exists_common_projective_scale k _ hlo_118
    choose h_mem_1338 h_le_1469 h_arg_4435 using hR1
    choose h_ne_zero_319 h_loc_8506 h_arg_2961 using h_loc_22411
    have h_loc_15028 : ArithmeticProjectorData k ((s * F) • is_algebraic_of_mem_adjoin_1 E θ (2 * h_loc_14912) p') := by
      apply projector_data_of_common_factor k _ (maximal_valuation_difference * local_pair_relation)
      intro a
      refine ⟨∑ m, ρ a m * (h_mem_1338 (q a m).1 * h_ne_zero_319 (q a m).2), ?_, ?_⟩
      · exact sum_mem fun m _ => mul_mem (h_loc_12735 a m) (mul_mem (h_le_1469 _) (h_loc_8506 _))
      · rw [h_loc_17490 a, Finset.sum_mul]
        refine Finset.sum_congr rfl fun m _ => ?_
        simp only [w]
        rw [h_arg_4435, h_arg_2961]
        ring
    intro a a'
    have := h_loc_15028 a a'
    rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_div_mul_left _ _ hsF] at this
    exact this

end is_admissible_matrix.NumberFieldSubfields_1
