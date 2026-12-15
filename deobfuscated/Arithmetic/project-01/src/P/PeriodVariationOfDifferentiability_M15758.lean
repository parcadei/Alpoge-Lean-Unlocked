import P.ExistsPhaseOfCongruence_M45004

namespace NumberFieldEmbeddings_1

open ComplexArithmetic.K Matrix

variable {g N M R : ℕ} {Ω Ω' : Matrix (Fin g) (Fin g) ℂ} {F : Set (Matrix (Fin g) (Fin g) ℂ)} {a a' : V (Fin g)}
  {χ : FiniteRelationWitnesses (Fin g) 2 → FiniteRelationWitnesses (Fin g) M} {γ : PhasedCongruenceEquiv (Fin g)}

theorem congruent_zero_of_level (b : FiniteRelationWitnesses (Fin g) N) : congruent_mod_valuation N (field_range_le_of_ratios_generate b) (0 : V (Fin g)) := by
  simpa using congruent_add_multiple (0 : V (Fin g)) b

theorem PhasedCongruenceEquiv.norm_phased_period_coordinate (γ : PhasedCongruenceEquiv (Fin g)) (a : V (Fin g)) (j : Option (Fin g)) :
    ‖γ.phased_period_coordinate Ω a j‖ = ‖exists_glued_residue_data Ω (γ.map a) j‖ := by
  rw [PhasedCongruenceEquiv.phased_period_coordinate, norm_mul, γ.norm_phase_eq_one_1, one_mul]

theorem phased_period_coordinate_norm_bound (I : Option (Fin g) → FiniteRelationWitnesses (Fin g) N) (b : FiniteRelationWitnesses (Fin g) M) :
    ‖theta_coordinate_products N M a χ (γ.phased_period_coordinate Ω) (.inr (.inr (I, b)))‖ =
      (M ^ g * ‖period_matrix_factor Ω fun i => γ.map (a + field_range_le_of_ratios_generate (I i))‖) ^ matrix_index_size g * ‖γ.phased_period_coordinate Ω (field_range_le_of_ratios_generate b) none‖ := by
  have e : (of fun i j => ex (sym (field_range_le_of_ratios_generate (I i)) a) * γ.phased_period_coordinate Ω (a + field_range_le_of_ratios_generate (I i)) j) =
      of fun i j => (ex (sym (field_range_le_of_ratios_generate (I i)) a) * γ.phase (a + field_range_le_of_ratios_generate (I i))) * exists_glued_residue_data Ω (γ.map (a + field_range_le_of_ratios_generate (I i))) j := by
    ext i j
    simp only [of_apply, PhasedCongruenceEquiv.phased_period_coordinate, mul_assoc]
  have p : ‖∏ i, ex (sym (field_range_le_of_ratios_generate (I i)) a) * γ.phase (a + field_range_le_of_ratios_generate (I i))‖ = 1 := by
    rw [norm_prod]
    exact Finset.prod_eq_one fun i _ => by rw [norm_mul, norm_ex_1, γ.norm_phase_eq_one_1, one_mul]
  simp only [theta_coordinate_products]
  rw [e, det_row_scale_period_matrix, norm_mul, norm_pow, norm_mul, norm_mul, p, one_mul, norm_pow, Complex.norm_natCast]

theorem PhasedCongruenceEquiv.norm_period_matrix_factor_le (hP : local_factor_finite_matrix_condition) (γ : PhasedCongruenceEquiv (Fin g)) (hN : N ≠ 0) (h_mem_2487 : Adj_101 Ω) (a : V (Fin g))
    (I : Option (Fin g) → FiniteRelationWitnesses (Fin g) N) : ∃ J : Option (Fin g) → FiniteRelationWitnesses (Fin g) N,
      ‖period_matrix_factor Ω fun i => γ.map (a + field_range_le_of_ratios_generate (J i))‖ = ‖period_matrix_factor Ω fun i => γ.map a + field_range_le_of_ratios_generate (I i)‖ := by
  choose J blo_104 using fun i => γ.projective_sequence_ultrafilter_bound a hN (I i)
  exact ⟨J, norm_period_matrix_factor_congr hP h_mem_2487 blo_104⟩

theorem exists_common_logarithmic_derivative {κ : Type} {w : ℂ → ℂ} {f : κ → ℂ → ℂ} {c : ℂ} {b₀ : κ}
    (hd : ∀ b, HasDerivAt (fun t => w t * f b t) (c * (w 0 * f b 0)) 0) (hb : DifferentiableAt ℂ (f b₀) 0)
    (ne : w 0 * f b₀ 0 ≠ 0) : ∃ c', ∀ b, HasDerivAt (f b) (c' * f b 0) 0 := by
  have hw₀ := left_ne_zero_of_mul ne
  have hf₀ := right_ne_zero_of_mul ne
  have hw : DifferentiableAt ℂ w 0 := by
    refine ((hd b₀).differentiableAt.div hb hf₀).congr_of_eventuallyEq ?_
    filter_upwards [hb.continuousAt.eventually_ne hf₀] with t ht
    simp [ht]
  refine ⟨c - deriv w 0 / w 0, fun b => ?_⟩
  have key := ((hd b).div hw.hasDerivAt hw₀).congr_of_eventuallyEq (f₁ := f b) (by
    filter_upwards [hw.continuousAt.eventually_ne hw₀] with t ht
    simp [ht])
  convert key using 1
  field_simp

theorem MatrixReductionDomain.theta_coordinate_products_ne_zero (hP : local_factor_finite_matrix_condition) (hA : prescribed_local_factors_of_siegel_steps) (hC : exists_congruent_nonzero_automorphic_value) (h : MatrixReductionDomain N R F)
    (hM : M ≠ 0) (h₂ : Even M) (hN : N ∣ M) (h_mem_2487 : Adj_101 Ω) : theta_coordinate_products N M a χ (γ.phased_period_coordinate Ω) ∘ .inr ∘ .inr ≠ 0 := by
  have hN₀ : N ≠ 0 := ne_zero_of_dvd_ne_zero hM hN
  obtain ⟨I, hI⟩ := h.period_matrix_factor_ne_zero hP hA hN₀ h_mem_2487 (γ.map a)
  obtain ⟨J, blo_104⟩ := γ.norm_period_matrix_factor_le hP hN₀ h_mem_2487 a I
  obtain ⟨q, hq, hq₀⟩ := hC g Ω h_mem_2487 0
  obtain ⟨b, hb⟩ := γ.exists_congruent_witness hM h₂ (hq.integral_condition_of_dvd hM h₂.two_dvd)
  obtain ⟨η, hη, -, hj⟩ := hb.residue_data_proportional hP
  intro e
  have e' : ‖theta_coordinate_products N M a χ (γ.phased_period_coordinate Ω) (.inr (.inr (J, b)))‖ = 0 := norm_eq_zero.2 (congrFun e (J, b))
  rw [phased_period_coordinate_norm_bound, blo_104, γ.norm_phased_period_coordinate, hj Ω h_mem_2487, norm_mul, hη, one_mul, (hP g Ω h_mem_2487 q).1] at e'
  exact mul_ne_zero (pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 hM)) (norm_ne_zero_iff.2 hI)))
    (norm_ne_zero_iff.2 hq₀) e'

theorem MatrixReductionDomain.theta_coordinate_norm_comparison (hP : local_factor_finite_matrix_condition) (hB : derivation_tuple_condition) (h : MatrixReductionDomain N R F) (hR : R ≠ 0) (hM : M ≠ 0)
    (h₂ : Even M) (hN : N ∣ M) (hχ : relation_map_condition χ) {δ : ℝ} (hδ : 0 < δ) : ∃ r : ℝ, ∀ Ω ∈ F, ∀ b,
      δ * ‖theta_coordinate_products N M a χ (γ.phased_period_coordinate Ω) ∘ .inr ∘ .inr‖ ≤ ‖theta_coordinate_products N M a χ (γ.phased_period_coordinate Ω) (.inr (.inl b))‖ → Ω.trace.im ≤ r := by
  have hN₀ : N ≠ 0 := ne_zero_of_dvd_ne_zero hM hN
  obtain ⟨c, C, s, t, hc, hst, hd⟩ := h.decay
  rw [Fintype.card_fin] at hst
  set B : ℝ := (10 * R) ^ (g + 1) with h_arg_4920
  set A : ℝ := δ * ((M ^ g * c) ^ matrix_index_size g * (1 / 2)) with h_arg_14139
  set K : ℝ := (C * B ^ (Fintype.card (FiniteRelationWitnesses (Fin g) 2) - 1)) ^ 4 * B ^ ((g + 2) * matrix_index_size g + 1) with h_loc_10744
  have h_lt_1269 : (0 : ℝ) < M := Nat.cast_pos.2 (Nat.pos_of_ne_zero hM)
  have h_ne_zero_1198 : 0 < A := by positivity
  have hu : 0 < 4 * t - matrix_index_size g * s := by
    simp only [matrix_index_size, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    linarith
  refine ⟨K / A / (4 * t - matrix_index_size g * s), fun Ω h_mem_2487 b hb => ?_⟩
  have hS := h.exi_130 Ω h_mem_2487
  obtain ⟨hW, q, hq, hT⟩ := hd Ω h_mem_2487
  set T := Ω.trace.im
  have has_fderiv_at_im_of_has_deriv_at : matrix_tolerance_condition (1 / R) Ω := fun x => by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ ?_) (h.reciprocal_radius_condition Ω h_mem_2487 x)
    · gcongr
      norm_num
    · exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have height_bihomogeneous_le : ∀ x, ‖γ.phased_period_coordinate Ω x none‖ ≤ B := fun x => by
    rw [γ.norm_phased_period_coordinate]
    exact hB g R Ω hR has_fderiv_at_im_of_has_deriv_at _ _
  have low : A * Real.exp (-(matrix_index_size g * s) * T) ≤ δ * ‖theta_coordinate_products N M a χ (γ.phased_period_coordinate Ω) ∘ .inr ∘ .inr‖ := by
    obtain ⟨I, hI⟩ := hW (γ.map a)
    obtain ⟨J, blo_104⟩ := γ.norm_period_matrix_factor_le hP hN₀ hS a I
    obtain ⟨b₀, hb₀⟩ := h.exists_phased_coordinate_norm_ge_half hP hM h₂ hN h_mem_2487 γ
    have e : A * Real.exp (-(matrix_index_size g * s) * T) =
        δ * ((M ^ g * (c * Real.exp (-s * T))) ^ matrix_index_size g * (1 / 2)) := by
      rw [show -(matrix_index_size g * s) * T = matrix_index_size g * (-s * T) by ring, Real.exp_nat_mul, h_arg_14139]
      simp only [mul_pow]
      ring
    rw [e]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ (norm_le_pi_norm _ (J, b₀))) hδ.le
    change _ ≤ ‖theta_coordinate_products N M a χ (γ.phased_period_coordinate Ω) (.inr (.inr (J, b₀)))‖
    rw [phased_period_coordinate_norm_bound, blo_104]
    gcongr
  have up : ‖theta_coordinate_products N M a χ (γ.phased_period_coordinate Ω) (.inr (.inl b))‖ ≤ K * Real.exp (-(4 * t) * T) := by
    have hq' : congruent_mod_valuation 4 (γ.map.symm q) 0 := by
      rw [← γ.map_relation_iff, Equiv.apply_symm_apply]
      exact hq.trans (γ.map_zero.integral_condition_of_dvd (by norm_num) (by norm_num)).symm
    obtain ⟨c₀, hc₀⟩ := hχ _ hq'
    rw [← γ.map_relation_iff, Equiv.apply_symm_apply] at hc₀
    have small : ‖γ.phased_period_coordinate Ω (field_range_le_of_ratios_generate (χ c₀)) none‖ ≤ C * Real.exp (-t * T) := by
      rw [γ.norm_phased_period_coordinate, (hP g Ω hS _).1]
      exact hT _ hc₀
    have com_108 : ∏ c ∈ Finset.univ.erase c₀, ‖γ.phased_period_coordinate Ω (field_range_le_of_ratios_generate (χ c)) none‖ ≤ B ^ (Fintype.card (FiniteRelationWitnesses (Fin g) 2) - 1) := by
      rw [← Finset.card_univ, ← Finset.card_erase_of_mem (Finset.mem_univ c₀), ← Finset.prod_const]
      exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun _ _ => height_bihomogeneous_le _
    have all : ‖∏ c, γ.phased_period_coordinate Ω (field_range_le_of_ratios_generate (χ c)) none‖ ≤ C * Real.exp (-t * T) * B ^ (Fintype.card (FiniteRelationWitnesses (Fin g) 2) - 1) := by
      rw [norm_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ c₀)]
      exact mul_le_mul small com_108 (Finset.prod_nonneg fun _ _ => norm_nonneg _) ((norm_nonneg _).trans small)
    have e : K * Real.exp (-(4 * t) * T) = (C * Real.exp (-t * T) * B ^ (Fintype.card (FiniteRelationWitnesses (Fin g) 2) - 1)) ^ 4 *
        B ^ ((g + 2) * matrix_index_size g + 1) := by
      rw [show -(4 * t) * T = (4 : ℕ) * (-t * T) by push_cast; ring, Real.exp_nat_mul, h_loc_10744]
      simp only [mul_pow]
      ring
    rw [e]
    simp only [theta_coordinate_products]
    rw [norm_mul, norm_pow, norm_pow]
    have := height_bihomogeneous_le (field_range_le_of_ratios_generate b)
    gcongr
  have key : A * Real.exp ((4 * t - matrix_index_size g * s) * T) ≤ K := by
    have := mul_le_mul_of_nonneg_right (low.trans (hb.trans up)) (Real.exp_pos (4 * t * T)).le
    rw [mul_assoc A, mul_assoc K, ← Real.exp_add, ← Real.exp_add, show -(4 * t) * T + 4 * t * T = 0 by ring,
      Real.exp_zero, mul_one] at this
    rwa [show (4 * t - matrix_index_size g * s) * T = -(matrix_index_size g * s) * T + 4 * t * T by ring]
  rw [le_div_iff₀ hu, le_div_iff₀ h_ne_zero_1198]
  have := Real.add_one_le_exp ((4 * t - matrix_index_size g * s) * T)
  nlinarith

theorem MatrixReductionDomain.period_variation_of_differentiability (hP : local_factor_finite_matrix_condition) (h : MatrixReductionDomain N R F) (hM : M ≠ 0) (h₂ : Even M)
    (hN : N ∣ M) (h_mem_2487 : Ω ∈ F) {Z : Matrix (Fin g) (Fin g) ℂ} (int_109 : Z.IsSymm)
    (mab_100 : ∀ᶠ t : ℂ in nhds 0, Adj_101 (Ω + t • Z))
    (diff : ∀ b : FiniteRelationWitnesses (Fin g) M, DifferentiableAt ℂ (fun t : ℂ => EvenAutomorphicFunctionConditions (Ω + t • Z) (field_range_le_of_ratios_generate b)) 0)
    (ne : theta_coordinate_products N M a χ (γ.phased_period_coordinate Ω) ∘ .inr ∘ .inr ≠ 0) {c : ℂ}
    (hd : ∀ l, HasDerivAt (fun t : ℂ => theta_coordinate_products N M a χ (γ.phased_period_coordinate (Ω + t • Z)) (.inr (.inr l)))
      (c * theta_coordinate_products N M a χ (γ.phased_period_coordinate Ω) (.inr (.inr l))) 0) : Z = 0 := by
  obtain ⟨⟨I, b₀⟩, eva_108⟩ := Function.ne_iff.1 ne
  have hf : DifferentiableAt ℂ (fun t : ℂ => γ.phased_period_coordinate (Ω + t • Z) (field_range_le_of_ratios_generate b₀) none) 0 := by
    obtain ⟨b, η, -, hb⟩ := γ.exists_phase_of_congruence hP hM h₂ (congruent_zero_of_level b₀)
    refine ((diff b).const_mul η).congr_of_eventuallyEq ?_
    filter_upwards [mab_100] with t ht
    rw [hb _ ht, (hP g _ ht _).1]
  obtain ⟨c', hc'⟩ := exists_common_logarithmic_derivative (c := c) (b₀ := b₀)
    (f := fun (b : FiniteRelationWitnesses (Fin g) M) (t : ℂ) => γ.phased_period_coordinate (Ω + t • Z) (field_range_le_of_ratios_generate b) none)
    (w := fun t : ℂ => (M ^ g * (of fun i j => ex (sym (field_range_le_of_ratios_generate (I i)) a) * γ.phased_period_coordinate (Ω + t • Z) (a + field_range_le_of_ratios_generate (I i)) j).det) ^
      matrix_index_size g)
    (fun b => by simpa only [theta_coordinate_products, zero_smul, add_zero] using hd (I, b)) hf
    (by simpa only [theta_coordinate_products, zero_smul, add_zero, Function.comp, Pi.zero_apply] using eva_108)
  refine h.projective_derivative_injective Ω h_mem_2487 c' Z int_109 fun b => ?_
  obtain ⟨b', hb'⟩ := γ.exists_congruent_witness hM h₂ ((congruent_zero_of_level b).integral_condition_of_dvd hM hN)
  obtain ⟨η, hη, -, hj⟩ := hb'.residue_data_proportional hP
  have hu : γ.phase (field_range_le_of_ratios_generate b') * η ≠ 0 := by
    rw [← norm_ne_zero_iff, norm_mul, γ.norm_phase_eq_one_1, hη, one_mul]
    exact one_ne_zero
  have row : ∀ Ω', Adj_101 Ω' → EvenAutomorphicFunctionConditions Ω' (field_range_le_of_ratios_generate b) = (γ.phase (field_range_le_of_ratios_generate b') * η)⁻¹ * γ.phased_period_coordinate Ω' (field_range_le_of_ratios_generate b') none := fun Ω' h' => by
    rw [PhasedCongruenceEquiv.phased_period_coordinate, hj _ h', (hP g _ h' _).1, ← mul_assoc (γ.phase _), inv_mul_cancel_left₀ hu]
  have key := ((hc' b').const_mul (γ.phase (field_range_le_of_ratios_generate b') * η)⁻¹).congr_of_eventuallyEq
    (f₁ := fun t : ℂ => EvenAutomorphicFunctionConditions (Ω + t • Z) (field_range_le_of_ratios_generate b)) (by
      filter_upwards [mab_100] with t ht
      exact row _ ht)
  convert key using 1
  rw [row Ω (h.exi_130 Ω h_mem_2487), zero_smul, add_zero]
  ring

end NumberFieldEmbeddings_1
