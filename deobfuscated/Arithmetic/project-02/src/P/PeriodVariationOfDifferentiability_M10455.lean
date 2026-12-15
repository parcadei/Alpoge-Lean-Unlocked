import P.AnalyticOnNhdValue_M80041
import P.ValuationReductionInTower_M89735

section

open ExplicitBounds_1.ArithmeticLinearAlgebra
namespace NumberFieldEmbeddings_1

open Matrix

open NumberField Height Module ArithmeticAnalysis

variable {g N M : ℕ}

theorem theta_product_of_orbit_approximation (hP : local_factor_finite_matrix_condition) (hC : exists_congruent_nonzero_automorphic_value) (hM : M ≠ 0) (h₄ : 4 ∣ M)
    {c : ℕ} (h : ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (Ω : Matrix (Fin g) (Fin g) ℂ)
      l χ u w (α β : ℂ),
      is_period_matrix Ω → relation_map_condition χ → α ≠ 0 →
        theta_coordinate_products N M (torsion_card_le_degree_pow M l) χ (period_coordinate_2 Ω) ∘ .inr ∘ .inl = α • (i ∘ u) →
      theta_coordinate_products N M (torsion_card_le_degree_pow M l) χ (period_coordinate_2 Ω) ∘ .inr ∘ .inr = β • (i ∘ w) →
        logHeight u ≤ logHeight w + c * finrank ℚ L) :
    uniform_dimension_bound_2 g N M c := by
  rintro L _ _ z l w ⟨μ, -, hw⟩
  obtain ⟨κ, h_ne_zero_319, hy⟩ := z.torsion_subgroup_reduction
  obtain ⟨χ, m, n⟩ := holomorphic_norm_ne_zero hP hC hM h₄ z.exi_130
  have exists_rational_intertwiner_of_weight_vanishing (b) : theta_value_1 z.Ω (residue_period_coordinates b) = κ * z.i (z.y b) := congrFun hy b
  have tendsto_diagonal_of_uniform (b) : period_coordinate_2 z.Ω (residue_period_coordinates b) none = κ * z.i (z.y b) :=
    (hP g _ z.exi_130 _).1.trans (exists_rational_intertwiner_of_weight_vanishing b)
  have ne (c) : z.y (χ c) ≠ 0 := fun o => n c (by rw [exists_rational_intertwiner_of_weight_vanishing, o, map_zero, mul_zero])
  have padic_field_derivation : matrix_index_size g ≠ 0 := by
    unfold matrix_index_size
    positivity
  have k := h L z.i z.Ω l χ (z.y ^ ((g + 2) * matrix_index_size g + 1)) (fun x =>
    (w ^ matrix_index_size g) x.1 * z.y x.2)
    ((∏ c, theta_value_1 z.Ω (residue_period_coordinates (χ c))) ^ 4 * κ ^ ((g + 2) * matrix_index_size g + 1))
      ((M ^ g * μ) ^ matrix_index_size g * κ) z.exi_130 m
    (mul_ne_zero (pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun c _ => n c)) (pow_ne_zero _ h_ne_zero_319))
    (funext fun b => by simp [theta_coordinate_products, tendsto_diagonal_of_uniform, exists_rational_intertwiner_of_weight_vanishing, mul_pow, mul_assoc]) (funext fun ⟨I, b⟩ => by
      change (M ^ g * tangent_1 N z.Ω (torsion_card_le_degree_pow M l) I) ^ matrix_index_size g * period_coordinate_2 z.Ω
        (residue_period_coordinates b) none = _
      simp only [hw, tendsto_diagonal_of_uniform, Pi.smul_apply, Function.comp_apply, smul_eq_mul, map_mul, Pi.pow_apply,
        map_pow, mul_pow]
      ring)
  have frame_residual := logHeight_nonneg z.y
  have u : logHeight (fun x : _ × _ => (w ^ matrix_index_size g) x.1 * z.y x.2) ≤ matrix_index_size g * logHeight w +
    logHeight z.y := by
    rw [← logHeight_pow]
    rcases eq_or_ne (w ^ matrix_index_size g) 0 with o | o
    · rw [o]
      simpa [← Pi.zero_def] using frame_residual
    · exact (logHeight_fun_mul_eq o (Function.ne_iff.2 ⟨_, ne (0, 0)⟩)).le
  have D1 : (1 : ℝ) ≤ matrix_index_size g := Nat.one_le_cast.2 padic_field_derivation.bot_lt
  rw [logHeight_pow] at k
  push_cast at k
  refine le_of_mul_le_mul_left ?_ (one_pos.trans_le D1)
  nlinarith [mul_le_mul_of_nonneg_right D1 (by positivity : (0 : ℝ) ≤ c * finrank ℚ L)]

theorem computable_matrix_size_bound_1 {α : Type} [Primcodable α] {g M R : α →
    ℕ} (hg : Computable g) (hM : Computable M)
    (hR : Computable R) : Computable fun x => three_parameter_matrix_size_bound (g x) (M x) (R x) := by
  unfold three_parameter_matrix_size_bound matrix_level_bound matrix_dimension_bound_3 iterated_degree_bound matrix_dimension matrix_index_size
  fun_prop

end NumberFieldEmbeddings_1

end

section

open ExplicitBounds_1.ArithmeticLinearAlgebra
namespace NumberFieldEmbeddings_1

open Matrix

open ArithmeticAnalysis

variable {g N M : ℕ} {a : period_coordinate_space (Fin g)} {χ : paired_residue_indices (Fin g) 2 →
    paired_residue_indices (Fin g) M} {γ : PhasedCongruenceEquiv (Fin g)}

private theorem phased_period_coordinate_scale (hP : local_factor_finite_matrix_condition) (hE : finite_matrix_estimate_6) (hM : M ≠ 0) (h₂ : Even M)
    (ha : congruent_mod_valuation M a 0) (j : Option (Fin g)) :
      has_bounded_polynomial_representation_1 {ξ | is_period_matrix (exists_pos_period_on M ξ)} (2 * g + 2)
      fun ξ => j.elim 1 (fun _ => (M : ℂ)) * γ.phased_period_coordinate (exists_pos_period_on M ξ) a j := by
  obtain ⟨b, η, h₁, h₃⟩ := γ.exists_phase_of_congruence hP hM h₂ ha
  refine ((hE g M b j).mul_mem_add_filtration (isOfFinOrder_iff_pow_eq_one.2 ⟨4 * M, by
    omega, h₁⟩)).congr fun ξ hξ => ?_
  rw [h₃ _ hξ, mul_left_comm]

private theorem phase_pairing_finite_order (hM : M ≠ 0) {a' : period_coordinate_space (Fin g)} (ha : congruent_mod_valuation M a 0)
    (ha' : congruent_mod_valuation M a' 0) :
    IsOfFinOrder (complex_phase (real_pairing a' a)) := by
  obtain ⟨l, rfl⟩ := level_zero_iff_exists_torsion.1 ha
  obtain ⟨l', rfl⟩ := level_zero_iff_exists_torsion.1 ha'
  refine isOfFinOrder_iff_pow_eq_one.2 ⟨2 * M ^ 2, by positivity, ?_⟩
  rw [complex_phase, ← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
  refine ⟨l'.1 ⬝ᵥ l.2 - l'.2 ⬝ᵥ l.1, ?_⟩
  have : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM
  simp only [real_pairing, torsion_card_le_degree_pow, period_lattice_vector, dotProduct, Prod.smul_fst, Prod.smul_snd,
    Pi.smul_apply, smul_eq_mul,
    mul_mul_mul_comm _ _ (M : ℝ)⁻¹, ← Finset.mul_sum]
  push_cast
  field_simp

theorem phased_period_coordinate_products (hP : local_factor_finite_matrix_condition) (hE : finite_matrix_estimate_6) (hM : M ≠ 0) (h₂ : Even M)
    (hN : N ∣ M)
    (ha : congruent_mod_valuation M a 0) (i : matrix_level_data g N M) :
      has_bounded_polynomial_representation_1 {ξ | is_period_matrix (exists_pos_period_on M ξ)} (matrix_dimension_bound_3 g)
      fun ξ => theta_coordinate_products N M a χ (γ.phased_period_coordinate (exists_pos_period_on M ξ)) i := by
  have hn : Fintype.card (Sym2 (Fin g)) ≤ (g + 1) ^ 2 := by
    rw [Sym2.card, Fintype.card_fin]
    exact Nat.choose_le_pow _ _
  have hp : ∀ {n} (b : paired_residue_indices (Fin g) n), n ∣ M → congruent_mod_valuation M (residue_period_coordinates b) 0 :=
    fun b hn => by
    simpa using (add_period_congruent 0 b).integral_condition_of_dvd hM hn
  have h₀ : ∀ b : paired_residue_indices (Fin g) M,
    has_bounded_polynomial_representation_1 {ξ | is_period_matrix (exists_pos_period_on M ξ)} (2 * g + 2) fun ξ =>
    γ.phased_period_coordinate (exists_pos_period_on M ξ) (residue_period_coordinates b) none :=
    fun b => by simpa using phased_period_coordinate_scale hP hE hM h₂ (hp b dvd_rfl) none
  obtain ⟨e, he⟩ : ∃ e, e = (g + 2) ^ 3 := ⟨_, rfl⟩
  obtain ⟨n, hn'⟩ : ∃ n, n = Fintype.card (Sym2 (Fin g)) := ⟨_, rfl⟩
  have e₁ : (g + 1) * (2 * g + 2 + n) ≤ e := by
    rw [he, hn']
    nlinarith [Nat.mul_le_mul_left (g + 1) hn, Nat.zero_le (g ^ 2)]
  have e₂ : 2 * g + 2 + n ≤ e := le_trans (Nat.le_mul_of_pos_left _ g.succ_pos) e₁
  have e₃ : 1 ≤ 4 ^ g := Nat.one_le_pow _ _ (by norm_num)
  rcases i with b | b | ⟨I, b⟩
  · refine ((h₀ b).pow _).mono (Nat.mul_le_mul_left _ ?_)
    omega
  · refine (((has_bounded_polynomial_representation_1.witt_filtration_finset_prod fun c _ => h₀ (χ c)).pow 4).mul ((h₀ b).pow _)).mono ?_
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ← mul_pow,
      ← hn',
      matrix_dimension_bound_3, matrix_dimension, matrix_index_size, ← he, Nat.reduceMul]
    generalize 4 ^ g = k at e₃
    nlinarith [Nat.mul_le_mul_left k e₂, Nat.mul_le_mul_left (g * k) e₂, Nat.zero_le (g * k * e),
      Nat.zero_le (k * e),
      Nat.zero_le (((g + 3) * (4 * k) + 1) * (g + 1).factorial)]
  · have hd := has_bounded_polynomial_representation_1.det (F := fun ξ => of fun i j =>
      complex_phase (real_pairing (residue_period_coordinates (I i)) a) *
      (j.elim 1 (fun _ => (M : ℂ)) * γ.phased_period_coordinate (exists_pos_period_on M ξ) (a + residue_period_coordinates (I i)) j)) fun i
        j =>
        (phased_period_coordinate_scale hP hE hM h₂ (((add_period_congruent a (I i)).integral_condition_of_dvd hM hN).trans
          ha) j).mul_mem_add_filtration
          (phase_pairing_finite_order hM ha (hp _ hN))
    refine (((hd.pow (matrix_index_size g)).mul (h₀ b)).congr fun ξ _ => ?_).mono ?_
    · simp only [theta_coordinate_products, mul_left_comm (complex_phase _)]
      congr 2
      refine (det_mul_row (fun j : Option (Fin g) => j.elim 1 fun _ => (M : ℂ))
        (of fun i j => complex_phase (real_pairing (residue_period_coordinates (I i)) a) * γ.phased_period_coordinate (exists_pos_period_on M ξ)
          (a + residue_period_coordinates (I i)) j)).trans ?_
      simp [Fintype.prod_option]
    · simp only [Fintype.card_option, Fintype.card_fin, ← hn', matrix_dimension_bound_3, matrix_dimension, ← he]
      generalize matrix_index_size g = k
      generalize (g + 1).factorial = q
      nlinarith [Nat.mul_le_mul_left k e₁, Nat.mul_le_mul_left k e₂, Nat.zero_le (g * k * e),
        Nat.zero_le (k * e),
        Nat.zero_le (g * k * q), Nat.zero_le (k * q), Nat.zero_le (k * g)]

end NumberFieldEmbeddings_1

end

section

open ExplicitBounds_1.ArithmeticLinearAlgebra
namespace NumberFieldEmbeddings_1

open Matrix

variable {g N M R : ℕ} {Ω Ω' : Matrix (Fin g) (Fin g) ℂ} {F : Set (Matrix (Fin g) (Fin g) ℂ)}
    {a a' : period_coordinate_space (Fin g)}
  {χ : paired_residue_indices (Fin g) 2 → paired_residue_indices (Fin g) M} {γ : PhasedCongruenceEquiv (Fin g)}

theorem residue_period_congruence (b : paired_residue_indices (Fin g) N) :
    congruent_mod_valuation N (residue_period_coordinates b) (0 : period_coordinate_space (Fin g)) := by
  simpa using add_period_congruent (0 : period_coordinate_space (Fin g)) b

theorem PhasedCongruenceEquiv.norm_phased_period_coordinate_1 (γ : PhasedCongruenceEquiv (Fin g)) (a : period_coordinate_space (Fin g))
    (j : Option (Fin g)) :
    ‖γ.phased_period_coordinate Ω a j‖ = ‖period_coordinate_2 Ω (γ.map a) j‖ := by
  rw [PhasedCongruenceEquiv.phased_period_coordinate, norm_mul, γ.norm_phase_eq_one_1, one_mul]

theorem phased_period_coordinate_norm_bound (I : Option (Fin g) → paired_residue_indices (Fin g) N) (b : paired_residue_indices (Fin g) M) :
    ‖theta_coordinate_products N M a χ (γ.phased_period_coordinate Ω) (.inr (.inr (I, b)))‖ =
      (M ^ g * ‖period_matrix_factor Ω fun i => γ.map (a + residue_period_coordinates (I i))‖) ^ matrix_index_size g * ‖γ.phased_period_coordinate
        Ω (residue_period_coordinates b) none‖ := by
  have e : (of fun i j => complex_phase (real_pairing (residue_period_coordinates (I i)) a) * γ.phased_period_coordinate Ω
    (a + residue_period_coordinates (I i)) j) =
      of fun i j =>
        (complex_phase (real_pairing (residue_period_coordinates (I i)) a) * γ.phase (a + residue_period_coordinates
          (I i))) * period_coordinate_2 Ω (γ.map (a + residue_period_coordinates (I i))) j := by
    ext i j
    simp only [of_apply, PhasedCongruenceEquiv.phased_period_coordinate, mul_assoc]
  have p : ‖∏ i, complex_phase (real_pairing (residue_period_coordinates (I i)) a) * γ.phase
    (a + residue_period_coordinates (I i))‖ = 1 := by
    rw [norm_prod]
    exact Finset.prod_eq_one fun i _ => by rw [norm_mul, norm_complex_phase_eq_one, γ.norm_phase_eq_one_1, one_mul]
  simp only [theta_coordinate_products]
  rw [e, det_period_matrix_row_smul, norm_mul, norm_pow, norm_mul, norm_mul, p, one_mul, norm_pow,
    Complex.norm_natCast]

theorem PhasedCongruenceEquiv.norm_period_matrix_factor_le (hP : local_factor_finite_matrix_condition) (γ : PhasedCongruenceEquiv (Fin g)) (hN : N ≠ 0)
    (h_mem_2487 : is_period_matrix Ω) (a : period_coordinate_space (Fin g))
    (I : Option (Fin g) → paired_residue_indices (Fin g) N) : ∃ J : Option (Fin g) → paired_residue_indices (Fin g) N,
      ‖period_matrix_factor Ω fun i => γ.map (a + residue_period_coordinates (J i))‖ = ‖period_matrix_factor Ω fun i =>
        γ.map a + residue_period_coordinates (I i)‖ := by
  choose J blo_104 using fun i => γ.exists_congruent_residue_pair a hN (I i)
  exact ⟨J, norm_period_matrix_factor_congr hP h_mem_2487 blo_104⟩

theorem exists_common_logarithmic_derivative {κ : Type} {w : ℂ → ℂ} {f : κ → ℂ → ℂ} {c : ℂ} {b₀ : κ}
    (hd : ∀ b, HasDerivAt (fun t => w t * f b t) (c * (w 0 * f b 0)) 0) (hb : DifferentiableAt ℂ
      (f b₀) 0)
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

theorem MatrixReductionDomain.theta_coordinate_products_ne_zero (hP : local_factor_finite_matrix_condition) (hA : prescribed_local_factors_of_siegel_steps) (hC : exists_congruent_nonzero_automorphic_value)
    (h : MatrixReductionDomain N R F)
    (hM : M ≠ 0) (h₂ : Even M) (hN : N ∣ M) (h_mem_2487 : is_period_matrix Ω) :
      theta_coordinate_products N M a χ (γ.phased_period_coordinate Ω) ∘ .inr ∘ .inr ≠ 0 := by
  have hN₀ : N ≠ 0 := ne_zero_of_dvd_ne_zero hM hN
  obtain ⟨I, hI⟩ := h.period_matrix_factor_ne_zero hP hA hN₀ h_mem_2487 (γ.map a)
  obtain ⟨J, blo_104⟩ := γ.norm_period_matrix_factor_le hP hN₀ h_mem_2487 a I
  obtain ⟨q, hq, hq₀⟩ := hC g Ω h_mem_2487 0
  obtain ⟨b, hb⟩ := γ.exists_congruent_period_vector hM h₂ (hq.integral_condition_of_dvd hM h₂.two_dvd)
  obtain ⟨η, hη, -, hj⟩ := hb.period_coordinates_proportional hP
  intro e
  have e' : ‖theta_coordinate_products N M a χ (γ.phased_period_coordinate Ω) (.inr (.inr (J, b)))‖ = 0 :=
    norm_eq_zero.2 (congrFun e (J, b))
  rw [phased_period_coordinate_norm_bound, blo_104, γ.norm_phased_period_coordinate_1, hj Ω h_mem_2487, norm_mul, hη, one_mul,
    (hP g Ω h_mem_2487 q).1] at e'
  exact mul_ne_zero (pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 hM))
    (norm_ne_zero_iff.2 hI)))
    (norm_ne_zero_iff.2 hq₀) e'

theorem MatrixReductionDomain.theta_coordinate_norm_comparison (hP : local_factor_finite_matrix_condition) (hB : derivation_tuple_condition) (h : MatrixReductionDomain N R F) (hR : R ≠ 0)
    (hM : M ≠ 0)
    (h₂ : Even M) (hN : N ∣ M) (hχ : relation_map_condition χ) {δ : ℝ} (hδ : 0 < δ) : ∃ r : ℝ, ∀ Ω ∈ F, ∀ b,
      δ * ‖theta_coordinate_products N M a χ (γ.phased_period_coordinate Ω) ∘ .inr ∘ .inr‖ ≤ ‖theta_coordinate_products N M a χ (γ.phased_period_coordinate Ω)
        (.inr (.inl b))‖ → Ω.trace.im ≤ r := by
  have hN₀ : N ≠ 0 := ne_zero_of_dvd_ne_zero hM hN
  obtain ⟨c, C, s, t, hc, hst, hd⟩ := h.decay
  rw [Fintype.card_fin] at hst
  set B : ℝ := (10 * R) ^ (g + 1) with h_arg_4920
  set A : ℝ := δ * ((M ^ g * c) ^ matrix_index_size g * (1 / 2)) with h_arg_14139
  set K : ℝ := (C * B ^ (Fintype.card (paired_residue_indices (Fin g) 2) - 1)) ^ 4 * B ^ ((g + 2) * matrix_index_size g +
    1) with h_loc_10744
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
    rw [γ.norm_phased_period_coordinate_1]
    exact hB g R Ω hR has_fderiv_at_im_of_has_deriv_at _ _
  have low : A * Real.exp (-(matrix_index_size g * s) * T) ≤ δ * ‖theta_coordinate_products N M a χ
    (γ.phased_period_coordinate Ω) ∘ .inr ∘ .inr‖ := by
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
    have small : ‖γ.phased_period_coordinate Ω (residue_period_coordinates (χ c₀)) none‖ ≤ C * Real.exp (-t * T) := by
      rw [γ.norm_phased_period_coordinate_1, (hP g Ω hS _).1]
      exact hT _ hc₀
    have com_108 : ∏ c ∈ Finset.univ.erase c₀,
      ‖γ.phased_period_coordinate Ω (residue_period_coordinates (χ c)) none‖ ≤ B ^ (Fintype.card
      (paired_residue_indices (Fin g) 2) - 1) := by
      rw [← Finset.card_univ, ← Finset.card_erase_of_mem (Finset.mem_univ c₀), ← Finset.prod_const]
      exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun _ _ => height_bihomogeneous_le _
    have all : ‖∏ c, γ.phased_period_coordinate Ω (residue_period_coordinates (χ c)) none‖ ≤ C * Real.exp
      (-t * T) * B ^ (Fintype.card (paired_residue_indices (Fin g) 2) - 1) := by
      rw [norm_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ c₀)]
      exact mul_le_mul small com_108 (Finset.prod_nonneg fun _ _ =>
        norm_nonneg _) ((norm_nonneg _).trans small)
    have e : K * Real.exp (-(4 * t) * T) = (C * Real.exp (-t * T) * B ^ (Fintype.card
      (paired_residue_indices (Fin g) 2) - 1)) ^ 4 *
        B ^ ((g + 2) * matrix_index_size g + 1) := by
      rw [show -(4 * t) * T = (4 : ℕ) * (-t * T) by push_cast; ring, Real.exp_nat_mul, h_loc_10744]
      simp only [mul_pow]
      ring
    rw [e]
    simp only [theta_coordinate_products]
    rw [norm_mul, norm_pow, norm_pow]
    have := height_bihomogeneous_le (residue_period_coordinates b)
    gcongr
  have key : A * Real.exp ((4 * t - matrix_index_size g * s) * T) ≤ K := by
    have := mul_le_mul_of_nonneg_right (low.trans (hb.trans up)) (Real.exp_pos (4 * t * T)).le
    rw [mul_assoc A, mul_assoc K, ← Real.exp_add, ← Real.exp_add,
      show -(4 * t) * T + 4 * t * T = 0 by ring,
      Real.exp_zero, mul_one] at this
    rwa [show (4 * t - matrix_index_size g * s) * T = -(matrix_index_size g * s) * T + 4 * t * T by ring]
  rw [le_div_iff₀ hu, le_div_iff₀ h_ne_zero_1198]
  have := Real.add_one_le_exp ((4 * t - matrix_index_size g * s) * T)
  nlinarith

theorem MatrixReductionDomain.period_variation_of_differentiability (hP : local_factor_finite_matrix_condition) (h : MatrixReductionDomain N R F) (hM : M ≠ 0)
    (h₂ : Even M)
    (hN : N ∣ M) (h_mem_2487 : Ω ∈ F) {Z : Matrix (Fin g) (Fin g) ℂ} (int_109 : Z.IsSymm)
    (mab_100 : ∀ᶠ t : ℂ in nhds 0, is_period_matrix (Ω + t • Z))
    (diff : ∀ b : paired_residue_indices (Fin g) M, DifferentiableAt ℂ (fun t : ℂ =>
      theta_value_1 (Ω + t • Z) (residue_period_coordinates b)) 0)
    (ne : theta_coordinate_products N M a χ (γ.phased_period_coordinate Ω) ∘ .inr ∘ .inr ≠ 0) {c : ℂ}
    (hd : ∀ l, HasDerivAt (fun t : ℂ => theta_coordinate_products N M a χ (γ.phased_period_coordinate (Ω + t • Z)) (.inr (.inr l)))
      (c * theta_coordinate_products N M a χ (γ.phased_period_coordinate Ω) (.inr (.inr l))) 0) : Z = 0 := by
  obtain ⟨⟨I, b₀⟩, eva_108⟩ := Function.ne_iff.1 ne
  have hf : DifferentiableAt ℂ (fun t : ℂ =>
    γ.phased_period_coordinate (Ω + t • Z) (residue_period_coordinates b₀) none) 0 := by
    obtain ⟨b, η, -, hb⟩ := γ.exists_phase_of_congruence hP hM h₂ (residue_period_congruence b₀)
    refine ((diff b).const_mul η).congr_of_eventuallyEq ?_
    filter_upwards [mab_100] with t ht
    rw [hb _ ht, (hP g _ ht _).1]
  obtain ⟨c', hc'⟩ := exists_common_logarithmic_derivative (c := c) (b₀ := b₀)
    (f := fun (b : paired_residue_indices (Fin g) M) (t : ℂ) =>
      γ.phased_period_coordinate (Ω + t • Z) (residue_period_coordinates b) none)
    (w := fun t : ℂ =>
      (M ^ g * (of fun i j => complex_phase (real_pairing (residue_period_coordinates (I i)) a) * γ.phased_period_coordinate
        (Ω + t • Z) (a + residue_period_coordinates (I i)) j).det) ^
      matrix_index_size g)
    (fun b => by simpa only [theta_coordinate_products, zero_smul, add_zero] using hd (I, b)) hf
    (by simpa only [theta_coordinate_products, zero_smul, add_zero, Function.comp, Pi.zero_apply] using eva_108)
  refine h.projective_derivative_injective Ω h_mem_2487 c' Z int_109 fun b => ?_
  obtain ⟨b', hb'⟩ :=
    γ.exists_congruent_period_vector hM h₂ ((residue_period_congruence b).integral_condition_of_dvd hM hN)
  obtain ⟨η, hη, -, hj⟩ := hb'.period_coordinates_proportional hP
  have hu : γ.phase (residue_period_coordinates b') * η ≠ 0 := by
    rw [← norm_ne_zero_iff, norm_mul, γ.norm_phase_eq_one_1, hη, one_mul]
    exact one_ne_zero
  have row : ∀ Ω', is_period_matrix Ω' →
    theta_value_1 Ω' (residue_period_coordinates b) = (γ.phase (residue_period_coordinates b') * η)⁻¹ * γ.phased_period_coordinate Ω'
    (residue_period_coordinates b') none := fun Ω' h' => by
    rw [PhasedCongruenceEquiv.phased_period_coordinate, hj _ h', (hP g _ h' _).1, ← mul_assoc (γ.phase _), inv_mul_cancel_left₀ hu]
  have key := ((hc' b').const_mul (γ.phase (residue_period_coordinates b') * η)⁻¹).congr_of_eventuallyEq
    (f₁ := fun t : ℂ => theta_value_1 (Ω + t • Z) (residue_period_coordinates b)) (by
      filter_upwards [mab_100] with t ht
      exact row _ ht)
  convert key using 1
  rw [row Ω (h.exi_130 Ω h_mem_2487), zero_smul, add_zero]
  ring

end NumberFieldEmbeddings_1

end

section

open ExplicitBounds_1.ArithmeticLinearAlgebra
namespace NumberFieldEmbeddings_1

open Matrix

open ArithmeticAnalysis Filter Topology

variable {g N M R : ℕ} {F : Set (Matrix (Fin g) (Fin g) ℂ)}

theorem MatrixReductionDomain.field_polynomial_complexity_bound (hP : local_factor_finite_matrix_condition) (hA : prescribed_local_factors_of_siegel_steps) (hC : exists_congruent_nonzero_automorphic_value)
    (hB : derivation_tuple_condition)
    (hE : finite_matrix_estimate_6) (h : MatrixReductionDomain N R F) (hR : R ≠ 0) (hM : M ≠ 0) (h₄ : 4 ∣ N) (hN : N ∣ M) :
    uniform_dimension_bound_2 g N M (cone_polynomial_complexity_bound (three_parameter_matrix_size_bound g M R)) := by
  have h₂ : Even M := even_iff_two_dvd.2 ((show 2 ∣ 4 by norm_num).trans (h₄.trans hN))
  refine theta_product_of_orbit_approximation hP hC hM (h₄.trans hN) fun L _ _ i Ω l χ u w α β h_mem_2487 hχ hα hu hw =>
    ?_
  have ha : congruent_mod_valuation M (torsion_card_le_degree_pow M l) 0 := level_zero_iff_exists_torsion.2 ⟨l, rfl⟩
  obtain ⟨S, _, δ, card, mod, all⟩ := exists_bounded_phased_congruence_family hP hM h₂ hN ha χ
  have red : ∀ Ω, is_period_matrix Ω → ∃ s ξ, exists_pos_period_on M ξ ∈ F ∧ ∃ c : ℂ, c ≠ 0 ∧
      theta_coordinate_products N M (torsion_card_le_degree_pow M l) χ (period_coordinate_2 Ω) = c • theta_coordinate_products N M (torsion_card_le_degree_pow M l) χ
        ((δ s).phased_period_coordinate (exists_pos_period_on M ξ)) := fun Ω h_mem_2487 => by
    obtain ⟨Ω', hF, st⟩ := h.reduce Ω h_mem_2487
    obtain ⟨γ, h₁, h₃⟩ := hA g Ω Ω' h_mem_2487 st
    obtain ⟨s, hs⟩ := all γ h₁
    obtain ⟨ξ, rfl⟩ := exists_period_of_symmetric hM (h.exi_130 _ hF).1
    exact ⟨s, ξ, hF, hs _ (h.exi_130 _ hF) ▸ h₃.theta_coordinate_products_transform hP h_mem_2487 (h.exi_130 _ hF)⟩
  have back : ∀ s Ω', is_period_matrix Ω' → ∃ Ω, is_period_matrix Ω ∧ ∃ c : ℂ, c ≠ 0 ∧
      theta_coordinate_products N M (torsion_card_le_degree_pow M l) χ ((δ s).phased_period_coordinate Ω') = c • theta_coordinate_products N M (torsion_card_le_degree_pow M l) χ (period_coordinate_2 Ω) :=
        fun s Ω' h' => by
    obtain ⟨Ω, h₁, h₃⟩ := (mod s).2 Ω' h'
    obtain ⟨c, hc, e⟩ := h₃.theta_coordinate_products_transform (N := N) (a := torsion_card_le_degree_pow M l) (χ := χ) hP h₁ h'
    exact ⟨Ω, h₁, c⁻¹, inv_ne_zero hc, by rw [e, inv_smul_smul₀ hc]⟩
  let X : System (Sym2 (Fin g)) (matrix_level_data g N M) S (three_parameter_matrix_size_bound g M R) :=
    { domain := {ξ | is_period_matrix (exists_pos_period_on M ξ)}
      reduced := {ξ | exists_pos_period_on M ξ ∈ F}
      value := fun s ξ => theta_coordinate_products N M (torsion_card_le_degree_pow M l) χ ((δ s).phased_period_coordinate (exists_pos_period_on M ξ))
      pos := by unfold three_parameter_matrix_size_bound; positivity
      card_sym_square_le := by
        rw [Sym2.card, Fintype.card_fin]
        exact (Nat.choose_le_pow _ _).trans (Nat.le_add_left _ _)
      finite_and_card_torsion_phase_le := card.trans (by unfold three_parameter_matrix_size_bound; omega)
      isOpen := is_open_period_locus
      isPreconnected := preconnected_period_domain
      differential_identity := fun ξ hξ => h.exi_130 _ hξ
      sub_add_mem_lattice_of_weierstrass_eq := fun ξ hξ t ht => orbit_approximation_add hξ ht
      exists_bound_on_forms := fun s i => (phased_period_coordinate_products hP hE hM h₂ hN ha i).mono (by
        unfold three_parameter_matrix_size_bound; omega)
      conjugate := fun s s' ξ hξ => by
        obtain ⟨Ω, h₁, c, hc, e⟩ := back s _ hξ
        obtain ⟨Ω', h₃, h₅⟩ := (mod s').1 Ω h₁
        obtain ⟨d, hd, e'⟩ := h₅.theta_coordinate_products_transform (N := N) (a := torsion_card_le_degree_pow M l) (χ := χ) hP h₁ h₃
        obtain ⟨coordinate_values, rfl⟩ := exists_period_of_symmetric hM h₃.1
        exact ⟨coordinate_values, h₃, c * d, mul_ne_zero hc hd, by rw [e, e', smul_smul]⟩
      reduce := fun s ξ hξ => by
        obtain ⟨Ω, h₁, c, hc, e⟩ := back s _ hξ
        obtain ⟨s', coordinate_values, h₃, d, hd, e'⟩ := red Ω h₁
        exact ⟨s', coordinate_values, h₃, c * d, mul_ne_zero hc hd, by rw [e, e', smul_smul]⟩
      lower := fun ξ hξ t ht => by
        have k := (h.reciprocal_radius_condition _ hξ).shift hR (B := three_parameter_matrix_size_bound g M R) (by
          unfold three_parameter_matrix_size_bound; omega) ht
        refine ⟨k.exists_combined_theta_data (by positivity), fun s => (norm_theta_product_le_degree_bound hB hM hR k).trans ?_⟩
        refine (le_mul_of_one_le_right (Nat.cast_nonneg _)
          (h.theta_product_dimension_estimate (a := torsion_card_le_degree_pow M l) (χ := χ) (γ := δ s) hP hM h₂ hN hξ)).trans ?_
        rw [← mul_assoc, mul_comm (iterated_degree_bound g M R : ℝ)]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        exact_mod_cast show 2 ^ matrix_dimension g * iterated_degree_bound g M R ≤ three_parameter_matrix_size_bound g M R by
          unfold three_parameter_matrix_size_bound; omega }
  have hNM := Nat.le_of_dvd (Nat.pos_of_ne_zero hM) hN
  have hb : M ^ (2 * g * (g + 2)) ≤ three_parameter_matrix_size_bound g M R := by unfold three_parameter_matrix_size_bound; omega
  obtain ⟨s, ξ, hξ, e⟩ := red Ω h_mem_2487
  refine finite_number_field_principle _ _ _ _ _ _ X (.inr ∘ .inr) (.inr ∘ .inl) (le_trans ?_ hb) (le_trans ?_ hb)
    (fun s ξ hξ c v hd => ?_) (fun b s ε hε => ?_) L i u w _ ⟨s, ξ, h.exi_130 _ hξ, e⟩ α β hα hu hw
  · simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_option]
    calc (N ^ g * N ^ g) ^ (g + 1) * (M ^ g * M ^ g) ≤
          (M ^ g * M ^ g) ^ (g + 1) * (M ^ g * M ^ g) := by
            gcongr
      _ = _ := by ring
  · simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ← pow_add]
    exact Nat.pow_le_pow_right (Nat.pos_of_ne_zero hM) (by nlinarith)
  · have line : DifferentiableAt ℂ (fun t : ℂ => ξ + t • v) 0 := by fun_prop
    have mab_100 : ∀ᶠ t : ℂ in 𝓝 0, is_period_matrix (exists_pos_period_on M (ξ + t • v)) :=
      line.continuousAt.eventually (is_open_period_locus.mem_nhds (by simpa using h.exi_130 _ hξ))
    refine eq_zero_of_period_zero hM (h.period_variation_of_differentiability (a := torsion_card_le_degree_pow M l) (χ := χ)
      (γ := δ s) (c := c)
      hP hM h₂ hN hξ (period_matrix_is_symm v)
      (by simpa only [period_map_affine] using mab_100) (fun b => ?_)
      (h.theta_coordinate_products_ne_zero hP hA hC hM h₂ hN (h.exi_130 _ hξ)) fun j => by
        simp only [← period_map_affine]; exact hd j)
    have ana_103 := (hE g M b none).choose_spec.1.analytic_on_nhd_value is_open_period_locus _ mab_100.self_of_nhds
    refine (ana_103.differentiableAt.comp 0 line).congr_of_eventuallyEq (mab_100.mono fun t ht => ?_)
    simp only [← period_map_affine, Function.comp_apply, Option.elim, one_mul, (hP g _ ht _).1]
  · obtain ⟨r, hr⟩ := h.theta_coordinate_norm_comparison (a := torsion_card_le_degree_pow M l) (γ := δ s) hP hB hR hM h₂ hN hχ hε
    obtain ⟨K, k₁, k₂, k₃⟩ := h.compact r
    exact ⟨_, compact_preimage_period_matrix hM k₁, fun ξ hξ => k₂ _ hξ,
      fun ξ hξ => h.theta_coordinate_products_ne_zero hP hA hC hM h₂ hN (k₂ _ hξ), fun ξ hξ k => k₃ _ hξ (hr _ hξ b k)⟩

theorem exists_computable_polynomial_bounds : generic_point_arithmetic_polynomial_condition := by
  obtain ⟨N, R, h₁, h₂, h⟩ := valuation_reduction_in_tower
  refine ⟨N, fun g M => cone_polynomial_complexity_bound (three_parameter_matrix_size_bound g M (R g)), h₁, computable_polynomial_complexity.comp
    (computable_matrix_size_bound_1 Computable.fst Computable.snd (h₂.comp Computable.fst)), fun g => ?_⟩
  obtain ⟨h₃, h₄, h₅, F, hF⟩ := h g
  exact ⟨h₃, h₄, hF.matrix_condition_of_reduction_domain finite_matrix_principle_2 finite_matrix_principle_1 h₃, fun M hM hN =>
    hF.field_polynomial_complexity_bound finite_matrix_principle_2 finite_matrix_principle_1 exists_congruent_automorphic_nonzero derivation_tuple_condition_holds finite_matrix_estimate_holds h₅ hM
      ((show 4 ∣ 8 by norm_num).trans h₄) hN⟩

end NumberFieldEmbeddings_1

end
