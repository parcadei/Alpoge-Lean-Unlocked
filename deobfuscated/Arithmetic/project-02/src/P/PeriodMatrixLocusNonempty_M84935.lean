import P.MemPrimeMatrixLatticeIff_M39482
import P.ExistsBoundedCounterexampleCondition_M82821
import P.MatrixBoundOfSplitMap_M98138

section
open ExplicitBounds_1.AnalyticDifferentials_1
open Module Matrix
noncomputable section
namespace ExplicitBounds_1.ArithmeticLinearAlgebra.operator_compatibility.Cone

variable {g r : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem complex_parameter_matrix_symmetric (u : has_bounded_algebraic_relation g) : (complex_parameter_matrix_1 u).IsSymm :=
  IsSymm.ext fun i j => by simp [complex_parameter_matrix_1, Sym2.eq_swap]

theorem pos_def_im_iff {u : has_bounded_algebraic_relation g} :
    is_period_matrix (complex_parameter_matrix_1 u) ↔ ∀ x : Fin g → ℝ, x ≠ 0 →
    0 < x ⬝ᵥ (complex_parameter_matrix_1 u).map Complex.im *ᵥ x :=
  ⟨fun h x hx => by simpa using h.2.dotProduct_mulVec_pos hx, fun h => ⟨complex_parameter_matrix_symmetric u,
    .of_dotProduct_mulVec_pos (IsHermitian.ext fun i j => by
      simp [complex_parameter_matrix_1, Sym2.eq_swap]) fun x hx => by
      simpa using h x hx⟩⟩

theorem differentiable_parameter_entry (i j : Fin g) :
    Differentiable ℂ fun u : has_bounded_algebraic_relation g => complex_parameter_matrix_1 u i j := by
  simp only [complex_parameter_matrix_1, of_apply]; fun_prop

theorem exists_parameter_of_symmetric_matrix (h : Ω.IsSymm) (c : ℂ) :
    ∃ u : has_bounded_algebraic_relation g, u.1 = c ∧ complex_parameter_matrix_1 u = Ω :=
  ⟨(c, Sym2.lift ⟨fun i j => Ω i j, fun i j => (h.apply i j).symm⟩), rfl, by
    ext i j; simp [complex_parameter_matrix_1]⟩

theorem period_matrix_locus_nonempty :
    IsOpen {u : has_bounded_algebraic_relation g | is_period_matrix (complex_parameter_matrix_1 u)} ∧
    IsPreconnected {u : has_bounded_algebraic_relation g | is_period_matrix (complex_parameter_matrix_1 u)} ∧
    {u : has_bounded_algebraic_relation g | is_period_matrix (complex_parameter_matrix_1 u)}.Nonempty := by
  refine ⟨isOpen_iff_mem_nhds.2 fun u hu => ?_, Convex.isPreconnected fun u hu v wed_100 a b a0 exi_122 norm_bound_operator_action =>
    ?_, ?_⟩
  · obtain ⟨c, c0, hc⟩ := pos_def_lower_bound hu.2
    have h1 : ∀ᶠ x in nhds u, ∀ i j,
      |((complex_parameter_matrix_1 x).map Complex.im - (complex_parameter_matrix_1 u).map Complex.im) i j| ≤ c / 2 := by
      simp only [Filter.eventually_all]
      intro i j
      have := Metric.tendsto_nhds.1
        ((Complex.continuous_im.comp (differentiable_parameter_entry i j).continuous).tendsto u)
          (c / 2) (by positivity)
      filter_upwards [this] with x hx
      exact le_of_lt (by simpa [Real.dist_eq] using hx)
    filter_upwards [h1] with v wed_100
    refine pos_def_im_iff.2 fun x hx => ?_
    have h2 : |x ⬝ᵥ ((complex_parameter_matrix_1 v).map Complex.im - (complex_parameter_matrix_1 u).map Complex.im) *ᵥ x| ≤ c /
      2 * (∑ i, |x i|) * ∑ i, |x i| := by
      refine abs_dot_product_le_sum _ _ fun i => ?_
      change |((complex_parameter_matrix_1 v).map Complex.im - (complex_parameter_matrix_1 u).map Complex.im) i ⬝ᵥ x| ≤ _
      rw [dotProduct_comm]
      exact abs_dot_product_le_sum _ _ fun j => wed_100 i j
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
    have s : 0 < ∑ i, |x i| := (abs_pos.2 hi).trans_le
      (Finset.single_le_sum (f := fun i => |x i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i))
    rw [sub_mulVec, dotProduct_sub] at h2
    have := hc x
    have := mul_pos c0 (mul_pos s s)
    nlinarith [neg_abs_le (x ⬝ᵥ (complex_parameter_matrix_1 v).map Complex.im *ᵥ x - x ⬝ᵥ
      (complex_parameter_matrix_1 u).map Complex.im *ᵥ x)]
  · refine pos_def_im_iff.2 fun x hx => ?_
    have e : (complex_parameter_matrix_1 (a • u + b • v)).map Complex.im = a • (complex_parameter_matrix_1 u).map Complex.im +
      b • (complex_parameter_matrix_1 v).map Complex.im := by
      ext i j; simp [complex_parameter_matrix_1]
    have h1 := pos_def_im_iff.1 hu x hx
    have h2 := pos_def_im_iff.1 wed_100 x hx
    rw [e, add_mulVec, smul_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, dotProduct_smul,
      smul_eq_mul,
      smul_eq_mul]
    rcases a0.eq_or_lt with rfl | a1
    · obtain rfl : b = 1 := by linarith
      simpa using h2
    · positivity
  · obtain ⟨u, -, hu⟩ :=
      exists_parameter_of_symmetric_matrix (Ω := diagonal fun _ : Fin g => Complex.I) (isSymm_diagonal _) 0
    refine ⟨u, complex_parameter_matrix_symmetric u, ?_⟩
    rw [hu, diagonal_map (by simp)]
    simpa using PosDef.one

theorem period_locus_eq_residue_set :
    frame_rank_coordinates r '' {u : has_bounded_algebraic_relation g | is_period_matrix (complex_parameter_matrix_1 u)} = residue_function_set g r := by
  ext y
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨_, _, hu, Complex.exp_ne_zero _, rfl⟩
  · rintro ⟨W, c, h, c0, rfl⟩
    obtain ⟨u, h1, rfl⟩ := exists_parameter_of_symmetric_matrix h.1 (Complex.log c)
    exact ⟨u, h, by rw [frame_rank_coordinates, h1, Complex.exp_log c0]⟩

theorem period_matrix_locus_property :
    AnalyticOnNhd ℂ (frame_rank_coordinates r) {u : has_bounded_algebraic_relation g | is_period_matrix (complex_parameter_matrix_1 u)} := by
  rw [analyticOnNhd_pi_iff]
  intro b
  have hp : ∀ i, Differentiable ℂ fun u : has_bounded_algebraic_relation g =>
    period_vector (complex_parameter_matrix_1 u) (geometric_differential (matrix_parameter_of_residues b)) i := by
    intro i
    simp only [period_vector, dotProduct, mulVec, Pi.add_apply]
    exact (Differentiable.fun_sum fun j _ =>
      (differentiable_parameter_entry i j).mul_const _).add_const _
  simp only [frame_rank_coordinates, period_residue_value, theta_value_1, Pi.smul_apply, smul_eq_mul]
  refine AnalyticOnNhd.mul
    (analytic_on_nhd_of_differentiable_on period_matrix_locus_nonempty.1 (by fun_prop))
    (AnalyticOnNhd.mul
      (analytic_on_nhd_of_differentiable_on period_matrix_locus_nonempty.1 ?_)
      (differentiable_theta_summand period_matrix_locus_nonempty.1
      (fun i j => (differentiable_parameter_entry i j).differentiableOn)
        (differentiable_pi.2 hp).differentiableOn fun _ h => h))
  refine differentiable_complex_phase.comp_differentiableOn ?_
  simp only [dotProduct]
  exact (Differentiable.fun_sum fun i _ => (hp i).const_mul _).differentiableOn

theorem nsmul_mem_prime_lattice {m : ℕ} (b : paired_residue_indices (Fin g) m) :
    m • matrix_parameter_of_residues b ∈ prime_matrix_lattice (Fin g) := by
  refine mem_prime_matrix_lattice_iff.2 ⟨(fun i => (b.1 i : ℕ), fun i => (b.2 i : ℕ)), ?_⟩
  ext i
  · have : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (b.1 i).pos.ne'
    simp [matrix_parameter_of_residues, integer_pair_parameter]; field_simp
  · have : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (b.1 i).pos.ne'
    simp [matrix_parameter_of_residues, integer_pair_parameter]; field_simp

theorem theta_lattice_translation_1 {θ : ℂ → matrix_parameter_space (Fin g) → ℂ} (t : ∀ᶠ s in nhds 0,
    QuarticThetaRelations (fun t : ℚ => complex_phase t) (θ s)) {j : ℕ}
    (h : ∀ a, 2 ^ (j + 2) • a ∈ prime_matrix_lattice _ →
      HasDerivAt (θ · a) 0 0) {x e : matrix_parameter_space (Fin g)} (hx : 2 ^ (j + 3) • x ∈ prime_matrix_lattice _)
    (he : 2 • e ∈ prime_matrix_lattice _) : HasDerivAt (fun s => θ s x * θ s (x + e) ^ 3) 0 0 := by
  let a : Fin 4 → matrix_parameter_space (Fin g) :=
    ![(2 : ℚ) • x + (3 / 2 : ℚ) • e, (1 / 2 : ℚ) • e, (1 / 2 : ℚ) • e, (1 / 2 : ℚ) • e]
  have m : ∀ i (b : paired_residue_indices (Fin g) 2),
    2 ^ (j + 2) • (a i + matrix_parameter_of_residues b) ∈ prime_matrix_lattice _ := fun i b => by
    have shifted_commutator_sandwich_eq_zero : 2 ^ (j + 2) • matrix_parameter_of_residues b ∈ prime_matrix_lattice _ := by
      rw [pow_succ, mul_smul]; exact nsmul_mem (nsmul_mem_prime_lattice b) _
    have mul_106 : 2 ^ (j + 2) • (1 / 2 : ℚ) • e ∈ prime_matrix_lattice _ := by
      convert nsmul_mem he (2 ^ j) using 1
      simp only [← Nat.cast_smul_eq_nsmul ℚ]; push_cast; module
    rw [smul_add]
    refine add_mem ?_ shifted_commutator_sandwich_eq_zero
    fin_cases i
    · convert add_mem hx (nsmul_mem mul_106 3) using 1
      simp only [← Nat.cast_smul_eq_nsmul ℚ, a]; simp; module
    all_goals exact mul_106
  have d : HasDerivAt (fun s => ((2 : ℂ) ^ g)⁻¹ * ∑ b : paired_residue_indices (Fin g) 2,
    complex_phase (matrix_parameter_pairing (matrix_parameter_of_residues b) (∑ j, a j) : ℚ) *
      ∏ i, θ s (a i + matrix_parameter_of_residues b)) 0 0 := by
    have := (HasDerivAt.fun_sum (u := Finset.univ) fun (b : paired_residue_indices (Fin g) 2) _ =>
      (HasDerivAt.fun_finsetProd (u := Finset.univ) fun i _ => h _ (m i b)).const_mul
        (complex_phase (matrix_parameter_pairing (matrix_parameter_of_residues b) (∑ j, a j) : ℚ))).const_mul ((2 : ℂ) ^ g)⁻¹
    simpa using this
  refine d.congr_of_eventuallyEq ?_
  filter_upwards [t] with s hs
  have e0 : a 0 - (2 : ℚ)⁻¹ • ∑ j, a j = x := by simp [a, Fin.sum_univ_four]; module
  have e1 : (1 / 2 : ℚ) • e - (2 : ℚ)⁻¹ • ∑ j, a j = -(x + e) := by
    simp [a, Fin.sum_univ_four]; module
  rw [← hs.exists_shift_norm_prod_ge a, Fin.prod_univ_four, e0]
  change _ = _ * (_ * (_ * θ s ((1 / 2 : ℚ) • e - _) * θ s ((1 / 2 : ℚ) • e - _) * θ s
    ((1 / 2 : ℚ) • e - _)))
  rw [e1, hs.affine_map_intertwines.even, Fintype.card_fin]
  field_simp

theorem theta_derivative_vanishing_criterion {θ : ℂ → matrix_parameter_space (Fin g) → ℂ} (t : ∀ᶠ s in nhds 0,
    QuarticThetaRelations (fun t : ℚ => complex_phase t) (θ s))
    (p : matrix_parameter_function_condition 2 (θ 0)) (a : ∀ a, DifferentiableAt ℂ (θ · a) 0)
    (h : ∀ a, 4 • a ∈ prime_matrix_lattice _ → deriv (θ · a) 0 = 0) :
      ∀ a, matrix_parameter_condition a → deriv (θ · a) 0 = 0 := by
  have key : ∀ (j : ℕ) x, 2 ^ (j + 2) • x ∈ prime_matrix_lattice _ → HasDerivAt (θ · x) 0 0 := by
    intro j
    induction j with
    | zero => exact fun x hx => (a x).hasDerivAt.congr_deriv (h x hx)
    | succ j ih =>
      intro x hx
      obtain ⟨e, he, ne⟩ := p x
      have hy : 2 ^ (j + 3) • (x + e) ∈ prime_matrix_lattice _ := by
        rw [smul_add, pow_succ 2 (j + 2), mul_smul _ _ e]
        exact add_mem hx (nsmul_mem he _)
      have d1 := theta_lattice_translation_1 t ih hy (e := 0) (by simp)
      have d2 := theta_lattice_translation_1 t ih hx he
      simp only [add_zero] at d1
      have u1 := (((a (x + e)).hasDerivAt.mul ((a (x + e)).hasDerivAt.fun_pow 3))).unique d1
      have map_zeta_ratio_inv_action : deriv (θ · (x + e)) 0 = 0 := by
        have : 4 * θ 0 (x + e) ^ 3 * deriv (θ · (x + e)) 0 = 0 := by
          refine Eq.trans ?_ u1; push_cast; ring
        simpa [ne] using this
      have mem_subfield_of_algebraic_sequence := (((a x).hasDerivAt.mul ((a (x + e)).hasDerivAt.fun_pow 3))).unique d2
      have determinant_product_equations_of_fintype : deriv (θ · x) 0 = 0 := by simpa [map_zeta_ratio_inv_action, ne] using mem_subfield_of_algebraic_sequence
      exact (a x).hasDerivAt.congr_deriv determinant_product_equations_of_fintype
  rintro x ⟨j, hj⟩
  refine (key j x ?_).deriv
  rw [pow_add, mul_comm, mul_smul]
  exact nsmul_mem hj _

end ExplicitBounds_1.ArithmeticLinearAlgebra.operator_compatibility.Cone

end

end

section
open Module Matrix
noncomputable section
namespace ExplicitBounds_1.ArithmeticLinearAlgebra.operator_compatibility.Cone

variable {g r : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem smul_mem_lattice_of_dvd {m k : ℕ} (d : m ∣ k) {a : matrix_parameter_space (Fin g)}
    (h : m • a ∈ prime_matrix_lattice _) : k • a ∈ prime_matrix_lattice _ := by
  obtain ⟨c, rfl⟩ := d
  rw [mul_comm, mul_smul]
  exact nsmul_mem h _

theorem norm_theta_add_period (s : is_period_matrix Ω) (x : period_coordinate_space (Fin g)) (l) :
    ‖theta_value_1 Ω (x + period_lattice_vector l)‖ = ‖theta_value_1 Ω x‖ := by
  rw [theta_lattice_translate s, norm_mul, ← Complex.ofReal_intCast, ← Complex.ofReal_sub,
    norm_complex_phase, one_mul]

theorem period_residue_nonvanishing_criterion (d : 2 ∣ r) (z : r ≠ 0) (s : is_period_matrix Ω) :
    paired_residue_criterion (period_residue_value r Ω · ≠ 0) := by
  intro b
  obtain ⟨c, hc⟩ :=
    Function.ne_iff.1 (s.theta_period_value_ne_zero even_two two_ne_zero ((2 : ℝ)⁻¹ • geometric_differential
    (matrix_parameter_of_residues b)))
  have h1 : theta_value_1 Ω (geometric_differential (matrix_parameter_of_residues b + matrix_parameter_of_residues c)) ≠ 0 := by
    simp only [theta_period_value, stable_of_integral_pairing, Pi.zero_apply, Nat.cast_ofNat] at hc
    rw [smul_inv_smul₀ two_ne_zero] at hc
    rw [geometric_differential_add, geometric_differential_of_residues c]
    exact right_ne_zero_of_mul hc
  obtain ⟨i, l, e⟩ :=
    exists_residue_add_lattice z (b := matrix_parameter_of_residues b + matrix_parameter_of_residues c) (by
    rw [smul_add]; exact add_mem (nsmul_mem_prime_lattice b) (smul_mem_lattice_of_dvd d
      (nsmul_mem_prime_lattice c)))
  refine ⟨i, ?_, ?_⟩
  · rw [show matrix_parameter_of_residues i - matrix_parameter_of_residues b = matrix_parameter_of_residues c - integer_pair_parameter l by
      rw [sub_eq_sub_iff_add_eq_add, ← e, add_comm], smul_sub]
    exact sub_mem (smul_mem_lattice_of_dvd (by
      norm_num) (nsmul_mem_prime_lattice c))
        (nsmul_mem (mem_prime_matrix_lattice_iff.2 ⟨l, rfl⟩) _)
  · rw [e, geometric_differential_add, geometric_differential_eq_period, ← norm_ne_zero_iff,
      norm_theta_add_period s, norm_ne_zero_iff] at h1
    exact h1

theorem theta_norm_le_period_residue_norm (z : r ≠ 0) (s : is_period_matrix Ω) {a : matrix_parameter_space (Fin g)}
    (h : r • a ∈ prime_matrix_lattice _) : ‖theta_value_1 Ω (geometric_differential a)‖ ≤ ‖period_residue_value r Ω‖ := by
  obtain ⟨i, l, rfl⟩ := exists_residue_add_lattice z h
  rw [geometric_differential_add, geometric_differential_eq_period, norm_theta_add_period s]
  exact norm_le_pi_norm (period_residue_value r Ω) i

theorem exists_theta_norm_maximizer (s : is_period_matrix Ω) :
    ∃ x, 1 ≤ ‖theta_value_1 Ω x‖ ∧ ∀ y, ‖theta_value_1 Ω y‖ ≤ ‖theta_value_1 Ω x‖ := by
  obtain ⟨K, shifted_commutator_sandwich_eq_zero, mul_106⟩ := exists_compact_period_representatives_1 (n := Fin g)
  obtain ⟨x, -, hx⟩ := shifted_commutator_sandwich_eq_zero.exists_isMaxOn ((mul_106 0).imp fun _ h => h.1)
    s.period_matrix_level_one.continuous_of_power_perturbation_bound.norm.continuousOn
  have all : ∀ y, ‖theta_value_1 Ω y‖ ≤ ‖theta_value_1 Ω x‖ := fun y => by
    obtain ⟨u, hu, l, rfl⟩ := mul_106 y
    rw [norm_theta_add_period s]
    exact hx hu
  refine ⟨x, ?_, all⟩
  have h := theta_term_at_zero_1 s 0
  have z : complex_lattice_vector (0 : Fin g → ℤ) = 0 := funext fun i => by simp [complex_lattice_vector]
  simp only [period_fourier_coefficient, complexify_zero_2, z, zero_dotProduct, mul_zero, add_zero,
    neg_zero, complex_phase_zero,
    one_mul] at h
  have := MeasureTheory.norm_setIntegral_le_of_norm_le_const (μ := MeasureTheory.volume)
    (s := coordinate_box (0 : Fin g → ℝ)) (f := fun y => theta_value_1 Ω (0, y)) (C := ‖theta_value_1 Ω x‖)
    (by rw [volume_coordinate_box]; simp) fun y _ => all _
  rw [h] at this
  simpa [MeasureTheory.measureReal_def, volume_coordinate_box] using this

theorem one_le_scaled_period_norm (d : 2 ∣ r) (z : r ≠ 0) (s : is_period_matrix Ω) :
    1 ≤ 2 ^ g * ‖period_residue_value r Ω‖ := by
  obtain ⟨x, x1, hx⟩ := exists_theta_norm_maximizer s
  obtain ⟨c, hc⟩ := (even_theta_relations s two_ne_zero).exists_shift_norm_prod_ge
  have is_compatible_lie_extension := norm_nonneg (period_residue_value r Ω)
  set N := ‖period_residue_value r Ω‖ with hN
  set S := ‖theta_value_1 Ω x‖
  have key : ∀ a : matrix_parameter_space (Fin g), 2 ^ g * ‖theta_value_1 Ω (geometric_differential a)‖ ^ 4 ≤ 2 ^ g *
    (2 ^ g * (N ^ 3 * S)) := fun a => by
    have h := congrArg norm (hc ![0, (2 : ℚ) • a, 0, 0])
    have e : ((2 : ℕ) : ℚ)⁻¹ • ∑ j : Fin (2 * 2), ![0, (2 : ℚ) • a, 0, 0] j = a := by
      simp [Fin.sum_univ_four, smul_smul]
    have ev := (even_theta_relations s two_ne_zero).even a
    rw [e, Fin.prod_univ_four] at h
    simp only [Matrix.cons_val, zero_sub, two_smul, add_sub_cancel_right, ev, norm_mul, norm_pow,
      Fintype.card_fin, Nat.cast_ofNat, Complex.norm_ofNat] at h
    refine (le_of_eq (by rw [← h]; ring)).trans ((norm_sum_le _ _).trans
      ((Finset.sum_le_card_nsmul _ _ (N ^ 3 * S) fun b _ => ?_).trans (le_of_eq ?_)))
    · have t := theta_norm_le_period_residue_norm z s (smul_mem_lattice_of_dvd d
        (nsmul_mem_prime_lattice b))
      rw [norm_mul, ← Complex.ofReal_ratCast, norm_complex_phase, one_mul, Fin.prod_univ_four]
      simp only [Matrix.cons_val, zero_add, norm_mul]
      have := hx (geometric_differential (a + a + matrix_parameter_of_residues b))
      calc _ ≤ N * S * N * N := by gcongr
        _ = _ := by ring
    · simp [mul_assoc]
  have cl : IsClosed {y : period_coordinate_space (Fin g) | 2 ^ g * ‖theta_value_1 Ω y‖ ^ 4 ≤ 2 ^ g *
    (2 ^ g * (N ^ 3 * S))} :=
    isClosed_le (continuous_const.mul (s.period_matrix_level_one.continuous_of_power_perturbation_bound.norm.pow 4))
      continuous_const
  have h1 : 2 ^ g * S ^ 4 ≤ 2 ^ g * (2 ^ g * (N ^ 3 * S)) :=
    (cl.closure_subset_iff.2 (by rintro _ ⟨a, -, rfl⟩; exact key a)) (dense_scaled_lattice_image le_rfl x)
  have h2 := le_of_mul_le_mul_left h1 (by positivity)
  rw [← mul_assoc, pow_succ] at h2
  have h3 := (one_le_pow₀ x1).trans (le_of_mul_le_mul_right h2 (by positivity))
  have p : (1 : ℝ) ≤ 2 ^ g := one_le_pow₀ one_le_two
  by_contra! H
  have : N ≤ 1 := by nlinarith
  have : N ^ 3 ≤ N := pow_le_of_le_one is_compatible_lie_extension this (by norm_num)
  nlinarith

end ExplicitBounds_1.ArithmeticLinearAlgebra.operator_compatibility.Cone

end

end

section
open ExplicitBounds_1.AnalyticDifferentials_1
open Module Matrix
noncomputable section
namespace ExplicitBounds_1.ArithmeticLinearAlgebra.operator_compatibility.Cone

variable {g r : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem quartic_theta_relations_scaled (s : is_period_matrix Ω) (c : ℂ) :
    QuarticThetaRelations (fun t : ℚ => complex_phase t) fun a => c * theta_value_1 Ω (geometric_differential a) := by
  have t := even_theta_relations s (r := 2) two_ne_zero
  have k : ∀ a : Fin 4 → matrix_parameter_space (Fin g),
      2 ^ Fintype.card (Fin g) * ∏ i, c * theta_value_1 Ω (geometric_differential (a i - (2 : ℚ)⁻¹ • ∑ j, a j)) =
      ∑ b : paired_residue_indices (Fin g) 2, complex_phase (matrix_parameter_pairing (matrix_parameter_of_residues b) (∑ j, a j) : ℚ) * ∏ i,
        c * theta_value_1 Ω (geometric_differential (a i + matrix_parameter_of_residues b)) := fun a => by
    have e : 2 • (2 : ℚ)⁻¹ • ∑ j, a j = ∑ j, a j := by
      rw [← Nat.cast_smul_eq_nsmul ℚ, Nat.cast_ofNat, smul_inv_smul₀ two_ne_zero]
    have := theta_identity_of_symmetric_endomorphisms s (r := 2) (m := 4) two_ne_zero (fun _ => 1)
      (by simp) (fun _ => by simp) a ((2 : ℚ)⁻¹ • ∑ j, a j)
      (by simp only [matrix_action_one_1, e])
    simp only [matrix_action_one_1, e, Nat.cast_ofNat] at this
    simp only [Finset.prod_mul_distrib, Finset.prod_const, mul_left_comm _ (c ^ _),
      ← Finset.mul_sum, this]
  refine ⟨⟨t.add, t.one, fun a => congrArg _ (t.even a), fun a l h => ?_, 0, fun a => ?_⟩, k⟩
  · exact (congrArg _ (t.eve_101 a l h)).trans (mul_left_comm _ _ _)
  · simpa only [Pi.zero_apply, zero_add, Nat.cast_ofNat] using k a

theorem scaled_theta_differential_condition (s : is_period_matrix Ω) {c : ℂ} (h : c ≠ 0) :
    matrix_parameter_function_condition 2 fun a => c * theta_value_1 Ω (geometric_differential a) := fun a => by
  obtain ⟨b, hb⟩ :=
    Function.ne_iff.1 (s.theta_period_value_ne_zero even_two two_ne_zero ((2 : ℝ)⁻¹ • geometric_differential a))
  refine ⟨matrix_parameter_of_residues b, mem_prime_matrix_lattice_iff.2 ⟨(fun i => (b.1 i : ℕ),
    fun i => (b.2 i : ℕ)), ?_⟩, mul_ne_zero h ?_⟩
  · ext i <;> simp [matrix_parameter_of_residues, integer_pair_parameter] <;> ring
  · rw [theta_period_value, stable_of_integral_pairing, Nat.cast_ofNat, smul_inv_smul₀ two_ne_zero] at hb
    rw [geometric_differential_add, geometric_differential_of_residues]
    exact right_ne_zero_of_mul hb

theorem exists_continuous_theta_derivative {U : Set ℂ} (hU : IsOpen U) {W : ℂ →
    Matrix (Fin g) (Fin g) ℂ}
    (hW : ∀ i j, Differentiable ℂ fun u => W u i j) (h : ∀ u ∈ U, is_period_matrix (W u)) {τ : ℂ}
      (hτ : τ ∈ U) :
    ∃ D : period_coordinate_space (Fin g) → ℂ, Continuous D ∧ ∀ a, HasDerivAt (fun u =>
      theta_value_1 (W u) a) (D a) τ := by
  let Φ : ℂ × (Fin g → ℂ) × (Fin g → ℂ) → ℂ := fun z =>
    complex_phase (z.2.1 ⬝ᵥ (W z.1 *ᵥ z.2.1 + z.2.2)) * riemann_theta (W z.1) (W z.1 *ᵥ z.2.1 + z.2.2)
  have o : IsOpen (U ×ˢ (Set.univ : Set ((Fin g → ℂ) × (Fin g → ℂ)))) := hU.prod isOpen_univ
  have w (i j) : DifferentiableOn ℂ (fun z : ℂ × (Fin g → ℂ) × (Fin g → ℂ) => W z.1 i j)
      (U ×ˢ Set.univ) := ((hW i j).comp differentiable_fst).differentiableOn
  have map_zeta_ratio_inv_action : DifferentiableOn ℂ (fun z : ℂ × (Fin g → ℂ) × (Fin g → ℂ) => W z.1 *ᵥ z.2.1 + z.2.2)
      (U ×ˢ Set.univ) := differentiableOn_pi.2 fun i => by
    simp only [Pi.add_apply, mulVec, dotProduct]
    exact (DifferentiableOn.fun_sum fun j _ => (w i j).fun_mul (by fun_prop)).fun_add (by fun_prop)
  have ana_103 : AnalyticOnNhd ℂ Φ (U ×ˢ Set.univ) :=
    (analytic_on_nhd_of_differentiable_on o (differentiable_complex_phase.comp_differentiableOn
      (DifferentiableOn.fun_sum fun j _ => DifferentiableOn.fun_mul (by fun_prop)
        (differentiableOn_pi.1 map_zeta_ratio_inv_action j)))).mul (differentiable_theta_summand o w map_zeta_ratio_inv_action fun z hz => h _ hz.1)
  exact ⟨fun a => fderiv ℂ Φ (τ, complexify_vector_1 a.1, complexify_vector_1 a.2) (1, 0),
    (continuous_on_partial_derivative ana_103).comp_continuous
    (f := fun a : period_coordinate_space (Fin g) => (τ, complexify_vector_1 a.1, complexify_vector_1 a.2)) (by
      fun_prop) fun _ => ⟨hτ, trivial⟩,
    fun a => has_deriv_at_first_variable ana_103 hτ (complexify_vector_1 a.1, complexify_vector_1 a.2)⟩

theorem injective_fderiv_frame_coordinates (d : 4 ∣ r) (z : r ≠ 0) {u : has_bounded_algebraic_relation g}
    (s : is_period_matrix (complex_parameter_matrix_1 u)) :
    Function.Injective (fderiv ℂ (frame_rank_coordinates r) u) := by
  refine (injective_iff_map_eq_zero _).2 fun t ht => ?_
  let W : ℂ → Matrix (Fin g) (Fin g) ℂ := fun x => complex_parameter_matrix_1 (u + x • t)
  have eventually_zero_of_wronskian_eq_zero : W 0 = complex_parameter_matrix_1 u := by simp [W]
  have det_scaled_evaluation_matrix (i j) (x : ℂ) : HasDerivAt (fun x => W x i j) (t.2 s(i, j)) x := by
    simpa [W, complex_parameter_matrix_1] using ((hasDerivAt_id x).mul_const (t.2 s(i, j))).const_add (u.2 s(i, j))
  have hW (i j) : Differentiable ℂ fun x => W x i j := fun x => (det_scaled_evaluation_matrix i j x).differentiableAt
  have o : IsOpen {x : ℂ | is_period_matrix (W x)} :=
    period_matrix_locus_nonempty.1.preimage (f := fun x : ℂ => u + x • t) (by fun_prop)
  have m : (0 : ℂ) ∈ {x : ℂ | is_period_matrix (W x)} := show is_period_matrix (W 0) from eventually_zero_of_wronskian_eq_zero ▸ s
  obtain ⟨D, c, hD⟩ := exists_continuous_theta_derivative o hW (fun _ => id) m
  have h_loc_23986 (a) : HasDerivAt (fun x : ℂ => Complex.exp (u.1 + x * t.1) * theta_value_1 (W x) a)
      (Complex.exp u.1 * (t.1 * theta_value_1 (complex_parameter_matrix_1 u) a + D a)) 0 := by
    refine ((((hasDerivAt_id (0 : ℂ)).mul_const t.1).const_add u.1).cexp.fun_mul (hD a)).congr_deriv
      ?_
    simp only [id, zero_mul, add_zero, eventually_zero_of_wronskian_eq_zero]
    ring
  have l : HasDerivAt (fun x : ℂ => frame_rank_coordinates r (u + x • t)) 0 0 :=
    ht ▸ (period_matrix_locus_property u s).differentiableAt.hasFDerivAt.hasLineDerivAt t
  have k := theta_derivative_vanishing_criterion (θ := fun x a =>
    Complex.exp (u.1 + x * t.1) * theta_value_1 (W x) (geometric_differential a))
    (Filter.mem_of_superset (o.mem_nhds m) fun x hx => quartic_theta_relations_scaled hx _)
    (scaled_theta_differential_condition m (Complex.exp_ne_zero _)) (fun a =>
      (h_loc_23986 _).differentiableAt) fun a ha => by
      obtain ⟨q, rfl⟩ := d
      obtain ⟨b, y, rfl⟩ := exists_residue_add_lattice z (b := a) (by
        rw [mul_comm, mul_smul]; exact nsmul_mem ha _)
      have := (hasDerivAt_pi.1 l b).const_mul (complex_phase ((y.1 ⬝ᵥ y.2 : ℤ) - real_pairing
        (period_lattice_vector y) (geometric_differential (matrix_parameter_of_residues b))))
      rw [Pi.zero_apply, mul_zero] at this
      refine (this.congr_of_eventuallyEq (Filter.mem_of_superset (o.mem_nhds m) fun x hx =>
        ?_)).deriv
      simp only [Set.mem_ofPred_eq]
      rw [geometric_differential_add, geometric_differential_eq_period, theta_lattice_translate hx, mul_left_comm]
      rfl
  have e : (fun a => t.1 * theta_value_1 (complex_parameter_matrix_1 u) a + D a) = fun _ => 0 :=
    Continuous.ext_on (dense_scaled_lattice_image le_rfl)
      ((s.period_matrix_level_one.continuous_of_power_perturbation_bound.const_mul _).add c) continuous_const (by
      rintro _ ⟨a, ha, rfl⟩
      exact (mul_eq_zero.1 ((h_loc_23986 _).deriv.symm.trans (k a ha))).resolve_left (Complex.exp_ne_zero _))
  have t2 : t.2 = 0 := funext fun i => Sym2.inductionOn i fun i j => (det_scaled_evaluation_matrix i j 0).deriv.symm.trans
    (theta_derivative_proportional (c := -t.1) o (fun i j => (hW i j).differentiableOn) (fun _ =>
      id) m
      (fun a _ => by rw [(hD a).deriv, eventually_zero_of_wronskian_eq_zero]; linear_combination congrFun e a) i j)
  obtain ⟨a, ha⟩ := Function.ne_iff.1 s.theta_value_ne_zero
  have complex_parameter_condition_1 : W = fun _ => complex_parameter_matrix_1 u := by
    funext x
    ext i j
    simp [W, complex_parameter_matrix_1, t2]
  have padic_field_derivation : D a = 0 := by
    have := hD a
    rw [complex_parameter_condition_1] at this
    exact this.unique (hasDerivAt_const _ _)
  have := congrFun e a
  rw [padic_field_derivation, add_zero] at this
  exact Prod.ext ((mul_eq_zero.1 this).resolve_right ha) t2

end ExplicitBounds_1.ArithmeticLinearAlgebra.operator_compatibility.Cone

end

end
