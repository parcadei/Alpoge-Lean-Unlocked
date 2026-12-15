import P.HomogeneousEliminationData_M64548
set_option autoImplicit false

noncomputable section
namespace SiegelGeometry.number_field_prime_condition_16
open Matrix Complex Filter Topology

theorem determinant_product_equations_add (a b : ℂ) : ex (a + b) = ex a * ex b := by simp [ex, mul_add, exp_add]
theorem ex_zero_2 : ex 0 = 1 := by simp [ex]
theorem ex_pow_succ_ne_zero (a : ℂ) : ex a ≠ 0 := exp_ne_zero _
theorem quadratic_exp_invariant_int_shift (n : ℤ) : ex n = 1 := by
  unfold ex; rw [mul_comm]; exact exp_int_mul_two_pi_mul_I n
theorem exists_int_of_ex_eq_one {a : ℂ} (h : ex a = 1) : ∃ n : ℤ, a = n := by
  obtain ⟨n, hn⟩ := exp_eq_one_iff.1 h
  exact ⟨n, mul_left_cancel₀ two_pi_I_ne_zero (by rw [hn]; ring)⟩
theorem ex_eq_of_sub_even {a b : ℂ} (n : ℤ) (h : a = b + n) : ex a = ex b := by rw [h, determinant_product_equations_add, quadratic_exp_invariant_int_shift, mul_one]
theorem exp_ad_and_neg_eq {a b : ℂ} (h : ex a = ex b) : ∃ n : ℤ, a = b + n := by
  obtain ⟨n, hn⟩ := exists_int_of_ex_eq_one (a := a - b) (mul_right_cancel₀ (ex_pow_succ_ne_zero b) (by rw [← determinant_product_equations_add, one_mul, sub_add_cancel, h]))
  exact ⟨n, by rw [← hn]; ring⟩
theorem automorphy_bound_of_finite_cosets (a : ℂ) : ‖ex a‖ = Real.exp (-(2 * Real.pi * a.im)) := by
  unfold ex; rw [norm_exp]; congr 1; simp
theorem ex_zpow (a : ℂ) (n : ℤ) : ex (n * a) = ex a ^ n := by
  unfold ex; rw [← exp_int_mul]; congr 1; ring
@[fun_prop] theorem differentiable_ex : Differentiable ℂ ex := by unfold ex; fun_prop
@[fun_prop] theorem continuous_ex : Continuous ex := differentiable_ex.continuous

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def com_124 : Matrix ι ι ℤ →+* Matrix ι ι ℂ := (Int.castRingHom ℂ).mapMatrix
def exists_nonzero_twisted_power_sum : Matrix ι ι ℝ →+* Matrix ι ι ℂ := ofRealHom.mapMatrix
def bifiltration_and_deriv_compatibility_of_over : Matrix ι ι ℤ →+* Matrix ι ι ℝ := (Int.castRingHom ℝ).mapMatrix
theorem complexify_quadratic_matrix_apply (X : Matrix ι ι ℤ) (i j : ι) : com_124 X i j = X i j := rfl
theorem matrix_entry_apply (X : Matrix ι ι ℝ) (i j : ι) : exists_nonzero_twisted_power_sum X i j = X i j := rfl
theorem lift_integer_matrix_apply (X : Matrix ι ι ℤ) (i j : ι) : bifiltration_and_deriv_compatibility_of_over X i j = X i j := rfl
theorem complexify_transpose_1 (X : Matrix ι ι ℤ) : com_124 Xᵀ = (com_124 X)ᵀ := rfl
theorem twisted_matrix_transpose (X : Matrix ι ι ℝ) : exists_nonzero_twisted_power_sum Xᵀ = (exists_nonzero_twisted_power_sum X)ᵀ := rfl
theorem matrix_map_transpose (X : Matrix ι ι ℤ) : bifiltration_and_deriv_compatibility_of_over Xᵀ = (bifiltration_and_deriv_compatibility_of_over X)ᵀ := rfl
theorem transform_eq_complexification (X : Matrix ι ι ℤ) : exists_nonzero_twisted_power_sum (bifiltration_and_deriv_compatibility_of_over X) = com_124 X := by ext i j; simp [matrix_entry_apply, lift_integer_matrix_apply, complexify_quadratic_matrix_apply]
theorem complexify_matrix_rat_smul_1 (n : ℤ) (X : Matrix ι ι ℤ) : com_124 (n • X) = (n : ℂ) • com_124 X := by
  ext i j; rw [complexify_quadratic_matrix_apply, Matrix.smul_apply, Matrix.smul_apply, complexify_quadratic_matrix_apply]; simp

def prime_dvd_of_deriv_eq_zero_of_residue_eq_zero {ι : Type} : (ι → ℤ) →+ (ι → ℂ) where
  toFun m i := m i
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp
def siegel_lattice_integrality {ι : Type} (r : ι → ℝ) : ι → ℂ := fun i => r i
theorem int_family_apply {ι : Type} (m : ι → ℤ) (i : ι) : prime_dvd_of_deriv_eq_zero_of_residue_eq_zero m i = m i := rfl
theorem complex_map_nsmul {ι : Type} (n : ℤ) (m : ι → ℤ) : prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (n • m) = (n : ℂ) • prime_dvd_of_deriv_eq_zero_of_residue_eq_zero m := by ext; simp [int_family_apply]
theorem complexify_matrix_mul_vec_eq (X : Matrix ι ι ℤ) (m : ι → ℤ) : com_124 X *ᵥ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero m = prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (X *ᵥ m) := by
  ext i; simp [mulVec, dotProduct, complexify_quadratic_matrix_apply, int_family_apply]
theorem matrix_action_on_siegel_lattice (X : Matrix ι ι ℝ) (m : ι → ℝ) : exists_nonzero_twisted_power_sum X *ᵥ siegel_lattice_integrality m = siegel_lattice_integrality (X *ᵥ m) := by
  ext i; simp [mulVec, dotProduct, matrix_entry_apply, siegel_lattice_integrality]
def adjoint_orbit_functions (ι : Type) : AddSubgroup (ι → ℂ) := prime_dvd_of_deriv_eq_zero_of_residue_eq_zero.range
def bounded_ideal_neighborhood {ι : Type} (y : ι → ℂ) : Prop := ∃ N : ℕ, 0 < N ∧ (N : ℂ) • y ∈ adjoint_orbit_functions ι
def arithmetic_compatibility_of_three_comparisons {ι : Type} (y : ι → ℂ) : Prop := ∀ i, (y i).im = 0
theorem integer_frequency_mem {ι : Type} (m : ι → ℤ) : prime_dvd_of_deriv_eq_zero_of_residue_eq_zero m ∈ adjoint_orbit_functions ι := ⟨m, rfl⟩
theorem complexify_mul_vec_mem_adjoint_orbit (X : Matrix ι ι ℤ) {v : ι → ℂ} (h : v ∈ adjoint_orbit_functions ι) : com_124 X *ᵥ v ∈ adjoint_orbit_functions ι := by
  obtain ⟨m, rfl⟩ := h; rw [complexify_matrix_mul_vec_eq]; exact integer_frequency_mem _
theorem int_smul_mem_adjoint_orbit {ι : Type} (n : ℤ) {v : ι → ℂ} (h : v ∈ adjoint_orbit_functions ι) : (n : ℂ) • v ∈ adjoint_orbit_functions ι := by
  obtain ⟨m, rfl⟩ := h; rw [← complex_map_nsmul]; exact integer_frequency_mem _
theorem nat_smul_mem_adjoint_orbit {ι : Type} (n : ℕ) {v : ι → ℂ} (h : v ∈ adjoint_orbit_functions ι) : (n : ℂ) • v ∈ adjoint_orbit_functions ι := by
  simpa using int_smul_mem_adjoint_orbit (n : ℤ) h
theorem smul_mem_of_dvd {ι : Type} {N N' : ℕ} (hd : N ∣ N') {v : ι → ℂ} (h : (N : ℂ) • v ∈ adjoint_orbit_functions ι) : (N' : ℂ) • v ∈ adjoint_orbit_functions ι := by
  obtain ⟨e, rfl⟩ := hd
  have := nat_smul_mem_adjoint_orbit e h
  rwa [smul_smul, mul_comm, ← Nat.cast_mul] at this
theorem smul_mul_vec_mem_of_integral (X : Matrix ι ι ℤ) {c : ℂ} {v : ι → ℂ} (h : c • v ∈ adjoint_orbit_functions ι) : c • com_124 X *ᵥ v ∈ adjoint_orbit_functions ι := by
  rw [← mulVec_smul]; exact complexify_mul_vec_mem_adjoint_orbit X h
theorem bounded_ideal_neighborhood.commute_or_bounded_common_multiple {ι : Type} {y : ι → ℂ} (h : bounded_ideal_neighborhood y) : arithmetic_compatibility_of_three_comparisons y := by
  obtain ⟨N, hN, m, hm⟩ := h
  intro i
  have := congrArg im (congrFun hm i)
  simp [int_family_apply] at this
  rcases this with h | h
  · omega
  · exact h
theorem bounded_ideal_neighborhood.add {ι : Type} {x y : ι → ℂ} (hx : bounded_ideal_neighborhood x) (hy : bounded_ideal_neighborhood y) : bounded_ideal_neighborhood (x + y) := by
  obtain ⟨N, hN, h⟩ := hx
  obtain ⟨N', hN', h'⟩ := hy
  exact ⟨N * N', by positivity, by
    rw [smul_add]; exact add_mem (smul_mem_of_dvd (Dvd.intro _ rfl) h) (smul_mem_of_dvd (Dvd.intro_left _ rfl) h')⟩
theorem bounded_neighborhood_of_adjoint {ι : Type} {y : ι → ℂ} (h : y ∈ adjoint_orbit_functions ι) : bounded_ideal_neighborhood y := ⟨1, one_pos, by simpa using h⟩
theorem bounded_ideal_neighborhood.hol_100 {ι : Type} {y : ι → ℂ} (h : bounded_ideal_neighborhood y) {D : ℕ} (hD : 0 < D) : bounded_ideal_neighborhood ((D : ℂ)⁻¹ • y) := by
  obtain ⟨N, hN, h⟩ := h
  refine ⟨N * D, by positivity, ?_⟩
  have : (D : ℂ) ≠ 0 := by exact_mod_cast hD.ne'
  rw [smul_smul]; convert h using 2; push_cast; field_simp
theorem bounded_ideal_neighborhood.mul {y : ι → ℂ} (h : bounded_ideal_neighborhood y) (X : Matrix ι ι ℤ) : bounded_ideal_neighborhood (com_124 X *ᵥ y) := by
  obtain ⟨N, hN, h⟩ := h; exact ⟨N, hN, smul_mul_vec_mem_of_integral X h⟩
theorem siegel_lattice_integrality_bound {ι : Type} (r : ι → ℝ) : arithmetic_compatibility_of_three_comparisons (siegel_lattice_integrality r) := fun i => by simp [siegel_lattice_integrality]
theorem arithmetic_compatibility_of_three_comparisons.eq {ι : Type} {y : ι → ℂ} (h : arithmetic_compatibility_of_three_comparisons y) : y = siegel_lattice_integrality fun i => (y i).re := by
  ext i; apply Complex.ext <;> simp [siegel_lattice_integrality, h i]
omit [DecidableEq ι] in
theorem bounded_ideal_neighborhood_rat_cast (q : ι → ℚ) : bounded_ideal_neighborhood (fun i => (q i : ℂ)) := by
  refine ⟨∏ i, (q i).den, Finset.prod_pos fun i _ => (q i).den_pos, ?_⟩
  have : ∀ i, ∃ n : ℤ, (n : ℂ) = ((∏ i, (q i).den : ℕ) : ℂ) * q i := fun i => by
    obtain ⟨e, he⟩ := Finset.dvd_prod_of_mem (fun i => (q i).den) (Finset.mem_univ i)
    refine ⟨e * (q i).num, ?_⟩
    have h : ((q i).den : ℂ) * q i = (q i).num := by exact_mod_cast Rat.den_mul_eq_num (q i)
    rw [he]; push_cast; rw [← h]; ring
  choose n hn using this
  exact ⟨n, by ext i; simpa [int_family_apply] using hn i⟩
omit [DecidableEq ι] in
theorem valuation_bound_induction {P : (ι → ℂ) → Prop} (hP : IsClosed {y | P y}) (h : ∀ y, bounded_ideal_neighborhood y → P y) {y : ι → ℂ} (hy : arithmetic_compatibility_of_three_comparisons y) :
    P y := by
  rw [hy.eq]
  have hd : DenseRange (Pi.map fun _ : ι => (Rat.cast : ℚ → ℝ)) := DenseRange.piMap fun _ => Rat.denseRange_cast
  refine hd.induction_on (p := fun r => P (siegel_lattice_integrality r)) _ (hP.preimage (f := siegel_lattice_integrality) (by unfold siegel_lattice_integrality; fun_prop)) fun q => ?_
  convert h _ (bounded_ideal_neighborhood_rat_cast q) using 1
  ext i; simp [siegel_lattice_integrality]

def exists_integral_adjoint_separator (Ω : Matrix ι ι ℤ) (x y : ι → ℂ) : ℂ := x ⬝ᵥ com_124 Ω *ᵥ y
section
variable (Ω : Matrix ι ι ℤ) (x y z : ι → ℂ) (c : ℂ)
theorem quadratic_pairing_add_left : exists_integral_adjoint_separator Ω (x + y) z = exists_integral_adjoint_separator Ω x z + exists_integral_adjoint_separator Ω y z := by simp [exists_integral_adjoint_separator]
theorem separator_add_right : exists_integral_adjoint_separator Ω x (y + z) = exists_integral_adjoint_separator Ω x y + exists_integral_adjoint_separator Ω x z := by simp [exists_integral_adjoint_separator, mulVec_add]
theorem separator_smul_left : exists_integral_adjoint_separator Ω (c • x) y = c * exists_integral_adjoint_separator Ω x y := by simp [exists_integral_adjoint_separator]
theorem separator_smul_right : exists_integral_adjoint_separator Ω x (c • y) = c * exists_integral_adjoint_separator Ω x y := by simp [exists_integral_adjoint_separator, mulVec_smul]
theorem adjoint_separator_zero : exists_integral_adjoint_separator Ω 0 y = 0 := by simp [exists_integral_adjoint_separator]
theorem projective_pairing_eq : exists_integral_adjoint_separator Ω x 0 = 0 := by simp [exists_integral_adjoint_separator]
theorem quadratic_pairing_congruence (a : Matrix ι ι ℂ) : exists_integral_adjoint_separator Ω (a *ᵥ x) (a *ᵥ y) = x ⬝ᵥ (aᵀ * com_124 Ω * a) *ᵥ y := by
  unfold exists_integral_adjoint_separator; rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec x, vecMul_transpose]
end
theorem adjoint_separator_integral (Ω : Matrix ι ι ℤ) {x y : ι → ℂ} (hx : x ∈ adjoint_orbit_functions ι) (hy : y ∈ adjoint_orbit_functions ι) : ∃ n : ℤ, exists_integral_adjoint_separator Ω x y = n := by
  obtain ⟨m, rfl⟩ := hx
  obtain ⟨m', h⟩ := complexify_mul_vec_mem_adjoint_orbit Ω hy
  exact ⟨m ⬝ᵥ m', by unfold exists_integral_adjoint_separator; rw [← h]; simp [dotProduct, int_family_apply]⟩
theorem adjoint_separator_im_eq_zero (Ω : Matrix ι ι ℤ) {x y : ι → ℂ} (hx : arithmetic_compatibility_of_three_comparisons x) (hy : arithmetic_compatibility_of_three_comparisons y) : (exists_integral_adjoint_separator Ω x y).im = 0 := by
  rw [hx.eq, hy.eq, exists_integral_adjoint_separator, ← transform_eq_complexification, matrix_action_on_siegel_lattice]; simp [dotProduct, siegel_lattice_integrality]
structure CommonFormallyEtaleHypersurfaceChart (Ω : Matrix ι ι ℤ) : Prop where
  ad_kernel_stable : Ωᵀ = -Ω
  sq : Ω * Ω = -1
theorem CommonFormallyEtaleHypersurfaceChart.commute_local_parameter_pow {Ω : Matrix ι ι ℤ} (h : CommonFormallyEtaleHypersurfaceChart Ω) (x y : ι → ℂ) : exists_integral_adjoint_separator Ω x y + exists_integral_adjoint_separator Ω y x = 0 := by
  unfold exists_integral_adjoint_separator
  rw [dotProduct_mulVec y, ← mulVec_transpose, ← complexify_transpose_1, h.ad_kernel_stable, map_neg, neg_mulVec, dotProduct_comm]; simp
theorem CommonFormallyEtaleHypersurfaceChart.exists_dual_coordinate_expansion {Ω : Matrix ι ι ℤ} (h : CommonFormallyEtaleHypersurfaceChart Ω) (x y : ι → ℂ) : exists_integral_adjoint_separator Ω x (com_124 (-Ω) *ᵥ y) = x ⬝ᵥ y := by
  unfold exists_integral_adjoint_separator; rw [mulVec_mulVec, ← map_mul, mul_neg, h.sq]; simp

def complex_function_condition_2 {ι : Type} (f : (ι → ℂ) → ℂ) : Prop :=
  Continuous f ∧ ∀ p q : ι → ℂ, Differentiable ℂ fun ζ : ℂ => f (p + ζ • q)
theorem complex_function_condition_2.add {ι : Type} {f f' : (ι → ℂ) → ℂ} (h : complex_function_condition_2 f) (h' : complex_function_condition_2 f') : complex_function_condition_2 (fun y => f y + f' y) :=
  ⟨h.1.add h'.1, fun p q => (h.2 p q).add (h'.2 p q)⟩
theorem complex_function_condition_2.mul {ι : Type} {f f' : (ι → ℂ) → ℂ} (h : complex_function_condition_2 f) (h' : complex_function_condition_2 f') : complex_function_condition_2 (fun y => f y * f' y) :=
  ⟨h.1.mul h'.1, fun p q => (h.2 p q).mul (h'.2 p q)⟩
theorem complex_function_condition_const {ι : Type} (c : ℂ) : complex_function_condition_2 (fun _ : ι → ℂ => c) := ⟨continuous_const, fun _ _ => differentiable_const _⟩
theorem complex_function_condition_2.comp {ι κ : Type} [Fintype κ] {f : (ι → ℂ) → ℂ} (h : complex_function_condition_2 f) (T : (κ → ℂ) →ₗ[ℂ] (ι → ℂ)) (c : ι → ℂ) :
    complex_function_condition_2 fun y => f (T y + c) := by
  refine ⟨h.1.comp (T.continuous_of_finiteDimensional.add continuous_const), fun p q => ?_⟩
  convert h.2 (T p + c) (T q) using 3
  simp only [map_add, map_smul]; abel
theorem complex_condition_ex_dot_product {κ : Type} [Fintype κ] (x : κ → ℂ) (c : ℂ) : complex_function_condition_2 fun y => ex (c * (x ⬝ᵥ y)) := by
  refine ⟨by unfold dotProduct; fun_prop, fun p q => ?_⟩
  simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]; fun_prop
theorem complex_condition_ex_pairing (Ω : Matrix ι ι ℤ) (x : ι → ℂ) : complex_function_condition_2 fun y => ex (-exists_integral_adjoint_separator Ω x y / 2) := by
  convert complex_condition_ex_dot_product (x ᵥ* com_124 Ω) (-1 / 2) using 3
  rw [exists_integral_adjoint_separator, dotProduct_mulVec]; ring
theorem eq_zero_of_vanishes_on_real {h : ℂ → ℂ} (hd : Differentiable ℂ h) (h0 : ∀ x : ℝ, h x = 0) (z : ℂ) : h z = 0 := by
  have : h = fun _ => 0 := by
    refine AnalyticOnNhd.eq_of_frequently_eq (z₀ := 0) (fun x _ => hd.analyticAt x) analyticOnNhd_const ?_
    have ht : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[≠] 0) (𝓝[≠] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((continuous_ofReal.tendsto' 0 0 rfl).mono_left nhdsWithin_le_nhds)
        (eventually_nhdsWithin_of_forall fun x hx => by simpa using hx)
    exact ht.frequently (Frequently.of_forall h0)
  rw [this]
theorem complex_function_condition_2.analytic_eq_zero_of_vanishing {ι : Type} {f : (ι → ℂ) → ℂ} (h : complex_function_condition_2 f) (h0 : ∀ y, arithmetic_compatibility_of_three_comparisons y → f y = 0) (y : ι → ℂ) : f y = 0 := by
  have := eq_zero_of_vanishes_on_real (h.2 (siegel_lattice_integrality fun i => (y i).re) (siegel_lattice_integrality fun i => (y i).im)) (fun x => h0 _ fun i => by simp [siegel_lattice_integrality]) I
  convert this using 2
  ext i; apply Complex.ext <;> simp [siegel_lattice_integrality]
omit [DecidableEq ι] in
theorem complex_function_condition_2.rank_correction_bound {f f' : (ι → ℂ) → ℂ} (h : complex_function_condition_2 f) (h' : complex_function_condition_2 f') (h0 : ∀ y, bounded_ideal_neighborhood y → f y = f' y) (y : ι → ℂ) :
    f y = f' y := by
  have := (h.add ((complex_function_condition_const (-1)).mul h')).analytic_eq_zero_of_vanishing (fun y hy => by
    have : f y = f' y := valuation_bound_induction (isClosed_eq h.1 h'.1) h0 hy
    rw [this]; ring) y
  linear_combination this

def L (Ω : Matrix ι ι ℤ) (x : ι → ℂ) : ((ι → ℂ) → ℂ) →ₗ[ℂ] ((ι → ℂ) → ℂ) where
  toFun f y := ex (-exists_integral_adjoint_separator Ω x y / 2) * f (y + x)
  map_add' f f' := by ext y; simp [mul_add]
  map_smul' c f := by ext y; simp [mul_left_comm]
theorem translation_operator_apply (Ω : Matrix ι ι ℤ) (x : ι → ℂ) (f : (ι → ℂ) → ℂ) (y : ι → ℂ) :
    L Ω x f y = ex (-exists_integral_adjoint_separator Ω x y / 2) * f (y + x) := rfl
theorem translation_zero_apply (Ω : Matrix ι ι ℤ) (f : (ι → ℂ) → ℂ) : L Ω 0 f = f := by ext y; simp [translation_operator_apply, adjoint_separator_zero, ex_zero_2]
theorem translation_comp_translation {Ω : Matrix ι ι ℤ} (h : CommonFormallyEtaleHypersurfaceChart Ω) (x x' : ι → ℂ) (f : (ι → ℂ) → ℂ) :
    L Ω x (L Ω x' f) = ex (exists_integral_adjoint_separator Ω x x' / 2) • L Ω (x + x') f := by
  ext y
  simp only [translation_operator_apply, Pi.smul_apply, smul_eq_mul, ← mul_assoc, ← determinant_product_equations_add, add_assoc, quadratic_pairing_add_left, separator_add_right]
  congr 2; linear_combination (-1 / 2) * h.commute_local_parameter_pow x x'
theorem linear_transform_ne_zero {Ω : Matrix ι ι ℤ} (x : ι → ℂ) {f : (ι → ℂ) → ℂ} (hf : f ≠ 0) : L Ω x f ≠ 0 := by
  intro h; apply hf; ext y
  have := congrFun h (y - x)
  simpa [translation_operator_apply, ex_pow_succ_ne_zero] using this
def bou_100 (Ω : Matrix ι ι ℤ) (f : (ι → ℂ) → ℂ) (v : ι → ℂ) : Prop := ∀ y, f (y + v) = ex (-exists_integral_adjoint_separator Ω v y / 2) * f y
def period_comparison_family (Ω : Matrix ι ι ℤ) (J : Matrix ι ι ℝ) : Submodule ℂ ((ι → ℂ) → ℂ) where
  carrier := {f | complex_function_condition_2 f ∧ ∀ v, exists_nonzero_twisted_power_sum J *ᵥ v = I • v → bou_100 Ω f v}
  zero_mem' := ⟨complex_function_condition_const 0, fun _ _ _ => by simp⟩
  add_mem' h h' := ⟨h.1.add h'.1, fun v wed_100 y => by simp [h.2 v wed_100 y, h'.2 v wed_100 y, mul_add]⟩
  smul_mem' c f h := ⟨(complex_function_condition_const c).mul h.1, fun v wed_100 y => by simp [h.2 v wed_100 y, mul_left_comm]⟩
theorem period_family_closed_under_translation {Ω : Matrix ι ι ℤ} (h : CommonFormallyEtaleHypersurfaceChart Ω) {J : Matrix ι ι ℝ} {f : (ι → ℂ) → ℂ} (hf : f ∈ period_comparison_family Ω J) (x : ι → ℂ) :
    L Ω x f ∈ period_comparison_family Ω J := by
  refine ⟨(complex_condition_ex_pairing Ω x).mul (hf.1.comp LinearMap.id x), fun v wed_100 y => ?_⟩
  rw [translation_operator_apply, translation_operator_apply, add_right_comm, hf.2 v wed_100]
  simp only [← mul_assoc, ← determinant_product_equations_add, separator_add_right]
  congr 2; linear_combination (-1 / 2) * h.commute_local_parameter_pow x v
theorem period_family_comp_matrix {Ω : Matrix ι ι ℤ} {J J' : Matrix ι ι ℝ} {a : Matrix ι ι ℂ} (ha : aᵀ * com_124 Ω * a = com_124 Ω)
    (blo_104 : a * exists_nonzero_twisted_power_sum J = exists_nonzero_twisted_power_sum J' * a) {f : (ι → ℂ) → ℂ} (hf : f ∈ period_comparison_family Ω J') : (fun y => f (a *ᵥ y)) ∈ period_comparison_family Ω J := by
  refine ⟨by simpa using hf.1.comp a.mulVecLin 0, fun v wed_100 y => ?_⟩
  have := hf.2 (a *ᵥ v) (by rw [mulVec_mulVec, ← blo_104, ← mulVec_mulVec, wed_100, mulVec_smul]) (a *ᵥ y)
  rw [quadratic_pairing_congruence, ha] at this
  simpa [mulVec_add, exists_integral_adjoint_separator] using this
theorem translate_comp_mul_vec {Ω : Matrix ι ι ℤ} {a : Matrix ι ι ℂ} (ha : aᵀ * com_124 Ω * a = com_124 Ω) (f : (ι → ℂ) → ℂ) (x y : ι → ℂ) :
    L Ω x (fun y => f (a *ᵥ y)) y = L Ω (a *ᵥ x) f (a *ᵥ y) := by
  rw [translation_operator_apply, translation_operator_apply, quadratic_pairing_congruence, ha, mulVec_add]; rfl
theorem exists_rescaled_parameter_bounds {Ω : Matrix ι ι ℤ} (h : CommonFormallyEtaleHypersurfaceChart Ω) {f : (ι → ℂ) → ℂ} (hf : f ≠ 0) {v w : ι → ℂ}
    (wed_100 : ∀ c : ℂ, bou_100 Ω f (c • v)) (hw : bou_100 Ω f w) : exists_integral_adjoint_separator Ω v w = 0 := by
  by_contra h0
  obtain ⟨y, hy⟩ := Function.ne_iff.1 hf
  set c := (2 * exists_integral_adjoint_separator Ω v w)⁻¹ with hc
  have h1 := hw (y + c • v)
  rw [add_right_comm, wed_100 c, wed_100 c, hw, ← mul_assoc, ← mul_assoc, ← determinant_product_equations_add, ← determinant_product_equations_add] at h1
  obtain ⟨n, hn⟩ := exp_ad_and_neg_eq (mul_right_cancel₀ hy h1)
  simp only [separator_add_right, separator_smul_left, separator_smul_right] at hn
  have h2 : c * exists_integral_adjoint_separator Ω v w = 1 / 2 := by rw [hc]; field_simp
  have h3 : ((2 * n : ℤ) : ℂ) = ((-1 : ℤ) : ℂ) := by
    push_cast; linear_combination -2 * hn - 2 * h2 + c * h.commute_local_parameter_pow v w
  have := Int.cast_injective h3
  omega

end SiegelGeometry.number_field_prime_condition_16
