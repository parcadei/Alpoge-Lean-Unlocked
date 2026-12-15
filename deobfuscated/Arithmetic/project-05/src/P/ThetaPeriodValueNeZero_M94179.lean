import Mathlib.Analysis.Calculus.LineDeriv.Basic
import P.RealPairingZeroRight_M03460

namespace ExplicitBounds_1.ArithmeticLinearAlgebra

open Complex Matrix Topology

variable {n : Type} [Fintype n] [DecidableEq n] {Ω Ω' : Matrix n n ℂ} {m : ℕ}

theorem dense_nonzero_of_period_law (h : is_period_matrix Ω) {k : ℝ} {F : period_coordinate_space n →
    ℂ} (hF : period_transformation_law Ω k F) (hn : F ≠ 0) :
    Dense {x | F x ≠ 0} := by
  obtain ⟨P, hP⟩ := h.exists_period_linear_equiv
  obtain ⟨f, hf, e⟩ := hF
  have pair_eq_code_of_equality : f ≠ 0 := by
    rintro rfl
    exact hn (funext fun a => by simp [e])
  have := (dense_ne_zero_of_differentiable hf pair_eq_code_of_equality).preimage P.toHomeomorph.isOpenMap
  convert this using 1
  ext x
  simp [e, complex_phase_ne_zero_1, hP]

theorem is_open_theta_ne_zero (h : is_period_matrix Ω) (a : period_coordinate_space n) :
    IsOpen {x | theta_value_1 Ω (a + x) ≠ 0} :=
  isOpen_ne_fun (h.period_matrix_level_one.continuous_of_power_perturbation_bound.comp (by fun_prop)) continuous_const

theorem dense_theta_ne_zero (h : is_period_matrix Ω) (a : period_coordinate_space n) :
    Dense {x | theta_value_1 Ω (a + x) ≠ 0} :=
  (dense_nonzero_of_period_law h h.period_matrix_level_one
    h.theta_value_ne_zero).preimage (Homeomorph.addLeft a).isOpenMap

theorem is_period_matrix.theta_period_value_ne_zero (h : is_period_matrix Ω) (hm : Even m) (h0 : m ≠ 0)
    (a : period_coordinate_space n) : theta_period_value m Ω a ≠ 0 := by
  intro wed_100
  set y := (m / 2 : ℝ) • a with hy
  obtain ⟨u, u1, mem_subfield_of_algebraic_sequence⟩ :=
    ((dense_theta_ne_zero h y).inter_of_isOpen_left (dense_theta_ne_zero h (-y))
    (is_open_theta_ne_zero h y)).nonempty
  obtain ⟨e, he⟩ := theta_product_identity h hm h0 (a := u) (b := u) (c := -u) (d := -u) (by
    abel)
  have := he a
  rw [wed_100, ← hy] at this
  have triple_sub_one_mul_eq_zero : theta_value_1 Ω (y + -u) ≠ 0 := by
    rw [← theta_value_neg, show -(y + -u) = -y + u by abel]
    exact mem_subfield_of_algebraic_sequence
  simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero] at this
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero u1 u1) triple_sub_one_mul_eq_zero) triple_sub_one_mul_eq_zero this.symm

omit [Fintype n] in
theorem period_lattice_vector_single (i : n) :
    period_lattice_vector (Pi.single i 1, 0) = ((Pi.single i 1, 0) : period_coordinate_space n) := by
  ext j
  · by_cases e : j = i
    · subst e; simp [period_lattice_vector]
    · simp [period_lattice_vector, e]
  · simp [period_lattice_vector]

omit [Fintype n] in
theorem period_lattice_vector_single_1 (i : n) :
    period_lattice_vector (0, Pi.single i 1) = ((0, Pi.single i 1) : period_coordinate_space n) := by
  ext j
  · simp [period_lattice_vector]
  · by_cases e : j = i
    · subst e; simp [period_lattice_vector]
    · simp [period_lattice_vector, e]

theorem linear_map_eq_zero_of_vanish_on_periods {N : period_coordinate_space n →ₗ[ℝ] ℝ} (hN : ∀ l,
    N (period_lattice_vector l) = 0) : N = 0 := by
  apply LinearMap.prod_ext
  · apply LinearMap.pi_ext'
    intro i
    ext
    simpa [period_lattice_vector_single] using hN (Pi.single i 1, 0)
  · apply LinearMap.pi_ext'
    intro i
    ext
    simpa [period_lattice_vector_single_1] using hN (0, Pi.single i 1)

theorem norm_complex_phase (r : ℝ) : ‖complex_phase r‖ = 1 := by
  rw [complex_phase, show (Real.pi : ℂ) * I * r = ((Real.pi * r : ℝ) : ℂ) * I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

theorem integer_of_phase_two_mul_eq_one {r : ℝ} (h : complex_phase ((2 * r : ℝ) : ℂ) = 1) :
    ∃ k : ℤ, r = k := by
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.1 h
  refine ⟨k, ?_⟩
  have p : (Real.pi : ℂ) * I ≠ 0 := mul_ne_zero (by simp) I_ne_zero
  have : (r : ℂ) = (k : ℂ) := by
    apply mul_left_cancel₀ p
    push_cast at hk
    linear_combination hk / 2
  exact_mod_cast this

theorem theta_translate_lattice_shift (h : is_period_matrix Ω) (a w : period_coordinate_space n) (l : (n →
    ℤ) × (n → ℤ)) :
    stable_of_integral_pairing 1 a (theta_value_1 Ω) (w + period_lattice_vector l) = (-1 : ℂ) ^ (l.1 ⬝ᵥ l.2) * complex_phase
      (-(real_pairing (period_lattice_vector l) w : ℝ)) *
      complex_phase ((2 * real_pairing a (period_lattice_vector l) : ℝ) : ℂ) * stable_of_integral_pairing 1 a
        (theta_value_1 Ω) w := by
  simp only [stable_of_integral_pairing, add_right_comm w (period_lattice_vector l), theta_period_translation_2 h]
  have e : complex_phase ((1 : ℝ) * real_pairing a (w + period_lattice_vector l)) * complex_phase
    (-(real_pairing (period_lattice_vector l) (w + a) : ℝ)) =
      complex_phase (-(real_pairing (period_lattice_vector l) w : ℝ)) * complex_phase
        ((2 * real_pairing a (period_lattice_vector l) : ℝ) : ℂ) * complex_phase
        ((1 : ℝ) * real_pairing a w) := by
    rw [← complex_phase_add, ← complex_phase_add, ← complex_phase_add]
    congr 1
    rw [real_pairing_add_right, real_pairing_add_right, real_pairing_skew_1 (period_lattice_vector l) a]
    push_cast
    ring
  linear_combination ((-1 : ℂ) ^ (l.1 ⬝ᵥ l.2) * theta_value_1 Ω (w + a)) * e

omit [DecidableEq n] in
theorem theta_translate_product (a : period_coordinate_space n) {x y z w : period_coordinate_space n}
    (hs : x + y + z + w = 0) :
    stable_of_integral_pairing 1 a (theta_value_1 Ω) x * stable_of_integral_pairing 1 a (theta_value_1 Ω) y * stable_of_integral_pairing 1 a
      (theta_value_1 Ω) z * stable_of_integral_pairing 1 a (theta_value_1 Ω) w =
      theta_value_1 Ω (a + x) * theta_value_1 Ω (a + y) * theta_value_1 Ω (a + z) * theta_value_1 Ω (a + w) := by
  have e : complex_phase ((1 : ℝ) * real_pairing a x) * complex_phase ((1 : ℝ) * real_pairing a y) * complex_phase
    ((1 : ℝ) * real_pairing a z) *
      complex_phase ((1 : ℝ) * real_pairing a w) = 1 := by
    simp only [ofReal_one, one_mul]
    rw [← complex_phase_add, ← complex_phase_add, ← complex_phase_add, ← ofReal_add, ← ofReal_add, ← ofReal_add,
      ← real_pairing_add_right, ← real_pairing_add_right, ← real_pairing_add_right, hs, real_pairing_zero_right]
    simp [complex_phase_zero]
  simp only [stable_of_integral_pairing, add_comm _ a]
  linear_combination (theta_value_1 Ω (a + x) * theta_value_1 Ω (a + y) * theta_value_1 Ω (a + z) * theta_value_1 Ω
    (a + w)) * e

theorem is_period_matrix.exists_period_of_theta_proportional (h : is_period_matrix Ω)
    {a a' : period_coordinate_space n} {c : ℂ} (k : theta_period_value 2 Ω a = c • theta_period_value 2 Ω a') :
    ∃ l, a = a' + period_lattice_vector l := by
  classical
  obtain ⟨P, hP⟩ := h.exists_period_linear_equiv
  have c0 : c ≠ 0 := by
    rintro rfl
    exact h.theta_period_value_ne_zero even_two two_ne_zero a (by simpa using k)
  set F := stable_of_integral_pairing 1 a (theta_value_1 Ω) with hF
  set G := stable_of_integral_pairing 1 a' (theta_value_1 Ω) with hG
  set S : Set (period_coordinate_space n) :=
    {x | theta_value_1 Ω (a + x) ≠ 0} ∩ {x | theta_value_1 Ω (a' + x) ≠ 0} with hS
  have ho : IsOpen S :=
    (is_open_theta_ne_zero h a).inter (is_open_theta_ne_zero h a')
  have hd : Dense S :=
    (dense_theta_ne_zero h a).inter_of_isOpen_left (dense_theta_ne_zero h a')
    (is_open_theta_ne_zero h a)
  have fixed_subfield : ∀ x ∈ S, F x ≠ 0 := fun x hx =>
    mul_ne_zero (complex_phase_ne_zero_1 _) (by rw [add_comm]; exact hx.1)
  have period_function_space : ∀ x ∈ S, G x ≠ 0 := fun x hx =>
    mul_ne_zero (complex_phase_ne_zero_1 _) (by rw [add_comm]; exact hx.2)
  let r : period_coordinate_space n → ℂˣ := fun x =>
    if hx : x ∈ S then Units.mk0 (F x / G x) (div_ne_zero (fixed_subfield x hx) (period_function_space x hx)) else 1
  have hr : ∀ x ∈ S, (r x : ℂ) = F x / G x := fun x hx => by simp only [r, dite_eq_left hx]; rfl
  obtain ⟨χ, C, hχ, hC⟩ :=
    four_term_identity_on_dense_open ho hd (h := r) (s₀ := 0) (c := Units.mk0 c c0) (by
    intro x hx y hy z hz w hw hs
    apply Units.ext
    simp only [Units.val_mul, hr _ hx, hr _ hy, hr _ hz, hr _ hw, Units.val_mk0]
    obtain ⟨e, he⟩ := theta_product_identity h even_two two_ne_zero hs
    have e1 := he a
    have e2 := he a'
    simp only [Nat.cast_ofNat, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, div_self,
      one_smul] at e1 e2
    rw [← theta_translate_product _ hs] at e1 e2
    have spe_100 : F x * F y * F z * F w = c * (G x * G y * G z * G w) := by
      rw [hF, hG, ← e1, ← e2, k, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
    have := period_function_space x hx
    have := period_function_space y hy
    have := period_function_space z hz
    have := period_function_space w hw
    field_simp
    linear_combination spe_100)
  let X : period_coordinate_space n → ℂ := fun x => χ x
  have first_variable_not_mem_ideal : ∀ x, X x ≠ 0 := fun x => (χ x).ne_zero
  have vector_action_mul_apply : ∀ x y, X (x + y) = X x * X y := fun x y => by simp only [X, hχ, Units.val_mul]
  have finite_scale_index : ∀ x ∈ S, X x = F x / G x / C := fun x hx => by
    rw [← hr x hx, hC x hx]
    simp [X]
  have exists_minor_with_bounded_coordinates_1 : X 0 = 1 := by
    have := vector_action_mul_apply 0 0
    rw [add_zero] at this
    exact (mul_right_eq_self₀.1 this.symm).resolve_right (first_variable_not_mem_ideal 0)
  obtain ⟨f, hf, lie_generators_eq_smul⟩ := h.period_matrix_level_one.stable_of_integral_pairing h a
  obtain ⟨g, hg, eg⟩ := h.period_matrix_level_one.stable_of_integral_pairing h a'
  obtain ⟨w, hw⟩ := hd.nonempty
  have D1 : DifferentiableAt ℂ (fun z => X (P.symm z)) (P w) := by
    have symmetric_shear_conjugation : g (P w) ≠ 0 := by
      have := period_function_space w hw
      rw [hG, eg, ← hP] at this
      exact right_ne_zero_of_mul this
    have : DifferentiableAt ℂ (fun z => f z * (g z)⁻¹ * (C : ℂ)⁻¹) (P w) :=
      ((hf _).mul ((hg _).inv symmetric_shear_conjugation)).mul_const _
    apply this.congr_of_eventuallyEq
    have : ∀ᶠ z in 𝓝 (P w), P.symm z ∈ S :=
      P.symm.continuous.continuousAt.eventually (ho.mem_nhds (by simpa using hw))
    filter_upwards [this] with z hz
    rw [finite_scale_index _ hz, hF, hG, lie_generators_eq_smul, eg, mul_div_mul_left _ _ (complex_phase_ne_zero_1 _), ← hP,
      P.apply_symm_apply,
      div_eq_mul_inv, div_eq_mul_inv]
  have D2 : Differentiable ℂ fun z => X (P.symm z) := by
    intro z₀
    have : (fun z => X (P.symm z)) =
        fun z => X (P.symm (z + (P w - z₀))) * X (P.symm (z₀ - P w)) := by
      funext z
      rw [← vector_action_mul_apply, ← map_add]
      congr 2
      abel
    rw [this]
    refine DifferentiableAt.mul_const ?_ _
    exact DifferentiableAt.comp (g := fun z => X (P.symm z)) z₀ (by simpa using D1) (by fun_prop)
  have h_cont_92 : Continuous X := by
    have := D2.continuous.comp P.continuous
    convert this using 1
    funext x
    simp
  have normalization_eq : ∀ l,
    X (period_lattice_vector l) = complex_phase ((2 * real_pairing (a - a') (period_lattice_vector l) : ℝ) : ℂ) := by
    intro l
    obtain ⟨u, u1, mem_subfield_of_algebraic_sequence⟩ := (hd.inter_of_isOpen_left
      (hd.preimage (Homeomorph.addRight (period_lattice_vector l)).isOpenMap) ho).nonempty
    have e1 := finite_scale_index _ mem_subfield_of_algebraic_sequence
    simp only [Homeomorph.coe_addRight] at e1
    rw [vector_action_mul_apply, finite_scale_index _ u1, hF, hG, theta_translate_lattice_shift h, theta_translate_lattice_shift h,
      ← hF, ← hG] at e1
    have e2 : complex_phase ((2 * real_pairing a (period_lattice_vector l) : ℝ) : ℂ) =
        complex_phase ((2 * real_pairing (a - a') (period_lattice_vector l) : ℝ) : ℂ) * complex_phase
          ((2 * real_pairing a' (period_lattice_vector l) : ℝ) : ℂ) := by
      rw [← complex_phase_add, ← ofReal_add, ← mul_add, ← real_pairing_add_left_1, sub_add_cancel]
    rw [e2] at e1
    have := fixed_subfield u u1
    have := period_function_space u u1
    have := C.ne_zero
    have := complex_phase_ne_zero_1 (-(real_pairing (period_lattice_vector l) u : ℝ))
    have := complex_phase_ne_zero_1 ((2 * real_pairing a' (period_lattice_vector l) : ℝ) : ℂ)
    have : (-1 : ℂ) ^ (l.1 ⬝ᵥ l.2) ≠ 0 := zpow_ne_zero _ (by simp)
    field_simp at e1
    exact e1
  let N : period_coordinate_space n →+ ℝ := AddMonoidHom.mk' (fun x => Real.log ‖X x‖) fun x y => by
    rw [vector_action_mul_apply, norm_mul, Real.log_mul (norm_ne_zero_iff.2 (first_variable_not_mem_ideal x)) (norm_ne_zero_iff.2 (first_variable_not_mem_ideal y))]
  have UnitRatioConditions : Continuous N := h_cont_92.norm.log fun x => norm_ne_zero_iff.2 (first_variable_not_mem_ideal x)
  have is_compatible_lie_extension := linear_map_eq_zero_of_vanish_on_periods (N := (N.toRealLinearMap UnitRatioConditions : period_coordinate_space n →ₗ[ℝ] ℝ))
    fun l => by
    change Real.log ‖X (period_lattice_vector l)‖ = 0
    rw [normalization_eq, norm_complex_phase, Real.log_one]
  have log_growth_profile : ∀ x, ‖X x‖ = 1 := fun x => by
    have : Real.log ‖X x‖ = 0 := LinearMap.congr_fun is_compatible_lie_extension x
    rw [← Real.exp_log (norm_pos_iff.2 (first_variable_not_mem_ideal x)), this, Real.exp_zero]
  have h_loc_5076 : ∀ x, X x = 1 := fun x => by
    have := D2.apply_eq_apply_of_bounded
      ((Metric.isBounded_closedBall (x := (0 : ℂ)) (r := 1)).subset (by
        rintro _ ⟨z, rfl⟩
        simp [log_growth_profile])) (P x) (P 0)
    simpa [exists_minor_with_bounded_coordinates_1] using this
  have I : ∀ l, ∃ k : ℤ, real_pairing (a - a') (period_lattice_vector l) = k :=
    fun l => integer_of_phase_two_mul_eq_one (by rw [← normalization_eq, h_loc_5076])
  choose κ hκ using I
  refine ⟨(fun i => κ (0, Pi.single i 1), fun i => -κ (Pi.single i 1, 0)), ?_⟩
  ext i
  · have := hκ (0, Pi.single i 1)
    rw [period_lattice_vector_single_1] at this
    simp [real_pairing] at this
    simp only [period_lattice_vector, Prod.fst_add, Pi.add_apply]
    linarith
  · have := hκ (Pi.single i 1, 0)
    rw [period_lattice_vector_single] at this
    simp [real_pairing] at this
    simp only [period_lattice_vector, Prod.snd_add, Pi.add_apply]
    push_cast
    linarith

theorem analytic_riemann_theta (h : is_period_matrix Ω) :
    AnalyticOnNhd ℂ (riemann_theta Ω) Set.univ :=
  differentiable_theta_summand (E := n → ℂ) isOpen_univ (Ω := fun _ => Ω) (z := fun z => z)
    (fun _ _ => differentiableOn_const _) differentiableOn_id fun _ _ => h

theorem riemann_theta_addition_1 (h : is_period_matrix Ω) {a b c d : n →
    ℂ} (hs : a + b + c + d = 0) :
    ∃ e : paired_residue_indices n 2 → ℂ, ∀ z, ∑ i, e i * theta_term 2 Ω z i =
      riemann_theta Ω (z + a) * riemann_theta Ω (z + b) * riemann_theta Ω (z + c) * riemann_theta Ω
        (z + d) := by
  obtain ⟨P, hP⟩ := h.exists_period_linear_equiv
  obtain ⟨a, rfl⟩ := P.surjective a
  obtain ⟨b, rfl⟩ := P.surjective b
  obtain ⟨c, rfl⟩ := P.surjective c
  obtain ⟨d, rfl⟩ := P.surjective d
  have hs' : a + b + c + d = 0 := P.injective (by simpa using hs)
  obtain ⟨e, he⟩ := theta_product_identity h even_two two_ne_zero hs'
  set K := complex_phase (complexify_vector_1 a.1 ⬝ᵥ P a + complexify_vector_1 b.1 ⬝ᵥ P b + complexify_vector_1 c.1 ⬝ᵥ P c +
    complexify_vector_1 d.1 ⬝ᵥ P d) with hK
  have K0 : K ≠ 0 := complex_phase_ne_zero_1 _
  refine ⟨fun i => K⁻¹ * e i, fun z => ?_⟩
  obtain ⟨x, rfl⟩ := P.surjective z
  have e1 := he x
  simp only [Nat.cast_ofNat, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, div_self,
    one_smul, h.theta_eq_phase_smul, theta_value_1, ← hP, map_add,
      Pi.smul_apply, smul_eq_mul, Prod.fst_add,
    complexify_add_1] at e1
  have e2 : complex_phase ((complexify_vector_1 x.1 + complexify_vector_1 a.1) ⬝ᵥ (P x + P a)) * complex_phase
    ((complexify_vector_1 x.1 + complexify_vector_1 b.1) ⬝ᵥ (P x + P b)) *
      complex_phase ((complexify_vector_1 x.1 + complexify_vector_1 c.1) ⬝ᵥ (P x + P c)) * complex_phase
        ((complexify_vector_1 x.1 + complexify_vector_1 d.1) ⬝ᵥ (P x + P d)) =
      complex_phase (2 ^ 2 * (complexify_vector_1 x.1 ⬝ᵥ P x)) * K := by
    rw [hK, ← complex_phase_add, ← complex_phase_add, ← complex_phase_add, ← complex_phase_add]
    congr 1
    have s1 : complexify_vector_1 x.1 ⬝ᵥ P a + complexify_vector_1 x.1 ⬝ᵥ P b + complexify_vector_1 x.1 ⬝ᵥ P c +
      complexify_vector_1 x.1 ⬝ᵥ P d = 0 := by
      rw [← dotProduct_add, ← dotProduct_add, ← dotProduct_add, hs, dotProduct_zero]
    have s2 : complexify_vector_1 a.1 ⬝ᵥ P x + complexify_vector_1 b.1 ⬝ᵥ P x + complexify_vector_1 c.1 ⬝ᵥ P x +
      complexify_vector_1 d.1 ⬝ᵥ P x = 0 := by
      rw [← add_dotProduct, ← add_dotProduct, ← add_dotProduct, ← complexify_add_1,
        ← complexify_add_1,
        ← complexify_add_1, ← Prod.fst_add, ← Prod.fst_add, ← Prod.fst_add, hs']
      simp [complexify_vector_1, dotProduct]
    simp only [add_dotProduct, dotProduct_add]
    linear_combination s1 + s2
  have inverse_matrix_relations := complex_phase_ne_zero_1 (2 ^ 2 * (complexify_vector_1 x.1 ⬝ᵥ P x))
  apply mul_left_cancel₀ (mul_ne_zero inverse_matrix_relations K0)
  have spe_100 : complex_phase (2 ^ 2 * (complexify_vector_1 x.1 ⬝ᵥ P x)) * K * ∑ i,
    K⁻¹ * e i * theta_term 2 Ω (P x) i =
      ∑ i, e i * (complex_phase (2 ^ 2 * (complexify_vector_1 x.1 ⬝ᵥ P x)) * theta_term 2 Ω
        (P x) i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by field_simp
  rw [spe_100, e1, ← e2]
  ring

theorem riemann_theta_quasiperiodic (h : is_period_matrix Ω) (l : (n → ℤ) × (n → ℤ)) :
    ∃ κ : ℂ, κ ≠ 0 ∧ ∀ z,
    riemann_theta Ω (z + period_vector Ω (period_lattice_vector l)) = κ * complex_phase
      (-2 * (complexify_vector_1 (period_lattice_vector l).1 ⬝ᵥ z)) * riemann_theta Ω z := by
  obtain ⟨P, hP⟩ := h.exists_period_linear_equiv
  refine ⟨(-1 : ℂ) ^ (l.1 ⬝ᵥ l.2) * complex_phase (-(complexify_vector_1 (period_lattice_vector l).1 ⬝ᵥ P
    (period_lattice_vector l))),
    mul_ne_zero (zpow_ne_zero _ (by simp)) (complex_phase_ne_zero_1 _), fun z => ?_⟩
  obtain ⟨x, rfl⟩ := P.surjective z
  have e1 := theta_period_translation_2 h l x
  generalize period_lattice_vector l = y at e1 ⊢
  simp only [theta_value_1, ← hP, map_add, Prod.fst_add, complexify_add_1] at e1
  have s : complexify_vector_1 x.1 ⬝ᵥ P y = complexify_vector_1 y.1 ⬝ᵥ P x - (real_pairing y x : ℝ) := by
    have : complexify_vector_1 x.1 ⬝ᵥ Ω *ᵥ complexify_vector_1 y.1 = complexify_vector_1 y.1 ⬝ᵥ Ω *ᵥ complexify_vector_1
      x.1 := by
      rw [dotProduct_mulVec, dotProduct_comm, ← mulVec_transpose, h.1.eq]
    have c1 : ∀ u v : n → ℝ, complexify_vector_1 u ⬝ᵥ complexify_vector_1 v = ((u ⬝ᵥ v : ℝ) : ℂ) :=
      fun u v => by
      simp [complexify_vector_1, dotProduct]
    simp only [hP, period_vector, dotProduct_add, this, c1, real_pairing]
    rw [dotProduct_comm x.1]
    push_cast
    ring
  have e2 : complex_phase ((complexify_vector_1 x.1 + complexify_vector_1 y.1) ⬝ᵥ (P x + P y)) * complex_phase
    (-(complexify_vector_1 y.1 ⬝ᵥ P y)) *
      complex_phase (-2 * (complexify_vector_1 y.1 ⬝ᵥ P x)) = complex_phase (-(real_pairing y x : ℝ)) * complex_phase
        (complexify_vector_1 x.1 ⬝ᵥ P x) := by
    rw [← complex_phase_add, ← complex_phase_add, ← complex_phase_add]
    congr 1
    simp only [add_dotProduct, dotProduct_add]
    linear_combination s
  apply mul_left_cancel₀ (complex_phase_ne_zero_1 ((complexify_vector_1 x.1 + complexify_vector_1 y.1) ⬝ᵥ
    (P x + P y)))
  rw [← hP, e1]
  linear_combination (-(-1 : ℂ) ^ (l.1 ⬝ᵥ l.2) * riemann_theta Ω (P x)) * e2

omit [DecidableEq n] in
theorem has_deriv_at_translated_line {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] {f : (n → ℂ) → F}
    (hf : Differentiable ℂ f) (z a t : n → ℂ) :
    HasDerivAt (fun s : ℂ => f (z + s • t + a)) (fderiv ℂ f (z + a) t) 0 := by
  have := (hf (z + a)).hasFDerivAt.hasLineDerivAt t
  simp only [add_right_comm z _ a]
  exact this

theorem is_period_matrix.eq_zero_of_theta_derivative_proportional (h : is_period_matrix Ω) {z t : n → ℂ} {c : ℂ}
    (k : fderiv ℂ (theta_term 2 Ω) z t = c • theta_term 2 Ω z) : t = 0 := by
  obtain ⟨P, hP⟩ := h.exists_period_linear_equiv
  have ana_103 := analytic_riemann_theta h
  have h_loc_23986 : Differentiable ℂ (riemann_theta Ω) := differentiableOn_univ.1 ana_103.differentiableOn
  have exists_monic_division_degree_bound : Differentiable ℂ (theta_term 2 Ω) := differentiableOn_univ.1
    (differentiable_on_theta_family (E := n → ℂ) isOpen_univ (Ω := fun _ => Ω) (z := fun z =>
      z)
      (fun _ _ => differentiableOn_const _) differentiableOn_id (fun _ _ => h) 2).differentiableOn
  let D : (n → ℂ) → ℂ := fun w => fderiv ℂ (riemann_theta Ω) w t
  have cartan_type_d_apply : Differentiable ℂ D :=
    (differentiableOn_univ.1 ana_103.fderiv.differentiableOn).clm_apply (differentiable_const _)
  have exists_theta_ne_zero : riemann_theta Ω ≠ 0 :=
    fun e => h.theta_value_ne_zero (funext fun a => by simp [theta_value_1, e])
  have hd := dense_ne_zero_of_differentiable h_loc_23986 exists_theta_ne_zero
  have ho : IsOpen {w | riemann_theta Ω w ≠ 0} := isOpen_ne_fun h_loc_23986.continuous continuous_const
  obtain ⟨χ, C, hχ, hC⟩ := four_term_identity_on_dense_open ho hd
    (h := fun w => Multiplicative.ofAdd (D w / riemann_theta Ω w)) (s₀ := z + z + z + z)
    (c := Multiplicative.ofAdd c) (by
    intro x hx y hy u hu w hw hs
    obtain ⟨e, he⟩ :=
      riemann_theta_addition_1 h (a := x - z) (b := y - z) (c := u - z) (d := w - z)
      (by rw [← sub_eq_zero.2 hs]; abel)
    have l1 := (((has_deriv_at_translated_line h_loc_23986 z (x - z) t).fun_mul (has_deriv_at_translated_line h_loc_23986 z
      (y - z) t)).fun_mul
      (has_deriv_at_translated_line h_loc_23986 z (u - z) t)).fun_mul (has_deriv_at_translated_line h_loc_23986 z (w - z) t)
    have exists_square_decomposition_of_quartic := has_deriv_at_translated_line exists_monic_division_degree_bound z 0 t
    simp only [add_zero, k] at exists_square_decomposition_of_quartic
    have exi_119 := HasDerivAt.fun_sum (u := Finset.univ)
      fun i _ => (hasDerivAt_pi.1 exists_square_decomposition_of_quartic i).const_mul (e i)
    simp only [he] at exi_119
    have exists_affine_fourth_power_repr := l1.unique exi_119
    have count_le_succ_height_mul_pi : ∑ i, e i * (c • theta_term 2 Ω z) i = c * ∑ i,
      e i * theta_term 2 Ω z i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
    rw [count_le_succ_height_mul_pi, he] at exists_affine_fourth_power_repr
    simp only [zero_smul, add_zero, add_sub_cancel] at exists_affine_fourth_power_repr
    rw [← ofAdd_add, ← ofAdd_add, ← ofAdd_add]
    congr 1
    have hx' : riemann_theta Ω x ≠ 0 := hx
    have hy' : riemann_theta Ω y ≠ 0 := hy
    have hu' : riemann_theta Ω u ≠ 0 := hu
    have hw' : riemann_theta Ω w ≠ 0 := hw
    simp only [D]
    field_simp
    linear_combination exists_affine_fourth_power_repr)
  let N : (n → ℂ) →+ ℂ := AddMonoidHom.mk' (fun x => (χ x).toAdd) fun x y => by
    rw [hχ, toAdd_mul]
  have finite_encoding_bound : ∀ w, riemann_theta Ω w ≠ 0 → N w = D w / riemann_theta Ω w - C.toAdd := fun w hw => by
    have := congrArg Multiplicative.toAdd (hC w hw)
    rw [toAdd_mul, toAdd_ofAdd] at this
    rw [this]
    simp [N]
  obtain ⟨w, hw⟩ := hd.nonempty
  have D1 : DifferentiableAt ℂ N w := by
    have : DifferentiableAt ℂ (fun w => D w * (riemann_theta Ω w)⁻¹ - C.toAdd) w :=
      ((cartan_type_d_apply _).mul ((h_loc_23986 _).inv hw)).sub_const _
    apply this.congr_of_eventuallyEq
    filter_upwards [ho.mem_nhds hw] with x hx
    rw [finite_encoding_bound x hx, div_eq_mul_inv]
  have D2 : Differentiable ℂ N := by
    intro z₀
    have : (N : (n → ℂ) → ℂ) = fun x => N (x + (w - z₀)) + N (z₀ - w) := by
      funext x
      rw [← map_add]
      congr 1
      abel
    rw [this]
    refine DifferentiableAt.add_const _ ?_
    exact DifferentiableAt.comp (g := N) z₀ (by simpa using D1) (by fun_prop)
  have operators_commute : ∀ x, N x = fderiv ℂ N 0 x := fun x => by
    have a := (N.toRealLinearMap D2.continuous).hasFDerivAt (x := 0)
    have b := (D2 0).hasFDerivAt.restrictScalars ℝ
    have := HasFDerivAt.unique a b
    exact DFunLike.congr_fun this x
  have growth_ideal : ∀ l, N (period_vector Ω (period_lattice_vector l)) = Real.pi * I *
    (-2 * (complexify_vector_1 (period_lattice_vector l).1 ⬝ᵥ t)) := by
    intro l
    obtain ⟨κ, h_ne_zero_319, hκ⟩ := riemann_theta_quasiperiodic h l
    have l1 := has_deriv_at_translated_line h_loc_23986 w (period_vector Ω (period_lattice_vector l)) t
    have exists_square_decomposition_of_quartic := has_deriv_at_translated_line h_loc_23986 w 0 t
    simp only [add_zero] at exists_square_decomposition_of_quartic
    have exi_119 : HasDerivAt (fun s : ℂ =>
      Real.pi * I * (-2 * (complexify_vector_1 (period_lattice_vector l).1 ⬝ᵥ (w + s • t))))
        (Real.pi * I * (-2 * (complexify_vector_1 (period_lattice_vector l).1 ⬝ᵥ t))) 0 := by
      simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]
      simpa using ((((hasDerivAt_id (0 : ℂ)).mul_const
        (complexify_vector_1 (period_lattice_vector l).1 ⬝ᵥ t)).const_add
        (complexify_vector_1 (period_lattice_vector l).1 ⬝ᵥ w)).const_mul (-2)).const_mul (Real.pi * I)
    have exists_affine_fourth_power_repr := (exi_119.cexp.const_mul κ).fun_mul exists_square_decomposition_of_quartic
    simp only [hκ, complex_phase] at l1
    have count_le_succ_height_mul_pi := l1.unique exists_affine_fourth_power_repr
    simp only [zero_smul, add_zero] at count_le_succ_height_mul_pi
    have hw' : riemann_theta Ω w ≠ 0 := hw
    have exists_norm_reduction : riemann_theta Ω (w + period_vector Ω (period_lattice_vector l)) ≠ 0 := by
      rw [hκ]
      exact mul_ne_zero (mul_ne_zero h_ne_zero_319 (complex_phase_ne_zero_1 _)) hw'
    have e1 := finite_encoding_bound _ exists_norm_reduction
    rw [map_add, finite_encoding_bound _ hw', hκ] at e1
    simp only [D, count_le_succ_height_mul_pi, complex_phase] at e1
    have := Complex.exp_ne_zero (Real.pi * I * (-2 * (complexify_vector_1 (period_lattice_vector l).1 ⬝ᵥ w)))
    generalize cexp (Real.pi * I * (-2 * (complexify_vector_1 (period_lattice_vector l).1 ⬝ᵥ w))) = E at e1 this
    field_simp at e1
    apply mul_left_cancel₀ hw'
    linear_combination e1
  have h_loc_19327 : fderiv ℂ N 0 = 0 := by
    apply ContinuousLinearMap.coe_injective
    apply LinearMap.pi_ext'
    intro i
    ext
    have := growth_ideal (0, Pi.single i 1)
    have e : period_vector Ω (period_lattice_vector (0, Pi.single i 1)) = Pi.single i 1 := by
      rw [period_lattice_vector_single_1]
      funext j
      by_cases e : j = i
      · subst e; simp [period_vector, complexify_vector_1, mulVec, dotProduct]
      · simp [period_vector, complexify_vector_1, mulVec, dotProduct, e]
    rw [e, operators_commute, period_lattice_vector_single_1] at this
    simpa [complexify_vector_1, dotProduct] using this
  funext i
  have := growth_ideal (Pi.single i 1, 0)
  rw [operators_commute, h_loc_19327, period_lattice_vector_single] at this
  have e : complexify_vector_1 (Pi.single i 1) ⬝ᵥ t = t i := by
    have : complexify_vector_1 (Pi.single i 1) = Pi.single i 1 := by
      funext j
      by_cases e : j = i
      · subst e; simp [complexify_vector_1]
      · simp [complexify_vector_1, e]
    rw [this, single_one_dotProduct]
  simpa [e] using this

end ExplicitBounds_1.ArithmeticLinearAlgebra
