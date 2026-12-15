import P.ComplexPhaseNeZero_M65550
import P.WittFiltrationFinsetProd_M55407

open ExplicitBounds_1.AnalyticDifferentials_1
namespace ExplicitBounds_1.ArithmeticLinearAlgebra

open Complex Matrix

variable {n : Type} [Fintype n] [DecidableEq n] {Ω Ω' : Matrix n n ℂ}

section
open MeasureTheory Filter Topology

variable {k : ℝ} {F : period_coordinate_space n → ℂ}

noncomputable def period_fourier_coefficient (k : ℝ) (F : period_coordinate_space n → ℂ) (a : n → ℝ) (l : n → ℤ) : ℂ :=
  ∫ x in coordinate_box 0,
    complex_phase (-(k * (complexify_vector_1 a ⬝ᵥ complexify_vector_1 x) + 2 * (complex_lattice_vector l ⬝ᵥ complexify_vector_1 x))) *
    F (a, x)

structure TwistedPeriodicity (k : ℝ) (F : period_coordinate_space n → ℂ) : Prop where
  p₁ : ∀ a x m, F (a, x + real_of_integer_vector_1 m) = complex_phase (k * (complexify_vector_1 a ⬝ᵥ complex_lattice_vector m)) * F (a, x)
  p₂ : ∀ x m, F (real_of_integer_vector_1 m, x) = complex_phase (-(k * (complex_lattice_vector m ⬝ᵥ complexify_vector_1 x))) * F (0, x)

omit [DecidableEq n] in
theorem complexify_dot_product (a b : n → ℝ) :
    ((a ⬝ᵥ b : ℝ) : ℂ) = complexify_vector_1 a ⬝ᵥ complexify_vector_1 b := by simp [dotProduct, complexify_vector_1]

omit [DecidableEq n] in
theorem twisted_periodicity_of_sign {e : (n → ℤ) × (n → ℤ) → ℤ} (he : ∀ l, l.1 ⬝ᵥ l.2 = 0 →
    e l = 0)
    (h : ∀ l, stable_of_integral_pairing k (period_lattice_vector l) F = (-1 : ℂ) ^ e l • F) : TwistedPeriodicity k F := by
  have l1 (m : n → ℤ) : period_lattice_vector (0, m) = (0, real_of_integer_vector_1 m) := by
    ext i <;> simp [period_lattice_vector, real_of_integer_vector_1]
  have exists_square_decomposition_of_quartic (m : n → ℤ) : period_lattice_vector (m, 0) = (real_of_integer_vector_1 m, 0) := by
    ext i <;> simp [period_lattice_vector, real_of_integer_vector_1]
  refine ⟨fun a x m => ?_, fun x m => ?_⟩
  · have := congrFun (h (0, m)) (a, x)
    rw [he _ (by simp), zpow_zero, one_smul, stable_of_integral_pairing, l1, real_pairing] at this
    simp only [zero_dotProduct, zero_sub, ofReal_neg, complexify_dot_product, complexify_integer_vector,
      Prod.mk_add_mk, add_zero] at this
    rw [← this, ← mul_assoc, ← complex_phase_add, dotProduct_comm]
    simp [complex_phase_zero]
  · have := congrFun (h (m, 0)) (0, x)
    rw [he _ (by simp), zpow_zero, one_smul, stable_of_integral_pairing, exists_square_decomposition_of_quartic, real_pairing] at this
    simp only [zero_dotProduct, sub_zero, complexify_dot_product, complexify_integer_vector,
      Prod.mk_add_mk, add_zero, zero_add] at this
    rw [← this, ← mul_assoc, ← complex_phase_add]
    simp [complex_phase_zero]

theorem period_translation_factor (h : is_period_matrix Ω) (hF : period_transformation_law Ω k F)
    (hi : TwistedPeriodicity k F) (a : n → ℝ) (l : n → ℤ) :
    period_fourier_coefficient k F a l = complex_phase (k * (complexify_vector_1 a ⬝ᵥ Ω *ᵥ complexify_vector_1 a) + 2 *
      (complex_lattice_vector l ⬝ᵥ Ω *ᵥ complexify_vector_1 a)) * period_fourier_coefficient k F 0 l := by
  obtain ⟨f, hf, e⟩ := hF
  obtain ⟨P, hP⟩ := h.exists_period_linear_equiv
  have p (z : n → ℂ) (m : n → ℤ) : f (z + complex_lattice_vector m) = f z := by
    obtain ⟨⟨a, x⟩, rfl⟩ := P.surjective z
    have := hi.p₁ a x m
    simp only [e, period_vector, complexify_vector_add, complexify_integer_vector, ← add_assoc] at this
    rw [dotProduct_add _ _ (complex_lattice_vector m), mul_add, complex_phase_add, mul_comm (complex_phase _),
      mul_assoc] at this
    simpa only [hP, period_vector] using mul_left_cancel₀ (complex_phase_ne_zero_1 _)
      (mul_left_cancel₀ (complex_phase_ne_zero_1 _) this)
  have c := integral_coordinate_box_translate (h := fun z =>
    complex_phase (-(2 * (complex_lattice_vector l ⬝ᵥ z))) * f z)
    (analytic_on_nhd_of_differentiable_on isOpen_univ (Differentiable.differentiableOn (by
      refine (differentiable_complex_phase.comp ?_).mul hf
      unfold dotProduct
      fun_prop))) (fun z m => by
      rw [p, dotProduct_add, mul_add, neg_add, complex_phase_add, ← mul_neg _ (_ ⬝ᵥ complex_lattice_vector m),
        ← dotProduct_neg, show -complex_lattice_vector m = complex_lattice_vector (-m) from funext fun i => by
          simp [complex_lattice_vector], phase_twice_lattice_pairing_eq_one, mul_one])
    (Ω *ᵥ complexify_vector_1 a)
  simp only [period_fourier_coefficient, e, period_vector, complexify_zero_2, mulVec_zero, zero_dotProduct,
    mul_zero, zero_add, complex_phase_zero, one_mul]
  rw [← c, ← integral_const_mul]
  congr 1
  funext x
  rw [← mul_assoc, ← mul_assoc, ← complex_phase_add, ← complex_phase_add]
  simp only [dotProduct_add]
  ring_nf

theorem eq_zero_of_twisted_coefficients_zero {k : ℕ} (hk : k ≠ 0) (h : is_period_matrix Ω)
    (hF : period_transformation_law Ω k F) (hi : TwistedPeriodicity k F)
    (h0 : ∀ r : n → Fin k, period_fourier_coefficient k F 0 (fun i => r i) = 0) : F = 0 := by
  have com_109 : (0 : ℤ) < k := by omega
  have h1 (l : n → ℤ) : period_fourier_coefficient k F 0 l = 0 := by
    let r : n → Fin k := fun i => ⟨(l i % k).toNat, by
      have := Int.emod_lt_of_pos (l i) com_109
      have := Int.emod_nonneg (l i) com_109.ne'
      omega⟩
    have e : complex_lattice_vector l = complex_lattice_vector (fun i => r i) + (k : ℂ) • complex_lattice_vector fun i =>
      l i / k := funext fun i => by
      have h2 : l i = (r i : ℕ) + k * (l i / k) := by
        simp only [r, Int.toNat_of_nonneg (Int.emod_nonneg (l i) com_109.ne'), Int.emod_add_mul_ediv]
      simp only [complex_lattice_vector, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact_mod_cast h2
    have := period_translation_factor h hF hi (real_of_integer_vector_1 fun i => l i / k) fun i => r i
    rw [h0, mul_zero] at this
    rw [← this, period_fourier_coefficient, period_fourier_coefficient]
    congr 1
    funext x
    rw [hi.p₂, ← mul_assoc, ← complex_phase_add, e, complexify_integer_vector, complexify_zero_2]
    simp only [add_dotProduct, smul_dotProduct, smul_eq_mul, zero_dotProduct, ofReal_natCast]
    ring_nf
  funext ⟨a, x⟩
  have c := hF.continuous_of_power_perturbation_bound
  have := eq_zero_of_fourier_coeff_zero (g := fun x =>
    complex_phase (-(k * (complexify_vector_1 a ⬝ᵥ complexify_vector_1 x))) * F (a, x)) (fun x m => by
    simp only [hi.p₁, complexify_vector_add, complexify_integer_vector, dotProduct_add, ← mul_assoc,
      ← complex_phase_add, ofReal_natCast]
    ring_nf) (by fun_prop) fun l => by
      have := period_translation_factor h hF hi a l
      rw [h1, mul_zero] at this
      simpa only [period_fourier_coefficient, ← mul_assoc, ← complex_phase_add, neg_add, add_comm,
        ofReal_natCast] using this
  exact (mul_eq_zero.1 (congrFun this x)).resolve_left (complex_phase_ne_zero_1 _)

omit [DecidableEq n] in
theorem twisted_coefficient_linear_combination {α : Type} [Fintype α] {F : α → period_coordinate_space n → ℂ} (c : ∀ i,
    Continuous (F i)) (g : α → ℂ)
    (a : n → ℝ) (l : n → ℤ) :
      period_fourier_coefficient k (∑ i, g i • F i) a l = ∑ i, g i * period_fourier_coefficient k (F i) a l := by
  simp only [period_fourier_coefficient, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
    ← integral_const_mul, mul_left_comm _ (g _)]
  exact integral_finsetSum _ fun i _ => integrable_on_coordinate_box (by have := c i; fun_prop)

omit [DecidableEq n] in
theorem TwistedPeriodicity.pol_100 {α : Type} [Fintype α] {F : α → period_coordinate_space n → ℂ} (h : ∀ i,
    TwistedPeriodicity k (F i)) (g : α → ℂ) :
    TwistedPeriodicity k (∑ i, g i • F i) :=
  ⟨fun a x m => by simp [(h _).p₁, Finset.mul_sum, mul_left_comm],
    fun x m => by simp [(h _).p₂, Finset.mul_sum, mul_left_comm]⟩

theorem period_law_linear_combination {α : Type} [Fintype α] {F : α → period_coordinate_space n → ℂ} (h : ∀ i,
    period_transformation_law Ω k (F i)) (g : α → ℂ) :
    period_transformation_law Ω k (∑ i, g i • F i) :=
  Finset.sum_induction _ (period_transformation_law Ω k) (fun _ _ => period_transformation_law.add) ⟨0,
    differentiable_const _, by simp⟩
    fun i _ => (h i).smul _

theorem theta_twisted_periodicity (h : is_period_matrix Ω) : TwistedPeriodicity 1 (theta_value_1 Ω) :=
  twisted_periodicity_of_sign (fun _ => id) h.theta_parity_transformation

theorem theta_term_at_zero_1 (h : is_period_matrix Ω) (a : n → ℝ) :
    period_fourier_coefficient 1 (theta_value_1 Ω) a 0 = complex_phase (complexify_vector_1 a ⬝ᵥ Ω *ᵥ complexify_vector_1 a) := by
  have z : complex_lattice_vector (0 : n → ℤ) = 0 := funext fun i => by simp [complex_lattice_vector]
  have e (l : n → ℤ) (x : n → ℝ) :
    complex_phase (complex_lattice_vector l ⬝ᵥ (Ω *ᵥ complex_lattice_vector l + 2 • complexify_vector_1 x)) =
      complex_phase (complex_lattice_vector l ⬝ᵥ Ω *ᵥ complex_lattice_vector l) * complex_phase
        (2 * (complex_lattice_vector l ⬝ᵥ complexify_vector_1 x)) := by
    rw [dotProduct_add, complex_phase_add, dotProduct_smul, nsmul_eq_mul, Nat.cast_ofNat]
  have n1 (l : n → ℤ) (x : n → ℝ) : ‖complex_phase (2 * (complex_lattice_vector l ⬝ᵥ complexify_vector_1 x))‖ = 1 := by
    rw [← complexify_integer_vector, ← complexify_dot_product, complex_phase, norm_exp]
    simp
  have power_growth_estimate_of_le_pow (l : n → ℤ) : ‖complex_phase (complex_lattice_vector l ⬝ᵥ Ω *ᵥ complex_lattice_vector l)‖ =
      Real.exp (-(Real.pi * (real_of_integer_vector_1 l ⬝ᵥ Ω.map im *ᵥ real_of_integer_vector_1 l))) := by
    rw [complex_phase, norm_exp]
    simp [complex_lattice_vector, real_of_integer_vector_1, dotProduct, mulVec]
  have h1 : period_fourier_coefficient 1 (theta_value_1 Ω) 0 0 = 1 := by
    simp only [period_fourier_coefficient, theta_value_1, riemann_theta, period_vector, complexify_zero_2, z,
      zero_dotProduct, mulVec_zero, mul_zero, zero_add,
      neg_zero, complex_phase_zero, one_mul]
    change ∫ x in coordinate_box 0, ∑' l :
      n → ℤ, complex_phase (complex_lattice_vector l ⬝ᵥ (Ω *ᵥ complex_lattice_vector l + 2 • complexify_vector_1 x)) = 1
    simp only [e]
    rw [← integral_tsum_of_summable_integral_norm (fun l => integrable_on_coordinate_box (by fun_prop)) (by
      simpa [n1, power_growth_estimate_of_le_pow, measureReal_def, volume_coordinate_box] using theta_term_norm_bound h.2)]
    simp only [integral_const_mul, integral_lattice_character]
    rw [tsum_eq_single 0 fun l hl => by simp [hl]]
    simp [z, complex_phase_zero]
  rw [period_translation_factor h h.period_matrix_level_one (theta_twisted_periodicity h),
    h1]
  simp [z]

theorem has_deriv_at_complex_phase {q : ℂ → ℂ} {q' τ : ℂ} (h : HasDerivAt q q' τ) :
    HasDerivAt (fun u => complex_phase (q u)) (Real.pi * I * q' * complex_phase (q τ)) τ := by
  rw [mul_comm]
  exact (h.const_mul _).cexp

end

theorem is_period_matrix.theta_value_ne_zero (h : is_period_matrix Ω) : theta_value_1 Ω ≠ 0 := by
  intro e
  have := theta_term_at_zero_1 h 0
  rw [e] at this
  exact complex_phase_ne_zero_1 _ (this.symm.trans (by simp [period_fourier_coefficient]))

theorem is_period_matrix.independent_theta_translates (h : is_period_matrix Ω) {k : ℕ} (hk : k ≠ 0)
    {α : Type} [Fintype α] {F : α → period_coordinate_space n → ℂ}
    (hF : ∀ i, period_transformation_law Ω k (F i))
    (hl : ∀ i l, stable_of_integral_pairing k (period_lattice_vector l) (F i) = (-1 : ℂ) ^ (k * (l.1 ⬝ᵥ l.2)) • F i)
    (hi : LinearIndependent ℂ F) : Fintype.card α ≤ k ^ Fintype.card n := by
  have ist_101 := fun i => twisted_periodicity_of_sign (k := k) (e := fun l =>
    k * (l.1 ⬝ᵥ l.2)) (fun l e => by simp [e]) (hl i)
  have : LinearIndependent ℂ fun i (r : n → Fin k) => period_fourier_coefficient k (F i) 0 fun j => r j :=
    Fintype.linearIndependent_iff.2 fun g hg => Fintype.linearIndependent_iff.1 hi g
      (eq_zero_of_twisted_coefficients_zero hk h (period_law_linear_combination hF g)
        (TwistedPeriodicity.pol_100 ist_101 g) fun r => by
        rw [twisted_coefficient_linear_combination fun i => (hF i).continuous_of_power_perturbation_bound]
        simpa using congrFun hg r)
  simpa using this.fintype_card_le_finrank

theorem is_period_matrix.exists_smul_theta_of_periods (h : is_period_matrix Ω) {F : period_coordinate_space n →
    ℂ} (hF : period_transformation_law Ω 1 F)
    (hl : ∀ l, stable_of_integral_pairing 1 (period_lattice_vector l) F = (-1 : ℂ) ^ (l.1 ⬝ᵥ l.2) • F) :
      ∃ c : ℂ, F = c • theta_value_1 Ω := by
  have h1 : ∀ i : Fin 2, period_transformation_law Ω 1 (![F, theta_value_1 Ω] i) :=
    Fin.forall_fin_two.2 ⟨hF, h.period_matrix_level_one⟩
  have h2 : ∀ i : Fin 2, TwistedPeriodicity 1 (![F, theta_value_1 Ω] i) :=
    Fin.forall_fin_two.2 ⟨twisted_periodicity_of_sign (fun _ => id) hl,
      theta_twisted_periodicity h⟩
  have := eq_zero_of_twisted_coefficients_zero (k := 1) one_ne_zero h (F := ∑ i,
    ![1, -period_fourier_coefficient 1 F 0 0] i • ![F, theta_value_1 Ω] i)
    (by rw [Nat.cast_one]; exact period_law_linear_combination h1 _) (by
      rw [Nat.cast_one]; exact TwistedPeriodicity.pol_100 h2 _) fun r => by
      rw [Nat.cast_one, twisted_coefficient_linear_combination fun i => (h1 i).continuous_of_power_perturbation_bound,
        show (fun i => ((r i : ℕ) : ℤ)) = 0 from funext fun i => by simp]
      simp [theta_term_at_zero_1 h, complexify_zero_2, complex_phase_zero]
  exact ⟨period_fourier_coefficient 1 F 0 0, by simpa [add_neg_eq_zero] using this⟩

theorem theta_derivative_proportional {U : Set ℂ} (hU : IsOpen U) {W : ℂ → Matrix n n ℂ}
    (hW : ∀ i j, DifferentiableOn ℂ (fun u => W u i j) U) (h : ∀ u ∈ U,
      is_period_matrix (W u)) {τ c : ℂ}
    (hτ : τ ∈ U) (k : ∀ a, admissible_period_coordinates a → deriv (fun u => theta_value_1 (W u) a) τ = c * theta_value_1
      (W τ) a) (i j : n) :
    deriv (fun u => W u i j) τ = 0 := by
  let Φ : ℂ × (n → ℂ) × (n → ℂ) → ℂ := fun z =>
    complex_phase (z.2.1 ⬝ᵥ (W z.1 *ᵥ z.2.1 + z.2.2)) * riemann_theta (W z.1) (W z.1 *ᵥ z.2.1 + z.2.2)
  have o : IsOpen (U ×ˢ (Set.univ : Set ((n → ℂ) × (n → ℂ)))) := hU.prod isOpen_univ
  have w (i j) : DifferentiableOn ℂ (fun z : ℂ × (n → ℂ) × (n → ℂ) => W z.1 i j) (U ×ˢ Set.univ) :=
    (hW i j).comp differentiableOn_fst fun _ hz => hz.1
  have map_zeta_ratio_inv_action : DifferentiableOn ℂ (fun z : ℂ × (n → ℂ) × (n → ℂ) => W z.1 *ᵥ z.2.1 + z.2.2)
      (U ×ˢ Set.univ) := differentiableOn_pi.2 fun i => by
    simp only [Pi.add_apply, mulVec, dotProduct]
    exact (DifferentiableOn.fun_sum fun j _ => (w i j).fun_mul (by fun_prop)).fun_add (by fun_prop)
  have ana_103 : AnalyticOnNhd ℂ Φ (U ×ˢ Set.univ) :=
    (analytic_on_nhd_of_differentiable_on o (differentiable_complex_phase.comp_differentiableOn
      (DifferentiableOn.fun_sum fun j _ => DifferentiableOn.fun_mul (by fun_prop)
        (differentiableOn_pi.1 map_zeta_ratio_inv_action j)))).mul (differentiable_theta_summand o w map_zeta_ratio_inv_action fun z hz => h _ hz.1)
  have e1 : (fun a : period_coordinate_space n => fderiv ℂ Φ (τ, complexify_vector_1 a.1, complexify_vector_1 a.2) (1,
    0)) = fun a => c * theta_value_1 (W τ) a :=
    Continuous.ext_on dense_admissible_period_coordinates ((continuous_on_partial_derivative ana_103).comp_continuous
      (f := fun a : period_coordinate_space n => (τ, complexify_vector_1 a.1, complexify_vector_1 a.2)) (by
        fun_prop) fun _ => ⟨hτ, trivial⟩)
      (continuous_const.mul (h τ hτ).period_matrix_level_one.continuous_of_power_perturbation_bound)
      fun a ha => (has_deriv_at_first_variable ana_103 hτ (complexify_vector_1 a.1,
        complexify_vector_1 a.2)).deriv.symm.trans (k a ha)
  let D : Matrix n n ℂ := of fun i j => deriv (fun u => W u i j) τ
  have e2 (a : n → ℝ) : Real.pi * I * (complexify_vector_1 a ⬝ᵥ D *ᵥ complexify_vector_1 a) = c := by
    have d1 := has_deriv_at_box_integral hU ana_103 (p := fun x => (complexify_vector_1 a, complexify_vector_1 x))
      (by fun_prop)
      (w := fun x =>
        complex_phase (-((1 : ℝ) * (complexify_vector_1 a ⬝ᵥ complexify_vector_1 x) + 2 *
          (complex_lattice_vector 0 ⬝ᵥ complexify_vector_1 x)))) (by fun_prop) hτ
    have d2 : HasDerivAt (fun u => complexify_vector_1 a ⬝ᵥ W u *ᵥ complexify_vector_1 a)
      (complexify_vector_1 a ⬝ᵥ D *ᵥ complexify_vector_1 a) τ :=
      HasDerivAt.fun_sum fun i _ => (HasDerivAt.fun_sum fun j _ =>
        ((hW i j).hasDerivAt (hU.mem_nhds hτ)).mul_const _).const_mul _
    have d3 := d1.unique ((has_deriv_at_complex_phase d2).congr_of_eventuallyEq
      (Filter.mem_of_superset (hU.mem_nhds hτ) fun u hu => theta_term_at_zero_1 (h u hu) a))
    simp only [fun x => congrFun e1 (a, x), mul_left_comm _ c,
      MeasureTheory.integral_const_mul] at d3
    change c * period_fourier_coefficient 1 (theta_value_1 (W τ)) a 0 = _ at d3
    rw [theta_term_at_zero_1 (h τ hτ)] at d3
    exact (mul_right_cancel₀ (complex_phase_ne_zero_1 _) d3).symm
  have c0 : c = 0 := by simpa [complexify_zero_2] using (e2 0).symm
  have s : D.IsSymm := IsSymm.ext fun i j => Filter.EventuallyEq.deriv_eq
    (Filter.mem_of_superset (hU.mem_nhds hτ) fun u hu => (h u hu).1.apply i j)
  exact congrFun (congrFun (symmetric_eq_zero_of_quadratic_zero s fun a => by simpa [c0] using e2 a) i) j

end ExplicitBounds_1.ArithmeticLinearAlgebra
