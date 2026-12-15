module

public import P.PowDvdOfMemSupSpan_M37672
public import P.CombinedArithmeticConditions_M53852

@[expose] public section

open Corollaries_1 AbcStatement_1 UpperHalfPlane Matrix Real NumberField IsDedekindDomain Module Filter Topology
open Function.Periodic ModularForm
open scoped MatrixGroups Classical Manifold

namespace PrimeValuations.B
noncomputable section

theorem iterated_derivative_at_zero_of_order {H : ℂ → ℂ} {z₀ : ℂ} (hH : AnalyticAt ℂ H z₀) (μ : ℕ) : ∀ (F : ℕ → ℂ → ℂ) (G : ℂ → ℂ),
    (∀ ν, F (ν + 1) =ᶠ[𝓝 z₀] fun z => H z * deriv (F ν) z) → AnalyticAt ℂ G z₀ →
    (F 0 =ᶠ[𝓝 z₀] fun z => (z - z₀) ^ μ * G z) →
    F μ z₀ = μ.factorial * (H z₀ ^ μ * G z₀) ∧ ∀ ν < μ, F ν z₀ = 0 := by
  induction μ with
  | zero => exact fun F G _ _ e => ⟨by simpa using e.self_of_nhds, by simp⟩
  | succ μ ih =>
    intro F G h hG e
    have hG' := hG.deriv
    obtain ⟨a, b⟩ := ih (fun ν => F (ν + 1)) (fun z => H z * ((μ + 1) * G z + (z - z₀) * deriv G z))
      (fun ν => h _) (by fun_prop) (by
        filter_upwards [h 0, e.deriv, hG.eventually_analyticAt] with z a b c
        rw [a, b, ((((hasDerivAt_id' z).sub_const z₀).fun_pow (μ + 1)).fun_mul
          c.differentiableAt.hasDerivAt).deriv]
        simp only [Nat.add_sub_cancel]
        push_cast; ring)
    refine ⟨by rw [a, Nat.factorial_succ]; push_cast; ring, ?_⟩
    rintro (_ | ν) l
    · simpa using e.self_of_nhds
    · exact b ν (by omega)

variable {p A : ℕ} {f : ℍ → ℂ} {τ : ℍ}

def valuation_div_two_le (τ : ℍ) : ℂ := E₄ τ * E₆ τ * (discriminant τ)⁻¹
def modular_value (p : ℕ) (τ : ℍ) : ℂ := p * (2 * π * Complex.I)⁻¹ * valuation_div_two_le τ
def hecke_transform (p : ℕ) (f : ℍ → ℂ) (τ : ℍ) : ℂ := modular_value p τ * deriv (fun z => f (ofComplex z)) τ
def upper_half_plane_value_1 (τ : ℍ) : ℂ := modular_discriminant τ * (modular_discriminant τ - 1728)
def bounded_constant {R : Type} [CommRing R] (c : ℕ → ℤ) (A : ℕ) (β : ℕ → R) (n : ℕ) : R :=
  ∑ i ∈ Finset.range (n + 1), ((i : R) - A) * β i * c (n - i)

theorem analytic_at_of_mdiff (h : MDiff f) (τ : ℍ) : AnalyticAt ℂ (fun z => f (ofComplex z)) τ :=
  (UpperHalfPlane.mdifferentiable_iff.1 h).analyticAt (isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos)

theorem exists_integral_fourier_expansion (hp : 0 < p) : ∃ c : ℕ → ℤ, has_fourier_expansion_2 p p valuation_div_two_le fun n => c n := by
  obtain ⟨a, ha⟩ := eisenstein_four_integral_modular_expansion p hp
  obtain ⟨b, hb⟩ := eisenstein_six_integral_modular_expansion p hp
  obtain ⟨d, -, hd⟩ := inverse_discriminant_expansion p hp
  have := (ha.mul hp hb).mul hp hd
  rw [← map_mul, ← map_mul] at this
  refine ⟨fun n => PowerSeries.coeff n (a * b * d), ?_, fun τ => by
    simpa only [PowerSeries.coeff_map, eq_intCast, zero_add, valuation_div_two_le] using this τ⟩
  have h4 := UpperHalfPlane.mdifferentiable_iff.1 E₄.holo'
  have abv_100 := UpperHalfPlane.mdifferentiable_iff.1 E₆.holo'
  refine UpperHalfPlane.mdifferentiable_iff.2 ((h4.mul abv_100).mul (DifferentiableOn.inv
    ((((h4.pow 3).sub (abv_100.pow 2)).div_const 1728).congr fun z _ => ?_) fun z _ => discriminant_ne_zero _))
  exact discriminant_eq_E₄_cube_sub_E₆_sq _

theorem mdiff_half_plane_function : MDiff valuation_div_two_le := (exists_integral_fourier_expansion one_pos).elim fun _ h => h.1

theorem modular_discriminant_derivative_identity (p : ℕ) (τ : ℍ) : modular_value p τ * deriv (fun z => modular_discriminant (ofComplex z)) τ = -p * upper_half_plane_value_1 τ := by
  have := Complex.two_pi_I_ne_zero
  have := discriminant_ne_zero τ
  rw [(has_deriv_at_modular_j τ).deriv, upper_half_plane_value_1, j_sub_exceptional_value, modular_discriminant, modular_value, valuation_div_two_le]
  generalize 2 * π * Complex.I = w at *
  field_simp

theorem half_plane_function_eq_zero (h : upper_half_plane_value_1 τ = 0) : valuation_div_two_le τ = 0 := by
  have := discriminant_ne_zero τ
  rw [upper_half_plane_value_1, j_sub_exceptional_value, modular_discriminant] at h
  simpa [valuation_div_two_le, this] using h

theorem fourier_expansion_scaled_deriv (hp : 0 < p) {b : ℕ → ℂ} (hb : has_fourier_expansion_2 p A f b) :
    has_fourier_expansion_2 p A (fun τ => p * (2 * π * Complex.I)⁻¹ * deriv (fun z => f (ofComplex z)) τ)
      fun k => ((k : ℂ) - A) * b k := by
  have p0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have p1 : (0 : ℝ) < p := by exact_mod_cast hp
  constructor
  · refine UpperHalfPlane.mdifferentiable_iff.2 ((((UpperHalfPlane.mdifferentiable_iff.1 hb.1).deriv
      isOpen_upperHalfPlaneSet).const_mul (p * (2 * π * Complex.I)⁻¹)).congr fun z hz => ?_)
    simp only [Function.comp_apply, ofComplex_apply_of_im_pos hz]
    rfl
  intro τ
  set F : ℂ → ℂ := fun z => f (ofComplex z) with hf
  have hq : ∀ (k : ℕ) (z : ℂ), HasDerivAt (fun w => qParam p w ^ k)
      (2 * π * Complex.I * k / p * qParam p z ^ k) z := fun k z => by
    have e : ∀ w : ℂ, qParam p w ^ k = Complex.exp (2 * π * Complex.I * k / p * w) := fun w => by
      rw [qParam, ← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring
    simp only [e]
    simpa [mul_comm] using ((hasDerivAt_id z).const_mul (2 * π * Complex.I * k / p)).cexp
  let τ' : ℍ := ⟨((τ.im / 2 : ℝ) : ℂ) * Complex.I, by simpa using τ.im_pos⟩
  have hτ' : (τ' : ℂ).im = τ.im / 2 := by simp [τ']
  have h1 := Complex.hasSum_deriv_of_summable_norm (F := fun k w => b k * qParam p w ^ k)
    (hb.2 τ').summable.norm
    (fun k w _ => ((hq k w).const_mul (b k)).differentiableAt.differentiableWithinAt)
    (isOpen_lt (continuous_const (y := τ.im / 2)) Complex.continuous_im)
    (fun k w hw => by
      simp only [norm_mul, norm_pow, norm_qParam, hτ']
      have hw' : τ.im / 2 < w.im := hw
      gcongr _ * Real.exp (?_ / _) ^ k
      nlinarith [Real.pi_pos]) (z := τ) (half_lt_self τ.im_pos)
  have exi_115 : (fun w => ∑' k, b k * qParam p w ^ k) =ᶠ[𝓝 (τ : ℂ)] fun w => qParam p w ^ A * F w := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos] with z hz
    simpa only [hf, ofComplex_apply_of_im_pos hz] using (hb.2 ⟨z, hz⟩).tsum_eq
  rw [exi_115.deriv_eq, ((hq A τ).fun_mul (analytic_at_of_mdiff hb.1 τ).differentiableAt.hasDerivAt).deriv] at h1
  simp only [((hq _ (τ : ℂ)).const_mul _).deriv] at h1
  have hπ := Complex.two_pi_I_ne_zero
  generalize 2 * π * Complex.I = w at *
  convert (h1.mul_left (p * w⁻¹)).sub ((hb.2 τ).mul_left (A : ℂ)) using 1
  · funext k
    field_simp
  · simp only [← hf, ofComplex_apply]
    field_simp
    ring

theorem fourier_expansion_hecke_transform (hp : 0 < p) {c : ℕ → ℤ} (hc : has_fourier_expansion_2 p p valuation_div_two_le fun n => c n) {b : ℕ → ℂ}
    (hb : has_fourier_expansion_2 p A f b) : has_fourier_expansion_2 p (A + p) (hecke_transform p f) (bounded_constant c A b) := by
  have : NeZero p := ⟨hp.ne'⟩
  have := (fourier_expansion_scaled_deriv hp hb).mul hc
  rwa [show (_ * valuation_div_two_le : ℍ → ℂ) = hecke_transform p f from funext fun τ => mul_right_comm _ _ _] at this

theorem mdiff_hecke_transform (h : MDiff f) : MDiff (hecke_transform p f) := by
  refine UpperHalfPlane.mdifferentiable_iff.2 ((((UpperHalfPlane.mdifferentiable_iff.1 mdiff_half_plane_function).const_mul
    (p * (2 * π * Complex.I)⁻¹)).mul ((UpperHalfPlane.mdifferentiable_iff.1 h).deriv
      isOpen_upperHalfPlaneSet)).congr fun z hz => ?_)
  simp only [Function.comp_apply, Pi.mul_apply, hecke_transform, modular_value, ofComplex_apply_of_im_pos hz]
  rfl

theorem mdiff_iterate_hecke (h : MDiff f) (ν : ℕ) : MDiff ((hecke_transform p)^[ν] f) := by
  induction ν with
  | zero => exact h
  | succ ν ih => rw [Function.iterate_succ_apply']; exact mdiff_hecke_transform ih

theorem mobius_action_local_factors (g : SL(2, ℤ)) (τ : ℍ) : ((g 1 0 : ℂ) * τ + g 1 1 ≠ 0 ∧
    ((g • τ : ℍ) : ℂ) = (g 0 0 * τ + g 0 1) / (g 1 0 * τ + g 1 1)) ∧ PrescribedLocalFactors g.1 τ (g • τ) := by
  have e : ((g • τ : ℍ) : ℂ) = (g 0 0 * τ + g 0 1) / (g 1 0 * τ + g 1 1) := by
    simpa using coe_specialLinearGroup_apply g τ
  have d : (g 1 0 : ℂ) * τ + g 1 1 ≠ 0 := fun z => (g • τ).ne_zero (by rw [e, z, div_zero])
  exact ⟨⟨d, e⟩, by simp, by rw [e, mul_div_cancel₀ _ d]⟩

theorem deriv_modular_smul (g : SL(2, ℤ)) (τ : ℍ) : ∃ d : ℂ, ∀ f : ℍ → ℂ,
    DifferentiableAt ℂ (fun z => f (ofComplex z)) (g • τ : ℍ) →
    deriv (fun z => f (g • ofComplex z)) τ = deriv (fun z => f (ofComplex z)) (g • τ : ℍ) * d := by
  have a := (((hasDerivAt_id' (τ : ℂ)).const_mul (g 0 0 : ℂ)).add_const (g 0 1 : ℂ)).fun_div
    (((hasDerivAt_id' (τ : ℂ)).const_mul (g 1 0 : ℂ)).add_const (g 1 1 : ℂ)) (mobius_action_local_factors g τ).1.1
  refine ⟨_, fun f h => Eq.trans (EventuallyEq.deriv_eq ?_)
    (h.hasDerivAt.comp_of_eq (τ : ℂ) a (mobius_action_local_factors g τ).1.2).deriv⟩
  filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos] with z hz
  rw [ofComplex_apply_of_im_pos hz, ← ofComplex_apply (g • (⟨z, hz⟩ : ℍ)), (mobius_action_local_factors g _).1.2]
  rfl

theorem modular_value_invariant (g : SL(2, ℤ)) (τ : ℍ) : upper_half_plane_value_1 (g • τ) = upper_half_plane_value_1 τ := by simp only [upper_half_plane_value_1, modular_discriminant_smul]

theorem hecke_transform_comp (hp : 0 < p) (h : MDiff f) (g : SL(2, ℤ)) :
    hecke_transform p (fun τ => f (g • τ)) = fun τ => hecke_transform p f (g • τ) := by
  funext τ
  obtain ⟨d, hd⟩ := deriv_modular_smul g τ
  have a := hd modular_discriminant (has_deriv_at_modular_j _).differentiableAt
  simp only [modular_discriminant_smul] at a
  have b := modular_discriminant_derivative_identity p τ
  have c := modular_discriminant_derivative_identity p (g • τ)
  rw [hecke_transform, hecke_transform, hd f (analytic_at_of_mdiff h _).differentiableAt, mul_left_comm, mul_comm]
  congr 1
  by_cases z : upper_half_plane_value_1 τ = 0
  · rw [modular_value, modular_value, half_plane_function_eq_zero z, half_plane_function_eq_zero ((modular_value_invariant g τ).trans z), mul_zero, zero_mul]
  · rw [modular_value_invariant] at c
    refine mul_right_cancel₀ (right_ne_zero_of_mul (c ▸ mul_ne_zero (by simpa using hp.ne') z)) ?_
    rw [c, ← b, a]; ring

theorem iterate_hecke_comp_action (hp : 0 < p) (h : MDiff f) (g : SL(2, ℤ)) (ν : ℕ) :
    (hecke_transform p)^[ν] (fun τ => f (g • τ)) = fun τ => (hecke_transform p)^[ν] f (g • τ) := by
  induction ν with
  | zero => rfl
  | succ ν ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, hecke_transform_comp hp (mdiff_iterate_hecke h ν)]

theorem iterate_hecke_sum {κ : Type} [Fintype κ] (c : κ → ℂ) {b : κ → ℍ → ℂ} (h : ∀ k, MDiff (b k)) (ν : ℕ) :
    (hecke_transform p)^[ν] (fun τ => ∑ k, c k * b k τ) = fun τ => ∑ k, c k * (hecke_transform p)^[ν] (b k) τ := by
  induction ν with
  | zero => rfl
  | succ ν ih =>
    funext τ
    simp only [Function.iterate_succ_apply', ih]
    rw [hecke_transform, deriv_fun_sum fun k _ => (analytic_at_of_mdiff (mdiff_iterate_hecke (h k) ν) τ).differentiableAt.const_mul _, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [deriv_const_mul_field, mul_left_comm, hecke_transform]

theorem iterate_hecke_transform_const_mul (c : ℂ) (h : MDiff f) (ν : ℕ) :
    (hecke_transform p)^[ν] (fun τ => c * f τ) = fun τ => c * (hecke_transform p)^[ν] f τ := by
  simpa using iterate_hecke_sum (p := p) (κ := Unit) (fun _ => c) (fun _ => h) ν

theorem iterate_hecke_factorial (p : ℕ) (h : MDiff f) {μ : ℕ} (o : valuation_pow_degree_le_of_total_degree_le f τ = μ) : ∃ G : ℂ → ℂ, AnalyticAt ℂ G τ ∧ G τ ≠ 0 ∧
    ((fun z => f (ofComplex z)) =ᶠ[𝓝 (τ : ℂ)] fun z => (z - τ) ^ μ * G z) ∧
    (hecke_transform p)^[μ] f τ = μ.factorial * (modular_value p τ ^ μ * G τ) ∧ ∀ ν < μ, (hecke_transform p)^[ν] f τ = 0 := by
  obtain ⟨G, a, b, c⟩ := (analytic_at_of_mdiff h τ).analyticOrderAt_eq_natCast.1 o
  refine ⟨G, a, b, c, ?_⟩
  have := iterated_derivative_at_zero_of_order (H := fun z => modular_value p (ofComplex z)) (analyticAt_const.mul (analytic_at_of_mdiff mdiff_half_plane_function τ)) μ
    (fun ν z => (hecke_transform p)^[ν] f (ofComplex z)) G (fun ν => by
      filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos] with z hz
      rw [Function.iterate_succ_apply', hecke_transform, ofComplex_apply_of_im_pos hz]) a c
  simpa only [ofComplex_apply] using this

theorem exists_limit_of_hecke_vanishing (hp : 0 < p) (h : MDiff f) {μ : ℕ} (o : valuation_pow_degree_le_of_total_degree_le f τ = μ) (j : upper_half_plane_value_1 τ ≠ 0) : ∃ ρ : ℂ, ρ ≠ 0 ∧
    Tendsto (fun t => f t / (modular_discriminant t - modular_discriminant τ) ^ μ) (𝓝[≠] τ) (𝓝 ρ) ∧
    (hecke_transform p)^[μ] f τ = μ.factorial * ((-p) ^ μ * (ρ * upper_half_plane_value_1 τ ^ μ)) := by
  obtain ⟨G, a, b, c, d, -⟩ := iterate_hecke_factorial p h o
  have e := modular_discriminant_derivative_identity p τ
  have n := right_ne_zero_of_mul (e ▸ mul_ne_zero (by simpa using hp.ne') j)
  have t : Tendsto ((↑) : ℍ → ℂ) (𝓝[≠] τ) (𝓝[≠] τ) :=
    continuous_coe.continuousWithinAt.tendsto_nhdsWithin fun z hz q => hz (UpperHalfPlane.ext q)
  have s := hasDerivAt_iff_tendsto_slope.1 (has_deriv_at_modular_j τ).differentiableAt.hasDerivAt
  refine ⟨_, div_ne_zero b (pow_ne_zero μ n), (((a.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).div
    (s.pow μ) (pow_ne_zero μ n)).comp t).congr' ?_, ?_⟩
  · filter_upwards [t.eventually (c.filter_mono nhdsWithin_le_nhds)] with z hz
    simp only [ofComplex_apply] at hz
    simp only [Function.comp, Pi.div_apply, slope_def_field, ofComplex_apply, hz, div_pow, div_div_eq_mul_div,
      mul_comm]
  · rw [d, mul_left_comm ((-p : ℂ) ^ μ), ← mul_pow, ← e, mul_pow]
    field_simp

theorem norm_inv_discriminant_le (τ : ℍ) (h : 1 / 2 ≤ τ.im) : ‖(discriminant τ)⁻¹‖ ≤ 4 * exp (2 * π * τ.im) := by
  rw [norm_inv]
  refine (inv_anti₀ (by positivity) (discriminant_norm_lower_bound_1 τ h)).trans (le_of_eq ?_)
  rw [neg_mul, neg_mul, exp_neg]; field_simp

theorem leading_term_of_first_nonzero_iterate (hp : 0 < p) (h : MDiff f) (fd : τ ∈ ModularGroup.fd) {μ μ' : ℕ} (o : valuation_pow_degree_le_of_total_degree_le f τ = μ') (j : upper_half_plane_value_1 τ ≠ 0)
    {ξ : ℂ} (e : (hecke_transform p)^[μ] f τ = μ.factorial * ξ) (h_loc_24935 : ξ ≠ 0) (z : ∀ ν < μ, (hecke_transform p)^[ν] f τ = 0) {K l : ℝ}
    (K0 : 0 ≤ K) (s : ∀ t, log ‖f t‖ ≤ K * (log⁺ ‖modular_discriminant t‖ + l)) :
    log ‖ξ‖ ≤ μ * (log p + 10 ^ 5 + log⁺ ‖modular_discriminant τ‖) + K * (log⁺ ‖modular_discriminant τ‖ + 110000 + l) := by
  obtain ⟨G, a, b, c, d, d'⟩ := iterate_hecke_factorial p h o
  have pair_eq_code_of_equality : ∀ n : ℕ, (n.factorial : ℂ) ≠ 0 := fun n => by exact_mod_cast n.factorial_ne_zero
  have n := left_ne_zero_of_mul (modular_discriminant_derivative_identity p τ ▸ mul_ne_zero (by simpa using hp.ne') j)
  obtain rfl : μ = μ' := le_antisymm (not_lt.1 fun l => mul_ne_zero (pair_eq_code_of_equality _) (mul_ne_zero (pow_ne_zero _ n) b)
    (d.symm.trans (z _ l))) (not_lt.1 fun l => mul_ne_zero (pair_eq_code_of_equality _) h_loc_24935 (e.symm.trans (d' _ l)))
  obtain rfl := mul_left_cancel₀ (pair_eq_code_of_equality _) (e.symm.trans d)
  have pi := pi_lt_four
  have pi' := pi_gt_three
  have i : 3 / 4 ≤ τ.im := by
    have := ModularGroup.three_le_four_mul_im_sq_of_mem_fd fd
    nlinarith [τ.im_pos]
  have valuation_threshold_1 := (abs_le.1 (combined_arithmetic_conditions.2.2.1 τ fd)).1
  have block_diagonal_adjoint : ∀ w ∈ Metric.closedBall (τ : ℂ) (1 / 4), 1 / 2 ≤ w.im ∧ w.im ≤ τ.im + 1 / 4 := fun w hw => by
    have := abs_le.1 ((Complex.abs_im_le_norm (w - τ)).trans (mem_closedBall_iff_norm.1 hw))
    rw [Complex.sub_im, coe_im] at this
    constructor <;> linarith
  have c1 := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le (f := fun z => f (ofComplex z))
    (c := τ) (R := 1 / 4) (C := exp (K * (log⁺ ‖modular_discriminant τ‖ + 110000 + l))) μ (by norm_num)
    (DifferentiableOn.diffContOnCl_ball (UpperHalfPlane.mdifferentiable_iff.1 h) fun w hw =>
      lt_of_lt_of_le (by norm_num) (block_diagonal_adjoint w hw).1) fun w hw => by
      obtain ⟨tez_100, twm_100⟩ := block_diagonal_adjoint w (Metric.sphere_subset_closedBall hw)
      rw [ofComplex_apply_of_im_pos (show 0 < w.im by linarith)]
      generalize wed_100 : (⟨w, _⟩ : ℍ) = v
      rw [show w.im = v.im by rw [← wed_100]; rfl] at tez_100 twm_100
      refine (le_exp_log _).trans (exp_le_exp.2 ((s v).trans ?_))
      gcongr
      have : ‖modular_discriminant v‖ ≤ exp (108000 + 2 * π * v.im) := by
        rw [modular_discriminant, div_eq_mul_inv, norm_mul, norm_pow, exp_add]
        refine (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (eisenstein_four_norm_le_four v tez_100) 3) (norm_inv_discriminant_le v tez_100) (norm_nonneg _)
          (by norm_num)).trans ?_
        rw [← mul_assoc]
        gcongr
        linarith [add_one_le_exp 108000]
      refine (posLog_le_posLog (neg_one_lt_zero.le.trans (norm_nonneg _)) this).trans ?_
      rw [posLog_apply, log_exp]
      exact max_le (by linarith [posLog_nonneg (x := ‖modular_discriminant τ‖)]) (by nlinarith)
  rw [(iterated_derivative_at_zero_of_order (H := fun _ => 1) analyticAt_const μ (fun ν => iteratedDeriv ν fun z => f (ofComplex z)) G
    (fun ν => by simp [iteratedDeriv_succ]) a (by simpa using c)).1, one_pow, one_mul, norm_mul,
    Complex.norm_natCast, mul_div_assoc, mul_le_mul_iff_right₀ (by positivity), one_div, inv_pow,
    div_inv_eq_mul] at c1
  have eval_zero_combination_eq_sq : ‖E₆ τ‖ ≤ 200 := by
    have a1 : E₆ τ ^ 2 = E₄ τ ^ 3 - 1728 * discriminant τ := by
      rw [discriminant_eq_E₄_cube_sub_E₆_sq]; ring
    have a2 := norm_sub_le (E₄ τ ^ 3) (1728 * discriminant τ)
    have a3 := pow_le_pow_left₀ (norm_nonneg _) (eisenstein_four_norm_le_four τ (by linarith)) 3
    have le_one_sub_inv_mul := discriminant_norm_le_exp τ (by linarith)
    have iterate_two_pow_le_ack : exp (-2 * π * τ.im) ≤ 1 := exp_le_one_iff.2 (by nlinarith)
    rw [← a1, norm_pow, norm_pow, norm_mul, Complex.norm_ofNat] at a2
    nlinarith
  have c2 : ‖modular_value p τ‖ * 4 ≤ exp (log p + 10 ^ 5 + log⁺ ‖modular_discriminant τ‖) := by
    have a1 : ‖(2 * π * Complex.I)⁻¹‖ ≤ 1 := by
      rw [norm_inv]
      refine inv_le_one_of_one_le₀ ?_
      simp only [norm_mul, Complex.norm_ofNat, Complex.norm_real, Complex.norm_I, norm_of_nonneg pi_pos.le]
      linarith
    rw [modular_value, valuation_div_two_le, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_natCast]
    calc _ ≤ p * 1 * (30 * 200 * (4 * exp (2 * π * τ.im))) * 4 := by
          gcongr
          exacts [eisenstein_four_norm_le_four τ (by linarith), norm_inv_discriminant_le τ (by linarith)]
      _ = p * (96000 * exp (2 * π * τ.im)) := by ring
      _ ≤ p * (exp 96000 * exp (2 * π * τ.im)) := by gcongr; linarith [add_one_le_exp 96000]
      _ ≤ _ := by
          rw [add_assoc, exp_add (log p), exp_log (by positivity), ← exp_add]
          gcongr _ * exp ?_
          linarith
  rw [log_le_iff_le_exp (norm_pos_iff.2 h_loc_24935), exp_add, exp_nat_mul, norm_mul, norm_pow]
  calc _ ≤ ‖modular_value p τ‖ ^ μ * (exp (K * (log⁺ ‖modular_discriminant τ‖ + 110000 + l)) * 4 ^ μ) := by gcongr
    _ = (‖modular_value p τ‖ * 4) ^ μ * exp (K * (log⁺ ‖modular_discriminant τ‖ + 110000 + l)) := by rw [mul_pow]; ring
    _ ≤ _ := by gcongr

theorem non_cm_of_prescribed_factors {X : matrix_degree_condition_1} {τ' : ℍ} (c : WithoutComplexMultiplication_1 τ) (h : PrescribedLocalFactors X τ τ') : WithoutComplexMultiplication_1 τ' := by
  intro Y hY
  obtain ⟨k, e⟩ := c _ (H.prescribed_local_factors_mul_1 (H.off_diag_pair_le_neg_one h) (H.prescribed_local_factors_mul_1 hY h))
  have e2 : X.det • X.det • Y = X.det • k • (1 : matrix_degree_condition_1) := by
    have := congrArg (fun Z => X * Z * X.adjugate) e
    simp only [← Matrix.mul_assoc, mul_adjugate] at this
    simp only [Matrix.mul_assoc, mul_adjugate, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one] at this
    rw [this, smul_comm]
  have spe_100 := smul_right_injective _ h.1.ne' e2
  have a := fun i j => congrFun (congrFun spe_100 i) j
  have a0 := a 0 0
  refine ⟨Y 0 0, smul_right_injective _ h.1.ne' (spe_100.trans ?_)⟩
  simp only [Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one] at a0
  simp only [smul_smul, a0]

theorem upper_half_plane_value_ne_zero_of_non_cm (c : WithoutComplexMultiplication_1 τ) : upper_half_plane_value_1 τ ≠ 0 := by
  intro h
  rcases mul_eq_zero.1 h with h | h
  · obtain ⟨g, e⟩ := exists_modular_action_of_discriminant_eq (h.trans modular_discriminant_rho_eq_zero.symm)
    obtain ⟨k, e⟩ := non_cm_of_prescribed_factors c (e ▸ (mobius_action_local_factors g τ).2) !![0, -1; 1, 1] ⟨by simp, by simp; linear_combination -ρ_sq⟩
    simpa using congrFun (congrFun e 1) 0
  · obtain ⟨g, e⟩ := exists_modular_action_of_discriminant_eq ((sub_eq_zero.1 h).trans modular_discriminant_at_i.symm)
    obtain ⟨k, e⟩ := non_cm_of_prescribed_factors c (e ▸ (mobius_action_local_factors g τ).2) !![0, -1; 1, 0] ⟨by simp, by simp⟩
    simpa using congrFun (congrFun e 1) 0

end
end PrimeValuations.B
