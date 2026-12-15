import Mathlib

set_option autoImplicit false
noncomputable section
open Filter Topology Asymptotics Metric
namespace ProjectiveVarieties_1.centralizes_rational_vector.differential_independence_3

section NaturalScalarFamilyCondition
variable {A : Type} [Ring A]

theorem sum_mul_orthogonal_idempotent {n : ℕ} {q : ℕ → A} (o : ∀ j k, q j * q k = if j = k then q k else 0) (z : ∀ k, n < k → q k = 0) (a : ℕ → A)
    (j : ℕ) : (∑ k ∈ Finset.range (n + 1), a k * q k) * q j = a j * q j := by
  rw [Finset.sum_mul, Finset.sum_eq_single j]
  · rw [mul_assoc, o, if_pos rfl]
  · exact fun k _ h => by rw [mul_assoc, o, if_neg h, mul_zero]
  · exact fun h => by rw [z j (by simpa using h), mul_zero]

theorem mul_sum_orthogonal_idempotents {n : ℕ} {q : ℕ → A} (o : ∀ j k, q j * q k = if j = k then q k else 0) (z : ∀ k, n < k → q k = 0)
    (a b c : ℕ → A) : (∑ k ∈ Finset.range (n + 1), a k * q k) * ∑ k ∈ Finset.range (n + 1), q k * b k * c k =
      ∑ k ∈ Finset.range (n + 1), a k * q k * b k * c k := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [← mul_assoc, ← mul_assoc, sum_mul_orthogonal_idempotent o z]

structure Or (p F : A) : Prop where
  graded_generator_bound : p * F = 0
  twisted_mul_iterate : F * p = 0
  pp : p * p = p
  assemble_coefficient_data : F * F = F

theorem ske_100 {q : ℕ → A} (o : ∀ j k, q j * q k = if j = k then q k else 0) (k : ℕ) : Or (q k) (∑ j ∈ Finset.range k, q j) := by
  have a : ∀ k, q k * ∑ j ∈ Finset.range k, q j = 0 := fun k => by
    rw [Finset.mul_sum]
    exact Finset.sum_eq_zero fun j h => by rw [o, if_neg (Finset.mem_range.1 h).ne']
  have b : ∀ k, (∑ j ∈ Finset.range k, q j) * q k = 0 := fun k => by
    rw [Finset.sum_mul]
    exact Finset.sum_eq_zero fun j h => by rw [o, if_neg (Finset.mem_range.1 h).ne]
  have c : ∀ k, q k * q k = q k := fun k => by rw [o, if_pos rfl]
  refine ⟨a k, b k, c k, ?_⟩
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, add_mul, mul_add, mul_add, ih, a, b, c, add_zero, zero_add]

structure BoundedCentralizerWitness (G P F : A) : Prop where
  GP : G * P = P
  SignedConeAction : P * G = G
  FG : F * G = F
  root_coordinate_subspace : G * F = G

theorem eval_sum_elim_eq_algebra_map_mul {p F r P G G₁ : A} (a : Or p F) (b : Or r P) (g : BoundedCentralizerWitness G P F) (g₁ : BoundedCentralizerWitness G₁ (P + r) (F + p)) :
    p * G₁ = p ∧ F * G₁ = F ∧ r * G₁ = (1 - P) * G₁ ∧ p * (1 - G) * r * G₁ * p = p ∧ r * G₁ * p * (1 - G) * r = r := by
  have h1 : p * G₁ = p := by
    have := congrArg (p * ·) g₁.FG
    simpa only [← mul_assoc, mul_add, a.graded_generator_bound, a.pp, zero_add] using this
  have h2 : F * G₁ = F := by linear_combination (norm := noncomm_ring) g₁.FG - h1
  have h3 : r * G₁ = (1 - P) * G₁ := by linear_combination (norm := noncomm_ring) g₁.SignedConeAction
  have h4 : G * G₁ = G := by rw [← g.root_coordinate_subspace, mul_assoc, h2]
  have h5 : G * p = 0 := by rw [← g.root_coordinate_subspace, mul_assoc, a.twisted_mul_iterate, mul_zero]
  have abv_100 : G₁ * r = r := by
    have := congrArg (· * r) g₁.GP
    simpa only [mul_assoc, add_mul, b.twisted_mul_iterate, b.pp, zero_add] using this
  have h7 : G₁ * P = P := by linear_combination (norm := noncomm_ring) g₁.GP - abv_100
  have h_loc_9582 : G₁ * G = G := by rw [← g.SignedConeAction, ← mul_assoc, h7]
  have h_loc_102 : r * G = 0 := by rw [← g.SignedConeAction, ← mul_assoc, b.graded_generator_bound, zero_mul]
  have shifted_commutator_sandwich_eq_zero : (1 - G) * r * G₁ = G₁ - G := by
    linear_combination (norm := noncomm_ring) (1 - G) * h3 + g.GP * G₁ - h4
  have mul_106 : G₁ * p * (1 - G) = G₁ - G := by
    linear_combination (norm := noncomm_ring) g₁.root_coordinate_subspace * (1 - G) + G₁ * g.FG - h_loc_9582
  refine ⟨h1, h2, h3, ?_, ?_⟩
  · linear_combination (norm := noncomm_ring) p * shifted_commutator_sandwich_eq_zero * p + h1 * p - p * h5 + a.pp
  · linear_combination (norm := noncomm_ring) r * mul_106 * r + r * abv_100 - h_loc_102 * r + b.pp
end NaturalScalarFamilyCondition

variable {B A : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] [CStarAlgebra A] {s : B} {i j : ℕ} {f g : B → A}

def compatible_derivation (s : B) (j : ℕ) (f : B → A) : Prop := f =O[𝓝 s] fun t => ‖t - s‖ ^ j

omit [NormedSpace ℂ B]
theorem compatible_derivation_const (c : A) : compatible_derivation s 0 fun _ => c := by
  simp only [compatible_derivation, pow_zero]
  exact isBigO_const_const _ one_ne_zero _
theorem compatible_derivation.mul (a : compatible_derivation s i f) (b : compatible_derivation s j g) : compatible_derivation s (i + j) fun t => f t * g t :=
  (IsBigO.mul a b).congr_right fun _ => (pow_add _ _ _).symm
theorem compatible_derivation.is_algebraic_of_mem_adjoin_1 (c : A) (b : compatible_derivation s j g) : compatible_derivation s j fun t => c * g t := by simpa only [zero_add] using (compatible_derivation_const c).mul b
theorem compatible_derivation.siegel_lattice_integrality (b : compatible_derivation s j g) (c : A) : compatible_derivation s j fun t => g t * c := b.mul (compatible_derivation_const c)
theorem compatible_derivation.add (a : compatible_derivation s j f) (b : compatible_derivation s j g) : compatible_derivation s j fun t => f t + g t := IsBigO.add a b
theorem compatible_derivation.fg_adjoin_and_is_transcendence_basis (a : compatible_derivation s j f) (b : compatible_derivation s j g) : compatible_derivation s j fun t => f t - g t := IsBigO.sub a b
theorem compatible_derivation.exi_106 (a : compatible_derivation s j f) : compatible_derivation s j fun t => -f t := IsBigO.neg_left a
theorem compatible_derivation.star (a : compatible_derivation s j f) : compatible_derivation s j fun t => star (f t) :=
  ((IsBigO.norm_left a).congr_left fun t => (norm_star (f t)).symm).of_norm_left
theorem compatible_derivation.exists_prime_le_of_derivative_det_not_mem (a : compatible_derivation s (j + 1) f) : compatible_derivation s j f :=
  IsBigO.trans a ((isLittleO_norm_pow_norm_pow j.lt_succ_self).comp_tendsto (tendsto_sub_nhds_zero_iff.2 tendsto_id)).isBigO
theorem compatible_derivation.ev (a : compatible_derivation s j f) (h : ∀ᶠ t in 𝓝 s, g t = f t) : compatible_derivation s j g := IsBigO.congr' a (EventuallyEq.symm h) .rfl
theorem compatible_derivation.eq (a : compatible_derivation s j f) (h : ∀ t, g t = f t) : compatible_derivation s j g := a.ev (.of_forall h)
theorem compatible_derivation.pol_100 {S : Finset ℕ} {f : ℕ → B → A} (h : ∀ k ∈ S, compatible_derivation s j (f k)) : compatible_derivation s j fun t => ∑ k ∈ S, f k t :=
  (IsBigO.sum h).congr_left fun _ => by simp only [Finset.sum_apply]
theorem order_one_of_is_big_o (h : f =O[𝓝 s] fun t => t - s) : compatible_derivation s 1 f := h.norm_right.congr_right fun _ => (pow_one _).symm
theorem compatible_derivation.bound (a : compatible_derivation s j f) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t in 𝓝 s, ‖f t‖ ≤ C * ‖t - s‖ ^ j := by
  obtain ⟨c, c0, h⟩ := IsBigO.exists_nonneg a
  exact ⟨c, c0, h.bound.mono fun t h => by rwa [norm_pow, norm_norm] at h⟩

theorem exists_hermitian_quadratic_potential (σ : A) (a : compatible_derivation s 2 fun t => f t - g t) (b : compatible_derivation s 1 g) :
    compatible_derivation s 3 fun t => σ * star (f t) * σ * f t - σ * star (g t) * σ * g t :=
  have c : compatible_derivation s 1 f := (a.exists_prime_le_of_derivative_det_not_mem.add b).eq fun _ => (sub_add_cancel _ _).symm
  ((((a.star.is_algebraic_of_mem_adjoin_1 σ).siegel_lattice_integrality σ).mul c).add (((b.star.is_algebraic_of_mem_adjoin_1 σ).siegel_lattice_integrality σ).mul a)).eq fun t => by rw [star_sub]; noncomm_ring

theorem term {p F σ : A} {τ G P : B → A} (o : Or p F) (sp : star p = p) (sF : star F = F) (is_semisimple_ad_of_commuting : σ * σ = 1) (cp : σ * p = p * σ)
    (cF : σ * F = F * σ) (c1 : ∀ t, σ * τ t = -(τ t * σ)) (c2 : ∀ t, σ * star (τ t) = -(star (τ t) * σ))
    (curve_point_vanishing_of_fiber_hypotheses : ∀ t, F * star (τ t) * p = star (τ t) * p)
    (e : ∀ᶠ t in 𝓝 s, p * g t = p ∧ F * g t = 0 ∧ G t * P t = P t ∧ P t * G t = G t ∧ P t * P t = P t ∧ star (P t) * σ = σ * P t)
    (h_loc_18393 : compatible_derivation s 1 τ) (mem_of_compatible_ring_lift : compatible_derivation s 2 fun t => g t - p - τ t * p) (h_mem_741 : compatible_derivation s 2 fun t => G t - F - (1 - F) * τ t * F)
    (h_loc_7324 : compatible_derivation s 1 fun t => P t - F) :
    compatible_derivation s 3 fun t => σ * star (g t) * σ * (1 - P t) * g t - (p + p * τ t * star (τ t) * p - p * star (τ t) * τ t * p) := by
  have extend_integer_vector : compatible_derivation s 1 fun t => g t - p := (mem_of_compatible_ring_lift.exists_prime_le_of_derivative_det_not_mem.add (h_loc_18393.siegel_lattice_integrality p)).eq fun _ => (sub_add_cancel _ _).symm
  have h_loc_16357 : compatible_derivation s 1 fun t => G t - F := (h_mem_741.exists_prime_le_of_derivative_det_not_mem.add ((h_loc_18393.is_algebraic_of_mem_adjoin_1 (1 - F)).siegel_lattice_integrality F)).eq fun _ => (sub_add_cancel _ _).symm
  have zero_dependent_over_transport : compatible_derivation s 0 g := (extend_integer_vector.exists_prime_le_of_derivative_det_not_mem.add (compatible_derivation_const p)).eq fun _ => (sub_add_cancel _ _).symm
  have h_loc_20377 : compatible_derivation s 1 fun t => P t * g t := (h_loc_7324.mul zero_dependent_over_transport).ev (e.mono fun t h => by rw [sub_mul, h.2.1, sub_zero])
  have eventually_eq_of_equal_invariants : σ * F * σ = F := by rw [cF, mul_assoc, is_semisimple_ad_of_commuting, mul_one]
  have derivation_coordinate_eq_sum : σ * p * σ = p := by rw [cp, mul_assoc, is_semisimple_ad_of_commuting, mul_one]
  have h_loc_14411 := (h_loc_16357.star.is_algebraic_of_mem_adjoin_1 σ).siegel_lattice_integrality σ
  have h_loc_12936 : compatible_derivation s 2 fun t => P t * g t - -(star (τ t) * p) :=
    ((((((h_mem_741.star.is_algebraic_of_mem_adjoin_1 σ).siegel_lattice_integrality σ).siegel_lattice_integrality p).add (h_loc_14411.mul extend_integer_vector)).fg_adjoin_and_is_transcendence_basis (h_loc_14411.mul h_loc_20377)).add (h_loc_16357.mul h_loc_20377)).ev (e.mono fun t h => by
      obtain ⟨-, h2, h3, h4, -, abv_100⟩ := h
      have ist_101 : σ * (F * (star (τ t) * (1 - F))) * σ * p = -(star (τ t) * p) := by
        linear_combination (norm := noncomm_ring) σ * F * star (τ t) * (1 - F) * cp - σ * F * star (τ t) * o.twisted_mul_iterate * σ
          + σ * curve_point_vanishing_of_fiber_hypotheses t * σ + c2 t * p * σ - star (τ t) * derivation_coordinate_eq_sum
      have ite_101 : star (G t) * σ * g t = star (G t) * σ * (P t * g t) := by
        rw [← mul_assoc, mul_assoc (star (G t)) σ (P t), ← abv_100, ← mul_assoc, ← star_mul, h4]
      have ite_102 : σ * F * σ * g t = 0 := by rw [eventually_eq_of_equal_invariants, h2]
      have fou_104 : σ * F * σ * (P t * g t) = F * (P t * g t) := by rw [eventually_eq_of_equal_invariants]
      have iterate_five_apply : G t * (P t * g t) = P t * g t := by rw [← mul_assoc, h3]
      simp only [star_sub, star_mul, star_one, sF]
      linear_combination (norm := noncomm_ring) ist_101 - σ * ite_101 + ite_102 - fou_104 - iterate_five_apply)
  refine ((exists_hermitian_quadratic_potential σ mem_of_compatible_ring_lift (h_loc_18393.siegel_lattice_integrality p)).fg_adjoin_and_is_transcendence_basis (exists_hermitian_quadratic_potential σ h_loc_12936 (h_loc_18393.star.siegel_lattice_integrality p).exi_106)).ev (e.mono fun t h => ?_)
  obtain ⟨h1, -, -, -, h5, abv_100⟩ := h
  have h_loc_21736 : star (g t) * p = p := by simpa only [star_mul, sp] using congrArg star h1
  have shifted_commutator_sandwich_eq_zero : σ * p * σ * g t = p := by rw [derivation_coordinate_eq_sum, h1]
  have mul_106 : σ * star (g t) * σ * p = p := by
    linear_combination (norm := noncomm_ring) σ * star (g t) * cp + σ * h_loc_21736 * σ + derivation_coordinate_eq_sum
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : σ * p * σ * p = p := by rw [derivation_coordinate_eq_sum, o.pp]
  have deriv_eq_sub_base_value : σ * p * star (τ t) * σ = -(p * star (τ t)) := by
    linear_combination (norm := noncomm_ring) σ * p * c2 t - derivation_coordinate_eq_sum * star (τ t)
  have tensor_valuation_bound : σ * p * τ t * σ = -(p * τ t) := by linear_combination (norm := noncomm_ring) σ * p * c1 t - derivation_coordinate_eq_sum * τ t
  have coordinate_ratio_bound : star (P t) * σ * P t = σ * P t := by rw [abv_100, mul_assoc, h5]
  simp only [star_sub, star_mul, star_neg, star_star, sp]
  linear_combination (norm := noncomm_ring) shifted_commutator_sandwich_eq_zero + mul_106 - ad_mul_vec_eq_inclusion_mul_ad_mul_projection + deriv_eq_sub_base_value * τ t * p + σ * star (g t) * coordinate_ratio_bound * g t - tensor_valuation_bound * star (τ t) * p

theorem exi_104 {E H K : B → A} (h_loc_19584 : compatible_derivation s 2 E) (h_arg_11682 : compatible_derivation s 3 fun t => H t - (1 + E t)) (e : ∀ᶠ t in 𝓝 s, K t * H t = 1) :
    compatible_derivation s 3 fun t => K t - (1 - E t) := by
  have def_101 : compatible_derivation s 1 fun t => 1 - H t := (h_arg_11682.exists_prime_le_of_derivative_det_not_mem.add h_loc_19584).exists_prime_le_of_derivative_det_not_mem.exi_106.eq fun t => by noncomm_ring
  have z : Tendsto (fun t : B => ‖t - s‖ ^ 1) (𝓝 s) (𝓝 0) := by
    simpa only [pow_one] using tendsto_norm_sub_self s
  have l := (tendsto_zero_iff_norm_tendsto_zero.1 (IsBigO.trans_tendsto def_101 z)).eventually_le_const (show (0 : ℝ) < 1 / 2 by norm_num)
  have log_scale_bound : compatible_derivation s 0 K := IsBigO.of_bound (2 * ‖(1 : A)‖) ((e.and l).mono fun t h => by
    have a : K t = K t * (1 - H t) + 1 := by linear_combination (norm := noncomm_ring) h.1
    have b := (norm_add_le (K t * (1 - H t)) 1).trans (add_le_add_left ((norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_left h.2 (norm_nonneg _))) _)
    rw [← a] at b
    rw [pow_zero, norm_one (α := ℝ), mul_one]
    linarith)
  have matrix_criterion_of_valuation_reduction : compatible_derivation s (0 + 3) _ := log_scale_bound.mul ((h_loc_19584.mul h_loc_19584).exists_prime_le_of_derivative_det_not_mem.fg_adjoin_and_is_transcendence_basis (h_arg_11682.mul ((compatible_derivation_const 1).fg_adjoin_and_is_transcendence_basis h_loc_19584.exists_prime_le_of_derivative_det_not_mem.exists_prime_le_of_derivative_det_not_mem)))
  exact matrix_criterion_of_valuation_reduction.ev (e.mono fun t h => by linear_combination (norm := noncomm_ring) h * (1 - E t))

variable [NormedSpace ℂ B]
theorem compatible_derivation_linear_shift [FiniteDimensional ℂ B] (θ : B →ₗ[ℂ] A) : compatible_derivation s 1 fun t => θ (t - s) :=
  order_one_of_is_big_o ((LinearMap.toContinuousLinearMap θ).isBigO_sub _ s)
theorem second_order_taylor_remainder (d : ∀ᶠ t in 𝓝 s, DifferentiableAt ℂ f t) (d' : DifferentiableAt ℂ (fderiv ℂ f) s) :
    compatible_derivation s 2 fun t => f t - f s - fderiv ℂ f s (t - s) := by
  obtain ⟨c, c0, h⟩ := d'.isBigO_sub.exists_nonneg
  obtain ⟨r, tendsto_inv_pow_at_top_zero, hr⟩ := Metric.eventually_nhds_iff_ball.1 (d.and h.bound)
  refine IsBigO.of_bound c (mem_of_superset (ball_mem_nhds s tendsto_inv_pow_at_top_zero) fun t ht => ?_)
  have sub : closedBall s ‖t - s‖ ⊆ ball s r := closedBall_subset_ball (mem_ball_iff_norm.1 ht)
  have := (convex_closedBall s ‖t - s‖).norm_image_sub_le_of_norm_fderiv_le' (𝕜 := ℂ) (f := f) (φ := fderiv ℂ f s)
    (C := c * ‖t - s‖) (fun x hx => (hr x (sub hx)).1)
    (fun x hx => (hr x (sub hx)).2.trans (mul_le_mul_of_nonneg_left (mem_closedBall_iff_norm.1 hx) c0))
    (mem_closedBall_self (norm_nonneg _)) (mem_closedBall_iff_norm.2 le_rfl)
  rwa [Set.mem_setOf_eq, norm_pow, norm_norm, pow_two, ← mul_assoc]

end ProjectiveVarieties_1.centralizes_rational_vector.differential_independence_3
