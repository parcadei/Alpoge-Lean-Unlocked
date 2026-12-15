import P.IntegralFieldRealization_M64320
import P.CoordinateExtensionality_M29533
import P.ExistsBranchedFibersAndPullback_M45754
import P.LocalCongruenceOfIntertwining_M77392

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.PolynomialSpan_4.PolynomialFamilyEvaluation
open finite_scale_index K
open MvPolynomial hiding funext
open IntegralExtensionTheory (PeriodGrowthBounds)

section
variable {κ μ : Type} {𝒯 : Finset (Finset κ)} {j : ℕ} (s : ℂ) (x : κ → ℂ) (v : μ → ℂ) (p : {p : κ // {p} ∈ 𝒯})
theorem bounded_complexity_polynomial_locus : mixed_monomial_coordinate 𝒯 j (s • x) (s ^ j • v) = s ^ (j + 1) • mixed_monomial_coordinate 𝒯 j x v := by
  funext ⟨p, c⟩
  rcases c with i | i <;> simp only [mixed_monomial_coordinate, Sum.elim_inl, Sum.elim_inr, Pi.smul_apply, smul_eq_mul] <;> ring
theorem smul_mixed_monomial_inl : (fun i => (s • mixed_monomial_coordinate 𝒯 j x v) (p, .inl i)) = (s * x p ^ j) • x := funext fun _ => (mul_assoc _ _ _).symm
theorem mixed_monomial_reconstruction : (fun a => (s • mixed_monomial_coordinate 𝒯 (j + 1) x v) (p, .inr a) * (s • mixed_monomial_coordinate 𝒯 (j + 1) x v) (p, .inl p.1) ^ j) =
    (s * x p ^ (j + 1)) ^ (j + 1) • v := funext fun a => by
  simp only [mixed_monomial_coordinate, Sum.elim_inl, Sum.elim_inr, Pi.smul_apply, smul_eq_mul]
  ring
end
theorem is_algebraic_of_mem_adjoin_1 {B ι : Type} {Y : Set B} {Z : B → ι → ℂ} {z : ι → ℂ}
    (h : ∀ i (P : MvPolynomial ι ℂ), P.IsHomogeneous i → (∀ y ∈ Y, eval (Z y) P = 0) → eval z P = 0) (G : MvPolynomial ι ℂ)
    (g : ∀ y ∈ Y, ∀ s : ℂ, s ≠ 0 → eval (s • Z y) G = 0) : eval z G = 0 := by
  simpa only [one_smul] using (PadicComplexRealization.exists_branched_fibers_and_pullback G z).2
    (fun n l => h n _ (homogeneousComponent_isHomogeneous n G) fun y u => (PadicComplexRealization.exists_branched_fibers_and_pullback G _).1 (g y u) n l) 1 one_ne_zero

section
variable {r m b : ℕ} (𝒯 : Finset (Finset (Fin r))) (j : ℕ) (Φ : MvPolynomial (Fin r ⊕ Option (Fin m)) ℂ) (Y : Set (Fin r → ℂ))
def WeightedUnitaryPair (z : {p : Fin r // {p} ∈ 𝒯} × (Fin r ⊕ Fin m) → ℂ) : Prop :=
  ∃ (c : ℂ) (x : Fin r → ℂ) (v : Fin m → ℂ), c ≠ 0 ∧ x ∈ Y ∧ (∀ t, ev Φ x (t ⬝ᵥ v) t = 0) ∧ z = c • mixed_monomial_coordinate 𝒯 j x v
variable {j Φ Y}
set_option synthInstance.maxSize 100000 in
set_option synthInstance.maxHeartbeats 400000 in
theorem projective_incidence_locus (B : ContainsSpecialLinear_1 b) (l : r + j + m ≤ b) (d : bounded_automorphy_condition b (· ∈ Y)) (p : ZeroFreePolydisc b Φ) :
    bounded_automorphy_condition (A 1 b) fun z : {p : Fin r // {p} ∈ 𝒯} × (Fin r ⊕ Fin m) → ℂ => ∃ (c : ℂ) (x : Fin r → ℂ) (v : Fin m → ℂ), c ≠ 0 ∧ x ∈ Y ∧
      (∀ w : Fin r ⊕ Option (Fin m) → ℂ, (∀ i, w (.inl i) = x i) → w (.inr none) = ∑ a, w (.inr (some a)) * v a → eval w Φ = 0) ∧
        ∀ q, (∀ i, z (q, .inl i) = c * (x q.1 ^ j * x i)) ∧ ∀ a, z (q, .inr a) = c * (x q.1 * v a) := by
  have : ScaleDominates (det_102 B) r 0 := ⟨show r ≤ b by omega⟩
  have : ScaleDominates (det_102 B) j 0 := ⟨show j ≤ b by omega⟩
  have : ScaleDominates (det_102 B) m 0 := ⟨show m ≤ b by omega⟩
  have := (HasBoundedRelationComplexity.reindex_bounded_family (s := det_102 B) d).comp
  have := PadicComplexValuation.flat_step_of_bounded_projectors (s := det_102 B) p
  exact bounded_relation_estimate B
theorem bounded_polynomial_projection (B : ContainsSpecialLinear_1 b) (l : r + j + m ≤ b) (d : bounded_automorphy_condition b (· ∈ Y)) (p : ZeroFreePolydisc b Φ) : bounded_automorphy_condition (A 1 b) (WeightedUnitaryPair 𝒯 j Φ Y) := by
  rintro _ _ _ z e ⟨c, x, v, c0, y, h, rfl⟩
  obtain ⟨c, x, v, c0, y, h, k⟩ := projective_incidence_locus 𝒯 B l d p _ _ _ _ e ⟨c, x, v, c0, y, fun w a a' => by
    refine .trans ?_ (h fun a => w (.inr (some a)))
    refine congrArg (eval · Φ) (funext fun c => ?_)
    rcases c with i | _ | i
    exacts [a i, a', rfl], fun _ => ⟨fun _ => rfl, fun _ => rfl⟩⟩
  refine ⟨c, x, v, c0, y, fun t => h (Sum.elim x fun o => o.elim (t ⬝ᵥ v) t) (fun _ => rfl) rfl, funext fun ⟨q, i⟩ => ?_⟩
  rcases i with i | i
  exacts [(k q).1 i, (k q).2 i]
variable {𝒯} in
theorem prime_degree_bounds_map_cast_int_matrix {D : IsHypersurfacePresentation} {n : ℕ} {θ : complex_coordinate_condition D.n ℝ → Fin r → ℂ} {u : complex_coordinate_condition D.n ℝ → Fin m → ℂ} (local_congruence_of_intertwining : SiegelGeometry.F.ProjectiveImageCriterion D.X θ 𝒯)
    (definable_coordinate_bounds : ∀ y ∈ D.X, ∀ s : ℂ, s ≠ 0 → ∀ t, ev Φ (s • θ y) (t ⬝ᵥ (s ^ (n + 1) • u y)) t = 0)
    {z : {p : Fin r // {p} ∈ 𝒯} × (Fin r ⊕ Fin m) → ℂ} (p : {p : Fin r // {p} ∈ 𝒯}) (z0 : z (p, .inl p.1) ≠ 0)
    (h : ∀ i (P : MvPolynomial _ ℂ), P.IsHomogeneous i → (∀ y ∈ D.X, eval (mixed_monomial_coordinate 𝒯 (n + 1) (θ y) (u y)) P = 0) → eval z P = 0) :
    WeightedUnitaryPair 𝒯 (n + 1) Φ (PeriodGrowthBounds D.X θ) z := by
  have map_zeta_ratio_inv_action := pow_ne_zero (n + 1) z0
  refine ⟨_, fun i => z (p, .inl i), fun a => z (p, .inr a) * z (p, .inl p.1) ^ n, inv_ne_zero map_zeta_ratio_inv_action, ?_, fun t => ?_, ?_⟩
  · refine local_congruence_of_intertwining.image _ (fun e => z0 (congrFun e p)) ⟨_, p.2, by simpa using z0⟩ fun i P hP v => ?_
    have := h i (rename (fun i : Fin r => (p, Sum.inl i)) P) hP.rename_isHomogeneous fun y hy => by
      rw [eval_rename, show mixed_monomial_coordinate 𝒯 (n + 1) (θ y) (u y) ∘ (fun i : Fin r => (p, Sum.inl i)) = θ y p ^ (n + 1) • θ y from rfl,
        is_admissible_matrix.homogeneous_ideal_vanishes_smul hP, v y hy, mul_zero]
    rw [eval_rename] at this
    exact this
  · obtain ⟨G, hG⟩ : ∃ G : MvPolynomial ({p : Fin r // {p} ∈ 𝒯} × (Fin r ⊕ Fin m)) ℂ, ∀ w, eval w G = w (p, .inl p.1) *
        ev Φ (fun i => w (p, .inl i)) (t ⬝ᵥ fun a => w (p, .inr a) * w (p, .inl p.1) ^ n) t :=
      ⟨X (p, .inl p.1) * bind₁ (Sum.elim (fun i => X (p, .inl i)) fun o => o.elim
        (∑ a, MvPolynomial.C (t a) * (X (p, .inr a) * X (p, .inl p.1) ^ n)) fun a => MvPolynomial.C (t a)) Φ, fun w => by
          rw [map_mul, eval_X, is_admissible_matrix.eval_bind_2]
          refine congrArg _ (congrArg (eval · Φ) (funext fun c => ?_))
          rcases c with i | _ | a <;> simp [dotProduct]⟩
    refine (mul_eq_zero.1 ((hG z).symm.trans (is_algebraic_of_mem_adjoin_1 h G fun y v s s0 => (hG _).trans ?_))).resolve_left z0
    by_cases n0 : θ y p = 0
    · exact mul_eq_zero_of_left (by simp [mixed_monomial_coordinate, n0]) _
    rw [smul_mixed_monomial_inl, mixed_monomial_reconstruction]
    exact mul_eq_zero_of_right _ (definable_coordinate_bounds y v _ (mul_ne_zero s0 (pow_ne_zero _ n0)) t)
  rw [eq_inv_smul_iff₀ map_zeta_ratio_inv_action]
  funext ⟨q, c⟩
  have := is_algebraic_of_mem_adjoin_1 h (X (p, .inl p.1) ^ (n + 1) * X (q, c) - c.elim (fun i => X (p, .inl q.1) ^ (n + 1) * X (p, .inl i))
    fun a => X (p, .inl q.1) * (X (p, .inr a) * X (p, .inl p.1) ^ n)) fun y _ s _ => by
      rcases c with i | a <;>
        simp only [map_sub, map_mul, map_pow, eval_X, mixed_monomial_coordinate, Pi.smul_apply, smul_eq_mul, Sum.elim_inl, Sum.elim_inr] <;> ring
  rcases c with i | a <;> simp only [map_sub, map_mul, map_pow, eval_X, Sum.elim_inl, Sum.elim_inr] at this <;>
    exact sub_eq_zero.1 this
end

theorem weierstrass_invariants_and_torsion_mem (lv : finite_scale_index.F.CanonicalHeights_1) (ch : RationalBoxApproximation.differential_continuity_condition_36) (nu : RationalBoxApproximation.finite_fiber_closure) (de : coordinate_ratio_analyticity_and_matrix_ode) : analytic_relation_polynomials := by
  rintro D M k r θ 𝒯 M0 - bs wt one j N m u Γ o Φ b eventually_eq_of_equal_invariants B l d zero_free_polydisc_iff_ring_bifiltration ⟨⟨lattice_span_locus_mono, valuation_bound_polynomial_eval⟩, inj, le, st, tr⟩ ⟨normalized_coordinate_ratio, E, hE⟩
  obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
  have lw : ∀ γ ∈ D.norm_kronecker_eq_mul M, ∀ y ∈ D.X, θ (arithmeticAction_1 γ y) = D.automorphy_factor_pow_ne_zero_and_continuous (analytic_on_complex_ball.local_parameter D γ) y ^ k • θ y := fun γ g y v => funext fun i => by
    have := ((wt.2 1 (θ · i)).2 ⟨X i, isHomogeneous_X _ _, fun _ _ => by simp⟩).2 γ g y v
    rw [Nat.mul_one] at this
    exact this
  have prime_ideal_matrix_lift : ∀ γ ∈ D.norm_kronecker_eq_mul M, ∀ q, orbit_approximation D (k * (n + 1)) u γ o q → ∀ y ∈ D.X, mixed_monomial_coordinate 𝒯 (n + 1) (θ (arithmeticAction_1 γ y)) (u (arithmeticAction_1 γ y) o) =
      (D.automorphy_factor_pow_ne_zero_and_continuous (analytic_on_complex_ball.local_parameter D γ) y ^ k) ^ (n + 1 + 1) • mixed_monomial_coordinate 𝒯 (n + 1) (θ y) (u y q) := fun γ g q h y v => by
    rw [lw γ g y v, h y v, pow_mul, bounded_complexity_polynomial_locus]
  have homogeneous_relation_matrix : ∀ y ∈ D.X, ∃ p : {p : Fin r // {p} ∈ 𝒯}, θ y p ≠ 0 := fun y v => by
    obtain ⟨T, a, z⟩ := bs.model.exists_bounded_eliminant_of_invariant_family y v
    obtain ⟨t, rfl⟩ := Finset.card_eq_one.1 (one T a)
    exact ⟨⟨t, a⟩, by simpa using z⟩
  have definable_coordinate_bounds : ∀ y ∈ D.X, ∀ s : ℂ, s ≠ 0 → ∀ v, (∀ t, ev Φ (s • θ y) (t ⬝ᵥ v) t = 0) ↔ ∃ q, v = s ^ (n + 1) • u y q :=
    fun y v s s0 => (de _ _ N Φ _ _ (normalized_coordinate_ratio y v s s0)).1
  have cn : ∀ z, z ∈ PeriodGrowthBounds D.X (fun y => mixed_monomial_coordinate 𝒯 (n + 1) (θ y) (u y o)) ↔ WeightedUnitaryPair 𝒯 (n + 1) Φ (PeriodGrowthBounds D.X θ) z := fun z => by
    constructor
    · rintro ⟨y, v, s, s0, rfl⟩
      exact ⟨s, _, _, s0, ⟨y, v, 1, one_ne_zero, rfl⟩, (definable_coordinate_bounds y v 1 one_ne_zero _).2 ⟨o, rfl⟩, by rw [one_pow, one_smul, one_smul]⟩
    rintro ⟨c, _, v, c0, ⟨y, hy, s, s0, rfl⟩, h, rfl⟩
    obtain ⟨q, rfl⟩ := (definable_coordinate_bounds y hy s s0 v).1 h
    obtain ⟨γ, g, e⟩ := tr q
    have w : (D.automorphy_factor_pow_ne_zero_and_continuous (analytic_on_complex_ball.local_parameter D γ) y ^ k) ^ (n + 1 + 1) ≠ 0 := pow_ne_zero _ fun z =>
      bs.model.ne _ (RationalBoxApproximation.matrix_action_mem_of_maps_le lv g hy) (by rw [lw γ g y hy, z, zero_smul])
    refine ⟨arithmeticAction_1 γ y, RationalBoxApproximation.matrix_action_mem_of_maps_le lv g hy, _, mul_ne_zero (mul_ne_zero c0 (pow_ne_zero (n + 1 + 1) s0)) (inv_ne_zero w), ?_⟩
    beta_reduce
    rw [prime_ideal_matrix_lift γ g q e y hy, bounded_complexity_polynomial_locus, smul_smul, smul_smul, inv_mul_cancel_right₀ w]
  have norm_sq_mul_pow_le_sum_of_squares : ∀ (p : {p : Fin r // {p} ∈ 𝒯}) (f : _ → ℂ) (E : ℝ), (∀ y ∈ D.X, ‖f y‖ ≤ ‖θ y p‖ * (E * ‖θ y‖ ^ (n + 1))) →
      analytic_on_complex_ball.has_normalized_inverse_data D (k * (n + 1 + 1)) f := fun p f E h => by
    have : ∀ i, analytic_on_complex_ball.has_normalized_inverse_data D (k * (n + 1 + 1)) fun y => θ y p * θ y i ^ (n + 1) := fun i =>
      RationalBoxApproximation.PadicComplexRealization.filtered_independent_frame lv ch nu M0 bs p.2 (RationalBoxApproximation.mv_polynomial_eval_mem bs.integral_of_derivation_valuation_bounds (X i ^ (n + 1))).2
        (fun γ g y v => by simp only [lw γ g y v, Pi.smul_apply, smul_eq_mul]; ring) fun y => by simp
    choose c hc using fun i => RationalBoxApproximation.derivative_bounds_iff_list.1 (this i)
    refine RationalBoxApproximation.derivative_bounds_iff_list.2 ⟨|E| * ∑ i, |c i|, fun y v => ?_⟩
    have : Nonempty (Fin r) := ⟨p⟩
    obtain ⟨i, e⟩ := Finite.exists_max fun i => ‖θ y i‖
    refine (mul_le_mul_of_nonneg_right ((h y v).trans (mul_le_mul_of_nonneg_left (mul_le_mul (le_abs_self E) (pow_le_pow_left₀ (norm_nonneg _)
      ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 e) _) (by positivity) (abs_nonneg E)) (norm_nonneg _))) (by positivity)).trans
      (le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left ((hc i y v).trans ((le_abs_self _).trans
        (Finset.single_le_sum (f := fun i => |c i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)))) (abs_nonneg E)))
    rw [norm_mul, norm_pow]
    ring
  have exists_rational_intertwiner_of_weight_vanishing : ∀ i, (θ · i) ∈ RationalBoxApproximation.integral_of_derivation_valuation_bounds D := fun i => (bs.integral_of_derivation_valuation_bounds i).1
  have h_loc_8808 : ∀ a, (u · o a) ∈ RationalBoxApproximation.integral_of_derivation_valuation_bounds D := fun a => (lattice_span_locus_mono o a).1
  refine ⟨fun c => ⟨?_, fun γ g y v => ?_, ?_⟩, ?_, ⟨Set.range fun p : {p : Fin r // {p} ∈ 𝒯} => (p, .inl p.1),
    fun y v => (homogeneous_relation_matrix y v).elim fun p n0 => ⟨_, ⟨p, rfl⟩, mul_ne_zero (pow_ne_zero _ n0) n0⟩, ?_⟩,
    fun _ _ _ _ e h => (cn _).2 (bounded_polynomial_projection 𝒯 B l d zero_free_polydisc_iff_ring_bifiltration _ _ _ _ e ((cn _).1 h))⟩
  · obtain ⟨p, i | a⟩ := c
    exacts [(mul_mem (pow_mem (exists_rational_intertwiner_of_weight_vanishing p) (n + 1)) (exists_rational_intertwiner_of_weight_vanishing i) :), (mul_mem (exists_rational_intertwiner_of_weight_vanishing p) (h_loc_8808 a) :)]
  · rw [pow_mul]
    exact congrFun (prime_ideal_matrix_lift γ (le g) o ((st γ (le g)).1 g) y v) c
  · obtain ⟨p, i | a⟩ := c
    · refine norm_sq_mul_pow_le_sum_of_squares p _ 1 fun y v => show ‖θ y p ^ (n + 1) * θ y i‖ ≤ _ from ?_
      rw [norm_mul, norm_pow, pow_succ', mul_assoc, one_mul, pow_succ ‖θ y‖]
      gcongr <;> exact norm_le_pi_norm _ _
    exact norm_sq_mul_pow_le_sum_of_squares p _ E fun y v => (norm_mul (θ y p) (u y o a)).trans_le (mul_le_mul_of_nonneg_left
      (((norm_le_pi_norm _ a).trans (norm_le_pi_norm (u y) o)).trans (hE y v)) (norm_nonneg _))
  · rintro x hx y hy ⟨s, s0, e⟩
    obtain ⟨p, n0⟩ := homogeneous_relation_matrix x hx
    have n1 := pow_ne_zero (n + 1) n0
    have e1 : ∀ i, θ y p ^ (n + 1) * θ y i = s * (θ x p ^ (n + 1) * θ x i) := fun i => congrFun e (p, .inl i)
    have frame_residual := left_ne_zero_of_mul ((e1 p).trans_ne (mul_ne_zero s0 (mul_ne_zero n1 n0)))
    obtain ⟨β, g, rfl⟩ := (bs.sep x hx y hy).1 ⟨_, mul_ne_zero (inv_ne_zero frame_residual) (mul_ne_zero s0 n1), funext fun i => by
      rw [Pi.smul_apply, smul_eq_mul, mul_assoc, mul_assoc, ← e1, inv_mul_cancel_left₀ frame_residual]⟩
    obtain ⟨σ, hσ⟩ := valuation_bound_polynomial_eval β g
    have e2 := (prime_ideal_matrix_lift β g _ (hσ o) x hx).symm.trans e
    have spe_100 : (D.automorphy_factor_pow_ne_zero_and_continuous (analytic_on_complex_ball.local_parameter D β) x ^ k) ^ (n + 1 + 1) = s := mul_right_cancel₀ (mul_ne_zero n1 n0) (congrFun e2 (p, .inl p))
    rw [spe_100] at e2
    have finite_prime_condition_of_max_valuation_diff : σ o = o := inj x hx (funext fun a => mul_left_cancel₀ n0 (mul_left_cancel₀ s0 (congrFun e2 (p, .inr a))))
    have := hσ o
    rw [finite_prime_condition_of_max_valuation_diff] at this
    exact ⟨β, (st β g).2 this, rfl⟩
  rintro z ⟨_, ⟨p, rfl⟩, z0⟩ h
  exact (cn z).2 (prime_degree_bounds_map_cast_int_matrix (u := (u · o)) bs.model (fun y v s s0 => (definable_coordinate_bounds y v s s0 _).2 ⟨o, rfl⟩) p z0 h)

end PolynomialMethods.PolynomialSpan_4.PolynomialFamilyEvaluation
