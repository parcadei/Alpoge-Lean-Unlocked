import P.LieFactorIsomorphism_M84930
import P.WeightedSumOnCountFibre_M55796
import P.ExistsIntegralAdjointSeparator_M22991
import P.LeExpandedBoundOfLevelLe_M09462

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace PolynomialMethods.PolynomialPresentation.PolynomialIndicators
open finite_scale_index K PolynomialSpan_4
open MvPolynomial hiding funext
variable {r m n b : ℕ}

theorem is_term_conditional_prod {𝒯 : Finset (Finset (Fin r))} {Y : Set (Fin r → ℂ)} {Φ : MvPolynomial (Fin r ⊕ Option (Fin m)) ℂ} (B : ContainsSpecialLinear_1 b)
    (l : r + m + n ≤ b) (d : bounded_automorphy_condition b (· ∈ Y)) (p : ZeroFreePolydisc b Φ) :
    bounded_automorphy_condition (A 1 b) fun z : (Fin m → ℂ) × ({p : Fin r // {p} ∈ 𝒯} × (Fin r ⊕ Fin n) → ℂ) => ∃ (c c' : ℂ) (x : Fin r → ℂ), c ≠ 0 ∧ c' ≠ 0 ∧
      x ∈ Y ∧ (∀ w : Fin r ⊕ Option (Fin m) → ℂ, (∀ i, w (.inl i) = x i) → w (.inr none) = ∑ a, w (.inr (some a)) * (c * z.1 a) →
        eval w Φ = 0) ∧ ∀ q i, z.2 (q, .inl i) = c' * (x q.1 * x i) := by
  have : ScaleDominates (det_102 B) r 0 := ⟨show r ≤ b by omega⟩
  have : ScaleDominates (det_102 B) m 0 := ⟨show m ≤ b by omega⟩
  have : ScaleDominates (det_102 B) n 0 := ⟨show n ≤ b by omega⟩
  have := (HasBoundedRelationComplexity.reindex_bounded_family (s := det_102 B) d).comp
  have := PadicComplexValuation.flat_step_of_bounded_projectors (s := det_102 B) p
  exact bounded_relation_estimate B
theorem coeff_eq_zero_of_independent_powers (lv : finite_scale_index.F.CanonicalHeights_1) (de : coordinate_ratio_analyticity_and_matrix_ode) : analytic_descent_condition_2 := by
  rintro D M k r θ 𝒯 - - bs wt j N m u Γ o Φ b B l d zero_free_polydisc_iff_ring_bifiltration ⟨-, -, -, -, tr⟩ ⟨normalized_coordinate_ratio, -⟩
  have lw : ∀ γ ∈ D.norm_kronecker_eq_mul M, ∀ y ∈ D.X, θ (arithmeticAction_1 γ y) = D.automorphy_factor_pow_ne_zero_and_continuous (analytic_on_complex_ball.local_parameter D γ) y ^ k • θ y := fun γ g y v => funext fun i => by
    have := ((wt.2 1 (θ · i)).2 ⟨X i, isHomogeneous_X _ _, fun _ _ => by simp⟩).2 γ g y v
    rw [Nat.mul_one] at this
    exact this
  have definable_coordinate_bounds : ∀ y ∈ D.X, ∀ s : ℂ, s ≠ 0 → ∀ v, (∀ t, PolynomialSpan_4.ev Φ (s • θ y) (t ⬝ᵥ v) t = 0) ↔ ∃ q, v = s ^ j • u y q :=
    fun y v s s0 => (de _ _ N Φ _ _ (normalized_coordinate_ratio y v s s0)).1
  refine P.expression_bound_condition_mono (?_ : bounded_automorphy_condition (A 1 b) _) ((coordinate_row_pairing B).up (i := 1) (j := 9))
  rintro _ _ _ ⟨v, z⟩ e ⟨y, hy, s, s', s0, s1, rfl⟩
  obtain ⟨c, c', _, c0, c1, ⟨y, hy, t, t0, rfl⟩, h, h'⟩ := is_term_conditional_prod (n := 0) B (by omega) d zero_free_polydisc_iff_ring_bifiltration _ _ _ _ e
    ⟨s⁻¹, s', _, inv_ne_zero s0, s1, ⟨y, hy, 1, one_ne_zero, rfl⟩, fun w a a' => by
      refine .trans ?_ ((definable_coordinate_bounds y hy 1 one_ne_zero (s⁻¹ • s • u y o)).2 ⟨o, by rw [inv_smul_smul₀ s0, one_pow, one_smul]⟩
        fun a => w (.inr (some a)))
      refine congrArg (eval · Φ) (funext fun c => ?_)
      rcases c with i | _ | i
      exacts [a i, a', rfl], fun q i => by simp [mixed_monomial_coordinate]⟩
  obtain ⟨q, hq⟩ := (definable_coordinate_bounds y hy t t0 (c • v)).1 fun x => h (Sum.elim (t • θ y) fun o => o.elim (x ⬝ᵥ (c • v)) x) (fun _ => rfl) rfl
  obtain ⟨γ, g, f⟩ := tr q
  have mm := analytic_on_complex_ball.P.matrix_action_mem_of_maps_le (((lv D M).1 γ).1 g).1 hy
  have w : D.automorphy_factor_pow_ne_zero_and_continuous (analytic_on_complex_ball.local_parameter D γ) y ^ k ≠ 0 := fun z => bs.model.ne _ mm (by rw [lw γ g y hy, z, zero_smul])
  refine ⟨arithmeticAction_1 γ y, mm, _, _, mul_ne_zero (mul_ne_zero (inv_ne_zero c0) (pow_ne_zero j t0)) (inv_ne_zero (pow_ne_zero j w)),
    mul_ne_zero (inv_ne_zero (mul_ne_zero w w)) (mul_ne_zero c1 (mul_ne_zero t0 t0)), Prod.ext ?_ (funext fun ⟨p, i⟩ => ?_)⟩
  · show v = (_ : ℂ) • u (arithmeticAction_1 γ y) o
    rw [f y hy, pow_mul, smul_smul, inv_mul_cancel_right₀ (pow_ne_zero j w), mul_smul]
    exact (eq_inv_smul_iff₀ c0).2 hq
  rcases i with i | i
  · refine (h' p i).trans ?_
    show c' * (t * θ y p * (t * θ y i)) = _ * (θ (arithmeticAction_1 γ y) p ^ 1 * θ (arithmeticAction_1 γ y) i)
    rw [lw γ g y hy, mul_assoc (_ : ℂ)⁻¹, eq_inv_mul_iff_mul_eq₀ (mul_ne_zero w w)]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  exact i.elim0

theorem valuation_bound_mapped_linear_sum {κ ι : Type} [Fintype κ] [Fintype ι] {Y : Set ((κ → ℂ) × (ι → ℂ))} {a : Fin r × Fin r → MvPolynomial κ ℂ} (B : ContainsSpecialLinear_1 b)
    (l : Fintype.card κ + Fintype.card ι + r + n ≤ b) (d : bounded_automorphy_condition b (· ∈ Y)) (p : ∀ m, ZeroFreePolydisc b (a m)) :
    bounded_automorphy_condition (A 1 b) fun z : (Fin r → ℂ) × (ι → ℂ) => ∃ (c : ℂ) (v : κ → ℂ), c ≠ 0 ∧ (v, z.2) ∈ Y ∧
      ∀ m, eval v (a m) = c * (z.1 m.1 * z.1 m.2 ^ n) := by
  classical
  have : ScaleDominates (det_102 B) (Fintype.card κ) 0 := ⟨by change _ ≤ b; omega⟩
  have : ScaleDominates (det_102 B) (Fintype.card ι) 0 := ⟨by change _ ≤ b; omega⟩
  have : ScaleDominates (det_102 B) r 0 := ⟨show r ≤ b by omega⟩
  have : ScaleDominates (det_102 B) n 0 := ⟨show n ≤ b by omega⟩
  have := (HasBoundedRelationComplexity.reindex_bounded_family (s := det_102 B) d).comp
  have := fun m => PadicComplexValuation.flat_step_of_bounded_projectors (s := det_102 B) (p m)
  exact bounded_relation_estimate B
theorem adjoint_square_mul_eq_neg : bounded_automorphy_transfer_1 := fun D κ ι _ _ r η θ' Θ k l a Z b c B n p d => by
  refine P.expression_bound_condition_mono (?_ : bounded_automorphy_condition (A 1 b) _) ((coordinate_row_pairing B).up (i := 1) (j := 9))
  rintro _ _ _ ⟨x, z⟩ e ⟨y, hy, s, s', s0, s1, rfl⟩
  obtain ⟨t, t0, ht⟩ := c.par y hy
  have s2 := pow_ne_zero (l + 1) s0
  obtain ⟨f, v, pair_eq_code_of_equality, ⟨y, hy, s, s', s0, s1, q⟩, h⟩ := valuation_bound_mapped_linear_sum (Y := {w | joint_value_condition D.X η Z w}) B n d p _ _ _ _ e
    ⟨_, η y, mul_ne_zero (inv_ne_zero s2) t0, ⟨y, hy, 1, s', one_ne_zero, s1, Prod.ext (one_smul _ _).symm rfl⟩, fun m => (congrFun ht m).trans (by
      show t * (Θ y m.1 * Θ y m.2 ^ l) = _ * (s * Θ y m.1 * (s * Θ y m.2) ^ l)
      rw [mul_assoc (_ : ℂ)⁻¹, eq_inv_mul_iff_mul_eq₀ s2]
      ring)⟩
  obtain ⟨rfl, rfl⟩ : v = s • η y ∧ z = s' • Z y := Prod.ext_iff.1 q
  obtain ⟨t, t0, ht⟩ := c.par y hy
  have k' : ∀ i j, s ^ k * (t * (Θ y i * Θ y j ^ l)) = f * (x i * x j ^ l) := fun i j => by
    have := h (i, j)
    rw [is_admissible_matrix.homogeneous_ideal_vanishes_smul (c.hom.2 _)] at this
    exact (congrArg (s ^ k * ·) (congrFun ht (i, j))).symm.trans this
  obtain ⟨j, eventually_eq_of_equal_invariants⟩ : ∃ j, Θ y j ≠ 0 := Function.ne_iff.1 (c.inv y hy).1
  have derivation_coordinate_eq_sum := pow_ne_zero l eventually_eq_of_equal_invariants
  have x0 := mul_ne_zero pair_eq_code_of_equality (right_ne_zero_of_mul (right_ne_zero_of_mul
    ((k' j j).symm.trans_ne (mul_ne_zero (pow_ne_zero k s0) (mul_ne_zero t0 (mul_ne_zero eventually_eq_of_equal_invariants derivation_coordinate_eq_sum))))))
  refine ⟨y, hy, _, s', mul_ne_zero (inv_ne_zero x0) (mul_ne_zero (mul_ne_zero (pow_ne_zero k s0) t0) derivation_coordinate_eq_sum), s1,
    Prod.ext (funext fun i => ?_) rfl⟩
  show x i = _ * Θ y i
  rw [mul_assoc (_ : ℂ)⁻¹, eq_inv_mul_iff_mul_eq₀ x0]
  linear_combination -k' i j

theorem sum_mul_vec_smul (fl : K.power_series_valuation_hypothesis) (arithmetic_valuation_condition_holds : K.arithmetic_valuation_condition) : is_regular_within_at := fun b B => by
  obtain ⟨-, -, ξ, a1, -, a2, a3, -⟩ := fl _ {z | is_dependent_over_set ((coordinate_row_pairing B).arithmetic_function_family_of_intertwining 3) z} ((coordinate_row_pairing B).definable_vector_combination 3) fun _ h => h
  have block_diagonal_adjoint := AckermannBounds_1.le_expanded_bound_of_level_le 9 b
  refine ⟨ξ, fun z h => a2.ge (IntermediateField.subset_adjoin _ _ (AckermannBounds_1.is_dependent_over_set_mono_1 h (AckermannBounds_1.le_expanded_bound_of_level_le 3 b))), fun n L J r θ Γ ζ h => ?_⟩
  obtain ⟨f, p0, p1, p2⟩ := h.alg
  obtain ⟨𝓔, 𝓧, e1, e2⟩ := h.eqn
  have weighted_product_pos_and_bound := fun G : MvPolynomial (Fin r) ℂ => PadicComplexRealization.weighted_product_pos_and_bound (c := (coordinate_row_pairing B).arithmetic_function_family_of_intertwining 4) (G := G) arithmetic_valuation_condition_holds a3 (o097893 (coordinate_row_pairing B) _ 9) (o097893 (coordinate_row_pairing B) _ 9)
  have : ∀ f : MvPolynomial (Option (Fin r)) ℤ, PolynomialExpressionBound b f → ∃ H : MvPolynomial (Option (Fin r)) ℤ, PolynomialExpressionBound (A 9 b) H ∧
      ∀ x, aeval (fun o => o.elim ξ x) H = 0 ↔ aeval (fun o => o.elim ζ x) f = 0 := fun f u =>
    let ⟨G, bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := Q.H.exists_zero_free_specialization B h.card (IntegralExtensionTheory.PolynomialEvaluation_10.dependent_of_bounded_polynomial_root B p0 p1 p2) u
    (weighted_product_pos_and_bound G bracket_quadratic_form_le).imp fun _ v => ⟨v.1, fun x => (v.2 x).trans (by rw [definable_formula_exists_arrays])⟩
  choose! H h1 h2 using this
  refine ⟨h.card.trans block_diagonal_adjoint, h.form.imp fun _ u => ⟨u.1, u.2.1.trans block_diagonal_adjoint, u.2.2⟩, h.ne, h.sep,
    PadicComplexRealization.frame_root_cubic_eq_zero (AckermannBounds_1.is_dependent_over_set_mono_1 a1 ((coordinate_row_pairing B).up (i := 4) (j := 9))), H '' 𝓔, H '' 𝓧, ?_, e2.trans (Set.ext fun x => ?_)⟩
  · rintro _ (⟨f, u, rfl⟩ | ⟨f, u, rfl⟩)
    exacts [h1 f (e1 f (Or.inl u)), h1 f (e1 f (Or.inr u))]
  simp only [Set.mem_setOf_eq, Set.forall_mem_image, Set.exists_mem_image]
  exact and_congr (forall₂_congr fun f u => (h2 f (e1 f (Or.inl u)) x).symm)
    (exists_congr fun f => and_congr_right fun u => (h2 f (e1 f (Or.inr u)) x).not.symm)

end PolynomialMethods.PolynomialPresentation.PolynomialIndicators
