import P.DistLeOfRareResidueError_M96084
import P.ExistsIntegralAdjointSeparator_M28303
import P.QuadraticGrowthIdealProperty_M01707
import P.PeriodBoundOfLinearRelations_M93852
import P.PrimrecPow_M75877

set_option autoImplicit false

noncomputable section
namespace SiegelGeometry.N
open SiegelGeometry.SchemeSetting_1 w_arith.AbelianHeights_1 Matrix Complex MvPolynomial

theorem closed_embedding_of_bounded_equations {ι : Type} {s : ℕ} {P : MvPolynomial ι ℤ} (h : RankOneRootRelations.Bounded_1 s P) : scalar_extension_condition_1.ClosedProjectiveEmbedding P s (2 ^ s) := by
  intro t ρ hρ ht
  have h2 : ((∑ a ∈ P.support, (P.coeff a).natAbs : ℕ) : ℝ) ≤ 2 ^ s := by exact_mod_cast h.2
  rw [aeval_def, eval₂_eq]
  refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right h2 (by positivity)))
  rw [Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun a ha => ?_
  rw [norm_mul, norm_prod]
  refine mul_le_mul (le_of_eq (by simp)) ?_ (by positivity) (by positivity)
  refine (Finset.prod_le_prod₀ (g := fun i => ρ ^ a i) (fun _ _ => norm_nonneg _) fun i _ => by
    rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (ht i) _).trans ?_
  rw [Finset.prod_pow_eq_pow_sum]
  exact pow_le_pow_right₀ hρ ((le_totalDegree ha).trans h.1)

theorem exists_projective_relation {ι : Type} [Fintype ι] {s n : ℕ} (hn : 0 < n) {P : MvPolynomial ι ℤ} (h0 : P ≠ 0)
    (hP : scalar_extension_condition_1.ClosedProjectiveEmbedding P s (2 ^ s)) (ω : ι → ℂ) (hω : ∀ o, ω o ^ n = 1) : ∃ R : MvPolynomial ι ℤ, R ≠ 0 ∧
      scalar_extension_condition_1.ClosedProjectiveEmbedding R (n * s) (2 ^ (n * s)) ∧ ∀ x : ι → ℂ, aeval (fun o => x o * ω o) P = 0 → aeval x R = 0 := by
  classical
  haveI : NeZero n := ⟨hn.ne'⟩
  have hζ := Complex.isPrimitiveRoot_exp n hn.ne'
  choose e _ he using fun o => hζ.eq_pow_of_pow_eq_one (hω o)
  let Q : Polynomial (MvPolynomial ι ℤ) := aeval (fun o => Polynomial.C (X o) * Polynomial.X ^ e o) P
  let R := Polynomial.resultant (Polynomial.X ^ n - Polynomial.C 1) Q n Q.natDegree
  have key : ∀ x : ι → ℂ, aeval x R =
      ((Polynomial.nthRoots n (1 : ℂ)).map fun w => aeval (fun o => x o * w ^ e o) P).prod := by
    intro x
    let v : MvPolynomial ι ℤ →+* ℂ := (aeval x : MvPolynomial ι ℤ →ₐ[ℤ] ℂ).toRingHom
    have h1 := Polynomial.resultant_eq_prod_eval (Polynomial.X ^ n - Polynomial.C (1 : ℂ)) (Q.map v) Q.natDegree
      Polynomial.natDegree_map_le (IsAlgClosed.splits _)
    rw [(Polynomial.monic_X_pow_sub_C _ hn.ne').leadingCoeff, one_pow, one_mul, Polynomial.natDegree_X_pow_sub_C] at h1
    have h2 : (Polynomial.X ^ n - Polynomial.C 1 : Polynomial (MvPolynomial ι ℤ)).map v =
        Polynomial.X ^ n - Polynomial.C 1 := by simp
    refine (Polynomial.resultant_map_map _ _ _ _ v).symm.trans ?_
    rw [h2, h1]
    refine congrArg Multiset.prod (Multiset.map_congr rfl fun w _ => ?_)
    have h3 : (Polynomial.eval₂RingHom v w).comp (aeval (fun o => Polynomial.C (X o) * Polynomial.X ^ e o) :
        MvPolynomial ι ℤ →ₐ[ℤ] Polynomial (MvPolynomial ι ℤ)).toRingHom =
        (aeval (fun o => x o * w ^ e o) : MvPolynomial ι ℤ →ₐ[ℤ] ℂ).toRingHom :=
      ringHom_ext' (RingHom.ext_int _ _) fun o => by simp [v]
    rw [Polynomial.eval_map]
    exact DFunLike.congr_fun h3 P
  have hw : ∀ w ∈ Polynomial.nthRoots n (1 : ℂ), ‖w‖ = 1 := fun w h =>
    norm_eq_one_of_pow_eq_one ((Polynomial.mem_nthRoots hn).1 h) hn.ne'
  have exi_115 : ∀ x : ι → ℂ, aeval x P = eval x (MvPolynomial.map (algebraMap ℤ ℂ) P) := fun x => by
    rw [eval_map, aeval_def]
  refine ⟨R, fun hR => ?_, fun t ρ hρ ht => ?_, fun x hx => ?_⟩
  · obtain ⟨y, hy⟩ : ∃ y : ι → ℂ, aeval y P ≠ 0 := by
      by_contra hc
      push Not at hc
      exact h0 (map_injective (algebraMap ℤ ℂ) (RingHom.injective_int _)
        (MvPolynomial.funext fun x => by rw [← exi_115, hc, map_zero, map_zero]))
    obtain ⟨x, hx⟩ := ValuedEmbeddingAgreement.exists_product_ne_zero (Finset.range n)
      (fun k (x : ι → ℂ) => aeval (fun o => x o * (exp (2 * Real.pi * I / n) ^ k) ^ e o) P)
      (fun k => by
        simp only [exi_115]
        have := (ValuedEmbeddingAgreement.differentiable_mv_polynomial_eval (MvPolynomial.map (algebraMap ℤ ℂ) P)).comp
          (f := fun (x : ι → ℂ) o => x o * (exp (2 * Real.pi * I / n) ^ k) ^ e o) (by fun_prop)
        exact this)
      fun k => ⟨fun o => y o / (exp (2 * Real.pi * I / n) ^ k) ^ e o, by
        simpa only [div_mul_cancel₀ _ (pow_ne_zero _ (pow_ne_zero _ (exp_ne_zero _)))] using hy⟩
    have := key x
    rw [hR, map_zero] at this
    obtain ⟨w, h1, h2⟩ := Multiset.mem_map.1 (Multiset.prod_eq_zero_iff.1 this.symm)
    obtain ⟨k, hk, rfl⟩ := hζ.eq_pow_of_pow_eq_one ((Polynomial.mem_nthRoots hn).1 h1)
    exact hx (Finset.prod_eq_zero (Finset.mem_range.2 hk) h2)
  · have h1 : ∀ S : Multiset ℂ, (∀ w ∈ S, ‖w‖ = 1) →
        ‖(S.map fun w => aeval (fun o => t o * w ^ e o) P).prod‖ ≤ (2 ^ s * ρ ^ s) ^ S.card := by
      intro S
      induction S using Multiset.induction_on with
      | empty => simp
      | cons w S ih =>
        intro h
        rw [Multiset.map_cons, Multiset.prod_cons, norm_mul, Multiset.card_cons, pow_succ']
        exact mul_le_mul (hP _ ρ hρ fun o => by
          rw [norm_mul, norm_pow, h w (Multiset.mem_cons_self _ _), one_pow, mul_one]; exact ht o)
          (ih fun u hu => h u (Multiset.mem_cons_of_mem hu)) (norm_nonneg _) (by positivity)
    rw [key, mul_comm n s, pow_mul, pow_mul, ← mul_pow]
    exact (h1 _ hw).trans (pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two) (one_le_pow₀ hρ))
      (Polynomial.card_nthRoots n 1))
  · rw [key]
    exact Multiset.prod_eq_zero (Multiset.mem_map.2 ⟨_, (Polynomial.mem_nthRoots hn).2 hζ.pow_eq_one, by
      simpa only [he] using hx⟩)

theorem complex_coordinate_eq_theta_series {g M : ℕ} [NeZero M] (τ : WittCoordinateLift g) (c : FiniteRelationWitnesses g M) (j : Fin g) :
    holds_for_admissible_forms.lifted_complex_coordinate τ (fun a => ((c a : ℕ) : ℂ) / M) j = exists_integral_adjoint_separator c * theta_partial_derivative {j} M τ 0 (exi_103 c) := by
  have hM : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne M)
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne M)
  have e : (fun i => (((exi_103 c).1 i : ℕ) : ℝ) / M) = fun i => -(((c (.inr i) : ℕ) : ℝ) / M) +
      ((fun i => if (c (.inr i) : ℕ) = 0 then (0 : ℤ) else 1) i : ℤ) := by
    funext i
    show (((-c (.inr i) : Fin M) : ℕ) : ℝ) / M = _
    rcases fin_neg_val_add_val (c (.inr i)) with ⟨h1, h2⟩ | h
    · simp [h1, h2]
    · have h0 : (c (.inr i) : ℕ) ≠ 0 := fun h0 => by have := (-c (.inr i)).2; omega
      have h' : (((-c (.inr i) : Fin M) : ℕ) : ℝ) + (c (.inr i) : ℕ) = M := by exact_mod_cast h
      simp only [if_neg h0]
      push_cast; field_simp
      linear_combination h'
  rw [theta_partial_derivative, e, theta_multiderivative_term_periodic, theta_multiderivative_term, ← tsum_mul_left, holds_for_admissible_forms.lifted_complex_coordinate]
  refine tsum_congr fun n => ?_
  have hu : (fun i => (((n i : ℝ) + -(((c (.inr i) : ℕ) : ℝ) / M) : ℝ) : ℂ)) =
      fun i => (n i : ℂ) - ((c (.inr i) : ℕ) : ℂ) / M := by
    funext i; push_cast; ring
  have hb : (fun i => (0 : Fin g → ℂ) i + (((exi_103 c).2 i : ℕ) : ℂ) / M) = fun i => ((c (.inl i) : ℕ) : ℂ) / M :=
    funext fun i => zero_add _
  have ho : ((fun i => ((c (.inr i) : ℕ) : ℂ) / M) ⬝ᵥ fun i => ((c (.inl i) : ℕ) : ℂ) / M) =
      ((∑ i, (c (.inr i) : ℕ) * (c (.inl i) : ℕ) : ℕ) : ℂ) / M ^ 2 := by
    push_cast
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by field_simp
  rw [weighted_degree_1, Multiset.map_singleton, Multiset.prod_singleton, theta_series_lattice_term, hu, hb, congrFun hu j, mul_left_comm,
    holds_for_admissible_forms.lattice_theta_summand, ho, exists_integral_adjoint_separator, ex, ex, ← exp_add]
  congr 2
  ring

def polynomial_size_bound_2 (g : ℕ) : ℕ := 4 * dual_ideal_norm_bound g * (4 * dual_ideal_norm_bound (g + 1))
def rel (g M : ℕ) : ℕ := 8 * M ^ 2 * RankOneRootRelations.quadratic_growth_sequence matrix_differential_bound g M

theorem affine_ratio_relations : RankOneRootRelations.level_slope_condition (fun g => 4 * dual_ideal_norm_bound g) matrix_differential_bound := fun g =>
  ⟨by unfold dual_ideal_norm_bound matrix_degree_bound; positivity, dvd_mul_right _ _, fun M hM hd =>
    triangular_weight_differential_bound (finite_size_condition_of_four_dvd hM ((dvd_mul_right _ _).trans hd)
      (Nat.le_of_dvd hM ((dvd_mul_left _ _).trans hd)))⟩

theorem degree_relation_condition_polynomial_size_bound : degree_relation_condition polynomial_size_bound_2 rel := by
  refine fun g => ⟨Nat.mul_pos (affine_ratio_relations g).1 (affine_ratio_relations (g + 1)).1, fun M hM hd => ?_⟩
  haveI : NeZero M := ⟨hM.ne'⟩
  obtain ⟨h1, -, h3, -⟩ := RankOneRootRelations.quadratic_growth_ideal_property affine_ratio_relations hM hd
  have hθ : ∀ (s : ℂ) (τ : WittCoordinateLift g) (c : FiniteRelationWitnesses g M), s * number_field_evaluation_estimate M τ c * (exists_integral_adjoint_separator c)⁻¹ = s * theta_value_at_level M τ (exi_103 c) :=
    fun s τ c => by have := first_period_ne_zero_of_im_div_pos c; rw [theta_value_eq_scaled_eval]; field_simp
  refine ⟨fun f => ?_, fun E f => ?_⟩
  · obtain ⟨P, p0, pb, complex_coordinate_components⟩ := h1 (exi_103 (f none)) fun i => exi_103 (f (some i))
    obtain ⟨R, tendsto_inv_pow_at_top_zero, norm_leading_coeff_mul_le, is_analytic_over_of_involution_preserving⟩ := exists_projective_relation (n := 8 * M ^ 2) (by positivity) p0 (closed_embedding_of_bounded_equations pb)
      (fun o => (exists_integral_adjoint_separator (f o))⁻¹) fun o => by rw [inv_pow, ex_reciprocal_pow_eq_one, inv_one]
    refine ⟨R, tendsto_inv_pow_at_top_zero, norm_leading_coeff_mul_le, fun s τ hτ => is_analytic_over_of_involution_preserving _ ?_⟩
    refine Eq.trans (congrArg (fun x => aeval x P) (funext fun o => ?_)) (complex_coordinate_components (s, τ) hτ)
    rw [hθ]
    cases o
    exacts [by simp only [Option.elim, pow_one], rfl]
  · obtain ⟨P, p0, pb, complex_coordinate_components⟩ := h3 (fun i => exi_103 (E i)) fun i => exi_103 (f i)
    obtain ⟨R, tendsto_inv_pow_at_top_zero, norm_leading_coeff_mul_le, is_analytic_over_of_involution_preserving⟩ := exists_projective_relation (n := 8 * M ^ 2) (by positivity) p0 (closed_embedding_of_bounded_equations pb)
      (fun o => o.elim (∏ i, exists_integral_adjoint_separator (E i))⁻¹ fun i => (exists_integral_adjoint_separator (f i))⁻¹) fun o => by
        cases o <;> simp only [Option.elim, inv_pow, ← Finset.prod_pow, ex_reciprocal_pow_eq_one, Finset.prod_const_one, inv_one]
    refine ⟨R, tendsto_inv_pow_at_top_zero, norm_leading_coeff_mul_le, fun s τ hτ => is_analytic_over_of_involution_preserving _ ?_⟩
    refine Eq.trans (congrArg (fun x => aeval x P) (funext fun o => ?_)) (complex_coordinate_components (s, τ) hτ)
    cases o with
    | some i => exact hθ s τ (f i)
    | none =>
      have h0 : ∏ i, exists_integral_adjoint_separator (E i) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => first_period_ne_zero_of_im_div_pos _
      have := det_mul_column (fun i => exists_integral_adjoint_separator (E i)) (Matrix.of fun i j => theta_partial_derivative {j} M τ 0 (exi_103 (E i)))
      simp only [Matrix.of_apply] at this
      simp only [Option.elim, complex_coordinate_eq_theta_series, theta_matrix_value, this]
      field_simp

end SiegelGeometry.N
