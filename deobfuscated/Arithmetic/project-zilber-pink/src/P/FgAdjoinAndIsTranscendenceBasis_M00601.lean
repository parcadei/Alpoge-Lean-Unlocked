import P.IntegralFieldRealization_M64320
import P.MatrixBoundsOfEntrywiseApprox_M26085
import P.EventuallyAndOfFieldExtensions_M32523

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.PolynomialSpan_4.PolynomialMatrixFamilies_1
open finite_scale_index finite_scale_index.IsHypersurfacePresentation MvPolynomial
open analytic_on_complex_ball (height_estimate_of_quartic_duplication local_parameter)
open analytic_on_complex_ball.P (valuation_subring_coordinate_criterion matrix_action_mem_of_maps_le matrix_mul_action_eq_comp_apply local_parameter_mul exists_bounded_polynomial_coefficients intertwining_condition pointwise_sum_mem)
open RationalBoxApproximation (AdicLiftingConditions)
variable {D : IsHypersurfacePresentation} {M N w : ℕ} {Γ : Subgroup (matrix_transformation_group D.n)} {α β γ δ : matrix_transformation_group D.n} {μ : Type} {u : complex_coordinate_condition D.n ℝ → Fin N → μ → ℂ}
  {o q q' : Fin N}

theorem weighted_sum_on_count_fibre {ι : Type} {e : ℕ} {P : MvPolynomial ι ℂ} {x : ι → ℂ} {a : ℂ} (h : ∀ s : ℂ, s ≠ 0 → eval (s • x) P = s ^ e * a) :
    eval x (homogeneousComponent e P) = a := by
  have q := congrArg (·.coeff e) (Polynomial.eq_of_infinite_eval_eq
    (∑ i ∈ Finset.range (P.totalDegree + 1), Polynomial.monomial i (eval x (homogeneousComponent i P))) (Polynomial.monomial e a)
    ((Set.finite_singleton 0).infinite_compl.mono fun s s0 => by
      rw [Set.mem_setOf, Polynomial.eval_monomial, mul_comm, ← h s s0, Polynomial.eval_finset_sum]
      refine (Finset.sum_congr rfl fun i _ => ?_).trans ((map_sum _ _ _).symm.trans (congrArg _ (sum_homogeneousComponent P)))
      rw [Polynomial.eval_monomial, is_admissible_matrix.homogeneous_ideal_vanishes_smul (homogeneousComponent_isHomogeneous i P), mul_comm]))
  simp only [Polynomial.finset_sum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq', if_true] at q
  split_ifs at q with m
  · exact q
  · rw [homogeneousComponent_eq_zero _ _ (by simpa using m), map_zero, q]

theorem eval_aeval_sum_option {κ ν ι : Type} (Ψ : MvPolynomial (κ ⊕ Option ν) ℂ) (f : κ → ι) (T : MvPolynomial ι ℂ) (t : ν → ℂ) (z : ι → ℂ) :
    eval z (aeval (Sum.elim (fun i => X (f i)) fun o => o.elim T fun a => C (t a)) Ψ) = ev Ψ (z ∘ f) (eval z T) t := by
  unfold ev
  induction Ψ using MvPolynomial.induction_on with
  | C c => simp
  | add p q u v => simp only [map_add, u, v]
  | mul_X p i u => simp only [map_mul, u]; rcases i with i | _ | i <;> simp

theorem paired_matrix_action_mul (cn : analytic_on_complex_ball.smooth_continuity_condition_2) (a : real_matrix_condition D.L D.y₀ β) (h : orbit_approximation D w u α o q) (h' : orbit_approximation D w u β q q') : orbit_approximation D w u (α * β) o q' := fun y m => by
  rw [matrix_mul_action_eq_comp_apply, h _ (matrix_action_mem_of_maps_le a m), h' y m, local_parameter_mul, (valuation_subring_coordinate_criterion cn a m).2.1, smul_smul, mul_pow]

theorem orbit_approximation_unique (cn : analytic_on_complex_ball.smooth_continuity_condition_2) (a : real_matrix_condition D.L D.y₀ β) (i : Function.Injective (u D.y₀)) (h : orbit_approximation D w u β o q) (h' : orbit_approximation D w u β o q') :
    q = q' :=
  i (smul_right_injective _ (pow_ne_zero w (valuation_subring_coordinate_criterion cn a exists_bounded_polynomial_coefficients).1) ((h _ exists_bounded_polynomial_coefficients).symm.trans (h' _ exists_bounded_polynomial_coefficients)))

theorem orbit_height_estimate (cn : analytic_on_complex_ball.smooth_continuity_condition_2) {φ : complex_coordinate_condition D.n ℝ → ℂ} (l : AdicLiftingConditions D Γ w φ) (d : δ ∈ Γ) (e : δ * β = α * γ) (a : real_matrix_condition D.L D.y₀ α)
    (b : real_matrix_condition D.L D.y₀ β) (c : real_matrix_condition D.L D.y₀ γ) {y : complex_coordinate_condition D.n ℝ} (m : y ∈ D.X) :
    height_estimate_of_quartic_duplication D α w φ (arithmeticAction_1 γ y) = D.automorphy_factor_pow_ne_zero_and_continuous (local_parameter D γ) y ^ w * height_estimate_of_quartic_duplication D β w φ y := by
  have j := (valuation_subring_coordinate_criterion cn b m).2.1 (local_parameter D δ)
  have a0 := (valuation_subring_coordinate_criterion cn a (matrix_action_mem_of_maps_le c m)).1
  have exi_122 := (valuation_subring_coordinate_criterion cn b m).1
  rw [← local_parameter_mul, e, local_parameter_mul, (valuation_subring_coordinate_criterion cn c m).2.1] at j
  rw [height_estimate_of_quartic_duplication, height_estimate_of_quartic_duplication, ← matrix_mul_action_eq_comp_apply, ← e, matrix_mul_action_eq_comp_apply, l δ d _ (matrix_action_mem_of_maps_le b m), eq_div_of_mul_eq exi_122 j.symm, div_pow, mul_pow]
  field_simp

theorem orbit_approximation_quotient_mem (cn : analytic_on_complex_ball.smooth_continuity_condition_2) (lv : F.CanonicalHeights_1) (commuting_span_involution_bound : IterateGrowthBounds D M w u Γ o) (a : α ∈ D.norm_kronecker_eq_mul M) (b : β ∈ D.norm_kronecker_eq_mul M) (h : orbit_approximation D w u α o q)
    (h' : orbit_approximation D w u β o q) : α * β⁻¹ ∈ Γ := by
  have d := mul_mem a (inv_mem b)
  have i := commuting_span_involution_bound.2.1 _ exists_bounded_polynomial_coefficients
  have B := (((lv D M).1 _).1 b).1
  obtain ⟨e, he⟩ := commuting_span_involution_bound.1.2 _ d
  obtain ⟨f, hf⟩ := commuting_span_involution_bound.1.2 _ b
  have v := paired_matrix_action_mul cn B (he o) (hf _)
  rw [inv_mul_cancel_right] at v
  have := he o
  rw [f.injective ((orbit_approximation_unique cn (((lv D M).1 _).1 a).1 i v h).trans (orbit_approximation_unique cn B i h' (hf o)))] at this
  exact (commuting_span_involution_bound.2.2.2.1 _ d).2 this

theorem local_trivialization_of_constant_fibers [Fintype μ] (cn : analytic_on_complex_ball.smooth_continuity_condition_2) (h_loc_2298 : analytic_on_complex_ball.analytic_matrix_hypothesis) (lv : F.CanonicalHeights_1) {k j i : ℕ} (commuting_span_involution_bound : IterateGrowthBounds D M (k * j) u Γ o) {χ φ : complex_coordinate_condition D.n ℝ → ℂ}
    (c : D.OrthogonalTripotentDecomposition M (k * 1) χ) (m : φ ∈ D.affine_pullback_mem) (l : AdicLiftingConditions D Γ (k * (j + 1) * i) φ) (t : μ → ℂ) : ∃ U : _ → Fin N → Fin 2 → ℂ,
      HomogeneousMonomialCircuit D M (k * ((j + 1) * (i + 1))) U ∧ ∀ y ∈ D.X, U y o 1 = χ y ^ (j + 1) * φ y ∧
        ∀ q, U y q 0 = χ y ^ ((j + 1) * i + 1) * t ⬝ᵥ u y q := by
  have weighted_projectors_mul_inverse : ∀ {γ}, γ ∈ D.norm_kronecker_eq_mul M → real_matrix_condition D.L D.y₀ γ := fun h => (((lv D M).1 _).1 h).1
  choose ρ r1 r2 using commuting_span_involution_bound.2.2.2.2
  refine ⟨fun y q => ![χ y ^ ((j + 1) * i + 1) * t ⬝ᵥ u y q, χ y ^ (j + 1) * height_estimate_of_quartic_duplication D (ρ q) (k * (j + 1) * i) φ y],
    ⟨fun q => Fin.forall_fin_two.2 ⟨(intertwining_condition D).mul_mem ((intertwining_condition D).pow_mem c.1 _) (pointwise_sum_mem _ fun a => (intertwining_condition D).smul_mem (commuting_span_involution_bound.1.1 q a) (t a)),
      (intertwining_condition D).mul_mem ((intertwining_condition D).pow_mem c.1 _) (((h_loc_2298 D).2.2 _ _ _ (weighted_projectors_mul_inverse (r1 q))).1 m)⟩, fun γ g => ?_⟩, fun y hy => ⟨?_, fun _ => rfl⟩⟩
  · obtain ⟨e, he⟩ := commuting_span_involution_bound.1.2 γ g
    refine ⟨e, fun q y hy => ?_⟩
    have c2 : χ (arithmeticAction_1 γ y) = D.automorphy_factor_pow_ne_zero_and_continuous (local_parameter D γ) y ^ (k * 1) * χ y := c.2 γ g y hy
    simp only [c2, he q y hy, orbit_height_estimate cn l (orbit_approximation_quotient_mem cn lv commuting_span_involution_bound (mul_mem (r1 q) g) (r1 _) (paired_matrix_action_mul cn (weighted_projectors_mul_inverse g) (r2 q) (he q)) (r2 _))
      (inv_mul_cancel_right _ _) (weighted_projectors_mul_inverse (r1 q)) (weighted_projectors_mul_inverse (r1 _)) (weighted_projectors_mul_inverse g) hy, dotProduct_smul, Matrix.smul_cons, Matrix.smul_empty, smul_eq_mul]
    congr 1
    · ring
    · congr 1; ring
  · show _ * height_estimate_of_quartic_duplication D _ _ _ _ = _
    rw [height_estimate_of_quartic_duplication, l _ ((commuting_span_involution_bound.2.2.2.1 _ (r1 o)).2 (r2 o)) y hy, mul_div_cancel_left₀ _ (pow_ne_zero _ (valuation_subring_coordinate_criterion cn (weighted_projectors_mul_inverse (r1 o)) hy).1)]

theorem fg_adjoin_and_is_transcendence_basis {κ : Type} [Fintype μ] {𝒯 : Finset (Finset κ)} (p : {p // {p} ∈ 𝒯}) (j i : ℕ) (t : μ → ℂ)
    (Q : MvPolynomial (κ ⊕ Option (Fin 2)) ℂ) : ∃ P : MvPolynomial ({p // {p} ∈ 𝒯} × (κ ⊕ μ)) ℂ, ∀ (x : κ → ℂ) v (s a : ℂ),
      a = x p ^ ((j + 1) * i + 1) * t ⬝ᵥ v →
        eval (s • mixed_monomial_coordinate 𝒯 j x v) P = ev Q ((s * x p ^ j) • x) ((s * x p ^ j) ^ ((j + 1) * (i + 1)) * a) ![1, 0] := by
  refine ⟨aeval (Sum.elim (fun i => X (p, .inl i)) fun o => o.elim ((∑ a, C (t a) * X (p, .inr a)) * X (p, .inl p) ^ ((j + 1) * i + j))
    fun a => C (![1, 0] a)) Q, fun x v s a e => ?_⟩
  have e1 : (s • mixed_monomial_coordinate 𝒯 j x v) ∘ (fun i => (p, .inl i)) = (s * x p ^ j) • x := funext fun i => (mul_assoc _ _ _).symm
  have e2 : ∑ a, t a * (s * (x p * v a)) = s * x p * t ⬝ᵥ v := by
    rw [dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring
  rw [eval_aeval_sum_option Q fun i => (p, Sum.inl i), e1, e]
  refine congrArg (ev Q _ · _) ?_
  simp only [map_mul, map_sum, map_pow, eval_C, eval_X, Pi.smul_apply, smul_eq_mul, mixed_monomial_coordinate, Sum.elim_inl, Sum.elim_inr, e2]
  ring

theorem commuting_nilpotent_derivation_reduction (aev_100 : coordinate_ratio_analyticity_and_matrix_ode) {κ ι : Type} {Ψ : MvPolynomial (κ ⊕ Option (Fin 2)) ℂ} {J : ℕ} {x : κ → ℂ} {U : Fin N → Fin 2 → ℂ}
    (f : bilinear_indexed_matrix Ψ J x U) {c : ℂ} (c0 : c ≠ 0) {z : ι → ℂ} {exists_subst_hom_preserving_constant : _ → MvPolynomial ι ℂ}
    (hs : ∀ Q (s : ℂ), eval (s • z) (exists_subst_hom_preserving_constant Q) = ev Q ((s * c) • x) ((s * c) ^ J * U o 0) ![1, 0]) :
    eval z (homogeneousComponent (J * (Finset.univ.erase o).card) (exists_subst_hom_preserving_constant (pderiv (.inr none) Ψ))) =
      ∏ q ∈ Finset.univ.erase o, c ^ J * (U o 0 - U q 0) ∧
    eval z (homogeneousComponent (J * (Finset.univ.erase o).card + J) (exists_subst_hom_preserving_constant (pderiv (.inr (some 1)) Ψ))) =
      -(c ^ J * U o 1 * ∏ q ∈ Finset.univ.erase o, c ^ J * (U o 0 - U q 0)) := by
  have e : ∀ (a : ℂ) q, ![1, 0] ⬝ᵥ (a • U) q = a * U q 0 := fun a q => by simp [dotProduct, Fin.sum_univ_two]
  have d := fun s (s0 : s ≠ 0) => (aev_100 _ _ N Ψ _ _ (f _ (mul_ne_zero s0 c0))).2.2 ![1, 0] o
  simp only [e] at d
  have b : ∀ s : ℂ, ∏ q ∈ Finset.univ.erase o, ((s * c) ^ J * U o 0 - (s * c) ^ J * U q 0) =
      s ^ (J * (Finset.univ.erase o).card) * ∏ q ∈ Finset.univ.erase o, c ^ J * (U o 0 - U q 0) := fun s => by
    rw [pow_mul, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun q _ => by ring
  refine ⟨weighted_sum_on_count_fibre fun s s0 => by rw [hs, (d s s0).1, b], weighted_sum_on_count_fibre fun s s0 => ?_⟩
  rw [hs, (d s s0).2, (d s s0).1, b, Pi.smul_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem derivation_frame_base_change (cn : analytic_on_complex_ball.smooth_continuity_condition_2) (h_loc_2298 : analytic_on_complex_ball.analytic_matrix_hypothesis) (lv : F.CanonicalHeights_1) (sym : substitution_intermediate_valuation_condition) (aev_100 : coordinate_ratio_analyticity_and_matrix_ode) : independent_multiples_small_span_bound := by
  intro D M k r θ 𝒯 _ _ bs wt h1 j N m u Γ o _ commuting_span_involution_bound i φ φm h_loc_17602 x hx
  obtain ⟨T, T1, adjoint_translation_formula⟩ := bs.model.exists_bounded_eliminant_of_invariant_family x hx
  obtain ⟨p, rfl⟩ := Finset.card_eq_one.1 (h1 T T1)
  rw [Finset.prod_singleton] at adjoint_translation_formula
  obtain ⟨Φ, -, pair_eq_code_of_equality⟩ := sym D M k _ _ θ j N u wt commuting_span_involution_bound.1
  obtain ⟨t, ht⟩ := ((aev_100 _ _ N Φ (θ x) (u x) (by simpa using pair_eq_code_of_equality x hx 1 one_ne_zero)).2.1 (commuting_span_involution_bound.2.1 x hx)).1
  obtain ⟨U, sU, hU⟩ := local_trivialization_of_constant_fibers cn h_loc_2298 lv commuting_span_involution_bound ((wt.2 1 (θ · p)).2 ⟨X p, isHomogeneous_X _ _, fun y _ => (eval_X _).symm⟩) φm h_loc_17602 t
  obtain ⟨Ψ, -, f⟩ := sym D M k _ _ θ _ N U wt sU
  obtain ⟨J, blo_104⟩ : ∃ J, J = (j + 1) * (i + 1) := ⟨_, rfl⟩
  rw [← blo_104] at f
  choose exists_subst_hom_preserving_constant hs using fg_adjoin_and_is_transcendence_basis (𝒯 := 𝒯) ⟨p, T1⟩ j i t
  obtain ⟨n, hn⟩ : ∃ n, n = (Finset.univ.erase o).card := ⟨_, rfl⟩
  have key := fun y hy frame_residual => hn ▸ commuting_nilpotent_derivation_reduction aev_100 (f y hy) (pow_ne_zero j frame_residual) fun Q s => blo_104 ▸ hs Q (θ y) (u y o) s _ ((hU y hy).2 o)
  have z : ∀ y, mixed_monomial_coordinate 𝒯 j (θ y) (u y o) (⟨p, T1⟩, .inl p) = θ y p ^ j * θ y p := fun _ => rfl
  refine ⟨j * i + j + 2 + J * n, X (⟨p, T1⟩, .inl p) * -homogeneousComponent (J * n + J) (exists_subst_hom_preserving_constant (pderiv (.inr (some 1)) Ψ)),
    X (⟨p, T1⟩, .inl p) ^ (j * i + j + 2) * homogeneousComponent (J * n) (exists_subst_hom_preserving_constant (pderiv (.inr none) Ψ)), ?_,
    (isHomogeneous_X_pow _ _).mul (homogeneousComponent_isHomogeneous _ _), ?_, fun y hy => ?_⟩
  · rw [show j * i + j + 2 + J * n + i = 1 + (J * n + J) by rw [blo_104]; ring]
    exact (isHomogeneous_X _ _).mul (homogeneousComponent_isHomogeneous _ _).neg
  · beta_reduce
    rw [map_mul, map_pow, eval_X, z, (key x hx adjoint_translation_formula).1]
    refine mul_ne_zero (pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ adjoint_translation_formula) adjoint_translation_formula)) (Finset.prod_ne_zero_iff.2 fun q hq =>
      mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ adjoint_translation_formula)) (sub_ne_zero.2 fun e => (Finset.ne_of_mem_erase hq).symm (ht ?_)))
    rw [(hU x hx).2, (hU x hx).2] at e
    exact mul_left_cancel₀ (pow_ne_zero _ adjoint_translation_formula) e
  · beta_reduce
    rw [map_mul, map_mul, map_pow, map_neg, eval_X, z]
    by_cases frame_residual : θ y p = 0
    · simp [frame_residual]
    rw [(key y hy frame_residual).1, (key y hy frame_residual).2, (hU y hy).1, blo_104]
    ring

end PolynomialMethods.PolynomialSpan_4.PolynomialMatrixFamilies_1
