import P.EventuallyNormSubFderivLeSecondVariabl_M66701
import P.HomogeneousMemSpanOfDegreeGt_M61545

set_option autoImplicit false
noncomputable section
namespace ArithmeticAlgebra.DirectSumDecomposition
open Matrix Complex MvPolynomial finite_scale_index ArithmeticMatrix ArithmeticMatrix.exponential_coordinate_list PeriodDomainRepresentation
open is_admissible_matrix.holds_for_admissible_forms (coordinate_locus coe_div_eq_coeff_div)

theorem valuation_bound_of_scaled_power {σ τ : Type} {h : MvPolynomial σ ℂ} {ψ : (σ → ℂ) → τ → ℂ}
    (H : ∀ o, ∃ (N : ℕ) (R : MvPolynomial σ ℂ), ∀ z, eval z h ≠ 0 → eval z R = eval z h ^ N * ψ z o) (P : MvPolynomial τ ℂ) :
    ∃ (N : ℕ) (R : MvPolynomial σ ℂ), ∀ z, eval z h ≠ 0 → eval z R = eval z h ^ N * eval (ψ z) P := by
  induction P using MvPolynomial.induction_on with
  | C a => exact ⟨0, C a, fun _ _ => by simp⟩
  | add p q a b =>
    obtain ⟨⟨N, R, a⟩, N', R', b⟩ := And.intro a b
    exact ⟨N + N', R * h ^ N' + R' * h ^ N, fun z n => by simp only [map_add, map_mul, map_pow, a z n, b z n]; ring⟩
  | mul_X p o a =>
    obtain ⟨⟨N, R, a⟩, N', R', b⟩ := And.intro a (H o)
    exact ⟨N + N', R * R', fun z n => by simp only [map_mul, eval_X, a z n, b z n]; ring⟩
theorem theta_height_comparison (invariant_eq_prod_one_sub_sq : graded_vanishing_filtration_bound_1) {g r M k : ℕ} {B : PeriodDomainRepresentation g} {κ : Type} [Fintype κ] {Θ : B.P r → κ → ℂ} {W G Φ π c₀ 𝒰 p} {U : holds_after_finite_extension.siegel_uniformization_1 G (Option κ)}
    (exists_congruent_lift_of_small_coordinates : ConvexEquivariantParametrization M W G Φ π) (c0 : c₀ ∈ 𝒰) (m : p ∈ W) (chart_linear_comp_eq_transition : p ∈ coordinate_locus (B.X r) Θ 𝒰) (def_101 : U.Ω = G.X ∩ Φ ⁻¹' coordinate_locus (B.X r) Θ 𝒰)
    (ist_100 : U.x = fun v => coe_div_eq_coeff_div Θ c₀ 𝒰 (Φ v)) (matrix_criterion_of_valuation_reduction : U.Ω.Nonempty → ∃ P, holds_after_finite_extension.uniformization_ideal_condition U P) (parameter_product_le_1 : IsPreconnected U.Ω)
    (h_analytic_64 : ∀ c, AnalyticOnNhd ℂ (fun v => Θ (Φ v) c) G.X) {u : B.P r → ℂ} (ana_103 : AnalyticOnNhd ℂ (fun v => u (Φ v)) G.X)
    (h1 : ∀ x ∈ W, ∀ x' ∈ W, ∀ s : ℂ, Θ x' = s • Θ x → u x' = s ^ k * u x) (h2 : ∃ C : ℝ, ∀ x ∈ W, ‖u x‖ ≤ C * ‖Θ x‖ ^ k)
    {𝒢 : Set (κ ⊕ Unit → ℂ)} (hG : ∀ {z}, z ∈ 𝒢 ↔ ∃ s : ℂ, s ≠ 0 ∧ ∃ x ∈ W, z = Sum.elim (s • Θ x) fun _ => s ^ k * u x) :
    (vanishingIdeal ℂ 𝒢).IsPrime ∧ ∀ z ∈ zeroLocus ℂ (vanishingIdeal ℂ 𝒢), eval (z ∘ Sum.inl) (∏ c ∈ 𝒰, X c) ≠ 0 → z ∈ 𝒢 := by
  classical
  have i : ∀ v ∈ G.X, Φ v ∈ W := fun v m => exists_congruent_lift_of_small_coordinates.im.1.le ⟨v, m, rfl⟩
  refine ⟨⟨(Ideal.ne_top_iff_one _).2 fun z => one_ne_zero ((map_one _).symm.trans (z _ (hG.2 ⟨1, one_ne_zero, p, m, rfl⟩))),
    fun {P Q} z => by_contra fun n => ?_⟩, fun z map_zeta_ratio_inv_action determinant_product_equations_of_fintype => ?_⟩
  · let j := fun w : ℂ × holds_after_finite_extension.invariant_forms_submodule G => Sum.elim (exp w.1 • Θ (Φ w.2)) fun _ : Unit => exp w.1 ^ k * u (Φ w.2)
    have derivation_coordinate_eq_sum : ∀ P, AnalyticOnNhd ℂ (fun w => eval (j w) P) (Set.univ ×ˢ G.X) := fun P w m => is_admissible_matrix.holds_for_admissible_forms.P.analytic_at_mv_polynomial_eval_of_coords (analyticAt_pi_iff.2 (Sum.rec
      (fun c => analyticAt_fst.cexp.mul ((h_analytic_64 c _ m.2).comp analyticAt_snd)) fun _ =>
        (analyticAt_fst.cexp.pow k).mul ((ana_103 _ m.2).comp analyticAt_snd))) P
    have deriv_eq_sub_base_value : ∀ P ∉ vanishingIdeal ℂ 𝒢, ∃ w ∈ Set.univ ×ˢ G.X, eval (j w) P ≠ 0 := fun P n => by_contra fun c => n fun z i₀ => by
      obtain ⟨s, s0, x, i₁, rfl⟩ := hG.1 i₀
      obtain ⟨v, i, rfl⟩ := exists_congruent_lift_of_small_coordinates.im.1.ge i₁
      exact not_not.1 fun e => c ⟨(log s, v), ⟨trivial, i⟩, by simp only [j, exp_log s0]; exact e⟩
    obtain ⟨w, tez_100, twm_100⟩ := Sc.exists_rescaled_parameter_bounds (isOpen_univ.prod G.op) (convex_univ.prod exists_congruent_lift_of_small_coordinates.maps_ball_of_dense_sphere).isPreconnected (derivation_coordinate_eq_sum P) (derivation_coordinate_eq_sum Q)
      (deriv_eq_sub_base_value P (not_or.1 n).1) (deriv_eq_sub_base_value Q (not_or.1 n).2)
    exact twm_100 ((map_mul _ _ _).symm.trans (z _ (hG.2 ⟨_, exp_ne_zero _, _, i _ tez_100.2, rfl⟩)))
  have n := fun v (m : v ∈ U.Ω) => Finset.prod_ne_zero_iff.1 (def_101.le m).2.2 _ c0
  let ψ := fun (z : _ ⊕ Unit → ℂ) (o : Option (Option _)) => o.elim (z (.inr ()) / z (.inl c₀) ^ k) (coe_div_eq_coeff_div (· ∘ Sum.inl) c₀ 𝒰 z)
  have p1 : ∀ v ∈ U.Ω, ∀ s : ℂ, s ≠ 0 → ψ (Sum.elim (s • Θ (Φ v)) fun _ => s ^ k * u (Φ v)) =
      fun o => o.elim (u (Φ v) / Θ (Φ v) c₀ ^ k) (U.x v) := fun v m s s0 => funext fun o => by
    rcases o with _ | _ | c <;> simp [ψ, ist_100, coe_div_eq_coeff_div, SiegelGeometry.F.exists_intermediate_field_with_indep_generators, mul_pow, Finset.prod_mul_distrib, mul_div_mul_left, s0]
  have p2 : ∀ v ∈ U.Ω, ∀ w : _ → ℂ, w c₀ ≠ 0 → (∀ c, U.x v (some c) = w c / w c₀) → w = (w c₀ / Θ (Φ v) c₀) • Θ (Φ v) :=
    fun v m w wei_121 e => funext fun c => by
      have := e c
      simp only [ist_100, coe_div_eq_coeff_div, Option.elim, SiegelGeometry.F.exists_intermediate_field_with_indep_generators, eq_div_iff wei_121] at this
      rw [← this, Pi.smul_apply, smul_eq_mul]
      ring
  obtain ⟨P, zc⟩ := matrix_criterion_of_valuation_reduction (let ⟨v, i, e⟩ := exists_congruent_lift_of_small_coordinates.im.1.ge m; ⟨v, def_101.ge ⟨i, e.symm.subst (motive := (· ∈ _)) chart_linear_comp_eq_transition⟩⟩)
  obtain ⟨U', -, u1, mem_subfield_of_algebraic_sequence, P', -, triple_sub_one_mul_eq_zero⟩ := invariant_eq_prod_one_sub_sq G _ U P U.Γ (fun v => u (Φ v) / Θ (Φ v) c₀ ^ k) zc parameter_product_le_1 le_rfl
    (by rw [Subgroup.subgroupOf_self]; infer_instance) (fun v m => (ana_103 v (def_101.le m).1).div ((h_analytic_64 _ v (def_101.le m).1).pow k) (pow_ne_zero _ (n v m)))
    (fun γ j v m => by
      obtain ⟨m', e⟩ := U.der_100 γ j v m
      simp only [h1 _ (i _ (def_101.le m).1) _ (i _ (def_101.le m').1) _ (p2 v m _ (n _ m') fun c => by rw [← e, ist_100]; rfl), div_pow]
      field_simp [n v m, n _ m']) fun β ⟨_, evr_100, C, blm_100⟩ => by
      obtain ⟨K, hK⟩ := h2
      refine mem_entire_iff.1 (ex_le_exp_mul ((ex optional_place_transition).smul_mem (pow_mem (mem_ex_of_exp_bound (F := fun s => (‖U.x (β s)‖ : ℂ)) fun s _ j => by
        simpa using blm_100 s j) k) (K : ℂ)) fun s _ j => ?_)
      have m := evr_100 j
      have n1 := norm_pos_iff.2 (n _ m)
      rw [norm_div, norm_pow, div_le_iff₀ (by positivity), Pi.smul_apply, norm_smul, Pi.pow_apply, norm_pow, norm_real, norm_real, norm_norm,
        mul_assoc, ← mul_pow]
      refine (hK _ (i _ (def_101.le m).1)).trans (mul_le_mul (le_abs_self K) (pow_le_pow_left₀ (norm_nonneg _)
        ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun c => ?_) k) (by positivity) (norm_nonneg _))
      rw [← div_le_iff₀ n1, ← norm_div]
      exact ist_100 ▸ norm_le_pi_norm (coe_div_eq_coeff_div Θ c₀ 𝒰 (Φ (β s))) (some c)
  rw [u1, mem_subfield_of_algebraic_sequence] at triple_sub_one_mul_eq_zero
  have ev : ∀ z : _ ⊕ Unit → ℂ, eval z (rename Sum.inl (∏ c ∈ 𝒰, X c)) = ∏ c ∈ 𝒰, z (.inl c) := fun z => by simp
  replace determinant_product_equations_of_fintype : ∏ c ∈ 𝒰, z (.inl c) ≠ 0 := by simpa only [map_prod, eval_X, Function.comp] using determinant_product_equations_of_fintype
  have z0 := Finset.prod_ne_zero_iff.1 determinant_product_equations_of_fintype _ c0
  obtain ⟨v, m, e⟩ := (Set.ext_iff.1 triple_sub_one_mul_eq_zero (ψ z)).1 fun R j => by
    obtain ⟨N, R', e⟩ := valuation_bound_of_scaled_power (h := rename Sum.inl (∏ c ∈ 𝒰, X c)) (ψ := ψ) (fun o => by
      simp only [ev]
      have n0 := fun (z : κ ⊕ Unit → ℂ) (n : ∏ c ∈ 𝒰, z (.inl c) ≠ 0) => Finset.prod_ne_zero_iff.1 n _ c0
      rcases o with _ | _ | c
      · exact ⟨k, X (.inr ()) * (∏ c ∈ 𝒰.erase c₀, X (.inl c)) ^ k, fun z n => by
          simp only [map_mul, map_pow, map_prod, eval_X, ← Finset.mul_prod_erase _ _ c0, ψ, Option.elim, mul_pow]
          field_simp [n0 z n]⟩
      · exact ⟨1, X (.inl c₀) ^ 𝒰.card, fun z n => by rw [pow_one, map_pow, eval_X]; exact (mul_div_cancel₀ _ n).symm⟩
      · exact ⟨1, X (.inl c) * ∏ c ∈ 𝒰.erase c₀, X (.inl c), fun z n => by
          change _ = _ * (z (.inl c) / z (.inl c₀))
          simp only [map_mul, map_prod, eval_X, ← Finset.mul_prod_erase _ _ c0]
          field_simp [n0 z n]⟩) R
    have : eval z (rename Sum.inl (∏ c ∈ 𝒰, X c) * R') = 0 := map_zeta_ratio_inv_action _ fun w i₀ => (map_mul _ _ _).trans (mul_eq_zero.2 (or_iff_not_imp_left.2 fun n => by
      obtain ⟨s, s0, x, i, rfl⟩ := hG.1 i₀
      obtain ⟨v, i', rfl⟩ := exists_congruent_lift_of_small_coordinates.im.1.ge i
      have m := def_101.ge ⟨i', exists_congruent_lift_of_small_coordinates.im.2 i, fun z => n ((ev _).trans (by simp [Finset.prod_mul_distrib, z]))⟩
      exact (e _ n).trans (mul_eq_zero_of_right _ ((Set.ext_iff.1 triple_sub_one_mul_eq_zero _).2 ⟨v, m, (p1 v m s s0).symm⟩ R j))))
    rw [map_mul, e z ((ev z).trans_ne determinant_product_equations_of_fintype), ev] at this
    exact (mul_eq_zero.1 ((mul_eq_zero.1 this).resolve_left determinant_product_equations_of_fintype)).resolve_left (pow_ne_zero _ determinant_product_equations_of_fintype)
  refine hG.2 ⟨_, div_ne_zero z0 (n v m), _, i v (def_101.le m).1, funext (Sum.rec
    (congrFun (p2 v m (z ∘ Sum.inl) z0 fun c => congrFun e (some (some c)))) fun _ => ?_)⟩
  have := (eq_div_iff (pow_ne_zero k z0)).1 (congrFun e none)
  exact this.symm.trans (by simp only [Option.elim, Sum.elim_inr]; ring)
end ArithmeticAlgebra.DirectSumDecomposition
