import P.ExplicitBounds_M91209
import P.AevalPderivPolynomialAeval_M12702
set_option autoImplicit false

namespace SmoothHypersurfaces_1
open MvPolynomial w_arith w_arith.Hyperbolic_1 Filter Topology

theorem polynomial_constraint_of_analytic_bounds : BoxMeasureSpace → analytic_map_measure_condition → binary_growth_bound_condition → bombieri_lang_condition_6 → valuation_comparison_condition_8 → explicit_finite_place_condition := by
  intro sh integral_of_derivation_valuation_bounds local_orbit_comparison evaluation_via_divx adjoin_bound_of_polynomial_relation k E ι _ _ _ _ _ p A _ τ δ ξ u local_congruence_of_intertwining fg h_loc_7315 hδ ex h_loc_4320
  have := (algebraMap k ℂ).charZero
  choose D' hD' using ex
  obtain ⟨D, hD⟩ := (adjoin_bound_of_polynomial_relation k E).2.1 p ξ h_loc_4320.1
  have d' : ∀ a b, D' a (τ b) = if a = b then 1 else 0 := fun a b => by rw [← hD', hδ]; split_ifs <;> rfl
  have f1 : ∀ j x, D j x = ∑ i, D' i x * D j (τ i) := fun j => ((adjoin_bound_of_polynomial_relation k E).2.2 E).2 p _ D' h_loc_7315 d' (D j)
  have f2 : ∀ i x, D' i x = ∑ j, D j x * D' i (ξ j) := fun i => ((adjoin_bound_of_polynomial_relation k E).2.2 E).2 p ξ D h_loc_4320 hD (D' i)
  obtain ⟨s, hs⟩ := (Subalgebra.fg_top A).2 fg
  obtain ⟨t, Δ, Z, int_109, hS⟩ := local_orbit_comparison k E (ι ⊕ (s ⊕ Fin p × s) ⊕ Fin p × Fin p ⊕ Fin p × Fin p) p ξ
    (Sum.elim u (Sum.elim (Sum.elim (fun a => a.1.1) fun q => D q.1 q.2.1.1) (Sum.elim (fun q => D q.1 (τ q.2)) fun q => D' q.1 (ξ q.2)))) local_congruence_of_intertwining h_loc_4320
  let v := Polynomial.aevalTower (aeval ξ : MvPolynomial (Fin p) k →ₐ[k] E) t
  let e := fun q : Space_1 p × ℂ => Polynomial.aevalTower (aeval q.1 : MvPolynomial (Fin p) k →ₐ[k] ℂ) q.2
  have eval_product_coeff_relation : ∀ q S, e q S = eval_nested_mv_polynomial (complexify_polynomial S) q := fun q S => AnalyticDerivatives_5.aeval_tower_eq_eval_map S q.1 q.2
  have valuation_nat_eq_one_of_comap_eq : v (Polynomial.C Δ) = aeval ξ Δ := Polynomial.aevalTower_C _ _ _
  have exists_valuation_witnesses : ∀ q, e q (Polynomial.C Δ) = eval q.1 Z.scaled_ball_mean_le_integral := fun q => (Polynomial.aevalTower_C _ _ _).trans (by rw [int_109.1, eval_map, aeval_def])
  obtain ⟨R, hR, pt⟩ := AnalyticDerivatives_5.exists_column_choice_for_det_product v (c := Polynomial.C Δ) (valuation_nat_eq_one_of_comap_eq ▸ (map_ne_zero_iff _ h_loc_4320.1).2 fun z => Z.period_discriminant_ne_zero (by rw [int_109.1, z, map_zero]))
  rw [valuation_nat_eq_one_of_comap_eq] at hR pt
  have exists_specialization_aeval_ne_zero : ∀ q ∈ Z.homogeneous_system_of_integral_extension, ∃ ev : R →ₐ[k] ℂ, ∀ (x : R) (n : ℕ) S, v S = aeval ξ Δ ^ n * x → ev x = e q S / e q (Polynomial.C Δ) ^ n := fun q hq => by
    obtain ⟨P, hP, -, exists_monic_division_degree_bound⟩ := int_109.2.1
    refine pt (e q) (fun S z => ?_) (exists_valuation_witnesses q ▸ hq.2)
    obtain ⟨T, rfl⟩ := (exists_monic_division_degree_bound S).1 z
    rw [map_mul, eval_product_coeff_relation, ← hP, hq.1, zero_mul]
  have : Nonempty (R →ₐ[k] ℂ) := (sh p 0 0 Z fun _ => 0).1.elim fun q hq => (exists_specialization_aeval_ne_zero q hq).nonempty
  choose! ev exi_115 using exists_specialization_aeval_ne_zero
  have mem_theta_addition_law_iff := fun i => (hR _).2 ⟨1, (hS i).imp fun S h => h.trans (congrArg (· * _) (pow_one _).symm)⟩
  have h : A ≤ R := fun x hx => (Algebra.adjoin_le (S := R.comap A.val) fun a ha => mem_theta_addition_law_iff (.inr (.inl (.inl ⟨a, ha⟩)))) (hs.ge (Algebra.mem_top (x := ⟨x, hx⟩)))
  have one : ∀ q ∈ Z.homogeneous_system_of_integral_extension, ∀ (x : R) S, eval_section_at_point ξ t S = aeval ξ Δ * x → ev q x = eval_nested_mv_polynomial (complexify_polynomial S) q / eval q.1 Z.scaled_ball_mean_le_integral := fun q hq x S a => by
    rw [exi_115 q hq x 1 S (by rw [pow_one]; exact a), pow_one, exists_valuation_witnesses, eval_product_coeff_relation]
  have z0 : ∀ S, v S = aeval ξ Δ ^ 0 * eval_section_at_point ξ t S := fun S => by rw [pow_zero, one_mul]; rfl
  refine ⟨t, Δ, Z, R, h, ev, int_109, fun i => ⟨mem_theta_addition_law_iff (.inl i), hS (.inl i)⟩, fun S => ⟨(hR _).2 ⟨0, S, z0 S⟩, fun q hq => ?_⟩, fun U σ hU => ?_⟩
  · exact (exi_115 q hq ⟨_, (hR _).2 ⟨0, S, z0 S⟩⟩ 0 S (z0 S)).trans (by rw [pow_zero, div_one, eval_product_coeff_relation])
  have ana_103 : ∀ a, AnalyticOnNhd ℂ (fun y => ev (y, σ y) a) U := fun a y hy => by
    obtain ⟨n, S, b⟩ := (hR a).1 a.2
    have h_loc_21055 := ((integral_of_derivation_valuation_bounds p U hU.1).1 σ hU.2.1).1 y hy
    have ne : e (y, σ y) (Polynomial.C Δ) ^ n ≠ 0 := pow_ne_zero n ((exists_valuation_witnesses (y, σ y)).trans_ne (hU.2.2 y hy).2)
    exact ((AnalyticDerivatives_5.ana_103 S h_loc_21055).div ((AnalyticDerivatives_5.ana_103 (Polynomial.C Δ) h_loc_21055).pow n) ne).congr (mem_of_superset (hU.1.mem_nhds hy) fun z hz => (exi_115 _ (hU.2.2 z hz) a n S b).symm)
  let V : Fin p → Fin p → R := fun j i => ⟨D j (τ i), mem_theta_addition_law_iff (.inr (.inr (.inl (j, i))))⟩
  let W : Fin p → Fin p → R := fun i j => ⟨D' i (ξ j), mem_theta_addition_law_iff (.inr (.inr (.inr (i, j))))⟩
  refine ⟨ana_103, fun y => .of fun j i => ev (y, σ y) (V j i), AnalyticDerivatives_5.continuous_at_gram_of_coordinates fun j i => (ana_103 (V j i)).continuousOn, fun y hy => ⟨?_, fun a j => ?_⟩⟩
  · exact AnalyticDerivatives_5.evaluated_matrix_inverse _ V W fun i l => (f2 i (τ l)).symm.trans (d' i l)
  · refine AnalyticDerivatives_5.aev_100 (fun y => (ev (y, σ y)).comp (Subalgebra.inclusion h)) δ (fun i => ev (y, σ y) (V j i)) (drop_nonpos_of_zero_direction j) 
      (fun a => (ana_103 (Subalgebra.inclusion h a) y hy).differentiableAt) hs (fun a ha => ?_) a
    obtain ⟨S, b⟩ := hS (.inr (.inl (.inl ⟨a, ha⟩)))
    obtain ⟨S', b'⟩ := hS (.inr (.inl (.inr (j, ⟨a, ha⟩))))
    have c : (fun y => ev (y, σ y) (Subalgebra.inclusion h a)) =ᶠ[𝓝 y] fun z => eval_nested_mv_polynomial (complexify_polynomial S) (z, σ z) / eval z Z.scaled_ball_mean_le_integral :=
      mem_of_superset (hU.1.mem_nhds hy) fun z hz => one _ (hU.2.2 z hz) (Subalgebra.inclusion h a) S b
    have r : ((∑ i, V j i * Subalgebra.inclusion h (δ i a) : R) : E) = D j a :=
      (AnalyticDerivatives_5.exists_uniform_bound_of_small_sq_integral _ _).trans ((f1 j a).trans (Finset.sum_congr rfl fun i _ => congrArg (· * D j (τ i)) (hD' i a).symm)).symm
    refine (DFunLike.congr_fun (c.fderiv_eq (𝕜 := ℂ)) (drop_nonpos_of_zero_direction j)).trans ((evaluation_via_divx k E p ξ t Δ Z (D j) j a S S' int_109 (fun i => (hD j i).trans (if_congr eq_comm rfl rfl)) b b' U σ hU y hy).trans
      ((one _ (hU.2.2 y hy) (∑ i, V j i * Subalgebra.inclusion h (δ i a)) S' (b'.trans (congrArg (aeval ξ Δ * ·) r.symm))).symm.trans ?_))
    simp only [map_sum, map_mul, AlgHom.comp_apply]
end SmoothHypersurfaces_1
