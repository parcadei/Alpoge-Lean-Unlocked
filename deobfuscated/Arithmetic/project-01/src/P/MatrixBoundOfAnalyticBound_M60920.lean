import P.WittLiftCompatibility_M51688
import P.AutomorphicNormDifference_M79515
import P.WeightZeroOfLiftedBasis_M85867
import P.NumberFieldChartComparison_M28293
import P.TorsionActionOfFixedPoints_M99828

namespace NumberFieldEmbeddings_1

open ComplexArithmetic.K int_106 PairedCoreHypotheses DualLieFrames.T is_dependent_over_set finite_place_sum finite_place_sum.ControlledFiberMap IdealMatrices Matrix Module CategoryTheory

variable {K : Equ_100} [NumberField K] {A : Abe_100 K} {e : Alg_100 →+* ℂ} {g N : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}
  {j : V (Fin g) →+ BoundedCoefficientFamily A e}

theorem exists_extension_finrank_le_1 (t : PeriodUniformization A Ω j) (principal : ∀ l, j (exists_kernel_vector_or_bounded_multiplier l) = 0) (N₀ : N ≠ 0) (h_loc_9582 : 8 ∣ N) :
    ∃ (L : Equ_100) (_ : NumberField L), K ≤ L ∧ finrank ℚ L ≤ ((4 * N ^ 2) ^ (2 * g)).factorial * finrank ℚ K * 16 ∧
      ∀ (τ : RingAut ℂ) a, (∀ x : L, τ (e x) = e x) → specMap_1 (τ : ℂ →+* ℂ) ≫ (j a).derivation_compatibility_of_realizations = (j a).derivation_compatibility_of_realizations → ∀ b c,
        τ (weierstrass_root_parameters N Ω (eve_101 Ω a) c / weierstrass_root_parameters N Ω (eve_101 Ω a) b) = weierstrass_root_parameters N Ω (eve_101 Ω a) c / weierstrass_root_parameters N Ω (eve_101 Ω a) b := by
  have n₀ : 4 * N ^ 2 ≠ 0 := by positivity
  have fin := indexed_polynomial_row.finite_torsion_kernel is_dependent_over_set.encard_ge_of_short_vector A n₀
  obtain ⟨M, _, le, deg, fix⟩ := torsion_action_of_finite_stabilizer (DistribMulAction.toAddMonoidEnd (compatible_group_actions K) (PairedCoreHypotheses.TranslatedThresholdFamily A)) fin
    (t.dim ▸ (is_dependent_over_set.encard_ge_of_short_vector _ A _ n₀).2.le) (indexed_polynomial_row.exists_finite_fixing_set_of_finite fin)
  obtain ⟨ε, hε⟩ := finite_place_sum.K.exists_algebraic_lift_ex e
  have root : e (ε (1 / 8)) = ex (1 / 8) := by simpa using hε (1 / 8)
  obtain ⟨L, _, le', mem, total_degree_le_twice, -⟩ := exi_133 (K := M) (ζ := ε (1 / 8)) (N := 16) (by decide)
    (e.injective (by
      rw [map_pow, root, map_one, ← zpow_natCast, ← ex_int_mul]
      exact (congrArg ex (by norm_num)).trans (ex_even_int 1)))
  refine ⟨L, ‹_›, le.trans le', total_degree_le_twice.trans (Nat.mul_le_mul_right _ deg), fun τ a hτ q b c => ?_⟩
  have hσ (z) (m : z ∈ K) : τ (e z) = e z := hτ ⟨z, le' (le m)⟩
  obtain ⟨γ, hγ⟩ := exists_compatible_action_of_fixes e hσ
  obtain ⟨d, hd⟩ := (torsion_action_of_fixed_points (hσ := hσ) t principal N₀ h_loc_9582 (root ▸ hτ ⟨_, mem⟩) fun Q o => by
    obtain ⟨Q, rfl⟩ := exists_lift_of_torsion (field_condition_of_nat_condition is_dependent_over_set.encard_ge_of_short_vector) rfl n₀ o
    exact ((ThetaLevelHypotheses.ring_hom_comp_compatible rfl _ _ (embedding_comp_fixed hσ) Q).trans (ThetaLevelHypotheses.ring_hom_comp_compatible (RingHom.ext fun z => (hγ z).symm) _ _ _ Q).symm).trans
      (congrArg _ (show γ • Q = Q from (fix γ).1 (fun z m => e.injective ((hγ z).symm.trans (hτ ⟨z, le' m⟩))) Q
        (point_map_injective A e rfl (((WittCoordinateLift.map A e rfl).map_nsmul _ _).trans (o.trans (map_zero _).symm)))))).2 a a
    (PairedCoreHypotheses.WittCoordinateLift.ext q)
  have d₀ : d ≠ 0 := fun o => (exists_projective_torus_embedding t.sg (even_iff_two_dvd.2 (.trans (by decide) h_loc_9582)) N₀).2
    (eve_101 Ω a) (funext fun c => by simpa [o] using congrFun hd c)
  rw [map_div₀, congrFun hd, congrFun hd]
  exact mul_div_mul_left _ _ d₀

theorem integer_parameter_condition.matrix_bound_of_analytic_bound {d c D : ℕ} (hc : integer_parameter_condition g N D c fun _ => True) (N₀ : N ≠ 0) (h_loc_9582 : 8 ∣ N)
    (hD : ((4 * N ^ 2) ^ (2 * g)).factorial * d * 16 = D) : frame_degree_condition g N d (c + D) := by
  intro K _ A σ U t u Ω T P a hK dim x s T₀ ker ha dense
  obtain ⟨e, rfl⟩ : ∃ e : Alg_100 →+* ℂ, e.comp (algebraMap K Alg_100) = σ := by
    let _ := σ.toAlgebra
    have : Algebra.IsAlgebraic ℚ Alg_100 := AlgebraicClosure.isAlgebraic ℚ
    have : Algebra.IsAlgebraic K Alg_100 := .tower_top (K := ℚ) K
    exact ⟨_, (IsAlgClosed.lift : Alg_100 →ₐ[K] ℂ).comp_algebraMap⟩
  replace x : AbelianUniformizationCondition (X := commuting_span_involution_bound A) t u := ⟨x.1, x.2, x.3, x.4⟩
  obtain ⟨R, hR⟩ := s.exists_continuous_linear_equiv_uniformization
  let j : V (Fin g) →+ BoundedCoefficientFamily (commuting_span_involution_bound A) e := (u.comp T.mulVecLin.toAddMonoidHom).comp R.toLinearEquiv.toAddMonoidHom
  have hj (a) : j a = u (T *ᵥ eve_101 Ω a) := by rw [← hR]; rfl
  have principal (l) : j (exists_kernel_vector_or_bounded_multiplier l) = 0 := (hj _).trans ((ker _).2 ⟨Sum.elim l.1 l.2, period_map_eq_mul_vec Ω (Sum.elim l.1 l.2)⟩)
  obtain ⟨L, _, le, deg, fix⟩ := exists_extension_finrank_le_1 (A := commuting_span_involution_bound A) (j := j) ⟨dim, s, ⟨fun a z => by
    obtain ⟨l, q⟩ := (ker _).1 ((hj a).symm.trans z)
    rw [← period_map_eq_mul_vec, ← hR] at q
    exact mem_lattice_iff_exists_embedding.2 ⟨_, R.injective q⟩, 1, one_ne_zero, fun l q => (mem_lattice_iff_exists_embedding.1 q).elim fun v q => by
      rw [one_smul, q, principal]⟩, U, t, u, T, x, T₀, hj⟩ principal N₀ h_loc_9582
  replace deg : finrank ℚ L ≤ D := deg.trans (hD ▸ by gcongr)
  have E := exists_projective_torus_embedding s (even_iff_two_dvd.2 (.trans (by decide) h_loc_9582)) N₀
  have mor (n : ℕ) : (j (n • a)).derivation_compatibility_of_realizations = specMap_1 (e.comp (algebraMap K Alg_100)) ≫ (n • P).derivation_compatibility_of_realizations := by
    rw [map_nsmul, hj]
    exact congrArg Eff_100.WittCoordinateLift.derivation_compatibility_of_realizations ((congrArg (n • ·) ha).trans (map_nsmul _ n P).symm)
  have value (b) : ∃ κ : ℂ, κ ≠ 0 ∧ exi_109 N Ω (N • b) = κ • weierstrass_root_parameters N Ω (eve_101 Ω b) := ⟨_, AdjointGeneratingTriple.ex_pow_succ_ne_zero _, by
    rw [← s.four_tuple_congr, ← Nat.cast_smul_eq_nsmul ℝ]
    exact funext fun c => generic_point_eq_orbit_eval s _ c⟩
  have rep (n : ℕ) : ∃ y, is_etale_polynomial_presentation (e.comp (algebraMap L Alg_100)) y (exi_109 N Ω (n • N • a)) := by
    obtain ⟨κ, infinite_place_bounds_1, q⟩ := value (n • a)
    obtain ⟨b, hb⟩ := Function.ne_iff.1 (E.2 (eve_101 Ω (n • a)))
    choose _ y hy using fun c => ComplexArithmetic.K.mem_range_of_fixed_by_aut_1 1 (e.comp (algebraMap L Alg_100)).fieldRange fun τ hτ =>
      fix τ (n • a) (fun x => hτ _ ⟨x, rfl⟩) (by
        rw [mor, ← Category.assoc, exists_dvd_of_box_dimension.spec_map_comp_2, embedding_comp_fixed fun z m => hτ _ ⟨⟨z, le m⟩, rfl⟩]) b c
    refine ⟨y, _, mul_ne_zero infinite_place_bounds_1 hb, (congrArg _ (smul_comm ..)).trans (q.trans (funext fun c => ?_))⟩
    rw [Pi.smul_apply, Pi.smul_apply, Function.comp_apply, hy, one_pow, pow_one, smul_eq_mul, smul_eq_mul, mul_assoc,
      mul_div_cancel₀ _ hb]
  choose y hy using rep
  let W := (T.toLinearEquiv' (T.invertibleOfIsUnitDet T₀.isUnit)).toContinuousLinearEquiv
  let o : PeriodValueModel g N L := ⟨Ω, N • a, _, y, s, hy, fun Q n hQ zero b => by
    obtain ⟨κ, -, q⟩ := value ((N : ℝ)⁻¹ • b)
    rw [← nsmul_inv_cast_smul N₀ b, q, eval_smul_of_homogeneous_ternary hQ, ← W.symm_apply_apply (eve_101 Ω _)]
    refine mul_eq_zero_of_right _ (number_field_chart_comparison (A := commuting_span_involution_bound A) (P := fun n : ℕ => (n • P :)) x
      (e.comp (algebraMap L Alg_100)) (E.1.comp W.symm.differentiable) (fun z => E.2 _) (fun τ z p q => ?_) dense
      (z := fun n => W (eve_101 Ω (n • a))) (fun n => (congrArg WittCoordinateLift.derivation_compatibility_of_realizations (hj _)).symm.trans (mor n)) hQ (fun n => ?_) _)
    · obtain ⟨z, rfl⟩ := W.surjective z
      obtain ⟨z, rfl⟩ := hR ▸ R.surjective z
      rw [Function.comp_apply, W.symm_apply_apply]
      exact fix τ z p (hj z ▸ q)
    · obtain ⟨κ, infinite_place_bounds_1, q⟩ := value (n • a)
      have := zero n
      rw [smul_comm, q, eval_smul_of_homogeneous_ternary hQ] at this
      rw [Function.comp_apply, W.symm_apply_apply]
      exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ infinite_place_bounds_1)⟩
  exact ⟨L, ‹_›, o, le_add_left deg, rfl, rfl, o.exists_period_matrix_height N₀ (.trans (by decide) h_loc_9582), fun η k =>
    (hc L o η deg trivial k).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 le_self_add) k.nonneg_of_invariant_approximation)⟩

theorem arithmetic_geometry_estimate : arithmetic_geometry_condition_10 := fun pow_dvd_of_mem_sup_span g N _ g₀ hN h_loc_9582 =>
  ((number_field_polynomial_condition_valid g N _ g₀ hN (.trans (by decide) h_loc_9582)).1 pow_dvd_of_mem_sup_span).elim fun _ hc =>
    ⟨_, hc.matrix_bound_of_analytic_bound (lt_of_lt_of_le (by unfold matrix_dimension_bound_1; positivity) hN).ne' h_loc_9582 rfl⟩

end NumberFieldEmbeddings_1
