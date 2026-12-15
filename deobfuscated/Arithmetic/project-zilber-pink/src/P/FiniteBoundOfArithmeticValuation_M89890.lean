import P.IntegralFieldRealization_M64320
import P.CurvePointVanishingOfFiberHypotheses_M07487
import P.CoordinateExtensionality_M29533
import P.WeightedProductPosAndBound_M69756
import P.ExistsMonicDivisionDegreeBound_M25418
import P.LeExpandedBoundOfLevelLe_M09462

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.PolynomialSpan_4.PolynomialIndex
open finite_scale_index finite_scale_index.IsHypersurfacePresentation MvPolynomial PolynomialMethods.PadicComplexRealization
open IntegralExtensionTheory (PeriodGrowthBounds)
open K (ScaleDominates HasBoundedRelationComplexity coordinate_row_pairing quotient_mem_of_not_exceptional o097893)

theorem finite_bound_of_arithmetic_valuation (lv : finite_scale_index.F.CanonicalHeights_1) (fr : RationalBoxApproximation.weighted_irreducibility_automorphism_condition) (ho : RationalBoxApproximation.analytic_differential_condition_7) (zero_free_polydisc_iff_ring_bifiltration : RationalBoxApproximation.analytic_differential_condition_15) (eval_eq_zero_of_mapped_theta_vanishing : K.minimal_prime_count_and_generator_bounds) (fl : K.power_series_valuation_hypothesis) (arithmetic_valuation_condition_holds : K.arithmetic_valuation_condition) : bounded_forms_realizing_point_cones := fun b B => by
  obtain ⟨-, -, ζ, a1, -, -, a3, -⟩ := fl _ {z | is_dependent_over_set ((coordinate_row_pairing B).arithmetic_function_family_of_intertwining 14) z} ((coordinate_row_pairing B).definable_vector_combination 14) fun _ h => h
  refine ⟨ζ, fun D Γ le w ι _ Z r e com_109 l ⟨exists_valuation_comparison_family, sep, ⟨S, s1, s2⟩, bounded_polynomial_projection⟩ reg => ?_⟩
  have weighted_product_pos_and_bound := fun G : MvPolynomial (Fin r) ℂ => weighted_product_pos_and_bound (c := (coordinate_row_pairing B).arithmetic_function_family_of_intertwining 15) (G := G) arithmetic_valuation_condition_holds a3 (o097893 (coordinate_row_pairing B) _ 20) (o097893 (coordinate_row_pairing B) _ 20)
  have : ScaleDominates (coordinate_row_pairing B) (Fintype.card ι) 0 := ⟨((Fintype.card_congr e).symm.trans (Fintype.card_fin r)).trans_le (le_of_add_le_right l)⟩
  have d' : bounded_automorphy_condition ((coordinate_row_pairing B).arithmetic_function_family_of_intertwining 5) fun p : Unit × (ι → ℂ) => p.2 ∈ PeriodGrowthBounds D.X Z :=
    (((HasBoundedRelationComplexity.reindex_bounded_family (s := coordinate_row_pairing B) bounded_polynomial_projection).comp (Unit × (ι → ℂ)) (·.2) _).up (by decide)).h
  have I : vanishingIdeal ℂ (PeriodGrowthBounds D.X Z) = Ideal.span {f ∈ vanishingIdeal ℂ (PeriodGrowthBounds D.X Z) | ZeroFreePolydisc ((coordinate_row_pairing B).arithmetic_function_family_of_intertwining 14) f} :=
    ((eval_eq_zero_of_mapped_theta_vanishing Unit ι _ _ () ((coordinate_row_pairing B).definable_vector_combination 5) (o097893 (coordinate_row_pairing B) _ 5) (o097893 (coordinate_row_pairing B) _ 5) d').2 _ (Set.mem_insert _ _)).2 fun j => j.elim
  obtain ⟨d, d0, has_deriv_at_linear_exp_action, up, exi_145⟩ := RationalBoxApproximation.PadicComplexRealization.coordinate_extensionality lv fr ho le
  choose θ f1 f2 using fun s => exi_145 _ _ (exists_valuation_comparison_family (e s)).1 (exists_valuation_comparison_family (e s)).2.1 (exists_valuation_comparison_family (e s)).2.2
  have res : ∀ y (t : ℂ), (t • Z y ∘ e) ∘ e.symm = t • Z y := fun y t => funext fun i => congrArg (t * Z y ·) (e.apply_symm_apply i)
  have wei_121 := fun y F h => pow_ne_zero w (d0 y F h)
  have map_ring_bifiltration_exp_mul_exp : ∀ y F, IntegralDifferentialBasis D.L D.y₀ y F → (θ · F) = (d F ^ w)⁻¹ • Z y ∘ e := fun y F h =>
    funext fun s => (f2 s y F h).trans (div_eq_inv_mul _ _)
  have cn : ∀ W x, x ∈ con_100 D.L D.y₀ θ W ↔ ∃ y ∈ W, y ∈ D.X ∧ ∃ t : ℂ, t ≠ 0 ∧ x = t • Z y ∘ e := fun W x =>
    ⟨fun ⟨y, a, F, h, s, s0, e⟩ => ⟨y, a, h.1, _, mul_ne_zero s0 (inv_ne_zero (wei_121 y F h)), by rw [mul_smul, ← map_ring_bifiltration_exp_mul_exp y F h]; exact e⟩,
      fun ⟨y, a, u, t, t0, e⟩ => (has_deriv_at_linear_exp_action y u).elim fun F h => ⟨y, a, F, h, _, mul_ne_zero t0 (wei_121 y F h), funext fun s => by
        rw [e, f2 s y F h, mul_assoc, mul_div_cancel₀ _ (wei_121 y F h)]; rfl⟩⟩
  have nz : ∀ y ∈ D.X, ∀ t : ℂ, t ≠ 0 → ∃ p ∈ S, (t • Z y ∘ e) (e.symm p) ≠ 0 := fun y u t t0 => (s1 y u).imp fun p h =>
    ⟨h.1, (congrFun (res y t) p).trans_ne (mul_ne_zero t0 h.2)⟩
  choose H h1 h2 using fun s => weighted_product_pos_and_bound (X s) (AckermannBounds_1.zero_free_polydisc_variable (PolynomialMethods.K.P.exists_rescaled_parameter_bounds ((coordinate_row_pairing B).definable_vector_combination 14)) s)
  have block_diagonal_adjoint := AckermannBounds_1.le_expanded_bound_of_level_le 20 b
  refine ⟨θ, ⟨(le_of_add_le_right l).trans block_diagonal_adjoint, ⟨w, com_109, (le_of_add_le_left l).trans block_diagonal_adjoint, f1, fun j f hf x hx => ?_⟩, fun h => ?_,
    fun J a J' a' h => ?_, frame_root_cubic_eq_zero (AckermannBounds_1.is_dependent_over_set_mono_1 a1 ((coordinate_row_pairing B).up (i := 15) (j := 20))),
    {H | PolynomialExpressionBound (A 20 b) H ∧ ∀ y ∈ D.X, ∀ t : ℂ, t ≠ 0 → aeval (fun o => o.elim ζ (t • Z y ∘ e)) H = 0}, (H ∘ e.symm) '' S, ?_,
    Set.ext fun x => (cn _ x).trans ⟨?_, ?_⟩⟩, fun y u => Set.ext fun x => (cn _ x).trans
      ⟨fun ⟨y, a, _, k⟩ => ⟨y, a, k⟩, fun ⟨y, a, k⟩ => ⟨y, a, a.symm ▸ u, k⟩⟩⟩
  · obtain ⟨y, -, u, t, t0, rfl⟩ := (cn _ _).1 hx
    obtain ⟨φ, a, c⟩ := up f _ hf
    obtain ⟨i, P, Q, p, q, n, h⟩ := reg j φ ((zero_free_polydisc_iff_ring_bifiltration D _ le).1 ⟨_, a⟩) a.2.1 y u
    refine ⟨i, rename e.symm P, rename e.symm Q, p.rename_isHomogeneous, q.rename_isHomogeneous, ?_, fun J F hF => ?_⟩
    · rw [eval_rename, res, is_admissible_matrix.homogeneous_ideal_vanishes_smul q]
      exact mul_ne_zero (pow_ne_zero _ t0) n
    have v := wei_121 J F hF
    rw [map_ring_bifiltration_exp_mul_exp J F hF, eval_rename, eval_rename, res, is_admissible_matrix.homogeneous_ideal_vanishes_smul p, is_admissible_matrix.homogeneous_ideal_vanishes_smul q, ← h J hF.1, ← c J F hF, pow_mul, pow_add, inv_pow _ j]
    generalize d F ^ w = z at v ⊢
    field_simp
  · obtain ⟨y, -, u, t, t0, e0⟩ := (cn _ _).1 h
    obtain ⟨p, -, n⟩ := nz y u t t0
    exact n (congrFun e0 _).symm
  · obtain ⟨y, hy, -, t, t0, e1⟩ := (cn _ _).1 (h.ge ((cn _ _).2 ⟨J', rfl, a', 1, one_ne_zero, rfl⟩))
    rw [show y = J from hy] at e1
    exact sep J a J' a' ⟨t, t0, (one_smul ℂ _).symm.trans ((res J' 1).symm.trans ((congrArg (· ∘ e.symm) e1).trans (res J t)))⟩
  · rintro _ (h | ⟨i, -, rfl⟩)
    exacts [h.1, h1 _]
  · rintro ⟨y, -, u, t, t0, rfl⟩
    exact ⟨fun H h => h.2 y u t t0, (nz y u t t0).elim fun p n => ⟨_, ⟨p, n.1, rfl⟩, (h2 _ _).not.2 ((eval_X _).trans_ne n.2)⟩⟩
  · rintro ⟨h, _, ⟨p, m, rfl⟩, n⟩
    have g : vanishingIdeal ℂ (PeriodGrowthBounds D.X Z) ≤ RingHom.ker (eval (x ∘ e.symm)) := I.trans_le (Ideal.span_le.2 fun f v =>
      let ⟨H, s, k⟩ := weighted_product_pos_and_bound _ (AckermannBounds_1.zero_free_polydisc_rename e.symm.injective v.2)
      (eval_rename _ _ _).symm.trans ((k x).1 (h H ⟨s, fun y u t t0 => (k _).2 (by
        rw [eval_rename, res]; exact v.1 _ ⟨y, u, t, t0, rfl⟩)⟩)))
    obtain ⟨y, u, t, t0, k⟩ := s2 (x ∘ e.symm) ⟨p, m, (eval_X (f := x) (e.symm p)).symm.trans_ne ((h2 (e.symm p) x).not.1 n)⟩ fun i P q z => g (by
      rintro _ ⟨y, u, t, -, rfl⟩
      exact (is_admissible_matrix.homogeneous_ideal_vanishes_smul q t _).trans (mul_eq_zero_of_right _ (z y u)))
    exact ⟨y, u, u, t, t0, funext fun s => (congrArg x (e.symm_apply_apply s)).symm.trans (congrFun k (e s))⟩

theorem mat_100 : polynomial_degree_condition_11 := by
  classical
  rintro n L J r θ Λ R ζ Γ V ⟨-, ⟨k, com_109, -, -, h⟩, -⟩ le ⟨T, t, e⟩
  obtain ⟨𝒢, g⟩ : (vanishingIdeal ℂ (con_100 L J θ V)).FG := IsNoetherian.noetherian _
  obtain ⟨d, K, shifted_commutator_sandwich_eq_zero, mul_106⟩ := IntegralExtensionTheory.IntegralExtension_4.exists_bounded_field_containing_finset (insert ζ (𝒢.biUnion coeffs))
  refine ⟨𝒢.sup totalDegree, d, K, shifted_commutator_sandwich_eq_zero, mul_106 _ (Finset.mem_insert_self _ _), 𝒢, fun G m =>
    ⟨Nat.cast_le.2 (Finset.le_sup (f := totalDegree) m), fun ν => ?_⟩, Set.ext fun y => ⟨fun w => ⟨(e.subset w).1, ?_⟩,
      fun w => e.superset ⟨w.1, fun f m B u => ?_⟩⟩⟩
  · by_cases z : G.coeff ν = 0
    · exact z ▸ K.zero_mem
    · exact mul_106 _ (Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨G, m, coeff_mem_coeffs ν z⟩))
  · rintro G m x ⟨_, rfl, v⟩
    exact g.le (Ideal.subset_span m) x ⟨_, w, v⟩
  obtain ⟨j, a⟩ := t f m
  obtain ⟨C, c⟩ := a.bdd
  have x : (θ · B) = fun i => 1 * θ i B := funext fun _ => (one_mul _).symm
  obtain ⟨i, P, Q, p, -, z, q⟩ := h j (f ^ k) ⟨a.holo.pow k, fun J B u g d => by
      rw [pow_mul']; exact (mul_pow _ _ _).symm.trans (congrArg (· ^ k) (a.wt J B u g d)), fun γ v J B u => congrArg (· ^ k) (a.inv γ (le v) J B u),
    C ^ k, fun J B u => by
      rw [Pi.pow_apply, norm_pow, pow_right_comm, pow_mul', ← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (c J B u) k⟩ (θ · B) ⟨y, w.1, B, u, 1, one_ne_zero, x⟩
  have : P ∈ RingHom.ker (eval (θ · B)) := (g.ge.trans (Ideal.span_le.2 fun G m => w.2 G m _ ⟨y, rfl, B, u, 1, one_ne_zero, x⟩)) (by
    rintro _ ⟨y', v, B', u', s, -, rfl⟩
    refine (is_admissible_matrix.homogeneous_ideal_vanishes_smul p s (θ · B')).trans (mul_eq_zero_of_right _ ?_)
    rw [← q y' B' u', Pi.pow_apply, (e.subset v).2 f m B' u', zero_pow com_109.ne', zero_mul])
  exact pow_eq_zero_iff com_109.ne' |>.1 ((mul_eq_zero.1 ((q y B u).trans this)).resolve_right z)
end PolynomialMethods.PolynomialSpan_4.PolynomialIndex
