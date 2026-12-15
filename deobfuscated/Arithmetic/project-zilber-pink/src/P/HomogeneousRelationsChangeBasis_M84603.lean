import P.ExistsRingMapsWithNilpotentImages_M22643
import P.MatrixBoundsOfEntrywiseApprox_M07585

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.period_coordinate_list
open Matrix RankedValueSpace RankedValueSpace.K RankedValueSpace.A RankedValueSpace.BoundedLieFiltration IsHypersurfacePresentation
open MvPolynomial (X)
open Ideal (mem_span_singleton)
variable {p : ℕ} {O K : Type} [CommRing O] [Field K]

theorem exists_prime_pow_mul_unit (pa : comm_ring_condition p O) (m : (differential_lie_comparison_reindex p O).IsMaximal) {a : O} (n : a ≠ 0) : ∃ (i : ℕ) (u : O), IsUnit u ∧ a = p ^ i * u := by
  have f : FiniteMultiplicity (p : O) a := by_contra fun h => n (eq_zero_of_forall_pow_dvd pa (FiniteMultiplicity.not_iff_forall.1 h))
  obtain ⟨c, h, k⟩ := f.exists_eq_pow_mul_and_not_dvd
  exact ⟨_, c, is_unit_of_not_dvd pa m k, h⟩
theorem is_domain_of_maximal_reindex (pa : comm_ring_condition p O) (m : (differential_lie_comparison_reindex p O).IsMaximal) : IsDomain O := by
  have : Nontrivial O := nontrivial_of_ne 1 0 fun h => m.ne_top ((Ideal.eq_top_iff_one _).2 (h ▸ zero_mem _))
  have : NoZeroDivisors O := ⟨fun {a b} h => or_iff_not_imp_left.2 fun n => by
    obtain ⟨i, u, v, rfl⟩ := exists_prime_pow_mul_unit pa m n
    exact ((pa.1.pow i).mul v.isRegular).1 (h.trans (mul_zero _).symm)⟩
  exact NoZeroDivisors.to_isDomain O
theorem dvd_or_dvd_of_maximal_reindex (pa : comm_ring_condition p O) (m : (differential_lie_comparison_reindex p O).IsMaximal) (a b : O) : a ∣ b ∨ b ∣ a := by
  by_cases h : a = 0
  · exact .inr (h ▸ dvd_zero b)
  by_cases k : b = 0
  · exact .inl (k ▸ dvd_zero a)
  obtain ⟨i, u, v, rfl⟩ := exists_prime_pow_mul_unit pa m h
  obtain ⟨j, u', v', rfl⟩ := exists_prime_pow_mul_unit pa m k
  exact (le_total i j).imp (fun l => v.mul_right_dvd.2 ((pow_dvd_pow _ l).mul_right _))
    fun l => v'.mul_right_dvd.2 ((pow_dvd_pow _ l).mul_right _)
theorem exists_valuation_subring_realization {ρ : O →+* LaurentSeries K} (pa : comm_ring_condition p O) (m : (differential_lie_comparison_reindex p O).IsMaximal) (ke : RingHom.ker ρ = differential_lie_comparison_reindex p O) :
    ∃ (F : Type) (_ : Field F) (ι : O →+* F) (𝒪 : ValuationSubring F), Function.Injective ι ∧
      ∀ x, x ∈ 𝒪 ↔ ∃ o, ρ o ∈ (zero_free_polydisc_iff_ring_bifiltration K).range ∧ ι o = x := by
  have := is_domain_of_maximal_reindex pa m
  have : ValuationRing O := { cond' := fun a b => (dvd_or_dvd_of_maximal_reindex pa m a b).elim (fun ⟨c, h⟩ => ⟨c, .inl h.symm⟩) fun ⟨c, h⟩ => ⟨c, .inr h.symm⟩ }
  let S := ((zero_free_polydisc_iff_ring_bifiltration K).range.comap ρ).map (algebraMap O (FractionRing O))
  have k : ∀ o, algebraMap O _ o ∈ S ∨ (algebraMap O _ o)⁻¹ ∈ S := fun o => by
    by_cases z : ρ o = 0
    · exact .inl ⟨o, ⟨0, (map_zero _).trans z.symm⟩, rfl⟩
    obtain ⟨u, rfl⟩ := is_unit_of_not_dvd pa m fun h => z (ke.ge (mem_span_singleton.2 h))
    exact (ValuationRing.isInteger_or_isInteger (PowerSeries K) (ρ u)).imp (fun h => ⟨_, h, rfl⟩)
      fun ⟨s, h⟩ => ⟨u⁻¹.1, ⟨s, h.trans (map_units_inv ρ u).symm⟩, map_units_inv _ u⟩
  refine ⟨FractionRing O, inferInstance, algebraMap _ _, ⟨S, fun x => ?_⟩, IsFractionRing.injective _ _, fun _ => Iff.rfl⟩
  obtain ⟨o, rfl⟩ | ⟨o, h⟩ := ValuationRing.isInteger_or_isInteger O x
  · exact k o
  · have := k o
    rw [h, inv_inv] at this
    exact this.symm
theorem degree_bound_of_polynomial_identity {s : PowerSeries K} {a : LaurentSeries K} (h : zero_free_polydisc_iff_ring_bifiltration K s * a ≠ 0) : a.order ≤ (zero_free_polydisc_iff_ring_bifiltration K s * a).order := by
  rw [HahnSeries.order_mul (left_ne_zero_of_mul h) (right_ne_zero_of_mul h), le_add_iff_nonneg_left]
  exact not_lt.1 fun l => left_ne_zero_of_mul h (HahnSeries.coeff_order_eq_zero.1 ((PowerSeries.coeff_coe s _).trans (if_pos l)))

theorem homogeneous_relations_change_basis (w : automorphic_norm_condition_1) (el : polynomial_integrality_principle) (exists_integral_regular_representation : subspace_weight_under_matrix_action) (hc : valuation_polynomial_hypothesis_1) (exists_valuation_comparison_family : valuation_polynomial_condition_4) (exists_unique_adic_variable_lift : prime_ideal_comparison_condition_1) : bounded_splitting_with_affine_relations := predicate_modus_ponens exists_integral_regular_representation <| predicate_modus_ponens hc <| predicate_modus_ponens exists_valuation_comparison_family <| predicate_modus_ponens exists_unique_adic_variable_lift <|
    determinant_equations_of_extension fun D 𝒞 p _ e _ h3 _ exists_unique_adic_variable_lift _ exists_valuation_comparison_family _ hc _ exists_integral_regular_representation N k M scaled_observable_family a m U φ I _ _ n a' κ V π x' g ⟨m', h_arg_9792, hm, integral_projection_criterion, F⟩ O K _ _ _ ρ z pa exists_injective_matrix_extension ke matrix_family_bilinear_form => by
  have homogeneous_relation_matrix : (differential_lie_comparison_reindex p O).IsMaximal := ke ▸ RingHom.ker_isMaximal_of_surjective ρ exists_injective_matrix_extension
  have p0 : (p : O) ∈ RingHom.ker ρ := ke.ge (Ideal.mem_span_singleton_self _)
  obtain ⟨Q, _, ι, 𝒪, weighted_polynomial_degree, h_arg_8175⟩ := exists_valuation_subring_realization pa homogeneous_relation_matrix ke
  have stable_under_fiber_extension := exists_nonarchimedean_approximation w e.toLoc
  have : CharZero e.W := (e.w.V.subtype.comp e.ι).charZero
  have : CharZero Q := charZero_of_injective_ringHom (f := ι.comp (z.comp V.j))
    (weighted_polynomial_degree.comp (injective_of_saturated (saturated_of_maximal stable_under_fiber_extension.2.2.1 homogeneous_relation_matrix.ne_top _) stable_under_fiber_extension.2.1 pa.1))
  have : CharP K p := (CharP.charP_iff_prime_eq_zero prod_vars_is_homogeneous).2 ((algebraMap K (LaurentSeries K)).injective (by
    rw [map_natCast, map_zero, ← map_natCast ρ]; exact p0))
  have P := exists_valuation_comparison_family M scaled_observable_family a m a' m' N κ V _ x' _ F
  have exists_integral_regular_representation := exists_integral_regular_representation _ N a m a' m' κ _ V.j (π.comp I.x) x' (g * n.map V.j * I.e.map π)
  have H := ((exists_integral_regular_representation.2 P.1).2.1 V.pad).1
  obtain ⟨i, f, o, -⟩ := e.integral_matrix_bound_data.fn _ a' m'
  have f1 : x' (f i) = 1 := sub_eq_zero.1 (by
    simpa [val] using H (X (.inr (.inl (f i))) - 1) fun α y ξ coordinate_values Γ ⟨_, _, _, _, _, u, _⟩ => by simp [val, frame_coordinate_eval_eq_one o u])
  obtain ⟨T, hT, t⟩ := ((hc M scaled_observable_family a m a' m' N κ).2 Q _ _ _ _ ((exists_integral_regular_representation.1 Q (ι.comp z)).1 H)).2.2 i f 𝒪 o fun r => (h_arg_8175 _).2 ⟨_, matrix_family_bilinear_form r, rfl⟩
  obtain ⟨b, combine_algebra_blocks, c, com_124, η, η', g₁, g₂, ξ, ζ, o₁, o₂, e₁, e₂⟩ := e.integral_matrix_bound_data.analytic_at_orbit_coordinates _ a' m' i f o K (ρ.comp (z.comp x')) ⟨T, hT, fun l u => by
    have k : ∀ l', ∃ s, ρ (z (x' (f l'))) = zero_free_polydisc_iff_ring_bifiltration K s * ρ (z (x' (f l))) := fun l' => by
      obtain ⟨r, ⟨s, h⟩, v⟩ := (h_arg_8175 _).1 ((t l u).2 l')
      refine ⟨s, ?_⟩
      rw [h, ← map_mul]
      exact congrArg ρ (weighted_polynomial_degree (((map_mul ι _ _).trans ((eq_div_iff (t l u).1).1 v)).symm))
    refine ⟨fun h => ?_, fun l' h => ?_⟩
    · obtain ⟨s, k⟩ := k i
      rw [f1, map_one, map_one, show ρ (z (x' (f l))) = 0 from h, mul_zero] at k
      exact one_ne_zero k
    · obtain ⟨s, k⟩ := k l'
      exact (degree_bound_of_polynomial_identity (k ▸ h)).trans_eq (congrArg _ k.symm)⟩
  let q := RingHom.quotientKerEquivOfSurjective exists_injective_matrix_extension
  obtain ⟨ζ₁, ⟨map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩, -⟩ := el p _ _ O η prod_vars_is_homogeneous ⟨c.aeval_mem_span_of_quotient_span, c.tendsto_of_completion_fixed⟩ (exists_unique_adic_variable_lift M scaled_observable_family c com_124 M scaled_observable_family a' m' η g₁ 1 ⟨1, Nat.coprime_one_left p, orbit_approximation_even_scale⟩ o₁)
    (RingHom.ker ρ) (ke ▸ pa.2) p0 (z.comp x') (q.symm.toRingHom.comp ξ)
    (RingHom.ext fun r => q.symm_apply_eq.2 (RingHom.congr_fun e₁ r))
  have def_101 : integral_matrix_polynomial_bound.pairing_condition_of_abs_det_le (1 : matrix_transformation_group D.n).1 = 1 := det_bound_one
  obtain ⟨V', π', ζ', z', h', v1, v2, -, F'⟩ := P.2.2.2.2.2.2 b combine_algebra_blocks c com_124 1 (one_mem _) η g₁ η' g₂ o₁ (def_101 ▸ o₂) O z ζ₁ pa.2 determinant_product_equations_of_fintype
  rw [def_101, endpoint_order_one, one_mul, Matrix.map_mul, Matrix.map_mul, ← mul_assoc, ← mul_assoc, Matrix.map_map, ← RingHom.coe_comp, h'.1] at F'
  refine ⟨V', z', b, π', _, _, h', ⟨combine_algebra_blocks, h_arg_9792, hm.comp h', ?_, F'⟩, v1, fun r => ⟨ζ r, ?_⟩⟩
  · rw [Units.val_mul, coe_units_inv]
    exact (siegel_arithmetic_action_mul (map_aeval_matrix (siegel_arithmetic_action_mul (exists_bounded_projective_scaling (automorphism_and_bifiltration o₂).1) (eval_fixed_of_mem (exists_bounded_projective_scaling (automorphism_and_bifiltration o₁).1))) _) (map_aeval_matrix (exists_bounded_projective_scaling integral_projection_criterion) _)).1
  · rw [← RingHom.comp_assoc, v2]
    exact (RingHom.congr_fun e₂ r).symm.trans (q.symm_apply_eq.1 (RingHom.congr_fun map_zeta_ratio_inv_action (η' r)).symm)

end finite_scale_index.period_coordinate_list
