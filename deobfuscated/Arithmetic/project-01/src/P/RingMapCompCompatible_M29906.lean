import P.NineDvdDegreeBoundFactorial_M01233
import P.NumberFieldProperties_M87384
import P.PeriodFunctionNeg_M95308
import P.ComputabilityProperty_M26467
import P.ConeConditionOfPrimeWindows_M32043
import P.IntegralPeriodPairing_M95260

namespace NumberFieldEmbeddings_1

open Eff_100 ComplexArithmetic.K MvPolynomial CategoryTheory AlgebraicGeometry Matrix NumberField

open private FlatGradedFrame.integral_period_pairing from P.IntegralPeriodPairing_M95260 in
theorem Com_100.exists_equivariant_polarization {K : Equ_100} [NumberField K] {A : Abe_100 K} {e g} (F : Com_100 A e g) {χ}
    (hχ : equivariant_character_condition χ) : ∃ E k, k ≠ 0 ∧ IsPolarizationOfExponent F.complex E k ∧ ∀ s, integral_matrix_pair_condition (F.law s) (χ s) E E := by
  obtain rfl := F.dim_eq
  have x : PairedCoreHypotheses.AbelianUniformizationCondition (X := finite_place_sum.ControlledFiberMap.commuting_span_involution_bound A) F.parameter F.exp := ⟨F.exp_parameter_spec.1, F.exp_parameter_spec.2, F.exp_parameter_spec.3, F.exp_parameter_spec.4⟩
  obtain ⟨H, pos, int⟩ := DualLieFrames.T.local_section_differential x (PairedCoreHypotheses.submodule_topology_property _ _ _ _ _ _ x)
  have mem (a) : F.exp (F.period.col a) = 0 := (F.kernel _).2 ⟨Pi.single a 1, (mulVec_single_one _ a).symm.trans
    (congrArg _ (funext fun i => by simp [Pi.single_apply]))⟩
  obtain ⟨E, hE⟩ := FlatGradedFrame.integral_period_pairing F.flat_graded_frame pos fun a b => int _ (mem a) _ (mem b)
  exact (arithmetic_scheme_condition_holds_3 K A e _ F χ hχ E 0 hE).exists_equivariant_polarization

theorem number_field_property_holds : number_field_extension_hypothesis_2 := by
  refine ⟨fun g hg => ⟨16 * matrix_dimension_bound_1 g, hg, by omega, dvd_mul_right _ _⟩, fun K _ A e => ?_⟩
  obtain ⟨⟨χ, hχ⟩, h⟩ := residue_matrix_bound_1 K
  obtain ⟨F⟩ := (h A e).1
  obtain ⟨D, k, k₀, hD, inv⟩ := F.exists_equivariant_polarization hχ
  exact ⟨k, fun N => field_extension_condition_holds K A e _ F χ D k N hχ hD k₀ inv⟩

variable {K : Equ_100} {A : Abe_100 K} {σ : K →+* ℂ} {e : Alg_100 →+* ℂ} {g k N m : ℕ}

private theorem ring_map_comp_compatible {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R''] {i : K →+* R} {i' : K →+* R'}
    {i'' : K →+* R''} {ψ : R →+* R'} {ψ' : R' →+* R''} {χ : R →+* R''} (w : ψ'.comp ψ = χ) (h : ψ.comp i = i')
    (h' : ψ'.comp i' = i'') (h'' : χ.comp i = i'') (P : WittCoordinateLift A i) :
    WittCoordinateLift.map A ψ' h' (WittCoordinateLift.map A ψ h P) = WittCoordinateLift.map A χ h'' P := finite_place_sum.ThetaLevelHypotheses.ring_hom_comp_compatible (A := finite_place_sum.ControlledFiberMap.commuting_span_involution_bound A) w h h' h'' P

private theorem witt_lift_map_id (P : WittCoordinateLift A σ) : WittCoordinateLift.map A (RingHom.id ℂ) σ.id_comp P = P := WittCoordinateLift.ext (by
  change specMap_1 (RingHom.id ℂ) ≫ P.derivation_compatibility_of_realizations = _
  simp [specMap_1])

private theorem AbelianUniformizationData.homogeneous_eval_map_eq_zero_iff (X : AbelianUniformizationData A σ g k N m) {τ : ℂ →+* ℂ} {h : τ.comp σ = σ} {x x'}
    (move : WittCoordinateLift.map A τ h (X.exists_ring_model_of_galois_rat_func x) = X.exists_ring_model_of_galois_rat_func x') {Q : MvPolynomial (Fin m) ℂ} {n : ℕ} (hQ : Q.IsHomogeneous n) :
    eval (X.form · x') (map τ Q) = 0 ↔ eval (X.form · x) Q = 0 := by
  obtain ⟨κ, infinite_place_bounds_1, q⟩ := (X.presentation_iff_form τ h (P := X.exists_ring_model_of_galois_rat_func x) (X.exists_derivation_test_family x) x').1 move
  rw [q, eval_smul_of_homogeneous_ternary (hQ.map τ), mul_eq_zero_iff_left (pow_ne_zero n infinite_place_bounds_1), ← map_eval, map_eq_zero]

open private etale_solution_descent from P.ExistsAffineRatioCover_M64154 in
private theorem AbelianUniformizationData.witt_lift_condition_of_even [NumberField K] (X : AbelianUniformizationData A (e.comp (algebraMap K Alg_100)) g k N m)
    (N₀ : N ≠ 0) (hN : Even N) {P : WittCoordinateLift A (RingHom.id K)} (off : witt_coordinate_lift_id_condition P) : witt_lift_compatibility P := by
  intro O h_loc_21430
  obtain ⟨a, ha⟩ := X.galois_model_surjective (WittCoordinateLift.map A _ (RingHom.comp_id _) P)
  let c := X.exists_curve_derivation_bound
  refine (etale_solution_descent ⟨c.1, c.2, c.3, c.4, c.5, c.6, c.7, c.8⟩ (u := fun x => (X.exists_ring_model_of_galois_rat_func x).hom)
    X.galois_model_surjective X.exists_derivation_test_family (z := (· • a)) (fun Q n hQ zero w => by_contra fun ne => ?_) h_loc_21430).imp fun j hj => ?_
  swap
  · rw [map_nsmul, ha, ← map_nsmul] at hj
    exact fun x _ => Subsingleton.elim (specMap_1 (e.comp (algebraMap K Alg_100)) default) x ▸
      hj (Set.mem_univ (default : Spec (.of ℂ)))
  have n₀ : n ≠ 0 := by
    rintro rfl
    have e (x) : eval x Q = eval 0 Q := by simpa using (eval_smul_of_homogeneous_ternary hQ 0 x).symm
    exact ne ((e _).trans ((e _).symm.trans (zero 0)))
  let S := (fun Q x => eval (X.form · x) Q) '' {Q | Q.IsHomogeneous n ∧ ∀ j : ℕ, eval (X.form · (j • a)) Q = 0}
  have fix (τ : ℂ →+* ℂ) (h) : WittCoordinateLift.map A τ h (X.exists_ring_model_of_galois_rat_func a) = X.exists_ring_model_of_galois_rat_func a := by
    rw [ha]
    exact ring_map_comp_compatible h _ _ _ P
  have key {τ : ℂ →+* ℂ} {h x x'} (move : WittCoordinateLift.map A τ h (X.exists_ring_model_of_galois_rat_func x) = X.exists_ring_model_of_galois_rat_func x') (z : ∀ F ∈ S, F x' = 0) :
      ∀ F ∈ S, F x = 0 := by
    rintro _ ⟨G, ⟨hG, G₀⟩, rfl⟩
    exact (X.homogeneous_eval_map_eq_zero_iff move hG).1 (z _ ⟨_, ⟨hG.map τ, fun j => (X.homogeneous_eval_map_eq_zero_iff (h := h)
      (by rw [map_nsmul, map_nsmul, fix]) hG).2 (G₀ j)⟩, rfl⟩)
  have k₀ := X.ne_zero
  have int_109 (x) : X.exists_ring_model_of_galois_rat_func x ∈ X.exists_ring_model_of_galois_rat_func '' {x | ∀ F ∈ S, F x = 0} ↔ ∀ F ∈ S, F x = 0 :=
    ⟨fun ⟨_, z, q⟩ => key ((witt_lift_map_id _).trans q.symm) z, fun z => ⟨x, z, rfl⟩⟩
  obtain ⟨p, δ, hp, p₁, δ₀, exists_bounded_rational_representation, ⟨x, hx⟩, der_100⟩ := weighted_frame_common_zero_condition X.exi_130 (even_two_mul k)
    (by positivity) (S := S) (q := n * N ^ 2) (by
      rintro _ ⟨G, hG, rfl⟩
      exact Wei_100.eval_binary_form X.weighted_frame_of_homogeneous_eval hG.1) (by positivity) ⟨_, ⟨Q, ⟨hQ, zero⟩, rfl⟩, Function.ne_iff.2 ⟨w, ne⟩⟩
    (a := a) (by
      rintro _ ⟨G, hG, rfl⟩
      exact hG.2) X.galois_model_surjective (fun l => by
      rw [Nat.cast_mul, mul_smul, Nat.cast_smul_eq_nsmul, map_nsmul, X.map_smul_lattice_eq_zero, smul_zero]) int_109
  obtain ⟨B, φ, sub, lt, mem⟩ := X.uniformization_lattice_relation N₀ hN hp p₁ δ₀ exists_bounded_rational_representation fun τ h => by
    have h' : (τ.symm : ℂ →+* ℂ).comp _ = _ := RingHom.ext fun z => τ.symm_apply_eq.2 (RingHom.congr_fun h z).symm
    have left (y) := (ring_map_comp_compatible (A := A) τ.symm_comp h h' _ y).trans (witt_lift_map_id y)
    refine der_100 ((WittCoordinateLift.map A _ h).toAddEquiv (WittCoordinateLift.map A _ h') (AddMonoidHom.ext left) (AddMonoidHom.ext fun y =>
      (ring_map_comp_compatible τ.comp_symm h' h _ y).trans (witt_lift_map_id y))) (fix _ h) fun y => ?_
    obtain ⟨y, rfl⟩ := X.galois_model_surjective y
    obtain ⟨y', q⟩ := X.galois_model_surjective (WittCoordinateLift.map A _ h (X.exists_ring_model_of_galois_rat_func y))
    rw [AddMonoidHom.toAddEquiv_apply, ← q, int_109, int_109]
    exact ⟨key q.symm, key ((congrArg (WittCoordinateLift.map A _ h') q).trans (left _))⟩
  exact off B φ δ sub (lt.trans_eq X.dim_eq.symm) δ₀ (mem _ x (by rw [ring_map_comp_compatible rfl _ _ (RingHom.comp_id _), map_nsmul, ← ha, hx]))

theorem number_field_geometric_property_1 : number_field_descent_condition_4 := by
  intro K _ A P
  have := AlgebraicClosure.isAlgebraic ℚ
  let e : Alg_100 →+* ℂ := (IsAlgClosed.lift : Alg_100 →ₐ[ℚ] ℂ)
  refine ⟨fun off => ?_, fun simple infinite B φ n sub lt n₀ ⟨Q, hQ⟩ => ?_⟩
  · obtain ⟨k, h⟩ := number_field_property_holds.2 K A e
    obtain ⟨m, ⟨X⟩⟩ := h 16 (by decide) dvd_rfl
    exact X.witt_lift_condition_of_even (by decide) (by decide) off
  obtain ⟨U, t, u, hu⟩ := exists_additive_base_change B (e.comp (algebraMap K Alg_100))
  have : IsEmpty (Fin (dim B)) := simple B φ sub lt ▸ inferInstance
  obtain rfl : Q = 0 := PairedCoreHypotheses.point_map_injective (finite_place_sum.ControlledFiberMap.commuting_span_involution_bound B) e rfl (hu.surj.subsingleton.elim _ _)
  exact infinite (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨n, n₀.bot_lt, PairedCoreHypotheses.point_map_injective (finite_place_sum.ControlledFiberMap.commuting_span_involution_bound A)
    (algebraMap K Alg_100) rfl (hQ.symm.trans ((map_zero φ).trans (map_zero _).symm))⟩)

open denominator_number_field_valuation_condition in
theorem abelian_variety_bound_of_level {e : ℕ → ℕ} {C : ℕ → ℕ → ℕ} (h : NumberFieldPolynomials_2.degree_coefficient_bounds e C) {b n : ℕ} [NumberField K]
    (deg : Module.finrank ℚ K ≤ min b n) (scaled_ball_mean_le_integral : (discr K).natAbs ≤ n) (good : abelian_variety_bound b n A) (i : Alg_100 →+* ℂ)
    (N₀ : N ≠ 0) (hN : 16 ∣ N) : ∃ m, Nonempty (AbelianUniformizationData A (i.comp (algebraMap K Alg_100)) (dim A)
      (field_degree_bound_1 b (field_complexity_bound b n (recursive_integrality_bound e C b))).factorial N m) := by
  obtain ⟨⟨χ, hχ⟩, frames⟩ := residue_matrix_bound_1 K
  obtain ⟨F⟩ := (frames A i).1
  obtain ⟨E, hE, inv⟩ := (bounded_field_complexity_of_integrality_bound e C h b n _ le_rfl).polarization_single_add_sub K A i _ F (le_min_iff.1 deg).1 good.1
    ⟨(le_min_iff.1 deg).2, scaled_ball_mean_le_integral⟩ good.2 χ hχ
  exact field_extension_condition_holds K A i _ F χ E _ N hχ hE (Nat.factorial_ne_zero _) inv N₀ hN

end NumberFieldEmbeddings_1
