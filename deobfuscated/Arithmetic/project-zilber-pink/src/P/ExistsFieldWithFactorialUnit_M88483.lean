import P.NormKroneckerEqMul_M64944
import P.DifferentialGeneratingSystem_M58570

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.growth_subalgebra
open Matrix finite_scale_index finite_scale_index.L finite_scale_index.growth_subalgebra
open multivariate_polynomial_analytic_hypothesis (WeightedLieBasis)
open binary_lie_comparison_property (SeparatedWeightBounds Mat_100 complex_vector_locus)
variable {N l R : ℕ} {H : WeightedLieBasis N l}

theorem normalized_weight_coordinates_of_equiv {K : Type} [Field K] {w : complex_vector_locus l} {g g' : transform_compatible N K} (s : Com_101 H w g g') (δ : SeparatedWeightBounds H K) {r : Fin N → Fin N}
    (e : ∀ a, H.wt (r a) = w (H.wt a)) : NormalizedWeightCoordinates H H r g' :=
  have m := s.mon.exi_104 s.inv
  have i : g' * g = 1 := mul_eq_one_comm.1 s.inv
  ⟨δ, s.hm.exi_104 s.inv, fun a p =>
    have z : H.wt (r a) ≠ 0 := fun z => p (w.map_eq_zero_iff.1 ((e a).symm.trans z))
    have c := m.homogeneous_gradient_estimate z (i := a) (by rw [e, w.symm_apply_apply])
    ⟨z, let ⟨b, f⟩ := binary_lie_comparison_property.exists_ne_zero_in_column i (r a); not_not.1 (mt (c b) f) ▸ f, c, fun j f => m a j fun u =>
      f (H.one _ _ (by rw [e, u, w.apply_symm_apply]) z).symm⟩,
  fun a j p q => m a j fun u => q (w.symm.map_eq_zero_iff.1 (u.symm.trans p)), fun a k p => by
    have := congrFun₂ i a a
    rwa [mul_apply, Finset.sum_eq_single_of_mem (r a) (Finset.mem_univ _) fun c _ u => by rw [s.mon.homogeneous_gradient_estimate (by simp [p]) (e a) c u, mul_zero],
      s.isi_100 _ a k p (e a), mul_one, one_apply_eq] at this⟩
theorem exists_field_with_factorial_unit (σ : Std H) (s : Sc R H.L) (h : 99 ≤ R) {w : complex_vector_locus l} (d : ∀ b, ∃ a, H.wt a = w (H.wt b)) (c : ℕ) (e : CompatibleLevelOperators R 6 ≤ c) : ∃ δ δ' : transform_compatible N ℤ,
    (∃ (k : Type) (_ : Field k), IsUnit (c.factorial : k) ∧ ∃ g g' : transform_compatible N k, Com_101 H w g g') →
      ∀ (A : Type) [CommRing A] (r : A), c.factorial * r = 1 → Com_101 H w (scaled_from_cols_weight_le r δ) (scaled_from_cols_weight_le r δ') := by
  choose r hr using d
  obtain ⟨D', δ', evr_100, blm_100, def_100⟩ := den σ s s h r
  have residue_comparison_index_condition : 5 * R + 9 ≤ R ^ 5 := le_trans (by nlinarith) (Nat.pow_le_pow_right (by omega) (by omega : 2 ≤ 5))
  obtain ⟨D, hD⟩ : ∃ D, D = (scaled_mul_mem_filtration H.L ℤ).det * D' := ⟨_, rfl⟩
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = (scaled_mul_mem_filtration H.L ℤ).adjugate * (δ'ᵀ * scaled_mul_mem_filtration H.L ℤ) := ⟨_, rfl⟩
  have a1 : SeparatingRingProjections R (2 * R ^ 5) D := hD ▸ ((separating_projections_det h s.1 s.scaled_mul_mem_filtration).mul evr_100).le h
  have a2 : ∀ a b, SeparatingRingProjections R (2 * R ^ 5) (δ a b) := fun a b => hδ ▸ (separating_projections_mul s.1 (fun i j => by
    rw [adjugate_apply]
    refine separating_projections_det (d := 4) h s.1 fun a b => ?_
    rw [updateRow_apply, Pi.single_apply]
    split_ifs
    exacts [separating_projections_of_large_parameter h, separating_projections_zero, s.scaled_mul_mem_filtration a b]) (separating_projections_mul (A := δ'ᵀ) s.1 (fun i j => blm_100 j i) s.scaled_mul_mem_filtration) a b).le h
  replace evr_100 : SeparatingRingProjections R (2 * R ^ 5) D' := evr_100.le h
  refine ⟨((c.factorial : ℤ) / D) • δ, ((c.factorial : ℤ) / D') • δ', fun ⟨k, _, u, g, g', q⟩ A _ x hx => ?_⟩
  have γ := (separated_weights_of_factorial_unit_1 σ s h ((norm_word_sum_le h (by omega)).trans e) k u).2.1
  obtain ⟨curve_point_vanishing_of_fiber_hypotheses, integer_ring_criterion_of_saturation⟩ := def_100 k g' (normalized_weight_coordinates_of_equiv q γ hr)
  have c1 : (D : k) ≠ 0 := by rw [hD, Int.cast_mul, ← determinant_eq_int_cast]; exact mul_ne_zero γ.scaled_mul_mem_filtration.ne_zero curve_point_vanishing_of_fiber_hypotheses
  have c2 : δ.map (Int.cast : ℤ → k) = (D : k) • g := by
    have t : g'ᵀ * scaled_mul_mem_filtration H.L k = scaled_mul_mem_filtration H.L k * g := by
      conv_lhs => rw [← q.hm.scaled_mul_mem_filtration q.inv, ← mul_assoc, ← mul_assoc, ← transpose_mul, q.inv, transpose_one, one_mul]
    change (Int.castRingHom k).mapMatrix δ = _
    rw [hδ, hD, map_mul, map_mul, RingHom.map_adjugate, show (Int.castRingHom k).mapMatrix (scaled_mul_mem_filtration H.L ℤ) = scaled_mul_mem_filtration H.L k from
      Matrix.ext fun _ _ => by simp [scaled_mul_mem_filtration], show (Int.castRingHom k).mapMatrix δ'ᵀ = (D' : k) • g'ᵀ from congrArg transpose integer_ring_criterion_of_saturation,
      smul_mul_assoc, t, mul_smul_comm, ← mul_assoc, adjugate_mul, smul_mul_assoc, one_mul, smul_smul, Int.cast_mul, determinant_eq_int_cast, mul_comm]
  have indexed_polynomial_parameter_condition : 4 * R ^ 5 + 9 ≤ R ^ 6 := by have := Nat.le_self_pow (n := 5) (by omega) R; rw [pow_succ R 5]; nlinarith
  have z : ∀ {x y : ℤ}, SeparatingRingProjections R (4 * R ^ 5 + 8) x → SeparatingRingProjections R (4 * R ^ 5 + 8) y → (x : k) = y → x = y := fun a b f => sub_eq_zero.1 (by_contra fun o =>
    (abs_val_eq_one_of_valuation_eq_one u o (((a.fg_adjoin_and_is_transcendence_basis h b).exists_ring_maps_with_nilpotent_images h indexed_polynomial_parameter_condition).trans e)).ne_zero (by rw [Int.cast_sub, f, sub_self]))
  have i : ∀ D : ℤ, SeparatingRingProjections R (2 * R ^ 5) D → (D : k) ≠ 0 → ∀ δ : transform_compatible N ℤ, ∃ y : A, y * D = 1 ∧ scaled_from_cols_weight_le x (((c.factorial : ℤ) / D) • δ) = scaled_from_cols_weight_le y δ := fun D a b δ =>
    ⟨x * ((c.factorial : ℤ) / D : ℤ), by
      rw [mul_assoc, ← Int.cast_mul, Int.ediv_mul_cancel (Int.natAbs_dvd.1 (Int.natCast_dvd_natCast.2 (Nat.dvd_factorial
        (Int.natAbs_pos.2 fun o => b (by rw [o, Int.cast_zero])) ((a.exists_ring_maps_with_nilpotent_images h (by omega)).trans e)))), Int.cast_natCast, mul_comm, hx],
      Matrix.ext fun i j => by simp only [scaled_from_cols_weight_le, Matrix.smul_apply, map_apply, smul_eq_mul, Int.cast_mul, mul_assoc]⟩
  obtain ⟨y, mixed_anticommutator_eq_scaled_delta, y2⟩ := i D a1 c1 δ
  obtain ⟨y', h_le_4472, distinguished_value_2⟩ := i D' evr_100 curve_point_vanishing_of_fiber_hypotheses δ'
  have en : ∀ a b, (δ a b : k) = D * g a b := congrFun₂ c2
  have en' : ∀ a b, (δ' a b : k) = D' * g' a b := congrFun₂ integer_ring_criterion_of_saturation
  rw [y2, distinguished_value_2]
  refine ⟨Matrix.ext fun a b => ?_, bounded_ratio_multiplier_of_joint_hypotheses fun j => Matrix.ext fun a b => ?_, fun a b f => ?_, fun a b j p f => ?_⟩
  · have := congrArg (Int.cast : ℤ → A) (z ((separating_projections_mul s.1 a2 blm_100 a b).le h) (((a1.mul evr_100).mul (e := 0) (y := if a = b then 1 else 0) (by
      split_ifs; exacts [separating_projections_of_large_parameter h, separating_projections_zero])).le h) (by
        have := congrFun₂ q.inv a b
        simp only [mul_apply, one_apply] at this ⊢
        push_cast
        rw [← this, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [en, en', mul_mul_mul_comm]))
    rw [scaled_from_cols_weight_le, scaled_from_cols_weight_le, smul_mul_smul_comm]
    simp only [Matrix.smul_apply, mul_apply, map_apply, one_apply, smul_eq_mul] at this ⊢
    push_cast at this
    rw [this, ← mul_assoc, mul_mul_mul_comm, mixed_anticommutator_eq_scaled_delta, h_le_4472, one_mul, one_mul]
  · have := congrArg (Int.cast : ℤ → A) (z ((a1.mul (separating_projections_mul s.1 a2 (s.c j) a b)).le h) ((separating_projections_mul (A := of fun a i => ∑ t, δ t j * H.L.c t a i) s.1
      (fun a i => separating_sum (by simpa using s.1) fun t => (a2 t j).mul (s.c t a i)) a2 a b).le h) (by
        have := congrFun₂ (q.hm (Pi.single j 1)) a b
        rw [coeff_derivative_recurrence] at this
        simp only [ad, mul_apply, map_apply, of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, mulVec_single_one, col_apply] at this ⊢
        push_cast
        simp only [en, mul_assoc, mul_left_comm _ (D : k), ← Finset.mul_sum, this]))
    rw [coeff_derivative_recurrence]
    simp only [scaled_from_cols_weight_le, ad, mul_apply, map_apply, of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, mulVec_single_one, col_apply] at this ⊢
    push_cast at this
    simp only [mul_assoc, mul_left_comm _ y, ← Finset.mul_sum, ← this]
    rw [← mul_assoc y D, mixed_anticommutator_eq_scaled_delta, one_mul]
  · simp [scaled_from_cols_weight_le, z ((a2 a b).le h) separating_projections_zero (by rw [en, q.mon a b f, mul_zero, Int.cast_zero])]
  · simpa [scaled_from_cols_weight_le, z ((a2 a b).le h) (a1.le h) (by rw [en, q.isi_100 a b j p f, mul_one])] using mixed_anticommutator_eq_scaled_delta
theorem exists_separated_modular_data (σ : Std H) (s : Sc R H.L) (h : 99 ≤ R) : ∃ c ≤ CompatibleLevelOperators R 7, 0 < c ∧ ∀ (A : Type) [CommRing A], IsUnit (c.factorial : A) →
    SeparatedWeightHypotheses H A ∧ SeparatedWeightBounds H A ∧ ConvexEquivariantParametrization H A ∧ ModularBranchData H A := ⟨_, le_rfl, Nat.pow_pos (by omega), fun A _ u =>
  let ⟨a, b, c⟩ := separated_weights_of_factorial_unit_1 σ s h (norm_word_sum_le h (by omega)) A u
  ⟨a, b, c, fun k i φ _ t t' q => let ⟨_, _, e⟩ := exists_field_with_factorial_unit σ s h (exists_transformed_weight q.mon q.inv) _ (norm_word_sum_le h (by omega : 6 ≤ 7))
    ⟨_, _, e ⟨k, i, map_natCast φ _ ▸ u.map φ, t, t', q⟩ A _ u.exists_right_inv.choose_spec⟩⟩⟩

end PolynomialMethods.growth_subalgebra
