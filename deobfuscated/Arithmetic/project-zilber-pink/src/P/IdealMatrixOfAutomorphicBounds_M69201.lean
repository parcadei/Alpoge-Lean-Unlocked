import P.ExistsRescaledParameterBounds_M89841
import P.ExistsBoundedAnnihilatorOfAeval_M86607
import P.LocalProductBound_M37438
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PolynomialMethods.ArithmeticPolynomial_4.LocalScaleSystem]
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.RankedValueSpace.has_prescribed_valuation_weights_1
open MvPowerSeries IsLocalRing
theorem ideal_matrix_of_automorphic_bounds (zero_free_polydisc_iff_ring_bifiltration : prime_ideal_condition_5) (cp : modular_matrix_condition_9) (wt : automorphic_norm_condition_1) : bounded_product_ring_nonempty_condition := fun _ => ⟨1, one_pos, fun p e _ _ => by
  have hp := e.v.hp.1
  obtain ⟨-, ad_mul_vec_decomposition, -, has_lift, -⟩ := wt.2 p e
  obtain ⟨⟨φ₁, exists_uniform_valuation_bound_of_is_algebraic, -⟩, affine_lie_morphism_of_torsion_fixed, pS, -, uS, total_degree_X_and_coeff_le_one, -⟩ := zero_free_polydisc_iff_ring_bifiltration p 1 e.W e.valuation_ring_endomorphism hp ad_mul_vec_decomposition has_lift
  obtain ⟨O, _, ι, φ, place_valuation_subring, h_arg_8142, cm, ⟨τ, hτ⟩, d1, d2, un⟩ := cp p _ φ₁ (X 0) hp pS.1 (affine_lie_morphism_of_torsion_fixed _ exists_uniform_valuation_bound_of_is_algebraic)
  let π : BasePointFreeForms 1 e.W →+* PowerSeries (ResidueField e.W) :=
    (renameEquiv _ finOneEquiv).toRingEquiv.toRingHom.comp (MvPowerSeries.map (residue e.W))
  have πX : π (X 0) = PowerSeries.X := (congrArg _ (map_X _ _)).trans (rename_X _ _)
  have πs : Function.Surjective π := (renameEquiv _ finOneEquiv).surjective.comp fun F => by
    choose c h using fun m => residue_surjective (coeff m F)
    exact ⟨c, MvPowerSeries.ext h⟩
  have h_loc_8287 : ∀ s, π s = 0 ↔ (p : BasePointFreeForms 1 e.W) ∣ s := fun s => ⟨fun h => map_natCast (C (σ := Fin 1) (R := e.W)) p ▸ constant_dvd_iff_dvd_coeff fun m =>
    (not_unit_iff_prime_dvd wt _).1 ((residue_eq_zero_iff _).1 (congrArg (coeff m) ((map_eq_zero_iff _ (renameEquiv _ finOneEquiv).injective).1 h))),
    fun ⟨c, h⟩ => by
      rw [h, map_mul, map_natCast, ← map_natCast (PowerSeries.C.comp (residue e.W)), RingHom.comp_apply,
        (residue_eq_zero_iff _).2 ((not_unit_iff_prime_dvd wt _).2 dvd_rfl), map_zero, zero_mul]⟩
  let κ := HahnSeries.ofPowerSeries ℤ (ResidueField e.W)
  have p0 : (p : LaurentSeries (ResidueField e.W)) = 0 := by
    rw [← map_natCast (κ.comp π), RingHom.comp_apply, (h_loc_8287 _).2 dvd_rfl, map_zero]
  have x0 : κ PowerSeries.X ≠ 0 := (map_ne_zero_iff _ HahnSeries.ofPowerSeries_injective).2 PowerSeries.X_ne_zero
  obtain ⟨ρ, hρ, -⟩ := un (LaurentSeries _) (κ.comp π) (by rw [p0, Ideal.span_singleton_zero]; infer_instance)
    (by rw [RingHom.comp_apply, πX]; exact x0.isUnit)
  have action_algebra_map_1 : ∀ s, ρ (ι s) = κ (π s) := RingHom.congr_fun hρ
  have h_le_8693 : ρ τ = κ PowerSeries.X := by rw [hτ, action_algebra_map_1, πX]
  have family_projection_1 : ∀ y, (p : O) ∣ y → ρ y = 0 := fun _ ⟨c, h⟩ => by rw [h, map_mul, map_natCast, p0, zero_mul]
  have st : IsSaturated_1 p ι := fun s h => (h_loc_8287 s).1 (HahnSeries.ofPowerSeries_injective (((action_algebra_map_1 s).symm.trans (family_projection_1 _ h)).trans (map_zero κ).symm))
  have h_loc_22696 : ∀ y, ρ y = 0 → (p : O) ∣ y := fun y h => by
    obtain ⟨a, k, q⟩ := d1 y
    have := family_projection_1 _ q
    rw [map_sub, map_mul, h, mul_zero, zero_sub, neg_eq_zero, action_algebra_map_1, map_eq_zero_iff _ HahnSeries.ofPowerSeries_injective, h_loc_8287] at this
    rwa [dvd_sub_left (by simpa only [map_natCast] using map_dvd ι this), ← hτ, (τ.isUnit.pow k).dvd_mul_left] at q
  have sj : Function.Surjective ρ := fun x => by
    obtain ⟨j, f, q⟩ := IsLocalization.Away.surj (PowerSeries.X : PowerSeries (ResidueField e.W)) x
    obtain ⟨s, rfl⟩ := πs f
    refine ⟨ι s * τ⁻¹.1 ^ j, mul_right_cancel₀ (pow_ne_zero j x0) (Eq.trans ?_ q.symm)⟩
    rw [← h_le_8693, ← map_pow, ← map_mul, mul_assoc, ← mul_pow, Units.inv_mul, one_pow, mul_one, action_algebra_map_1]; rfl
  choose θ hθ using fun d : ℕ => ((zero_free_polydisc_iff_ring_bifiltration p 1 _ φ₁ hp pS (affine_lie_morphism_of_torsion_fixed _ exists_uniform_valuation_bound_of_is_algebraic)).2.2.2.2.1 O _ place_valuation_subring.2 ι (fun _ => p * τ⁻¹.1 ^ d)
    fun _ => Ideal.mem_span_singleton.2 ⟨_, rfl⟩).exists
  obtain ⟨s, hs, -⟩ := un O (ι.comp (MvPowerSeries.map e.valuation_ring_endomorphism)) place_valuation_subring.2 (by rw [RingHom.comp_apply, map_X, ← hτ]; exact τ.isUnit)
  have cs : (MvPowerSeries.map e.valuation_ring_endomorphism).comp φ₁ = φ₁.comp (MvPowerSeries.map e.valuation_ring_endomorphism) :=
    (uS _ _ total_degree_X_and_coeff_le_one (C.comp (e.valuation_ring_endomorphism.comp e.valuation_ring_endomorphism)) (fun i => X i ^ p) fun i => Ideal.pow_mem_of_mem _ (Ideal.subset_span (Set.mem_range_self i)) _ hp.pos).unique
      ⟨RingHom.ext fun x => by simp [exists_uniform_valuation_bound_of_is_algebraic.2.2.2], fun i => by simp [exists_uniform_valuation_bound_of_is_algebraic.2.2.1]⟩ ⟨RingHom.ext fun x => by simp [exists_uniform_valuation_bound_of_is_algebraic.2.2.2], fun i => by
        simp [exists_uniform_valuation_bound_of_is_algebraic.2.2.1]⟩
  exact ⟨⟨O, ι, φ₁, φ, τ, ρ, fun d => (θ d).range, ⟨exists_uniform_valuation_bound_of_is_algebraic, cm, hτ⟩, ⟨place_valuation_subring, h_arg_8142, (show RingHom.ker ρ = _ from Ideal.ext fun y =>
      (Iff.intro (h_loc_22696 y) (family_projection_1 y)).trans Ideal.mem_span_singleton.symm) ▸ RingHom.ker_isMaximal_of_surjective ρ sj, st⟩,
    ⟨sj, family_projection_1 _ dvd_rfl, h_le_8693.trans (HahnSeries.ofPowerSeries_X ..), fun y => ⟨fun ⟨f, q⟩ => (πs f).imp fun s t => h_loc_22696 _ (by
      rw [map_sub, action_algebra_map_1, t, ← q, sub_self]), fun ⟨s, q⟩ => ⟨π s, ((sub_eq_zero.1 ((map_sub ρ _ _).symm.trans (family_projection_1 _ q))).trans (action_algebra_map_1 s)).symm⟩⟩⟩,
    fun d => ⟨θ d, (hθ d).1, (hθ d).2 0, rfl⟩, s, hs, (un O ((s.comp φ).comp ι) place_valuation_subring.2 (by
      rw [RingHom.comp_apply, ← hτ]; exact τ.isUnit.map _)).unique rfl (by
        rw [RingHom.comp_assoc, hs, ← RingHom.comp_assoc, cm, RingHom.comp_assoc, ← cs, RingHom.comp_assoc, cm,
          ← RingHom.comp_assoc _ ι s, hs, RingHom.comp_assoc])⟩⟩⟩
theorem finite_ring_condition_of_prime_ideal (zero_free_polydisc_iff_ring_bifiltration : prime_ideal_condition_5) : matrix_ideal_lifting_property := fun _ => ⟨1, one_pos, fun p e _ _ r => by
  have hp := e.v.hp.1
  obtain ⟨ad_mul_vec_decomposition, has_lift, variable_mem_family, definable_polynomial_system⟩ := r.exists_uniform_valuation_bound_of_is_algebraic.1
  obtain ⟨-, affine_lie_morphism_of_torsion_fixed, pS, -, u1, c1, -⟩ := zero_free_polydisc_iff_ring_bifiltration p 1 e.W e.valuation_ring_endomorphism hp ad_mul_vec_decomposition has_lift
  obtain ⟨-, -, -, -, mem_subfield_of_algebraic_sequence, c2, -⟩ := zero_free_polydisc_iff_ring_bifiltration p 2 e.W e.valuation_ring_endomorphism hp ad_mul_vec_decomposition has_lift
  obtain ⟨-, -, -, -, -, -, -, -, ψ, -, h_arg_12302, h_arg_2573⟩ := zero_free_polydisc_iff_ring_bifiltration p 1 _ r.φ₁ hp pS (affine_lie_morphism_of_torsion_fixed _ r.exists_uniform_valuation_bound_of_is_algebraic.1)
  let ε := (MvPowerSeries.finSuccEquiv e.W 1).toRingEquiv
  have h_loc_23727 : ∀ c, ε (C c) = .C (C c) := finSuccEquiv_C
  have ε0 : ε (X 0) = .X := finSuccEquiv_X_zero
  have h_loc_22067 : ε (X 1) = .C (X 0) := finSuccEquiv_X_succ 0
  let φ₂ := ε.symm.toRingHom.comp (ψ.comp ε.toRingHom)
  have h2 : ∀ F, ε (φ₂ F) = ψ (ε F) := fun F => ε.apply_symm_apply _
  have coordinate_variable : ∀ i, φ₂ (X i) = X i ^ p := Fin.forall_fin_two.2 ⟨ε.injective (by rw [h2, map_pow, ε0, h_arg_12302]),
    ε.injective (by rw [h2, map_pow, h_loc_22067, h_arg_2573, variable_mem_family, map_pow])⟩
  have scaled_degree_difference_correction : ∀ x, φ₂ (C x) = C (e.valuation_ring_endomorphism x) := fun x => ε.injective (by rw [h2, h_loc_23727, h_loc_23727, h_arg_2573, definable_polynomial_system])
  have m1 : ∀ i k : Fin 2, (if i = k then 0 else X 0 : BasePointFreeForms 1 e.W) ∈ Ideal.span (Set.range X) := fun i k => by
    split_ifs
    exacts [zero_mem _, Ideal.subset_span ⟨0, rfl⟩]
  choose affine_relation_system_and complex_structure_intertwine torsion_x_mem_valuation_subring using fun i => (mem_subfield_of_algebraic_sequence _ _ c1 C _ (m1 i)).exists
  choose pr bounded_constant variable_degree_and_coeff_sum_le using fun j : Fin 2 => (u1 _ _ c2 C (fun _ => X j.rev) fun _ => Ideal.subset_span (Set.mem_range_self _)).exists
  have h_loc_1610 : ∀ i x, affine_relation_system_and i (C x) = C x := fun i => RingHom.congr_fun (complex_structure_intertwine i)
  have h_loc_7524 : ∀ i x, pr i (C x) = C x := fun i => RingHom.congr_fun (bounded_constant i)
  have a0 : PowerSeries.constantCoeff.comp ε.toRingHom = affine_relation_system_and 0 := (mem_subfield_of_algebraic_sequence _ _ c1 C _ (m1 0)).unique
    ⟨RingHom.ext fun x => by simp [h_loc_23727], Fin.forall_fin_two.2 ⟨by simp [ε0], by simp [h_loc_22067]⟩⟩ ⟨complex_structure_intertwine 0, torsion_x_mem_valuation_subring 0⟩
  refine ⟨φ₂, affine_relation_system_and, pr, (PowerSeries.map r.ι).comp ε.toRingHom, ⟨ad_mul_vec_decomposition, has_lift, coordinate_variable, scaled_degree_difference_correction⟩, fun F ⟨G, q⟩ => ?_,
    RingHom.ext fun F => by rw [← a0]; rfl, fun c => by simp [h_loc_23727], fun φ' x c => RingHom.ext fun F => ?_, fun i => ⟨?_, ?_, bounded_constant i, fun j => ?_⟩⟩
  · have : C (p : BasePointFreeForms 1 e.W) ∣ (ε F : MvPowerSeries Unit _) := constant_dvd_iff_dvd_coeff fun m => r.matrix_bound_of_embedding_weights.2.2.2 _ ⟨coeff m G, (congrArg (coeff m) q).trans (by
      rw [← map_natCast (C (σ := Unit) (R := r.O)) p]; exact coeff_C_mul m G _)⟩
    rw [map_natCast] at this
    simpa only [map_natCast, RingEquiv.symm_apply_apply] using map_dvd ε.symm this
  · change φ' (PowerSeries.map r.ι (ε F)) = PowerSeries.map r.ι (ε (φ₂ F))
    rw [h2]
    refine sub_eq_zero.1 (eq_zero_of_recursive_divisibility (z := PowerSeries.X) inferInstance
      (fun G => φ' (PowerSeries.map r.ι G) - PowerSeries.map r.ι (ψ G)) (fun G => ⟨PowerSeries.X ^ (p - 1), .mk fun n => PowerSeries.coeff (n + 1) G, ?_⟩) _)
    rw [mul_pow_sub_one hp.ne_zero]
    conv_lhs => rw [PowerSeries.eq_X_mul_shift_add_const G]
    simp only [map_add, map_mul, map_pow, PowerSeries.map_X, PowerSeries.map_C, x, c, h_arg_12302, h_arg_2573,
      show ∀ s, r.φ (r.ι s) = r.ι (r.φ₁ s) from RingHom.congr_fun r.exists_uniform_valuation_bound_of_is_algebraic.2.1, add_sub_add_right_eq_sub, ← mul_sub]
  · refine (mem_subfield_of_algebraic_sequence _ _ c1 (C.comp e.valuation_ring_endomorphism) _ fun k => Ideal.pow_mem_of_mem _ (m1 i k) _ hp.pos).unique
      ⟨RingHom.ext fun x => by simp [h_loc_1610, definable_polynomial_system], fun k => ?_⟩ ⟨RingHom.ext fun x => by simp [h_loc_1610, scaled_degree_difference_correction], fun k => by simp only [RingHom.comp_apply, coordinate_variable, map_pow, torsion_x_mem_valuation_subring]⟩
    rw [RingHom.comp_apply, torsion_x_mem_valuation_subring]
    split_ifs
    exacts [by rw [map_zero, zero_pow hp.ne_zero], variable_mem_family 0]
  · refine (mem_subfield_of_algebraic_sequence _ ⊥ inferInstance (RingHom.id _) (fun _ => 0) fun _ => rfl).unique ⟨RingHom.ext fun x => by simp [h_loc_1610], fun k => ?_⟩
      ⟨RingHom.ext fun x => by simp, fun k => by simp⟩
    rw [RingHom.comp_apply, torsion_x_mem_valuation_subring]
    split_ifs <;> simp
  · refine (u1 _ _ c1 C (fun _ => if i = j.rev then 0 else X 0) fun _ => m1 _ _).unique
      ⟨RingHom.ext fun x => by simp [h_loc_1610, h_loc_7524], fun k => by rw [RingHom.comp_apply, variable_degree_and_coeff_sum_le, torsion_x_mem_valuation_subring]⟩ ⟨?_, fun k => ?_⟩
    · split_ifs
      exacts [rfl, RingHom.ext fun x => by simp]
    · obtain rfl := Subsingleton.elim k 0
      fin_cases i <;> fin_cases j <;> simp [Fin.rev]⟩
end finite_scale_index.RankedValueSpace.has_prescribed_valuation_weights_1
