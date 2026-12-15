import P.ScaledFiltrationIndependent_M16787
import P.DotProductAdEq_M00536

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.analytic_index_list_1.PeriodGrowthBounds
open Matrix finite_scale_index.valuation_polynomial_data_1 finite_scale_index.ValuationLinearAlgebra finite_scale_index.L
open integral_matrix_polynomial_bound (PadicComplexValuation WeightedPullbackData Eqv ContainsSpecialLinear_1 pairing_condition_of_abs_det_le intermediate_field_of_polynomial_hypotheses trdeg_of_independent_coordinate_polynomials Gal_100)
open finite_scale_index.IntegralValuations

open IsLocalRing in
theorem product_chart_scale_estimate {F : ℕ → ℕ} (transfer_invariant_valuation_predicate : PolynomialMethods.GradedFractionGenerators F) (map_ring_bifiltration_exp_mul_exp : fib_100.binary_cubic_value_1) (norm_lt_one_of_trace_bounds : conjugate_period_lattice_of_rank_one_tests) (curve_point_vanishing_of_fiber_hypotheses : intermediate_field_lifting_condition_1) (lie_normalizer_bound : PolynomialMethods.M.scale_valuation_extension_condition F) : PolynomialMethods.M.mul_pair_matrix_eq_mul_single (PolynomialMethods.mem_succ_of_bounded_iteration F) := fun D 𝔱 ρ M R sd derivation_residue_set lv => by
  classical
  obtain ⟨E, E', t, i, -, -, odd_box_size_mul_square, dg⟩ := exists_algebraic_projector_frame ρ
  have h_loc_4884 := dg _ _ ρ.exists_common_valuation_denominator.2.2
  have am : ∀ {S : Subring ℂ}, LabelledRowArray S E → LabelledRowArray S E' → ∀ σ, ρ.a σ ∈ S := fun a a' σ => by
    have : ρ.a (t (t.symm (σ, 0))).1 ∈ _ := (row_array_diagonal_iff i a a').1 (h_loc_4884 ▸ integral_matrix_cast_eq ρ.ω ▸ labelled_rows_of_integral_transform ρ.ω) _
    rwa [t.apply_symm_apply] at this
  have := transfer_invariant_valuation_predicate.exi_103 sd.1
  obtain ⟨M0, lie_word_functional_list, conjugate_orbit_condition⟩ := id lv
  have nn : Fintype.card (Fin D.n) ≤ R := (Fintype.card_fin _).trans_le sd.2.1.1
  have affine_product_remainder_le : ∀ x y, PolynomialMethods.is_dependent_over_set R (E x y) := fun x y => odd_box_size_mul_square x y ▸ derivation_residue_set.2.2.1 _ (x, ())
  have h_loc_10849 := transfer_invariant_valuation_predicate.inst_matrix_inverse_regularity affine_product_remainder_le i nn
  have uniform_bound_self_adjoint_integral_matrix : ∀ σ, PolynomialMethods.is_dependent_over_set (F (F (F R))) (ρ.a σ) := fun σ => by
    have := transfer_invariant_valuation_predicate.valuation_matrix_mul (transfer_invariant_valuation_predicate.valuation_matrix_mul h_loc_10849 (E' := intermediate_field_of_polynomial_hypotheses (pairing_condition_of_abs_det_le ρ.ω)) (fun x y => (PolynomialMethods.M.exists_bounded_annihilator_rat (derivation_residue_set.2.2.2 x y)).up) (by omega)) (fun x y => (affine_product_remainder_le x y).up) (by omega)
      (by omega) (t.symm (σ, 0)) (t.symm (σ, 0))
    rwa [integral_matrix_cast_eq, h_loc_4884, ← mul_assoc, ← mul_assoc, i, one_mul, mul_assoc, i, mul_one, diagonal_apply_eq, Function.comp, t.apply_symm_apply] at this
  intro p hp d V l σ
  obtain ⟨v, rfl⟩ : ∃ v : PadicComplexValuation p, v.V = V := ⟨⟨V, l⟩, rfl⟩
  have mv : ∀ {b z}, PolynomialMethods.is_dependent_over_set b z → b < p → z ∈ v.V := fun h o => PolynomialMethods.M.algebraic_eventually_mem_valuation_ring h p hp o _ l
  have exi_138 : M < p := by omega
  have a : LabelledRowArray v.V.toSubring E := fun x y => mv (affine_product_remainder_le x y) (by omega)
  have a' : LabelledRowArray v.V.toSubring E' := fun x y => mv (h_loc_10849 x y) (by omega)
  have k := mv (PolynomialMethods.AckermannBounds_1.dependent_inv (transfer_invariant_valuation_predicate.analytic_at_det_of_entries (PolynomialMethods.M.scaled_filtration_independent transfer_invariant_valuation_predicate sd) (by omega))) (by omega)
  have u := fun σ τ => mv (PolynomialMethods.AckermannBounds_1.dependent_inv (transfer_invariant_valuation_predicate.dependent_sub (uniform_bound_self_adjoint_integral_matrix σ) (uniform_bound_self_adjoint_integral_matrix τ))) (by omega)
  have sp : ∀ j (A B : transform_compatible D.n ℂ), (∀ s ∈ inv_height_bound_iff_mul_mem '' (D.norm_kronecker_eq_mul M : Set (matrix_transformation_group D.n)), LabelledRowArray v.V.toSubring (A * intermediate_field_of_polynomial_hypotheses s * B)) →
      LabelledRowArray v.V.toSubring (A * intermediate_field_of_polynomial_hypotheses (ad D.L ℚ (Pi.single j 1)) * B) := fun j A B h x y => by
    obtain ⟨S, c, m, q⟩ := lie_normalizer_bound D M R sd lv derivation_residue_set.1.2.1 j
    rw [q, show intermediate_field_of_polynomial_hypotheses (∑ γ ∈ S, c γ • inv_height_bound_iff_mul_mem γ) = ∑ γ ∈ S, (c γ : ℂ) • intermediate_field_of_polynomial_hypotheses (inv_height_bound_iff_mul_mem γ) from (map_sum (Rat.castHom ℂ).mapMatrix _ _).trans
      (Finset.sum_congr rfl fun γ _ => Matrix.ext fun _ _ => Rat.cast_mul _ _), Finset.mul_sum, Finset.sum_mul, Matrix.sum_apply]
    refine sum_mem fun γ w => ?_
    rw [mul_smul_comm, smul_mul_assoc]
    exact (h _ ⟨γ, (m γ w).1, rfl⟩).smul (mv (PolynomialMethods.M.exists_bounded_annihilator_rat (m γ w).2) (by omega)) x y
  have := Nat.le_of_dvd M0 lie_word_functional_list
  have nu : ∀ {x : ℂ}, x ≠ 0 → x⁻¹ ∈ v.V → ¬ v.V.valuation x < 1 := fun n m h => by simpa [n] using cont_diff_at_smul_fderiv_apply m h
  refine ⟨fun G _ μ Γ g r => ?_, fun _ d η η' δ co h e c ⟨⟨j, hk⟩, f, q, w⟩ => ?_⟩
  · have m768693 : ∀ g, μ g⁻¹ = (μ g)⁻¹ := fun g => (inv_eq_right_inv (by rw [← map_mul, mul_inv_cancel, map_one])).symm
    refine ⟨fun β h => ⟨Set.mem_preimage.2 (m768693 β ▸ inv_mem_level_subgroup k h), fun γ m => ?_, by_contra fun n => contradiction_of_adjoint_relation k h fun j => sp j _ _ ?_⟩, ?_⟩
    · obtain ⟨γ', b, e⟩ := (g γ).1 m
      exact Set.mem_preimage.2 (by rw [map_mul, e]; exact mul_mem_local_subgroup map_ring_bifiltration_exp_mul_exp lie_word_functional_list b h)
    · rintro _ ⟨γ, m, rfl⟩
      obtain ⟨x, e⟩ := r γ m
      obtain ⟨γ', -, b⟩ := (g _).1 (by_contra fun o => n ⟨x, (g x).2 ⟨γ, m, e⟩, o⟩)
      rw [map_mul, map_mul, m768693, e] at b
      rw [← matrix_lift_mul_2, ← matrix_lift_mul_2]
      exact (congrArg (fun X => LabelledRowArray _ (intermediate_field_of_polynomial_hypotheses X)) b).mpr (labelled_rows_of_integral_transform _)
    have := Fact.mk hp
    have := exists_galois_equivariant_injection (v := v) hp
    let ι := ZMod.castHom (dvd_refl p) (ResidueField v.V)
    let a₀ := fun τ => (⟨_, am a a' τ⟩ : v.V)
    let E₀ : transform_compatible D.n v.V := of fun x y => ⟨_, a x y⟩
    let E₁ : transform_compatible D.n v.V := of fun x y => ⟨_, a' x y⟩
    have inj := Matrix.map_injective (m := Fin D.n) (n := Fin D.n) (f := v.V.subtype) Subtype.val_injective
    have i₀ : E₁ * E₀ = 1 := inj (Matrix.map_mul.trans (i.trans (Matrix.map_one _ rfl rfl).symm))
    have e₀ : ρ.ω.map Int.cast = E₀ * diagonal (fun j => a₀ (t j).1) * E₁ := inj (h_loc_4884.trans (by
      simp only [Matrix.map_mul, diagonal_map (map_zero _)]; rfl))
    have mul_ad_eq_zero_of_weights : ∀ (R : Type) [CommRing R], (scaled_mul_mem_filtration D.L R).det = (scaled_mul_mem_filtration D.L ℤ).det := fun R _ => (Int.cast_det _).symm
    obtain ⟨W, tez_100, twm_100, analytic_tensor_entry⟩ := diagonalization_cardinality_estimate ι (ω := ρ.ω.map Int.cast) (E := E₀.map (residue _)) (E' := E₁.map (residue _))
      (a := fun j => residue _ (a₀ (t j).1)) (residue _ (a₀ σ)) (by rw [← Matrix.map_mul, i₀, Matrix.map_one _ (map_zero _) (map_one _)])
      (by rw [← diagonal_map (map_zero _), ← Matrix.map_mul, ← Matrix.map_mul, ← e₀]; ext; simp)
      ((Fintype.card_le_of_injective (fun j => (t j.1).2) fun x y e => by
        have s : ∀ x : {j // residue _ (a₀ (t j).1) = residue _ (a₀ σ)}, (t x.1).1 = σ := fun x => by_contra fun n =>
          nu (sub_ne_zero.2 (ρ.exists_common_valuation_denominator.1.ne n)) (u _ _) ((submodule_bound_of_compatible_valuations (a₀ _ - a₀ σ)).1 (by rw [map_sub, x.2, sub_self]))
        exact Subtype.ext (t.injective (Prod.ext ((s x).trans (s y).symm) e))).trans_eq (Fintype.card_fin 3))
      (transpose_action_intertwines ρ _) (fun z => nu (killing_det_ne_zero D.mem) k (by
        obtain ⟨m, e⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 ((mul_ad_eq_zero_of_weights _).symm.trans z)
        rw [mul_ad_eq_zero_of_weights, e, Int.cast_mul, Int.cast_natCast]; exact cont_diff_at_smul_fderiv_apply (intCast_mem _ m) l))
    obtain ⟨ln, S, s1, s2⟩ := curve_point_vanishing_of_fiber_hypotheses _ p _ W (by omega) scaled_mul_mem_filtration_transpose tez_100 twm_100
    have p0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
    have triple_iterate_le_of_ack_bound : ∀ {B B' : transform_compatible D.n ℤ} {β β'}, pairing_condition_of_abs_det_le B = (p : ℚ) • β → pairing_condition_of_abs_det_le B' = (p : ℚ) • β' → pairing_condition_of_abs_det_le (Bᵀ * scaled_mul_mem_filtration D.L ℤ * B') = (p ^ 2 : ℚ) • (βᵀ * scaled_mul_mem_filtration D.L ℚ * β') :=
      fun {B B' β β'} e e' => by
        rw [coordinate_map_mul_vec, coordinate_map_mul_vec, show pairing_condition_of_abs_det_le Bᵀ = (pairing_condition_of_abs_det_le B)ᵀ from rfl, e, e', transpose_smul, smul_mul_assoc, smul_mul_smul_comm, pow_two]; rfl
    let ConvexCoordinateChart := fun β s => μ β ∈ ρ.H v.V p M σ ∧ ∃ B, pairing_condition_of_abs_det_le B = (p : ℚ) • μ β ∧ ConjugatePeriodLattice (p ^ 2) (Bᵀ * scaled_mul_mem_filtration D.L ℤ * B) 0 ∧
      ∃ u : complex_coordinate_condition D.n (ZMod p), u ≠ 0 ∧ B.map Int.cast = vecMulVec s u
    have A : ∀ β, μ β ∈ ρ.H v.V p M σ → ∃ s ∈ S, ConvexCoordinateChart β s := fun β h => by
      obtain ⟨b, -, -, e, n⟩ := mem_pullback_iff_1.1 h
      obtain ⟨-, evr_100, blm_100, -, ⟨B, eB⟩, -⟩ := weighted_pullback_self_iff.1 b
      have o : Bᵀ * scaled_mul_mem_filtration D.L ℤ * B = (p : ℤ) ^ 2 • scaled_mul_mem_filtration D.L ℤ := representation_ext (by rw [triple_iterate_le_of_ack_bound eB eB, L.SurjectiveParabolicLieEndomorphism.scaled_mul_mem_filtration blm_100.1 evr_100, matrix_cast_smul]; push_cast; rfl)
      let x := fun j i => (B i j : ZMod p)
      have x0 : ∀ j j', x j ⬝ᵥ scaled_mul_mem_filtration D.L (ZMod p) *ᵥ x j' = 0 := fun j j' => by
        simpa [mul_apply, mulVec, dotProduct, scaled_mul_mem_filtration, x, -zsmul_eq_mul] using congrArg (Int.cast : ℤ → ZMod p) (congrFun₂ ((mul_assoc Bᵀ _ B).symm.trans o :) j j')
      have assemble_modular_levels : B.map Int.cast = (p : ℂ) • intermediate_field_of_polynomial_hypotheses (μ β) := (integral_matrix_cast_eq B).symm.trans (eB ▸ Matrix.ext fun _ _ => by simp)
      have finite_family_1 : ∀ j, x j ∈ W := fun j => analytic_tensor_entry _ (funext fun y => by
        have := (submodule_bound_of_compatible_valuations ((((ρ.ω * B) y j : ℤ) : v.V) - a₀ σ * ((B y j : ℤ) : v.V))).2 (Eq.trans_lt (congrArg _ (by
          have : (ρ.ω.map Int.cast * B.map Int.cast - ρ.a σ • B.map Int.cast : transform_compatible D.n ℂ) =
              (p : ℂ) • ((ρ.ω.map Int.cast - ρ.a σ • 1) * intermediate_field_of_polynomial_hypotheses (μ β) : transform_compatible D.n ℂ) := by
            rw [← mul_smul_comm, ← assemble_modular_levels, sub_mul, smul_mul_assoc, one_mul]
          simpa [mul_apply, a₀] using congrFun₂ this y j)) (cont_diff_at_smul_fderiv_apply (e y j) l))
        simpa [mul_apply, mulVec, dotProduct, x, sub_eq_zero] using this)
      obtain ⟨j, x1⟩ : ∃ j, x j ≠ 0 := by_contra fun z => n fun y j => by
        obtain ⟨m, e⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 (congrFun (not_not.1 (not_exists.1 z j)) y)
        rw [← mul_left_cancel₀ (Nat.cast_ne_zero.2 hp.ne_zero) (show (p : ℂ) * m = p * intermediate_field_of_polynomial_hypotheses (μ β) y j by simpa [e] using congrFun₂ assemble_modular_levels y j)]
        exact intCast_mem _ _
      obtain ⟨s, m, c, e⟩ := s2 _ (finite_family_1 j) (x0 j j) x1
      choose c' e' using fun j' => ln _ (finite_family_1 j) _ (finite_family_1 j') x1 (x0 j j) (x0 j j') (x0 j' j')
      have z : ∀ j' y, x j' y = s y * (c' j' * c) := fun j' y => by rw [e' j', e]; simp only [Pi.smul_apply, smul_eq_mul]; ring
      exact ⟨s, m, h, B, eB, fun y y' => ⟨scaled_mul_mem_filtration D.L ℤ y y', by simp [o, -zsmul_eq_mul]⟩, fun j => c' j * c,
        fun q => x1 (funext fun y => by rw [z, show c' j * c = 0 from congrFun q j, mul_zero]; rfl), Matrix.ext fun y j' => z j' y⟩
    have B : ∀ β β' s, ConvexCoordinateChart β s → ConvexCoordinateChart β' s → LabelledRowArray v.V.toSubring (intermediate_field_of_polynomial_hypotheses ((μ β)⁻¹ * μ β')) := by
      rintro β β' s ⟨h, B, e, b⟩ ⟨-, B', e', b'⟩
      choose Z z using norm_lt_one_of_trace_bounds _ p _ B B' s hp (by omega) scaled_mul_mem_filtration_transpose (by rintro _ (rfl | rfl); exacts [b, b'])
      have o : pairing_condition_of_abs_det_le (of Z) = (μ β)ᵀ * scaled_mul_mem_filtration D.L ℚ * μ β' := Matrix.ext fun x y => mul_left_cancel₀ (pow_ne_zero 2 p0) (by
        simpa using (congrArg (Int.cast : ℤ → ℚ) ((z x y).symm.trans (sub_zero _))).trans (congrFun₂ (triple_iterate_le_of_ack_bound e e') x y))
      refine dot_product_ad_eq k ?_
      have := labelled_rows_of_integral_transform (S := v.V.toSubring) (of Z)
      rwa [o, matrix_lift_mul_2, matrix_lift_mul_2, show intermediate_field_of_polynomial_hypotheses (scaled_mul_mem_filtration D.L ℚ) = scaled_mul_mem_filtration D.L ℂ from Matrix.ext fun _ _ => Rat.cast_intCast _,
        show intermediate_field_of_polynomial_hypotheses (μ β)ᵀ = (intermediate_field_of_polynomial_hypotheses (μ β))ᵀ from rfl, ← weighted_pullback_transpose h.1, mul_assoc, ← matrix_lift_mul_2] at this
    choose! y hy using fun s (h : ∃ β, ConvexCoordinateChart β s) => h
    refine ⟨S.image y, Finset.card_image_le.trans s1, fun β h => ?_⟩
    obtain ⟨s, m, c⟩ := A β h
    have c' := hy s ⟨β, c⟩
    obtain ⟨γ, b, e⟩ := exists_witness_of_equiv_pullbacks hp (Nat.coprime_of_lt_prime M0.ne' exi_138 hp).symm (j := 1) (j' := 1) ((pow_one p).symm ▸ c'.1.1)
      ((pow_one p).symm ▸ h.1) (eqv_trans c'.1.2.1 (eqv_symm h.2.1)) (B _ _ s c' c) (B _ _ s c c')
    exact ⟨_, Finset.mem_image_of_mem y m, (g _).2 ⟨γ, b, by rw [map_mul, m768693, e, ← mul_assoc, inv_mul_of_weighted_pullback c'.1.1, one_mul]⟩⟩
  obtain rfl := inv_eq_right_inv e
  choose x hx using InvariantTensorStabilizer.exists_eigenvalue_of_fixes_basis ρ.wt (height_coordinates_eq_mul_vec hk) fun τ => (Submodule.span_le (p := LinearMap.eqLocus (intermediate_field_of_polynomial_hypotheses δ).mulVecLin .id)).2 (by
    rintro _ ⟨a, m, rfl⟩
    exact (coordinates_action δ _).symm.trans (congrArg block_mem_lie_algebra_iff ((lifted_matrix_mul_vec δ a).trans (congrArg cartier_operator_of_perfect_field (f a m))))) (ρ.tor τ)
  have h_loc_8447 := dg _ _ hx
  have level_coordinate_comparison : ∀ j, v.V.valuation (x j) = v.V.valuation p ^ (if σ = j.1 then 1 - (j.2.1 : ℤ) else 0) := fun j =>
    w _ _ _ (ρ.e.ne_zero j) ((ρ.wt σ j).trans (by split_ifs <;> simp)) (hx j)
  obtain ⟨c1, c2, -⟩ := conj i (w := fun j => if σ = (t j).1 then 1 - ((t j).2.1 : ℤ) else 0) (fun j => by
    have := (t j).2.2
    split_ifs <;> omega) rfl hp a a' hk h_loc_8447 fun j => level_coordinate_comparison _
  obtain ⟨-, h1, h2, h3, -⟩ := weighted_pullback_self_iff.1 hk
  have q' := equiv_mul_left_right (show Eqv p (M * d * d) δ 1 by rwa [mul_assoc, ← pow_two]) (weighted_pullback_self_iff.1 h).2.2.2.2.1.choose_spec (weighted_pullback_self_iff.1 h).2.2.2.2.2.choose_spec
  rw [mul_one, e] at q'
  have r := (labelled_rows_of_weighted_pullback (v := v) hp co h).le hermitian_subring_le
  have r' := (labelled_rows_of_weighted_pullback (v := v) hp co (exists_left_inverse_pullback h)).le hermitian_subring_le
  refine mem_pullback_iff_1.2 ⟨weighted_pullback_of_equiv hp v co h (exists_left_inverse_pullback h) (weighted_pullback_self_iff.2 ⟨hp.pos, h1, h2, h3, exists_matrix_prime_smul hp hk c1, exists_matrix_prime_smul hp (exists_left_inverse_pullback hk) c2⟩) (det_bound_one.symm ▸ q'), q',
    (c.mul_left ?_).mul_left (exists_form_preserving_matrix h c), ?_, fun m => ?_⟩
  · refine Matrix.map_injective (f := (Rat.cast : ℚ → ℂ)) Rat.cast_injective ((matrix_lift_mul_2 ..).trans (Eq.trans ?_ (matrix_lift_mul_2 ..).symm))
    exact InvariantTensorStabilizer.matrix_ext_of_eval_eq ρ.e fun j => by simp only [integral_matrix_cast_eq, ← mulVec_mulVec, ρ.exists_common_valuation_denominator.2.2, hx, mulVec_smul, smul_smul, mul_comm]
  · rw [matrix_lift_mul_2, matrix_lift_mul_2, ← mul_assoc, ← mul_assoc, field_element_factorization c, mul_assoc (intermediate_field_of_polynomial_hypotheses η), dg (_ * intermediate_field_of_polynomial_hypotheses δ) (fun j => x j * (ρ.a j.1 - ρ.a σ)) fun j => by
      simp only [← mulVec_mulVec, hx, mulVec_smul, sub_mulVec, ρ.exists_common_valuation_denominator.2.2, smul_mulVec, one_mulVec, ← sub_smul, smul_smul]]
    refine (r.mul ((row_array_diagonal_iff i a a').2 fun j => ?_)).mul r'
    by_cases o : σ = (t j).1
    · simp [o]
    · exact mul_mem (mem_of_valuation_le_one_1 (by simp [level_coordinate_comparison, o])) (sub_mem (am a a' _) (am a a' _))
  · have := (r'.mul m).mul r
    rw [← matrix_lift_mul_2, ← matrix_lift_mul_2, mul_assoc, mul_assoc, inv_mul_of_weighted_pullback h, mul_one, ← mul_assoc, inv_mul_of_weighted_pullback h, one_mul, h_loc_8447, row_array_diagonal_iff i a a'] at this
    refine nu (Nat.cast_ne_zero.2 hp.ne_zero) (mem_of_valuation_le_one_1 ?_) l
    simpa [level_coordinate_comparison] using diagonal_exponent_le_add_one (this (t.symm (σ, 2)))

end finite_scale_index.analytic_index_list_1.PeriodGrowthBounds
