import P.PrimeFieldCondition_M77375
import P.BoundedCentralizerWitness_M81357
import P.ArithmeticValuationConditionHolds_M06449
import P.IsDependentOverSetMono_M79974
import P.LeExpandedBoundOfLevelLe_M09462

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.ArithmeticPolynomial_4.Pol_101
open PolynomialMethods PolynomialMethods.AckermannBounds_1 finite_scale_index finite_scale_index.RankedValueSpace finite_scale_index.RankedValueSpace.B Polynomial IsLocalRing

theorem exists_padic_preimage_of_fixed_1 (R : ℕ) (a : ℂ) (b : ContainsSpecialLinear_1 R) (h : is_dependent_over_set R a) : ∃ c ≤ A 9 R, ∀ (p : ℕ) [Fact p.Prime] (e : Loc p)
    (ι : ℚ_[p] →+* ℂ), c < p → (∀ x, e.v.ν (ι x) = ‖x‖) → e.v.σ a = a → ∃ x, ι x = a ∧ a ∈ e.w.V := by
  have t : 2 ≤ R := le_trans (by norm_num) b
  have r' : ∀ j, 2 ≤ exists_uniform_valuation_bound_of_is_algebraic^[j] R := fun j => t.trans (le_iterate_bounded_step j R)
  have it : ∀ m k, exists_uniform_valuation_bound_of_is_algebraic^[m] (exists_uniform_valuation_bound_of_is_algebraic^[k] R) = exists_uniform_valuation_bound_of_is_algebraic^[m + k] R := fun m k => (Function.iterate_add_apply _ _ _ _).symm
  obtain ⟨d, hd⟩ : ∃ d : ℤ, d = R.factorial := ⟨_, rfl⟩
  have d0 : d ≠ 0 := by rw [hd]; exact_mod_cast (Nat.factorial_pos R).ne'
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = d • a := ⟨_, rfl⟩
  have h_loc_10717 : θ = (R.factorial : ℂ) * a := by rw [hθ, zsmul_eq_mul, hd, Int.cast_natCast]
  have i : IsIntegral ℤ θ := h_loc_10717 ▸ (PolynomialMethods.K.ValuedSubfields_1.arithmetic_valuation_condition_holds R a h).2.2.2.2.1
  have h1 : is_dependent_over_set (exists_uniform_valuation_bound_of_is_algebraic^[5] R) θ := by
    have := dependent_mul (exists_int_eq_coordinate (K := ℂ) (c := (R.factorial : ℤ)) (R := exists_uniform_valuation_bound_of_is_algebraic^[1] R) (by simpa using is_unit_factorial_of_le_1 R)
      (one_le_two.trans (r' 1))) (PolynomialMethods.AckermannBounds_1.is_dependent_over_set_mono_1 h (le_iterate_bounded_step 1 R)) (r' 1)
    rw [it, Int.cast_natCast, ← h_loc_10717] at this
    exact this
  have f1 : aeval θ (derivative (minpoly ℤ θ)) ≠ 0 := by
    have := (minpoly.irreducible (i.tower_top (A := ℚ))).separable.aeval_derivative_ne_zero (minpoly.aeval ℚ θ)
    rwa [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ i, derivative_map, aeval_map_algebraMap] at this
  have bi : ∀ (V : ValuationSubring ℂ) (p : ℕ), p.Prime → exists_uniform_valuation_bound_of_is_algebraic^[13] R < p → V.valuation (p : ℂ) < 1 →
      (aeval θ (derivative (minpoly ℤ θ)))⁻¹ ∈ V := by
    intro V p hp c wed_100
    classical
    have m := (minpoly.monic i).map (algebraMap ℤ ℂ)
    rw [← eval_map_algebraMap, ← derivative_map, (IsAlgClosed.splits _).eval_root_derivative m ((mem_roots m.ne_zero).2
      ((eval_map_algebraMap _ _).trans (minpoly.aeval ℤ θ))), ← Multiset.prod_map_inv]
    refine multiset_prod_mem _ fun x u => ?_
    obtain ⟨t', v', rfl⟩ := Multiset.mem_map.1 u
    have h2 : is_dependent_over_set (exists_uniform_valuation_bound_of_is_algebraic^[5] R) t' := h1.imp fun P q => ⟨q.1, q.2.1, q.2.2.1, aeval_eq_zero_of_dvd_aeval_eq_zero
      (minpoly.isIntegrallyClosed_dvd i q.2.2.2)
      ((eval_map_algebraMap _ _).symm.trans ((mem_roots m.ne_zero).1 (Multiset.mem_of_mem_erase v')))⟩
    have h3 := dependent_add_1 (PolynomialMethods.AckermannBounds_1.is_dependent_over_set_mono_1 h1 (le_iterate_bounded_step 4 _)) (dependent_mul (exists_int_eq_coordinate (K := ℂ) (c := -1) (by simpa using one_le_two.trans (r' 5))
      (one_le_two.trans (r' 5))) h2 (r' 5)) ((r' 5).trans (le_iterate_bounded_step 4 _))
    rw [it, it, Int.cast_neg, Int.cast_one, neg_one_mul, ← sub_eq_add_neg] at h3
    exact (PolynomialMethods.K.ValuedSubfields_1.arithmetic_valuation_condition_holds _ _ (PolynomialMethods.K.ValuedSubfields_1.dependent_inv h3)).2.2.2.2.2.1 p hp c V wed_100
  refine ⟨exists_uniform_valuation_bound_of_is_algebraic^[13] R, (special_linear_small_rank b).trans (valuation_bound_mono_3 (by norm_num) R), fun p _ e ι l n s => ?_⟩
  have hp : p.Prime := Fact.out
  have fl : R.factorial < p := ((is_unit_factorial_of_le_1 R).trans (le_iterate_bounded_step 12 (exists_uniform_valuation_bound_of_is_algebraic R))).trans_lt l
  have dl : d.natAbs < p := by rw [hd, Int.natAbs_natCast]; exact fl
  have complex_coordinate_components : e.w.V.valuation (p : ℂ) < 1 := (comap_valuation_lt_one_iff e (p : ℂ)).1 (by rw [← map_natCast ι p, n]; exact Padic.norm_p_lt_one)
  have bV := bi e.w.V p hp l complex_coordinate_components
  clear bi
  have pair_eq_code_of_equality := minpoly.aeval ℤ θ
  generalize minpoly ℤ θ = f at pair_eq_code_of_equality f1 bV
  have exists_uniform_adjoint_residual_bound : ∀ x : ℂ, IsIntegral ℤ x → ∃ y : e.w.V, (y : ℂ) = x := fun x h => IsIntegrallyClosed.isIntegral_iff.1 (h.tower_top (A := e.w.V))
  obtain ⟨θ, rfl⟩ := exists_uniform_adjoint_residual_bound θ i
  let j : ℤ_[p] →+* e.w.V := (ι.comp PadicInt.Coe.ringHom).codRestrict _ fun z => (e.valuation_le_pow_of_mem_pow _).2 ((n _).trans_le z.2)
  have r : ∀ z, residue _ (j z) = 0 ↔ ‖z‖ < 1 := fun z => by
    rw [residue_eq_zero_iff, e.w.V.valuation_lt_one_iff, ← comap_valuation_lt_one_iff]; exact iff_of_eq (congrArg (· < 1) (n z))
  have ev : ∀ g : ℤ[X], ((aeval θ g : e.w.V) : ℂ) = aeval (θ : ℂ) g := fun g => (aeval_algHom_apply e.w.V.subtype.toIntAlgHom θ g).symm
  have symmetric_shear_conjugation : aeval θ f = 0 := Subtype.ext ((ev f).trans pair_eq_code_of_equality)
  have g1 : IsUnit (aeval θ (derivative f)) :=
    IsUnit.of_mul_eq_one ⟨_, bV⟩ (Subtype.ext (by rw [MulMemClass.coe_mul, ev, OneMemClass.coe_one]; exact mul_inv_cancel₀ f1))
  haveI : CharP (ResidueField e.w.V) p := (CharP.charP_iff_prime_eq_zero hp).2 (by
    rw [← map_natCast ((residue _).comp j)]; exact (r p).2 Padic.norm_p_lt_one)
  obtain ⟨m, hm⟩ := (mem_bot_iff_intCast p _).1 ((Subfield.mem_bot_iff_pow_eq_self _ p).2 (show residue _ θ ^ p = _ by
    obtain ⟨_, t⟩ := residue_frobenius_iterate e θ 1
    rw [pow_one p] at t
    exact t.symm.trans (congrArg _ (Subtype.ext (show e.v.σ _ = _ by rw [hθ, map_zsmul, s])))))
  have k : ∀ g : ℤ[X], residue _ (j (aeval (m : ℤ_[p]) g)) = residue _ (aeval θ g) := fun g =>
    (aeval_algHom_apply ((residue _).comp j).toIntAlgHom _ g).symm.trans ((congrArg (aeval · g) ((map_intCast _ m).trans hm)).trans
      (aeval_algHom_apply (residue _).toIntAlgHom θ g))
  have u : ‖aeval (m : ℤ_[p]) (derivative f)‖ = 1 := (PadicInt.norm_le_one _).eq_of_not_lt fun c =>
    (g1.map (residue _)).ne_zero ((k _).symm.trans ((r _).2 c))
  obtain ⟨z, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype, -⟩ := hensels_lemma (F := f) (a := (m : ℤ_[p])) (by
    rw [u, one_pow]; exact (r _).1 (by rw [k, symmetric_shear_conjugation, map_zero]))
  obtain rfl : θ = j z := IsLocalRing.eq_of_eval_eq_zero_of_not_isUnit_sub (f := f.map (algebraMap ℤ _)) ((eval_map_algebraMap _ _).trans symmetric_shear_conjugation)
    ((eval_map_algebraMap _ _).trans ((aeval_algHom_apply j.toIntAlgHom z f).trans (by rw [map_zeta_ratio_inv_action, map_zero]))) (fun c =>
      (c.map (residue _)).ne_zero (by
        have := (r _).2 (determinant_product_equations_of_fintype.trans_eq u)
        rw [map_sub, map_sub, map_intCast, map_intCast, hm, sub_eq_zero] at this
        rw [map_sub, this, sub_self])) (by rwa [derivative_map, eval_map_algebraMap])
  have x : ι (z / d) = a := by
    rw [map_div₀, map_intCast, div_eq_iff (Int.cast_ne_zero.2 d0), mul_comm, ← zsmul_eq_mul]; exact hθ
  exact ⟨_, x, (e.valuation_le_pow_of_mem_pow _).2 (by rw [← x, n, norm_div, padic_norm_int_eq_one_of_small d0 dl, div_one]; exact z.2)⟩

theorem number_field_integrality_criterion : relation_path_condition := fun R a b h => exists_padic_preimage_of_fixed_1 R a b h

end PolynomialMethods.ArithmeticPolynomial_4.Pol_101
