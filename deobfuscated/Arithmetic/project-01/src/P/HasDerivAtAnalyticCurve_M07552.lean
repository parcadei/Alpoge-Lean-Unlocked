import P.ExistsSubstHomPreservingConstant_M19671
import P.ExistsBoundedEliminantOfInvariantFamil_M28079

set_option autoImplicit false
noncomputable section
namespace UniformPoints_1.CoefficientValuation
open MvPolynomial E291425
open Filter hiding map
section
variable {k K ι τ τ' τ'' : Type} [Field k] [Field K] [Algebra k K] [Fintype ι] {y : ι → K}
theorem uniform_points_le_trans {g g' : ℕ} {F : MvPolynomial τ K} {G : MvPolynomial τ' K} {H : MvPolynomial τ'' K} (h : UniformPoints_1.Le k y g F G) (h' : UniformPoints_1.Le k y g' G H) : UniformPoints_1.Le k y (g + g') F H := by
  obtain ⟨φ, base_change_morphism, h⟩ := h
  obtain ⟨ψ, psi_cast_add, h'⟩ := h'
  refine ⟨ψ * φ, mul_ne_zero psi_cast_add base_change_morphism, fun O o => ?_⟩
  rw [map_mul, mul_assoc, add_comm g, pow_add, ← mul_assoc (adjoin_image_eq_top_of_base_change O H)]
  exact (mul_le_mul_right (h O o) _).trans ((mul_assoc _ _ _).symm.trans_le (mul_le_mul_left (h' O o) _))
theorem uniform_points_le_of_dvd (exists_bounded_specializations : UniformPoints_1.projective_box_power_comparison) {F G : MvPolynomial τ K} (h : F ∣ G) (period_function_space : G ≠ 0) (g : ℕ) : UniformPoints_1.Le k y g F G := by
  obtain ⟨R, rfl⟩ := h
  obtain ⟨a, ha⟩ := support_nonempty.2 (right_ne_zero_of_mul period_function_space)
  refine ⟨R.coeff a, mem_support_iff.1 ha, fun O _ => ?_⟩
  rw [exists_bounded_specializations, mul_comm]
  exact (mul_le_mul_right (Finset.le_sup (f := fun α => O.valuation (R.coeff α)) ha) _).trans (le_mul_of_one_le_right' (one_le_pow_of_one_le' (le_max_left _ _) g))
end

theorem has_deriv_at_analytic_curve (exists_shift_norm_prod_ge : root_coordinate_subspace.absolute_value_condition_56) (sym : UniformPoints_1.substitution_intermediate_valuation_condition) (weighted_monomial_mem : UniformPoints_1.tagged_matrix_inverse_separation_condition) (ideal_tuple_iff : UniformPoints_1.coeff_mem_adjoin_and_nonzero_criterion) (uniform_points_of_polynomial_bound : UniformPoints_1.ideal_tuple_product_and_comparison_laws) (exists_bounded_specializations : UniformPoints_1.projective_box_power_comparison) : UniformPoints_1.projective_box_power_comparison_1 := by
  classical
  rintro k K _ _ _ _ fg ι _ _ ac ne τ y hy ν _ μ W δ x x' hX ⟨E, _, _, _, α, v, v', wed_100, hv', hw⟩
  have weighted_monomial_mem := weighted_monomial_mem k K fg ι ac ne τ y hy
  have d0 (F : MvPolynomial τ K) (n : ℕ) (h : ideal_tuple_condition k y n F) : F ≠ 0 := (ideal_tuple_iff k K fg ι ac ne τ y hy F).2.2 ⟨n, h⟩
  obtain ⟨d1, d2⟩ := uniform_points_of_polynomial_bound k K fg ι ac ne τ y hy
  obtain ⟨r1, r2, -⟩ := exists_shift_norm_prod_ge k E
  obtain ⟨κ, a, inj, sp, li⟩ := exists_linearIndependent' k μ
  have : Finite κ := .of_injective a inj
  have := Fintype.ofFinite κ
  choose c hc using fun j => (Submodule.mem_span_range_iff_exists_fun k).1 (sp.ge (Submodule.subset_span ⟨j, rfl⟩))
  clear sp
  generalize μ ∘ a = β at li hc
  let F : (κ → k) → MvPolynomial τ K := fun t => ∑ l, t l • β l
  let p : (ν → k) → κ → k := fun t l => ∑ j, c j l * t j
  let α' : κ → E := fun l => ∑ j, c j l • α j
  have graded_generator_bound (t) : F (p t) = ∑ j, t j • μ j := by
    simp only [F, p, ← hc, Finset.sum_smul, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [mul_comm]
  let PairedRepresentationBounds (w : Place_1 k E) (T : κ → k) : Prop := NormalizedMultiplicativeWeight w α' T ∧ ideal_tuple_condition k y δ (F T)
  have g_of_lefschetz_and_symmetric_operators (w) (t) (h : NormalizedMultiplicativeWeight w α t) : PairedRepresentationBounds w (p t) := ⟨fun l => by
    convert Place_1.domain_vector_condition.pol_100 (s := Finset.univ) fun j _ => (h j).smul (c j l) using 1
    simp only [α', p, mul_sub, Finset.sum_sub_distrib, Algebra.smul_def, map_sum, map_mul], graded_generator_bound t ▸ hX t (hw w t h)⟩
  have reduction_of_canonical_height_hypotheses : {w | ¬ ∃ T, PairedRepresentationBounds w T}.Finite := (finite_exceptional_valuations_3 α).subset fun w h ⟨t, ht⟩ => h ⟨_, g_of_lefschetz_and_symmetric_operators w t ht⟩
  have fixed_subfield (t) (h : t ≠ 0) : F t ≠ 0 := fun e => h (funext (Fintype.linearIndependent_iff.1 li t e))
  have adjoint_relation_of_local_coordinates {w T} (h : PairedRepresentationBounds w T) : T ≠ 0 := fun e => d0 _ _ h.2 (by simp [F, e])
  have Fs (c : k) (t) : F (c • t) = C (algebraMap k K c) * F t := by
    refine Eq.trans ?_ (Algebra.smul_def c (F t))
    simp only [F, Finset.smul_sum, smul_smul, Pi.smul_apply, smul_eq_mul]
  have key {w T t} (h : PairedRepresentationBounds w T) (h' : t ≠ 0 ∧ ∃ e : E, NormalizedMultiplicativeWeight w (e • α') t) : ideal_tuple_condition k y δ (F t) ∧ F T ∣ F t ∧ F t ∣ F T := by
    obtain ⟨t0, e, he⟩ := h'
    obtain ⟨c, c0, rfl⟩ := exists_nonzero_scalar_multiple h.1 he (adjoint_relation_of_local_coordinates h) t0
    refine ⟨?_, Fs c T ▸ dvd_mul_left _ _, Dvd.intro_left _ ((Fs c⁻¹ _).symm.trans (by rw [inv_smul_smul₀ c0]))⟩
    have := (d2 _ _ δ (d1 _ ((map_ne_zero (algebraMap k K)).2 c0))).1 _ h.2
    rwa [zero_add, ← Fs] at this
  have dp {I : Type} (s : Finset I) (G : I → MvPolynomial τ K) (h : ∀ i ∈ s, ideal_tuple_condition k y δ (G i)) : ideal_tuple_condition k y (s.card * δ) (∏ i ∈ s, G i) := by
    induction s using Finset.cons_induction with
    | empty => simpa using d1 1 one_ne_zero
    | cons i s n ih =>
      rw [Finset.prod_cons, Finset.card_cons, add_mul, one_mul, add_comm]
      exact (d2 _ _ _ (h i (Finset.mem_cons_self _ _))).1 _ (ih fun j m => h j (Finset.mem_cons_of_mem m))
  have iterated_directional_deriv {G : MvPolynomial τ K} (h : ideal_tuple_condition k y δ G) (n : ℕ) : ideal_tuple_condition k y (n * δ) (G ^ n) := by simpa using dp (Finset.range n) (fun _ => G) fun _ _ => h
  have α0 : α' ≠ 0 := fun e => adjoint_relation_of_local_coordinates (g_of_lefschetz_and_symmetric_operators v x wed_100) (funext fun l => residue_representative_unique ((g_of_lefschetz_and_symmetric_operators v x wed_100).1 l) (by simp [e]))
  generalize root_coordinate_subspace.prime_matrix_condition_of_siegel_geometry k E = g at r1 r2
  have mat_110 {P S} (hP : PairedRepresentationBounds P S) {Z : Finset (Place_1 k E)} (ne : Z.Nonempty) (n : P ∉ Z) {T : Place_1 k E → κ → k} (hT : ∀ w ∈ Z, PairedRepresentationBounds w (T w)) :
      UniformPoints_1.Le k y 0 (∏ w ∈ Z, F (T w)) (F S ^ (g + Z.card)) := by
    obtain ⟨χ, c1, c2, curve_point_vanishing_of_fiber_hypotheses, integer_ring_criterion_of_saturation⟩ := exists_bounded_eliminant_of_invariant_family (fun D D' => (r1 D).2.2 D') P Z ne n
    obtain ⟨R, hR⟩ := sym k E χ c1 κ α' α0
    choose u t e1 e2 spe_100 using hR
    have finite_prime_condition_of_max_valuation_diff (c : k) : scaled_from_cols_weight_le (algebraMap k K c) (aeval (fun o : Option κ => o.elim (X none) fun l => rename some (β l)) R) = ∏ i, F (t c i) := by
      refine (aeval_option_rename β c R).trans ((congrArg (aeval β) (e1 c)).trans ?_)
      simp only [F, map_prod, map_sum, map_mul, aeval_C, aeval_X, Algebra.smul_def]
    have integral_polynomial_hypothesis_of_aux_conditions (c) : ∏ i, F (t c i) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => fixed_subfield _ (spe_100 c i).1
    obtain ⟨m, B, evr_100, blm_100, def_100⟩ := weighted_monomial_mem _ fun c => finite_prime_condition_of_max_valuation_diff c ▸ integral_polynomial_hypothesis_of_aux_conditions c
    simp only [finite_prime_condition_of_max_valuation_diff] at blm_100 def_100
    have fb (c) (i) : (u c i).domain_vector_condition (χ - algebraMap k E c) 1 := (e2 c).le ⟨i, rfl⟩
    have par_102 : ∀ᶠ c in cofinite, ∀ i, ∃ T, PairedRepresentationBounds (u c i) T := by
      refine (reduction_of_canonical_height_hypotheses.biUnion (t := fun w => {c | w.domain_vector_condition (χ - algebraMap k E c) 1}) fun w _ => Set.Subsingleton.finite fun c h c' h' => residue_representative_unique h h').subset fun c h => ?_
      obtain ⟨i, hi⟩ := not_forall.1 h
      exact Set.mem_biUnion hi (fb c i)
    obtain ⟨c, auxiliary_height_bound, polynomial_matrix_data_1⟩ := (def_100.and par_102).exists
    have ideal_polynomial_data := ((d2 _ _ _ auxiliary_height_bound).2 _ _ (dp Finset.univ _ fun i _ => (polynomial_matrix_data_1 i).elim fun _ h => (key h (spe_100 c i)).1) (uniform_points_le_of_dvd exists_bounded_specializations dvd_rfl (integral_polynomial_hypothesis_of_aux_conditions c) 0)).1
    have com_109 (i) := key (curve_point_vanishing_of_fiber_hypotheses _ (fb 0 i) ▸ hP : PairedRepresentationBounds (u 0 i) S) (spe_100 0 i)
    have hlo_149 := ((d2 _ _ _ (dp Finset.univ _ fun i _ => (com_109 i).1)).2 _ _ evr_100 (blm_100 0)).2
    rw [Nat.sub_eq_zero_of_le ideal_polynomial_data] at hlo_149
    choose j hj using fun w : Z => (e2 1).ge (integer_ring_criterion_of_saturation w w.2)
    have matrix_factor_eq_of_mul_eq : Function.Injective j := fun w w' e => Subtype.ext ((hj w).symm.trans ((congrArg _ e).trans (hj w')))
    have v1 : ∏ w ∈ Z, F (T w) ∣ ∏ i, F (t 1 i) := by
      rw [← Finset.prod_coe_sort]
      refine (Finset.prod_dvd_prod_of_dvd _ (fun w => F (t 1 (j w))) fun w _ => (key ((hj w).symm ▸ hT w w.2 : PairedRepresentationBounds (u 1 (j w)) (T w)) (spe_100 1 _)).2.1).trans ?_
      rw [← Finset.prod_image (f := fun i => F (t 1 i)) matrix_factor_eq_of_mul_eq.injOn]
      exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.subset_univ _)
    have v0 : ∏ i, F (t 0 i) ∣ F S ^ (g + Z.card) := (Finset.prod_dvd_prod_of_dvd _ (fun _ => F S) fun i _ => (com_109 i).2.2).trans (by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]; exact pow_dvd_pow _ c2)
    exact uniform_points_le_trans (g := 0) (g' := 0) (uniform_points_le_trans (g := 0) (g' := 0) (uniform_points_le_trans (g := 0) (g' := 0) (uniform_points_le_of_dvd exists_bounded_specializations v1 (integral_polynomial_hypothesis_of_aux_conditions 1) 0) (blm_100 1)) hlo_149) (uniform_points_le_of_dvd exists_bounded_specializations v0 (pow_ne_zero _ (d0 _ _ hP.2)) 0)
  refine ⟨0 + g * δ + (0 + g * δ), fun J => ?_⟩
  rcases J.eq_zero_or_pos with rfl | complex_block_matrix
  · exact uniform_points_le_of_dvd exists_bounded_specializations (by simp) (by simp) _
  have := (r2 v).elim fun ζ h => infinite_places_of_negative_order h.1.1
  obtain ⟨Z, map_zeta_ratio_inv_action, rfl⟩ := ((reduction_of_canonical_height_hypotheses.insert v).insert v').infinite_compl.exists_subset_card_eq J
  have determinant_product_equations_of_fintype (w) (h : w ∈ Z) : w ≠ v' ∧ w ≠ v ∧ ∃ T, PairedRepresentationBounds w T := by simpa only [Set.mem_compl_iff, Set.mem_insert_iff, not_or, Set.mem_setOf_eq, not_not] using map_zeta_ratio_inv_action h
  choose! T hT using fun w h => (determinant_product_equations_of_fintype w h).2.2
  have ne := Finset.card_pos.1 complex_block_matrix
  have s : (g + Z.card) * δ - Z.card * δ = g * δ := by rw [add_mul, Nat.add_sub_cancel]
  have g1 := g_of_lefschetz_and_symmetric_operators v x wed_100
  have g2 := g_of_lefschetz_and_symmetric_operators v' x' hv'
  have l {P S} (h : PairedRepresentationBounds P S) : UniformPoints_1.Le k y 0 (F S ^ Z.card) (F S ^ (g + Z.card)) := uniform_points_le_of_dvd exists_bounded_specializations (pow_dvd_pow _ (Nat.le_add_left _ _)) (pow_ne_zero _ (d0 _ _ h.2)) 0
  rw [← graded_generator_bound, ← graded_generator_bound]
  exact uniform_points_le_trans (uniform_points_le_trans (l g2) (s ▸ ((d2 _ _ _ (dp Z _ fun w h => (hT w h).2)).2 _ _ (iterated_directional_deriv g2.2 _) (mat_110 g2 ne (fun h => (determinant_product_equations_of_fintype _ h).1 rfl) hT)).2))
    (uniform_points_le_trans (mat_110 g1 ne (fun h => (determinant_product_equations_of_fintype _ h).2.1 rfl) hT) (s ▸ ((d2 _ _ _ (iterated_directional_deriv g1.2 _)).2 _ _ (iterated_directional_deriv g1.2 _) (l g1)).2))

end UniformPoints_1.CoefficientValuation
