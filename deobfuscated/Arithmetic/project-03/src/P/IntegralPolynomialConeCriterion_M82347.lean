module
public import P.BoundedMonicRelationAfterScaling_M36190
public import P.EffectiveFormBoundedMono_M82996

public section

noncomputable section

namespace w_arith.AbelianHeights_1.GradedOperatorExpansion.local_bound_of_relation_and_growth

open MvPolynomial w_arith.V.EffectiveForm_1 w_arith.number_field_absolute_value_condition_33

private lemma bounded_unit_variable : Bounded_1 1 (X () : MvPolynomial Unit ℤ) := by
  refine ⟨by rw [totalDegree_X], ?_⟩
  rw [support_X, Finset.sum_singleton, coeff_X]
  norm_num

theorem integral_polynomial_cone_criterion : integral_polynomial_bound_1 := by
  intro G hG hT E g r t x h_loc_6618 ht hx hxi M h_monic_27 hM
  classical
  obtain ⟨⟨⟨h_mem_1466, h_loc_22492, hlo_138, -, har_101, h_arg_14177, -, -, -, -, hInt, -⟩, -⟩, -, -, -, -, h_loc_14536⟩ := hT
  have it : ∀ k, G (G^[k] g) = G^[k + 1] g := fun k => (Function.iterate_succ_apply' G k g).symm
  have le_iterate_bounded_step : ∀ {i j : ℕ}, i ≤ j → G^[i] g ≤ G^[j] g := fun h => Num_100.iterate_le_size_add_mul hG h le_rfl
  have standard_growth_le : ∀ k, g ≤ G^[k] g := fun k => Num_100.le_iterate_of_growth hG k g
  have pos : ∀ k, 1 ≤ G^[k + 1] g := fun k => by
    rw [← it]; have := Num_100.add_two_le_majorant_1 hG (G^[k] g); omega
  have hr : r ≤ g := by simpa using h_loc_6618.2.1
  have h_loc_8343 : ∀ k, E.Inv_100 (G^[k] g) t := fun k => FinitelyIndexedField.Inv_100.mono' h_loc_6618 (standard_growth_le k)
  have hx' : ∀ k, Alg_102 (G^[k] g) E.y x := fun k => alg_111 (standard_growth_le k) hx
  obtain ⟨N, P, lie_103, -, hP⟩ := siegel_family_bound_of_prime_window hG hInt har_101 E (G^[1] g) r t (h_loc_8343 1)
    (fun _ : Unit => x) (by simpa using pos 0) (fun _ => hx' 1) fun _ => hxi
  have hm : M.natDegree ≤ G^[10] g := by
    refine (minimal_polynomial_divisibility_reduction t M x hM (P ()) (hP ()).1 N lie_103.ne' (hP ()).2.2).trans ?_
    have := (hP ()).2.1.1
    rw [← Function.iterate_add_apply] at this
    simpa using this
  have ten_101 : ∀ j, j ≤ G^[10] g → Alg_102 (G^[12] g) E.y (x ^ j) := fun j hj => by
    have hb : Bounded_1 (G^[11] g) ((X () : MvPolynomial Unit ℤ) ^ j) :=
      effective_form_bounded_mono_1 (by rw [mul_one]; exact hj.trans (le_iterate_bounded_step (by norm_num)))
        (mv_polynomial_bounded_pow bounded_unit_variable j)
    rw [← it]
    refine (h_loc_22492 E (G^[11] g) Unit).1 (fun _ => x) _ (fun _ => hx' 11)
      ⟨X () ^ j, 1, hb, ?_, by simp, by simp⟩
    simpa using bounded_constant_polynomial_1 (σ := Unit) (g := G^[11] g) 1 (by simp [Nat.one_le_two_pow])
  have h_linIndep_45 : ∀ z : E.K, Alg_102 (G^[12] g) E.y z →
      IsIntegral (Algebra.adjoin (gen (Empty.elim : Empty → E.K)) (Set.range t)) z →
      Alg_102 (G^[13] g) t z := fun z hz hzi => by
    rw [← it]
    refine hlo_138 E (G^[12] g) (Option (Fin r)) (fun o => o.elim z t) ⟨(h_loc_8343 12).1, ?_, ?_⟩
      (not_algebraic_independent_option hzi)
    · simpa using Num_100.lev_100 hG (hr.trans (standard_growth_le 11)) (pos 10)
    · rintro (_ | k)
      · exact hz
      · exact (h_loc_8343 12).2.2 k
  let E' : FinitelyIndexedField := { K := E.K, τ := Fin r, y := t, indep := ht }
  have h_le_8346 : Fintype.card E'.τ ≤ G^[13] g := by
    simp only [E', Fintype.card_fin]; exact hr.trans (standard_growth_le 13)
  have h_loc_22655 : E'.Inv_100 (G^[13] g) E'.y :=
    ⟨h_le_8346, h_le_8346, fun k => alg_111 (pos 12) (alg_106 t k)⟩
  have h_loc_5216 : E'.Inv_100 (G^[13] g) fun j : Fin M.natDegree => x ^ (j : ℕ) :=
    ⟨h_loc_22655.1, by simpa using hm.trans (le_iterate_bounded_step (i := 10) (j := 13) (by norm_num)), fun j =>
      h_linIndep_45 _ (ten_101 j (by have := j.2; omega)) (hxi.pow _)⟩
  have h_le_69 : M.eval₂ (aeval t).toRingHom x = 0 := (hM M).2 dvd_rfl
  have hmem : ∀ z ∈ IntermediateField.adjoin (gen t) {x},
      z ∈ Submodule.span (gen t) (Set.range fun j : Fin M.natDegree => x ^ (j : ℕ)) :=
    fun z hz => integral_relation_of_scaled_root t M h_monic_27 x h_le_69 1 one_ne_zero x (by simp) z hz
  obtain ⟨a, p, q, hxa, h_arg_817⟩ := exists_residue_approximation hG h_arg_14177 har_101 E' (G^[13] g) M.natDegree x
    (x ^ M.natDegree) h_loc_5216 h_loc_22655 (h_linIndep_45 _ (ten_101 M.natDegree hm) (hxi.pow _))
    (hmem _ (pow_mem (IntermediateField.mem_adjoin_simple_self _ _) _))
  have ha : ∀ j, a j = -aeval t (M.coeff j) := by
    have h0 := monic_relation_power_basis t M h_monic_27 x hM (fun j => a j + aeval t (M.coeff j))
      (fun j => p j + q j * M.coeff j) q (fun j => (h_arg_817 j).2.2.2.1)
      (fun j => by
        have h := (h_arg_817 j).2.2.2.2
        change aeval t (q j) * a j = aeval t (p j) at h
        rw [map_add, map_mul, ← h]; ring) (by
        simp only [add_mul, Finset.sum_add_distrib]
        rw [← hxa, root_power_eq_neg_lower_sum t M h_monic_27 x h_le_69]
        ring)
    exact fun j => eq_neg_of_add_eq_zero_left (h0 j)
  have h_loc_10337 : ∀ j : Fin M.natDegree, Bounded_1 (G^[16] g) (M.coeff j) := fun j => by
    have h1 : Alg_102 (G^[15] g) E'.y (-a j) := by
      rw [← it]; exact (h_mem_1466 E' (G^[14] g) (a j) (a j) (by rw [← it]; exact (h_arg_817 j).1)
        (by rw [← it]; exact (h_arg_817 j).1)).2.2.1
    rw [← it]
    refine h_loc_14536 E' (G^[15] g) (M.coeff j) (h_le_8346.trans (le_iterate_bounded_step (by norm_num))) ?_
    simpa [E', ha] using h1
  refine ⟨hm.trans (le_iterate_bounded_step (by norm_num)), fun k => ?_⟩
  rcases lt_trichotomy k M.natDegree with hk | hk | hk
  · exact effective_form_bounded_mono_1 (le_iterate_bounded_step (by norm_num)) (h_loc_10337 ⟨k, hk⟩)
  · rw [hk, h_monic_27.coeff_natDegree]
    exact bounded_constant_polynomial_1 1 (Nat.one_le_two_pow)
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hk]
    exact ⟨by simp, by simp⟩

end w_arith.AbelianHeights_1.GradedOperatorExpansion.local_bound_of_relation_and_growth
