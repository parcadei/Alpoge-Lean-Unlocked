import P.IsDedekindOrder_M64888

noncomputable section

namespace w_arith.EffectiveForm_1

open ValuedFieldExtensions_5 ValuedFieldExtensions_5.valued_extension_condition
open Module IntermediateFieldIndependence_2 NumberField DynamicalSetting_1
open scoped Classical

theorem ideal_norm_condition_holds_3 : ideal_norm_condition_13 := by
  intro P L hD ⟨c₁, scaled_matrix_product_expansion, hc⟩
  have t1 : SublatticeShiftAndTailConditions fun n : ℕ => Real.log n.factorial := .bounded_sum_log (by fun_prop)
  refine ⟨fun p => Real.log p.2.2.factorial + p.2.2 * c₁ (p.1, p.2.1) +
    p.2.2 * (p.1 ^ 2 * p.2.1 + 1 : ℕ) * Real.log p.1.factorial,
    ((t1.comp (by fun_prop)).bounded_sum_absolute_value_add (by fun_prop)).bounded_sum_absolute_value_add (.bounded_sum_absolute_value_mul (by fun_prop) (t1.comp (by fun_prop))),
    fun N₀ m N hm => ⟨_, rfl, ?_⟩⟩
  obtain ⟨A, eA, -, hA⟩ := hc N₀ m hm
  obtain ⟨k, hk⟩ : ∃ k, k = N₀ ^ 2 * m + 1 := ⟨_, rfl⟩
  dsimp only
  rw [← eA, ← hk]
  clear eA hc
  intro F K _ _ _ _ _ _ n C E _ _ _ E' _ _ _ T X Y s b f γ γ' hT hE hP hf hN
  obtain ⟨D⟩ := P.below E E' T hE
  obtain ⟨p1, -, -, -, p2⟩ := P.plain E'
  obtain ⟨projection_eq_of_bracket_eq_zero, transpose_mul_form_eq_form_mul⟩ := p2 _ N₀.factorial_ne_zero
  obtain ⟨l, l1, exists_square_decomposition_of_quartic⟩ := p1 T (fun v => Real.log (D.inf v (γ (D.inf v)).det) - (Real.log N.factorial + N * A))
    fun v => D.t v * Real.log (D.fin v (γ' (D.fin v)).det) + N * k * Real.log (v N₀.factorial)
  have pair_eq_code_of_equality : (Function.support fun v : FinitePlace E => Real.log (v (γ' v).det)).Finite :=
    hN.unit.subset fun v wed_100 h => wed_100 (by simp [h])
  have f1 : (Function.support fun v => D.t v * Real.log (D.fin v (γ' (D.fin v)).det)).Finite :=
    (pair_eq_code_of_equality.preimage' fun w _ => D.fibre w).subset fun v wed_100 => right_ne_zero_of_mul wed_100
  have f2 : (Function.support fun v : FinitePlace E' => N * k * Real.log (v N₀.factorial)).Finite :=
    projection_eq_of_bracket_eq_zero.subset fun v wed_100 => right_ne_zero_of_mul wed_100
  obtain ⟨-, -, y⟩ := (L.form K X).2.2 Y
  obtain ⟨mixed_anticommutator_eq_scaled_delta, y2, -⟩ := y m
  have mem : ∀ a : Fin N → base_field, ∑ j, a j • f j ∈ X.R m 0 := fun a => sum_mem fun j _ => Submodule.smul_mem _ _ (hf j)
  have eq : ∀ a : Fin N → base_field, ∑ j, a j • (f j * Y.D X.x ^ m) = (∑ j, a j • f j) * Y.D X.x ^ m := fun a => by
    simp only [Finset.sum_mul, smul_mul_assoc]
  have det := fun v (M : Matrix (Fin N) (Fin N) E) B hB => hD K Y s b hP.branch v m N (fun j => f j * Y.D X.x ^ m)
    ((algebraMap E base_field).mapMatrix M) B hm hB fun j => (mixed_anticommutator_eq_scaled_delta _).1 (hf j)
  simp only [eq, ← RingHom.map_det] at det
  refine ⟨l, ?_, ?_, ?_⟩
  · simp only [exists_square_decomposition_of_quartic]
    exact (f1.union f2).subset (Function.support_add _ _)
  · rintro _ (⟨v, rfl⟩ | ⟨v, rfl⟩) Q hQ
    · obtain ⟨σ, hσ⟩ := hT.inf v
      obtain ⟨n1, power_growth_estimate_of_le_pow⟩ := hN.inf (D.inf v)
      have := (det (T.inf v) (γ (D.inf v)) _ (Real.exp_pos A).le (fun i Q hQ ρ hρ h => by
        rw [hσ]
        exact hA F K n C X Y s b σ hP _ (mem _) (power_growth_estimate_of_le_pow i σ fun a => by rw [← hσ, D.inf_eq]) Q hQ ρ hρ
          fun j => hσ _ ▸ h j) Q hQ).1
      rw [l1, Real.exp_sub, Real.exp_add, Real.exp_log (InfinitePlace.pos_iff.2 n1), Real.exp_log (by positivity),
        Real.exp_nat_mul, div_mul_eq_mul_div, div_le_one (by positivity), ← D.inf_eq]
      exact this
    · obtain ⟨n1, power_growth_estimate_of_le_pow⟩ := hN.fin (D.fin v)
      obtain ⟨v', r1, r2⟩ := P.root E (T.fin v) (D.fin v) ⟨hT.fin v, D.t v, one_pos.trans_le (D.pos v), D.exists_finite_homogeneous_equations v⟩
      have c : T.fin v N₀.factorial = v N₀.factorial := by simpa using T.exists_finite_homogeneous_equations v N₀.factorial
      have c0 : 0 < v N₀.factorial := FinitePlace.pos_iff.2 (Nat.cast_ne_zero.2 N₀.factorial_ne_zero)
      have := (det (T.fin v) (γ' (D.fin v)) (1 / v N₀.factorial ^ k) (by positivity) (fun i Q hQ ρ hρ h => by
        rw [le_div_iff₀' (by positivity), ← c, hk]
        exact L.fin K Y s b hP.branch _ N₀ m (hT.fin v) (le_of_add_le_left hP.le) _ ((mixed_anticommutator_eq_scaled_delta _).1 (mem _))
          (fun V hV => y2 _ _ (power_growth_estimate_of_le_pow i v' V r1 fun a => (hV a).trans (r2 a).symm)) Q hQ ρ hρ h) Q hQ).2 (hT.fin v)
      rw [exists_square_decomposition_of_quartic, Real.exp_add, mul_comm (D.t v), Real.exp_mul, Real.exp_log (FinitePlace.pos_iff.2 n1), mul_assoc (N : ℝ),
        Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log c0, ← D.exists_finite_homogeneous_equations, mul_right_comm, ← le_div_iff₀ (by positivity),
        ← one_div_pow]
      exact this
  · have d0 : (0 : ℝ) < finrank ℚ E := by exact_mod_cast finrank_pos
    have s0 : ∑ v : InfinitePlace E', (v.mult : ℝ) = finrank ℚ E' := by exact_mod_cast InfinitePlace.sum_mult_eq
    have s1 := D.infinite_place_test fun v => Real.log (v (γ v).det)
    have s2 := D.finite_place_fiber_formula _ pair_eq_code_of_equality
    simp only [Ext.lie_word_functional_of_graph_condition, l1, exists_square_decomposition_of_quartic, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, s0]
    rw [finsum_add_distrib f1 f2, ← mul_finsum, transpose_mul_form_eq_form_mul, valued_extension_condition.compact_chart_density_gluing, ← mul_div_assoc, mul_add, ← s1, ← s2, ← mul_add,
      mul_div_cancel_left₀ _ d0.ne']
    exact le_of_eq (by ring)

end w_arith.EffectiveForm_1
