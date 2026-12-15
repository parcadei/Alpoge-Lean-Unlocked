import P.SublatticeShiftAndTailConditions_M25132
import P.ArithmeticAction_M01580
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AlgebraicCoordinates_1.padic_differential_family
open Filter ValuedFieldExtensions_6 E291425 ENNReal Polynomial
noncomputable section

theorem exceptional_valuation_count_le_weight {ι : Type} [Fintype ι] (σ : RationalUltrascale) (s : ι → σ.Q) (h : ∀ a ∈ exists_intermediate_field_with_indep_generators s, σ.projective_point_field_condition a) (h0 : ∀ i, s i ≠ 0)
    (i : ι) : σ.matrix_sequence_hom {q | (σ.quotient_valuation_subring q).valuation (s i) ≠ sup_coordinate_valuation (σ.quotient_valuation_subring q) s} ≤ σ.recursive_weight_bound s := by
  have h1 := σ.mul_bad_place_weight_le_height s i 1 (h0 i)
  rw [Nat.cast_one, one_mul, ← add_zero (σ.matrix_sequence_hom _), ← σ.exceptional_set_measure_zero (fun j => s i / s j) fun j => h _ ⟨i, j, rfl⟩] at h1
  refine (σ.matrix_sequence_hom_mono _ _ fun q hq => or_iff_not_imp_right.2 fun e => ?_).trans ((σ.matrix_sequence_union_le_add _ _).trans h1)
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨i, Finset.mem_univ i⟩ fun i => (σ.quotient_valuation_subring q).valuation (s i)
  have p := zero_lt_iff.2 ((map_ne_zero (σ.quotient_valuation_subring q).valuation).2 (h0 j))
  have := (σ.quotient_valuation_le_coordinate q).2.2 (s i / s j) (not_not.1 fun e' => e ⟨j, e'⟩) (by
    rw [map_div₀, div_lt_one₀ p, ← hj]
    exact lt_of_le_of_ne (Finset.le_sup (f := fun i => (σ.quotient_valuation_subring q).valuation (s i)) (Finset.mem_univ i)) hq)
  rwa [map_div₀, div_le_iff₀ p, ← hj, ← pow_one ((σ.quotient_valuation_subring q).valuation (σ.quotient_coord q))] at this

theorem sup_valuation_one_pair {Ω : Type} [Field Ω] (O : ValuationSubring Ω) (a : Ω) : sup_coordinate_valuation O ![1, a] = max 1 (O.valuation a) := by
  simp [sup_coordinate_valuation, Finset.univ_fin2]

theorem exists_integral_curve_polynomial : ∃ (σ : RationalUltrascale) (T : σ.Q), σ.projective_point_field_condition T ∧ σ.recursive_weight_bound ![1, T] = 1 ∧ Transcendental base_field T := by
  have hh : ∀ n : ℕ, affineHeight_1 ![1, ((n + 1 : ℕ) : base_field)] = Real.log (n + 1 : ℕ) := fun n => by
    obtain ⟨K⟩ : Nonempty translated_modular_norm := ⟨translated_modular_norm.gen fun _ : Unit => 1⟩
    have h1 := (affine_height_embedding_1 K fun j => algebraMap ℚ K.F (![1, ((n + 1 : ℕ) : ℚ)] j)).trans (map_ad_intertwiner (algebraMap ℚ K.F) _)
    rw [lie_hom_of_commutator, Module.finrank_self, Nat.cast_one, div_one, Height.logHeight_swap, ← Height.logHeight₁_eq_logHeight,
      Rat.logHeight₁_natCast] at h1
    refine Eq.trans (congrArg affineHeight_1 (funext fun j => ?_)) h1
    fin_cases j <;> simp
  obtain ⟨σ, n, blo_104, hn⟩ : ∃ (σ : RationalUltrascale) (n : σ.I → ℕ), (∀ i, Real.log (n i + 1 : ℕ) = σ.J i) ∧
      ∀ c, ∀ᶠ i in σ.U, c < n i := ⟨⟨ℕ, hyperfilter ℕ, fun n => Real.log (n + 1 : ℕ), (Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))).mono_left Nat.hyperfilter_le_atTop⟩, id,
    fun _ => rfl, fun c => Nat.hyperfilter_le_atTop (eventually_gt_atTop c)⟩
  obtain ⟨T, r⟩ : ∃ T : σ.Q, ∀ᶠ i in σ.U, σ.rep T i = ((n i + 1 : ℕ) : base_field) :=
    ⟨_, σ.eventually_rep_mk_eq fun i => ((n i + 1 : ℕ) : base_field)⟩
  have g : σ.recursive_weight_bound ![1, T] = 1 := (σ.filter_value_congr ((r.and σ.exists_submodule_limit_model_1).mono fun i h => Eq.trans (congrArg affineHeight_1
    (funext fun j => by fin_cases j; exacts [h.2, h.1])) ((hh (n i)).trans (blo_104 i)))).trans σ.projective_generator_bound_eq_one
  refine ⟨σ, T, ⟨⟨1, r.mono fun n h => ?_⟩, ?_, g.trans_ne one_ne_top⟩, g, fun h => ?_⟩
  · rw [h, ← map_natCast (algebraMap ℚ base_field), minpoly.eq_X_sub_C, natDegree_X_sub_C]
  · obtain ⟨c, hc⟩ := bounded_height_on_finite_extension ⊥
    have := σ.filter_weight_le_of_eventually_le (f := fun i => base_field_height (σ.rep T i)) (g := σ.J) (C := c) zero_le_one le_rfl (r.mono fun n h => by
      rw [h, one_mul, zero_mul, zero_add]; exact hc _ (natCast_mem _ _))
    rwa [ofReal_one, one_mul, ofReal_zero, zero_mul, nonpos_iff_eq_zero] at this
  · obtain ⟨c, rfl⟩ := minpoly.mem_range_of_degree_eq_one base_field T
      (IsAlgClosed.degree_eq_one_of_irreducible base_field (minpoly.irreducible h.isIntegral))
    have e := (r.and (σ.submodule_limit_of_constant c)).mono fun _ h => h.1.symm.trans h.2
    obtain ⟨i, h1⟩ := e.exists
    obtain ⟨i', h2, h3⟩ := (e.and (hn (n i))).exists
    exact h3.ne (Nat.succ_injective (Nat.cast_injective (h1.trans h2.symm)))

section
variable {Ω : Type} [Field Ω] [Algebra base_field Ω] {O : ValuationSubring Ω} (hO : Over base_field O) {T : Ω}
include hO

theorem valuation_le_of_norm_le {c : base_field} (h : c ≠ 0) : O.valuation (algebraMap base_field Ω c) = 1 := hO.valuation_base_unit h

theorem valuation_le_of_padic_norm_le {a : base_field[X]} {m : ℕ} (h : a.natDegree ≤ m) : O.valuation (aeval T a) ≤ max 1 (O.valuation T) ^ m := by
  rw [aeval_eq_sum_range]
  refine O.valuation.map_sum_le fun i hi => ?_
  rw [Algebra.smul_def, map_mul, map_pow]
  exact (mul_le_of_le_one_left' (O.valuation_le_one ⟨_, hO _⟩)).trans ((pow_le_pow_left' (le_max_right 1 _) i).trans
    (pow_le_pow_right' (le_max_left _ _) ((Nat.le_of_lt_succ (Finset.mem_range.1 hi)).trans h)))

theorem valuation_sub_polynomial_dichotomy (P : base_field) : O.valuation (aeval T (X - C P)) = max 1 (O.valuation T) ∨
    O.valuation (aeval T (X - C P)) < 1 ∧ max 1 (O.valuation T) = 1 := by
  rcases le_or_gt (O.valuation T) 1 with h | h
  · have := valuation_le_of_padic_norm_le hO (T := T) (natDegree_X_sub_C_le P)
    rw [pow_one, max_eq_left h] at this
    rw [max_eq_left h]
    exact this.eq_or_lt.imp_right fun h => ⟨h, rfl⟩
  · rw [max_eq_right h.le, map_sub, aeval_X, aeval_C]
    exact .inl (O.valuation.map_sub_eq_of_lt_left ((O.valuation_le_one ⟨_, hO P⟩).trans_lt h))

theorem valuation_aeval_eq_one_of_eval_ne_zero {P : base_field} (h : O.valuation (aeval T (X - C P)) < 1) (h1 : max 1 (O.valuation T) = 1) {a : base_field[X]}
    (h0 : a.eval P ≠ 0) : O.valuation (aeval T a) = 1 := by
  obtain ⟨b, e⟩ := X_sub_C_dvd_sub_C_eval (p := a) (a := P)
  have := valuation_le_of_padic_norm_le hO (T := T) (le_refl b.natDegree)
  rw [h1, one_pow] at this
  rw [eq_add_of_sub_eq' e, map_add, aeval_C, O.valuation.map_add_eq_of_lt_left, valuation_le_of_norm_le hO h0]
  rw [valuation_le_of_norm_le hO h0, map_mul, map_mul]
  exact (mul_le_of_le_one_right' this).trans_lt h

end

theorem recursive_weight_aeval_le {σ : RationalUltrascale} {T : σ.Q} (g1 : σ.recursive_weight_bound ![1, T] = 1) {ι : Type} [Fintype ι] (a : ι → base_field[X]) {d : ℕ}
    (hd : ∀ i, (a i).natDegree ≤ d) : σ.recursive_weight_bound (fun i => aeval T (a i)) ≤ d := by
  by_cases h : (fun i => aeval T (a i)) = 0
  · rw [h]; exact (σ.recursive_weight_const_eq_zero 0).trans_le zero_le
  have := σ.weight_le_of_valuation_le _ ![1, T] h 1 d one_ne_zero fun O hO => by
    rw [map_one, one_mul, pow_one, sup_valuation_one_pair]
    exact Finset.sup_le fun i _ => valuation_le_of_padic_norm_le hO (hd i)
  rwa [Nat.cast_one, one_mul, g1, mul_one] at this

theorem count_1 {σ : RationalUltrascale} {T : σ.Q} (hT : σ.projective_point_field_condition T) (g1 : σ.recursive_weight_bound ![1, T] = 1) (tr : Transcendental base_field T)
    {B κ : Type} [Fintype B] [Fintype κ] {j : B → σ.Q} {u : B → κ → σ.Q} {m : ℕ} (hb : σ.valuation_family_bound j u m)
    {x : Fin 3 → base_field[X]} (x0 : ∀ i, x i ≠ 0) (has_deriv_at_linear_exp_action : ∀ i, (x i).natDegree ≤ m) (β₀ : B) {c : base_field} (c0 : c ≠ 0)
    (eventually_eq_of_equal_invariants : j β₀ * (aeval T (x 1) / aeval T (x 0) * (aeval T (x 2) / aeval T (x 0)) * algebraMap base_field σ.Q c) = 1)
    (u0 : ∀ k, (∃ i, u β₀ k = aeval T (x i) / aeval T (x 0)) ∨ ∃ c ≠ 0, u β₀ k = algebraMap base_field σ.Q c)
    (S : Finset base_field) (h : ∀ P ∈ S, (∀ i, (x i).eval P ≠ 0) ∧ ∃ (β : B) (a b : base_field[X]), a.eval P ≠ 0 ∧
      j β * aeval T ((X - C P) ^ 2 * b) = aeval T a) : S.card ≤ 4 * m := by
  classical
  have n0 : ∀ a : base_field[X], a ≠ 0 → aeval T a ≠ 0 := fun a h e => h (transcendental_iff.1 tr a e)
  obtain ⟨E, hE⟩ := σ.exists_small_entry_of_triangle_sum_le
  have cont_diff_at_smul_fderiv_apply : ∀ {ι : Type} (a : ι → base_field[X]), ∀ y ∈ exists_intermediate_field_with_indep_generators fun i => aeval T (a i), σ.projective_point_field_condition y := by
    have : ∀ a : base_field[X], aeval T a ∈ E := fun a => by
      rw [aeval_eq_sum_range]
      exact sum_mem fun i _ => E.smul_mem (pow_mem ((hE T).2 hT) i)
    rintro ι a _ ⟨i, k, rfl⟩
    exact (hE _).1 (div_mem (this _) (this _))
  have t0 : ![1, T] ≠ 0 := fun e => one_ne_zero (congrFun e 0)
  obtain ⟨ι', _, a', a1, a2, -⟩ := σ.affine_height_scaling ![1, T] (S.card * 2)
  let l : S → Fin 2 → base_field[X] := fun P => ![1, X - C P.1]
  have analytic_at_of_local_condition : ∀ P i, l P i ≠ 0 := fun P i => by fin_cases i; exacts [one_ne_zero, X_sub_C_ne_zero _]
  have A : ∀ O : ValuationSubring σ.Q, (∀ P ∈ S, O.valuation (aeval T (X - C P)) = max 1 (O.valuation T)) →
      O.valuation (j β₀ / (∏ P ∈ S, aeval T (X - C P)) ^ 2) * sup_coordinate_valuation O a' ≤ O.valuation (j β₀) ^ 1 * sup_coordinate_valuation O a' ^ 0 :=
    fun O h => by
    rw [a1, sup_valuation_one_pair, map_div₀, map_pow, map_prod, Finset.prod_congr rfl h, Finset.prod_const, ← pow_mul, pow_one,
      pow_zero, mul_one, div_mul_cancel₀ _ (pow_ne_zero _ (zero_lt_one.trans_le (le_max_left _ _)).ne')]
  have m1 := σ.valuation_cover_criterion a' (a2 t0) hb 1 0 0 (div_ne_zero (left_ne_zero_of_mul_eq_one eventually_eq_of_equal_invariants) (pow_ne_zero 2
    (Finset.prod_ne_zero_iff.2 fun P (_ : P ∈ S) => n0 _ (X_sub_C_ne_zero P)))) ∅
    ({q | ∃ i, (σ.quotient_valuation_subring q).valuation (aeval T (x i)) ≠ sup_coordinate_valuation (σ.quotient_valuation_subring q) fun i => aeval T (x i)} ∪
      ⋃ P : S, {q | (σ.quotient_valuation_subring q).valuation (aeval T (l P 1)) ≠ sup_coordinate_valuation (σ.quotient_valuation_subring q) fun i => aeval T (l P i)})
    (fun O hO => ?_) (fun q hq => ⟨β₀, fun k => ?_, A _ fun P hP => (valuation_sub_polynomial_dichotomy (σ.quotient_valuation_subring_over_base q) P).resolve_right fun e => ?_⟩)
    fun _ h => h.elim
  · have dot_product_singleton_words := σ.weight_le_of_valuation_le ![1, T] a' t0 (S.card * 2) 1 one_ne_zero fun O _ => by rw [map_one, one_mul, pow_one, a1]
    have ad_cube_apply_eq_ad_apply := (σ.exceptional_coordinate_measure_le _ (cont_diff_at_smul_fderiv_apply x) fun i => n0 _ (x0 i)).trans (mul_le_mul' le_rfl (recursive_weight_aeval_le g1 x has_deriv_at_linear_exp_action))
    have number_field_polynomial_data_2 := σ.measure_union_le_card_mul _ _ fun P : S => (exceptional_valuation_count_le_weight σ _ (cont_diff_at_smul_fderiv_apply (l P)) (fun i => n0 _ (analytic_at_of_local_condition P i)) 1).trans
      (recursive_weight_aeval_le g1 (l P) (d := 1) fun i => by
        fin_cases i; exacts [natDegree_one.trans_le zero_le_one, natDegree_X_sub_C_le _])
    simp only [Nat.cast_zero, zero_mul, add_zero, zero_add, Nat.cast_one, one_mul,    mul_one, g1, Fintype.card_coe,
      Fintype.card_fin] at m1 dot_product_singleton_words ad_cube_apply_eq_ad_apply number_field_polynomial_data_2
    have core_condition_22 := dot_product_singleton_words.trans (m1.trans (add_le_add le_rfl ((σ.matrix_sequence_union_le_add _ _).trans (add_le_add ad_cube_apply_eq_ad_apply number_field_polynomial_data_2))))
    have : S.card * 2 ≤ m + (3 * m + S.card) := by exact_mod_cast core_condition_22
    omega
  · by_cases e : ∀ P ∈ S, O.valuation (aeval T (X - C P)) = max 1 (O.valuation T)
    · exact ⟨β₀, A O e⟩
    push Not at e
    obtain ⟨P, hP, e⟩ := e
    obtain ⟨e1, e2⟩ := (valuation_sub_polynomial_dichotomy hO P).resolve_left e
    obtain ⟨h1, β, a, b, h2, h3⟩ := h P hP
    have shifted_commutator_sandwich_eq_zero := congrArg O.valuation eventually_eq_of_equal_invariants
    have mul_106 := congrArg O.valuation h3
    have ad_mul_vec_eq_inclusion_mul_ad_mul_projection := valuation_le_of_padic_norm_le hO (T := T) (le_refl b.natDegree)
    simp only [map_mul, map_div₀, map_one, valuation_aeval_eq_one_of_eval_ne_zero hO e1 e2 (h1 _), valuation_le_of_norm_le hO c0, div_one, mul_one] at shifted_commutator_sandwich_eq_zero
    rw [valuation_aeval_eq_one_of_eval_ne_zero hO e1 e2 h2, map_mul, map_mul, map_mul, map_pow, map_pow, ← mul_assoc] at mul_106
    rw [e2, one_pow] at ad_mul_vec_eq_inclusion_mul_ad_mul_projection
    refine ⟨β, ?_⟩
    rw [a1, sup_valuation_one_pair, e2, one_pow, one_pow, mul_one, mul_one, pow_one, map_div₀, shifted_commutator_sandwich_eq_zero, map_pow, map_prod,
      Finset.prod_eq_single_of_mem P hP fun P' _ n => valuation_aeval_eq_one_of_eval_ne_zero hO e1 e2 (by simpa [sub_eq_zero] using n.symm),
      div_le_iff₀ (zero_lt_iff.2 (pow_ne_zero 2 ((_root_.map_ne_zero _).2 (n0 _ (X_sub_C_ne_zero P)))))]
    exact mul_106.ge.trans (mul_le_of_le_one_right' ad_mul_vec_eq_inclusion_mul_ad_mul_projection)
  · rcases u0 k with ⟨i, e⟩ | ⟨c, c0, e⟩
    · have v : ∀ i, (σ.quotient_valuation_subring q).valuation (aeval T (x i)) = _ := fun i => not_not.1 fun e => hq (.inl ⟨i, e⟩)
      rw [e, map_div₀, (v i).trans (v 0).symm, div_self ((_root_.map_ne_zero _).2 (n0 _ (x0 0)))]
    · rw [e, valuation_le_of_norm_le (σ.quotient_valuation_subring_over_base q) c0]
  · refine hq (.inr (Set.mem_iUnion.2 ⟨⟨P, hP⟩, (e.1.trans_le (le_trans (le_of_eq ?_) (Finset.le_sup
      (f := fun i => (σ.quotient_valuation_subring q).valuation (aeval T (l ⟨P, hP⟩ i))) (Finset.mem_univ 0)))).ne⟩))
    simp [l]

end
end AlgebraicCoordinates_1.padic_differential_family
