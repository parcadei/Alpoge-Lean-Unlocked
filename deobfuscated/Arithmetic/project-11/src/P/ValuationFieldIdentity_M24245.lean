module
public import P.RamificationIndexPos_M71027

@[expose] public section

open Module IntermediateField
open scoped WithZero NNReal
noncomputable section
namespace has_bounded_polynomial_representation.V

variable {k F k' E k'' G : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [Mie_100 k F] [Field k']
  [IsAlgClosed k'] [Field E] [Algebra k' E] [Mie_100 k' E] [Field k''] [IsAlgClosed k''] [Field G]
  [Algebra k'' G] [Mie_100 k'' G]
open Polynomial

omit [Mie_100 k F] in
theorem valuation_coeff_mul_pow_le_of_eval (P : PadicComplexValuation k F) (p : F[X]) (y : F) {γ : ℤᵐ⁰}
    (h : ∀ c : k, P.1 (p.eval (algebraMap k F c * y)) ≤ γ) (j : ℕ) : P.1 (p.coeff j * y ^ j) ≤ γ := by
  let W : Submodule k F :=
    { carrier := {z | P.1 z ≤ γ}
      add_mem' a b := P.1.map_add_le a b
      zero_mem' := by simp
      smul_mem' c z hz := by
        rcases eq_or_ne c 0 with rfl | hc
        · simp
        · simpa [Algebra.smul_def, P.2.2 c hc] using hz }
  refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff W _).1 fun l hl => ?_
  have : ∑ i ∈ Finset.range (p.natDegree + 1), monomial i (l (p.coeff i * y ^ i)) = 0 :=
    Polynomial.funext fun c => by
      rw [eval_zero, ← (Submodule.mem_dualAnnihilator l).1 hl _ (h c), eval_eq_sum_range (p := p),
        map_sum, eval_finsetSum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [eval_monomial, mul_comm, ← smul_eq_mul, ← map_smul, Algebra.smul_def, mul_pow, map_pow,
        mul_left_comm]
  have := congrArg (coeff · j) this
  simp only [finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq', Finset.mem_range, coeff_zero] at this
  split_ifs at this with c
  · exact this
  · rw [coeff_eq_zero_of_natDegree_lt (by omega), zero_mul, map_zero]

variable (m : DifferentialLieComparison k F k' E) {P : PadicComplexValuation k F}

omit [IsAlgClosed k] [Mie_100 k F] [IsAlgClosed k'] [Mie_100 k' E] in
theorem local_valuation_comparison_1 : letI := m.φ.toAlgebra; finrank F E = m.finrank_adjoin_le_card_of_galois_labels := by
  let _ := m.φ.toAlgebra
  exact Algebra.finrank_eq_of_equiv_equiv m.φ.rangeRestrictFieldEquiv (RingEquiv.refl E) rfl

theorem valuation_field_identity_1 : letI := m.φ.toAlgebra; FiniteDimensional F E := by
  let _ := m.φ.toAlgebra
  exact finite_of_finrank_pos (local_valuation_comparison_1 m ▸ m.flag_rank_pos)

omit [IsAlgClosed k] [Mie_100 k F] [IsAlgClosed k'] [Mie_100 k' E] in
theorem field_norm_mul (f g : E) : m.sum_sq_norm_inner_matrix_mul_vec_eq (f * g) = m.sum_sq_norm_inner_matrix_mul_vec_eq f * m.sum_sq_norm_inner_matrix_mul_vec_eq g := map_mul _ f g

theorem factorial_exp_ne_zero {f : E} (h : f ≠ 0) : m.sum_sq_norm_inner_matrix_mul_vec_eq f ≠ 0 := by
  let _ := m.φ.toAlgebra
  have := valuation_field_identity_1 m
  exact Algebra.norm_ne_zero_iff.2 h

theorem residue_restriction_lt_one {Q : PadicComplexValuation k' E} {a : F} (h : Q.1 (m.φ a) < 1) : (m.exists_residue_specialization Q).1 a < 1 := by
  rcases eq_or_ne a 0 with rfl | a0
  · simp
  rw [← PadicComplexValuation.valuation_factor_pos_of_finite _ ((_root_.map_ne_zero _).2 a0), m.subgroup_invariant_map_injective] at h
  exact (PadicComplexValuation.valuation_factor_pos_of_finite _ a0).1 ((mul_pos_iff_of_pos_left (m.ramification_index_pos Q)).1 h)

theorem valuation_lt_one_under_specialization {f : E} (hf : ∀ Q, m.exists_residue_specialization Q = P → Q.1 f ≤ 1) :
    P.1 (m.sum_sq_norm_inner_matrix_mul_vec_eq f) ≤ 1 ∧ ∀ Q, m.exists_residue_specialization Q = P → Q.1 f < 1 → P.1 (m.sum_sq_norm_inner_matrix_mul_vec_eq f) < 1 := by
  let _ := m.φ.toAlgebra
  have := valuation_field_identity_1 m
  let O := P.1.valuationSubring
  let _ := (m.φ.comp O.subtype).toAlgebra
  have : IsScalarTower O F E := .of_algebraMap_eq fun _ => rfl
  let A : Subalgebra k' E := { (m.φ.comp O.subtype).range.toSubsemiring with
    algebraMap_mem' a := ⟨⟨algebraMap k F (m.σ.symm a), (P.valuation_exponent_nonneg _).1 (P.order_constant_eq_zero _).ge⟩,
      (m.comm _).trans (by simp)⟩ }
  let _ : Algebra O A := (m.φ.comp O.subtype).rangeRestrict.toAlgebra
  have : IsScalarTower O A E := .of_algebraMap_eq fun _ => rfl
  have : Algebra.IsIntegral O A :=
    Algebra.isIntegral_of_surjective (m.φ.comp O.subtype).rangeRestrict_surjective
  have hi : IsIntegral O f := isIntegral_trans f (integral_of_valuation_bounds A
    (fun Q h => hf Q (m.frame_reciprocal_identity fun a ha => h _ ⟨⟨a, ha⟩, rfl⟩))
    ⟨m.φ P.u, ⟨⟨_, (P.valuation_exponent_nonneg _).1 (zero_le_one.trans P.uniformizer_spec.2.1.ge)⟩, rfl⟩, transcendental_iff_not_mem_range.2 fun ⟨a, ha⟩ => by
      obtain ⟨Q, rfl⟩ := m.residue_specialization_surjective P
      exact (m.ramification_index_pos Q).ne ((Q.order_constant_eq_zero a).symm.trans (congrArg _ ha))⟩)
  have e : P.1 (m.sum_sq_norm_inner_matrix_mul_vec_eq f) = P.1 ((minpoly O f).coeff 0 : F) ^ finrank F⟮f⟯ E := by
    have hi' := Algebra.IsIntegral.isIntegral (R := F) f
    rw [DifferentialLieComparison.sum_sq_norm_inner_matrix_mul_vec_eq, Algebra.norm_eq_norm_adjoin, ← adjoin.powerBasis_gen hi',
      Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly, adjoin.powerBasis_gen, minpoly_gen,
      minpoly.isIntegrallyClosed_eq_field_fractions' F hi]
    simp
  refine ⟨e ▸ pow_le_one' ((minpoly O f).coeff 0).2 _, fun Q hQ h => ?_⟩
  rw [e]
  refine pow_lt_one' (hQ ▸ residue_restriction_lt_one m ?_) finrank_pos.ne'
  have := congrArg (aeval f) (minpoly O f).X_mul_divX_add
  rw [minpoly.aeval, map_add, map_mul, aeval_X, aeval_C, add_eq_zero_iff_neg_eq] at this
  change Q.1 (algebraMap O E _) < 1
  rw [← this, Valuation.map_neg, map_mul]
  refine mul_lt_one_of_lt_of_le h ?_
  rw [aeval_eq_sum_range]
  refine Valuation.map_sum_le _ fun i _ => ?_
  rw [Algebra.smul_def, map_mul, map_pow]
  exact mul_le_one' (((m.spec_stalk_over_iff Q P).2 hQ _).2 ((minpoly O f).divX.coeff i).2)
    (pow_le_one' (hf Q hQ) _)

theorem valuation_norm_eq_one_of_fiber_units {f : E} (hf : ∀ Q, m.exists_residue_specialization Q = P → Q.1 f = 1) : P.1 (m.sum_sq_norm_inner_matrix_mul_vec_eq f) = 1 := by
  obtain ⟨Q, hQ⟩ := m.residue_specialization_surjective P
  have pair_eq_code_of_equality : f ≠ 0 := fun e => by simpa [e] using hf Q hQ
  have : P.1 (m.sum_sq_norm_inner_matrix_mul_vec_eq f) * P.1 (m.sum_sq_norm_inner_matrix_mul_vec_eq f⁻¹) = 1 := by
    rw [← map_mul, ← field_norm_mul, mul_inv_cancel₀ pair_eq_code_of_equality, DifferentialLieComparison.sum_sq_norm_inner_matrix_mul_vec_eq, map_one, map_one]
  exact (valuation_lt_one_under_specialization m fun Q h => (hf Q h).le).1.antisymm (this.ge.trans
    (mul_le_of_le_one_right' (valuation_lt_one_under_specialization m fun Q h => by simp [hf Q h]).1))

theorem ramification_index_eq_1 (P : PadicComplexValuation k F) : ∑ Q ∈ (m.exists_finite_field_parameters P).toFinset, m.e Q = m.finrank_adjoin_le_card_of_galois_labels :=
  (finsum_mem_eq_finite_toFinset_sum _ (m.exists_finite_field_parameters P)).symm.trans (m.ramification_sum_eq_degree P)

theorem valuation_exponent_sum_over_extensions (P : PadicComplexValuation k F) (f : E) :
    P.valuation_pow_degree_le_of_total_degree_le (m.sum_sq_norm_inner_matrix_mul_vec_eq f) = ∑ Q ∈ (m.exists_finite_field_parameters P).toFinset, Q.valuation_pow_degree_le_of_total_degree_le f := by
  classical
  let _ := m.φ.toAlgebra
  have := valuation_field_identity_1 m
  rcases eq_or_ne f 0 with rfl | pair_eq_code_of_equality
  · simp [DifferentialLieComparison.sum_sq_norm_inner_matrix_mul_vec_eq, PadicComplexValuation.valuation_pow_degree_le_of_total_degree_le]
  set S := (m.exists_finite_field_parameters P).toFinset
  have hS : ∀ {Q}, Q ∈ S ↔ m.exists_residue_specialization Q = P := (m.exists_finite_field_parameters P).mem_toFinset
  choose t ht using fun Q => approx S 0 fun Q' => if Q = Q' then -1 else 0
  simp only [Pi.zero_apply, sub_zero] at ht
  have t0 : ∀ Q ∈ S, t Q ≠ 0 := fun Q h e =>
    WithZero.exp_ne_zero ((ht Q Q h).symm.trans (by rw [e, map_zero]))
  have pr : ∀ (a : PadicComplexValuation k' E → ℤ), ∀ T ⊆ S, ∏ Q ∈ T, t Q ^ a Q ≠ 0 ∧
      P.valuation_pow_degree_le_of_total_degree_le (m.sum_sq_norm_inner_matrix_mul_vec_eq (∏ Q ∈ T, t Q ^ a Q)) = ∑ Q ∈ T, a Q * P.valuation_pow_degree_le_of_total_degree_le (m.sum_sq_norm_inner_matrix_mul_vec_eq (t Q)) ∧
      ∀ Q' ∈ S, Q'.valuation_pow_degree_le_of_total_degree_le (∏ Q ∈ T, t Q ^ a Q) = ∑ Q ∈ T, if Q = Q' then a Q else 0 := fun a T hT => by
    induction T using Finset.induction_on with
    | empty => simp [DifferentialLieComparison.sum_sq_norm_inner_matrix_mul_vec_eq, PadicComplexValuation.valuation_pow_degree_le_of_total_degree_le]
    | insert Q T h ih =>
      obtain ⟨i0, ist_101, ite_101⟩ := ih ((Finset.subset_insert _ _).trans hT)
      have n := zpow_ne_zero (a Q) (t0 Q (hT (Finset.mem_insert_self _ _)))
      simp only [Finset.prod_insert h, Finset.sum_insert h]
      refine ⟨mul_ne_zero n i0, ?_, fun Q' h' => ?_⟩
      · rw [field_norm_mul, P.valuation_exponent_mul (factorial_exp_ne_zero m n) (factorial_exp_ne_zero m i0), ist_101, ← P.valuation_exponent_zpow_1]
        exact congrArg (P.valuation_pow_degree_le_of_total_degree_le · + _) (map_zpow' (Algebra.norm F) Algebra.norm_inv _ _)
      · rw [Q'.valuation_exponent_mul n i0, ite_101 Q' h', Q'.valuation_exponent_zpow_1, PadicComplexValuation.valuation_pow_degree_le_of_total_degree_le, ht Q Q' h']
        split_ifs <;> simp
  have key : ∀ f ≠ 0, P.valuation_pow_degree_le_of_total_degree_le (m.sum_sq_norm_inner_matrix_mul_vec_eq f) = ∑ Q ∈ S, Q.valuation_pow_degree_le_of_total_degree_le f * P.valuation_pow_degree_le_of_total_degree_le (m.sum_sq_norm_inner_matrix_mul_vec_eq (t Q)) := fun f pair_eq_code_of_equality => by
    obtain ⟨i0, ist_101, ite_101⟩ := pr (·.valuation_pow_degree_le_of_total_degree_le f) S subset_rfl
    have := valuation_norm_eq_one_of_fiber_units m (P := P) (f := f / ∏ Q ∈ S, t Q ^ Q.valuation_pow_degree_le_of_total_degree_le f) fun Q h => by
      rw [map_div₀, Q.valuation_eq_exp_neg_valuation_exponent pair_eq_code_of_equality, Q.valuation_eq_exp_neg_valuation_exponent i0, ite_101 Q (hS.2 h), Finset.sum_ite_eq', if_pos (hS.2 h),
        div_self WithZero.exp_ne_zero]
    rw [← div_mul_cancel₀ f i0, field_norm_mul, P.valuation_exponent_mul (factorial_exp_ne_zero m (div_ne_zero pair_eq_code_of_equality i0)) (factorial_exp_ne_zero m i0), ist_101,
      PadicComplexValuation.valuation_pow_degree_le_of_total_degree_le, this, div_mul_cancel₀ f i0]
    simp
  have k := key _ ((_root_.map_ne_zero m.φ).2 P.uniformizer_spec.2.2)
  rw [show m.sum_sq_norm_inner_matrix_mul_vec_eq (m.φ P.u) = _ from Algebra.norm_algebraMap P.u, local_valuation_comparison_1, ← zpow_natCast, P.valuation_exponent_zpow_1,
    P.uniformizer_spec.2.1, mul_one, ← ramification_index_eq_1 m P, Finset.sum_congr rfl fun Q h =>
      show Q.valuation_pow_degree_le_of_total_degree_le (m.φ P.u) * _ = m.e Q * P.valuation_pow_degree_le_of_total_degree_le (m.sum_sq_norm_inner_matrix_mul_vec_eq (t Q)) by
        rw [DifferentialLieComparison.e, hS.1 h]] at k
  have one : ∀ Q ∈ S, 1 ≤ P.valuation_pow_degree_le_of_total_degree_le (m.sum_sq_norm_inner_matrix_mul_vec_eq (t Q)) := fun Q h =>
    (P.valuation_factor_pos_of_finite (factorial_exp_ne_zero m (t0 Q h))).2 ((valuation_lt_one_under_specialization m fun Q' h' => by
      rw [ht Q Q' (hS.2 h'), ← WithZero.exp_zero, WithZero.exp_le_exp]
      split_ifs <;> simp).2 Q (hS.1 h) (by
      rw [ht Q Q h, if_pos rfl, ← WithZero.exp_zero, WithZero.exp_lt_exp]; simp))
  have := (Finset.sum_eq_sum_iff_of_le fun Q h =>
    le_mul_of_one_le_right (m.ramification_index_pos Q).le (one Q h)).1 k
  rw [key f pair_eq_code_of_equality]
  exact Finset.sum_congr rfl fun Q h => by
    rw [mul_left_cancel₀ (m.ramification_index_pos Q).ne' ((this Q h).symm.trans (mul_one _).symm), mul_one]

theorem valuation_approximation_by_constants {f : E} (hf : ∀ Q, m.exists_residue_specialization Q = P → Q.1 f ≤ 1) : ∃ χ : k[X], χ.Monic ∧
    χ.natDegree = m.finrank_adjoin_le_card_of_galois_labels ∧ (∀ c, χ.eval c = P.ev (m.sum_sq_norm_inner_matrix_mul_vec_eq (m.φ (algebraMap k F c) - f))) ∧
    ∀ c (n : ℕ), (∀ c', P.1 (m.sum_sq_norm_inner_matrix_mul_vec_eq (m.φ (algebraMap k F c' * P.u + algebraMap k F c) - f)) ≤
      WithZero.exp (-n : ℤ)) → (X - C c) ^ n ∣ χ := by
  let _ := m.φ.toAlgebra
  have := valuation_field_identity_1 m
  let p := (Algebra.lmul F E f).charpoly
  have ev : ∀ x, p.eval x = m.sum_sq_norm_inner_matrix_mul_vec_eq (m.φ x - f) := fun x => by
    rw [LinearMap.eval_charpoly, ← (Algebra.lmul F E).commutes, ← map_sub]
    rfl
  have algebraic_relation_of_cofinite_specializations : ∀ c, P.1 (algebraMap k F c) ≤ 1 := fun c => (P.valuation_exponent_nonneg _).1 (P.order_constant_eq_zero _).ge
  obtain ⟨q, bracket_quadratic_form_le, definable_formula_exists_arrays, eva_104⟩ := lifts_and_natDegree_eq_and_monic
    (f := P.1.valuationSubring.subtype) ((lifts_iff_coeff_lifts p).2 fun j => ⟨⟨_, show P.1 (p.coeff j) ≤ 1 by
      simpa only [one_pow, mul_one] using valuation_coeff_mul_pow_le_of_eval P p 1 (fun c => by
        rw [ev, mul_one, m.comm]
        exact (valuation_lt_one_under_specialization m fun Q h => Q.1.map_sub_le ((Q.valuation_exponent_nonneg _).1 (Q.order_constant_eq_zero _).ge)
          (hf Q h)).1) j⟩, rfl⟩) (LinearMap.charpoly_monic _)
  obtain ⟨ρ, hρ⟩ := P.map_ev
  have r : ∀ c, ρ ⟨_, algebraic_relation_of_cofinite_specializations c⟩ = c := fun c => (hρ _).trans (P.eval_eq_quadratic_remainder (by simp))
  refine ⟨q.map ρ, eva_104.map ρ, by rw [eva_104.natDegree_map, definable_formula_exists_arrays, LinearMap.charpoly_natDegree, local_valuation_comparison_1],
    fun c => ?_, fun c n h => X_sub_C_pow_dvd_iff.2 (X_pow_dvd_iff.2 fun j hj => ?_)⟩
  · rw [← ev, ← bracket_quadratic_form_le]
    conv_lhs => rw [← r c, eval_map_apply, hρ]
    exact congrArg _ (eval_map_apply P.1.valuationSubring.subtype ⟨_, algebraic_relation_of_cofinite_specializations c⟩).symm
  · have := valuation_coeff_mul_pow_le_of_eval P (p.comp (X + C (algebraMap k F c))) P.u (fun c' => by simpa [ev] using h c') j
    have e : p.comp (X + C (algebraMap k F c)) =
        (q.comp (X + C ⟨_, algebraic_relation_of_cofinite_specializations c⟩)).map P.1.valuationSubring.subtype := by simp [map_comp, bracket_quadratic_form_le]
    have e' : (q.map ρ).comp (X + C c) = (q.comp (X + C ⟨_, algebraic_relation_of_cofinite_specializations c⟩)).map ρ := by simp [map_comp, r]
    rw [e, coeff_map, map_mul, map_pow, P.uniformizer_spec.1, ← WithZero.exp_nsmul,
      ← le_div_iff₀ WithZero.exp_pos, ← WithZero.exp_sub] at this
    rw [e', coeff_map, hρ]
    refine P.eval_eq_quadratic_remainder (((congrArg P.1 (by rw [map_zero, sub_zero]; rfl)).trans_le this).trans_lt ?_)
    rw [← WithZero.exp_zero, WithZero.exp_lt_exp]
    simp
    omega

theorem eval_norm_eq_prod_ramification {f : E} (hf : ∀ Q, m.exists_residue_specialization Q = P → Q.1 f ≤ 1)
    (h : ∀ Q, m.exists_residue_specialization Q = P → Q.1 (f - algebraMap k' E (Q.ev f)) ≤ WithZero.exp (-m.e Q)) :
    m.σ (P.ev (m.sum_sq_norm_inner_matrix_mul_vec_eq f)) = ∏ Q ∈ (m.exists_finite_field_parameters P).toFinset, Q.ev f ^ m.e Q := by
  classical
  obtain ⟨χ, c1, c2, curve_point_vanishing_of_fiber_hypotheses, integer_ring_criterion_of_saturation⟩ := valuation_approximation_by_constants m (P := P) (f := -f) (by simpa using hf)
  set S := (m.exists_finite_field_parameters P).toFinset
  have hS : ∀ {Q}, Q ∈ S ↔ m.exists_residue_specialization Q = P := (m.exists_finite_field_parameters P).mem_toFinset
  have eval_product_coeff_relation : ∀ Q, ((m.e Q).toNat : ℤ) = m.e Q := fun Q => Int.toNat_of_nonneg (m.ramification_index_pos Q).le
  let c := fun Q : PadicComplexValuation k' E => -m.σ.symm (Q.ev f)
  have d : ∏ Q ∈ S, (X - C (c Q)) ^ (m.e Q).toNat ∣ χ := by
    rw [← Finset.prod_fiberwise_of_maps_to fun Q h => Finset.mem_image_of_mem c h,
      Finset.prod_congr rfl fun a _ => (Finset.prod_congr rfl fun Q h => by
        rw [(Finset.mem_filter.1 h).2]).trans (Finset.prod_pow_eq_pow_sum ..)]
    refine Finset.prod_dvd_of_coprime (fun a _ b _ n => (pairwise_coprime_X_sub_C
      Function.injective_id n).pow) fun a _ => integer_ring_criterion_of_saturation a _ fun c' => ?_
    set g := m.φ (algebraMap k F c' * P.u + algebraMap k F a) - -f with hg
    rcases eq_or_ne g 0 with z | symmetric_shear_conjugation
    · let _ := m.φ.toAlgebra
      have := valuation_field_identity_1 m
      simp [z, DifferentialLieComparison.sum_sq_norm_inner_matrix_mul_vec_eq]
    have algebraic_relation_of_cofinite_specializations : ∀ (Q : PadicComplexValuation k' E) a, Q.1 (algebraMap k' E a) ≤ 1 := fun Q a =>
      (Q.valuation_exponent_nonneg _).1 (Q.order_constant_eq_zero _).ge
    have u : ∀ Q ∈ S, Q.1 (m.φ (algebraMap k F c' * P.u)) ≤ WithZero.exp (-m.e Q) := fun Q k => by
      rw [map_mul, map_mul, m.comm, Q.valuation_eq_exp_neg_valuation_exponent ((_root_.map_ne_zero m.φ).2 P.uniformizer_spec.2.2), ← hS.1 k]
      exact mul_le_of_le_one_left' (algebraic_relation_of_cofinite_specializations Q _)
    rw [P.valuation_eq_exp_neg_valuation_exponent (factorial_exp_ne_zero m symmetric_shear_conjugation), WithZero.exp_le_exp, neg_le_neg_iff, valuation_exponent_sum_over_extensions, Nat.cast_sum,
      Finset.sum_filter]
    refine Finset.sum_le_sum fun Q k => ?_
    split_ifs with e
    · rw [eval_product_coeff_relation, ← neg_le_neg_iff (α := ℤ), ← WithZero.exp_le_exp, ← Q.valuation_eq_exp_neg_valuation_exponent symmetric_shear_conjugation, hg, map_add, ← e, m.comm (c Q),
        map_neg, RingEquiv.apply_symm_apply, map_neg, sub_neg_eq_add, add_assoc, neg_add_eq_sub]
      exact Q.1.map_add_le (u Q k) (h Q (hS.1 k))
    · rw [Q.valuation_exponent_nonneg, hg, map_add, m.comm a]
      refine Q.1.map_sub_le (Q.1.map_add_le ((u Q k).trans ?_) (algebraic_relation_of_cofinite_specializations Q _)) (by simpa using hf Q (hS.1 k))
      rw [← WithZero.exp_zero, WithZero.exp_le_exp, neg_nonpos]
      exact (m.ramification_index_pos Q).le
  have := congrArg (eval 0) (eq_of_monic_of_dvd_of_natDegree_le
    (monic_prod_of_monic _ _ fun Q _ => (monic_X_sub_C _).pow _) c1 d (by
      rw [c2, natDegree_prod_of_monic _ _ fun Q _ => (monic_X_sub_C _).pow _]
      simp only [natDegree_pow, natDegree_X_sub_C, mul_one]
      exact_mod_cast ((ramification_index_eq_1 m P).symm.trans (Finset.sum_congr rfl fun Q _ => (eval_product_coeff_relation Q).symm)).le))
  rw [curve_point_vanishing_of_fiber_hypotheses, map_zero, map_zero, zero_sub, neg_neg] at this
  rw [this, eval_prod, map_prod]
  exact Finset.prod_congr rfl fun Q _ => by simp [c, ← zpow_natCast, eval_product_coeff_relation]

theorem eval_norm_eq_one_of_residue_one {f : E} (hf : ∀ Q, m.exists_residue_specialization Q = P → Q.1 (f - 1) < 1) : P.ev (m.sum_sq_norm_inner_matrix_mul_vec_eq f) = 1 := by
  obtain ⟨χ, c1, -, curve_point_vanishing_of_fiber_hypotheses, -⟩ := valuation_approximation_by_constants m (P := P) (f := 1 - f) fun Q h =>
    (Q.1.map_sub_swap _ _).trans_le (hf Q h).le
  have := curve_point_vanishing_of_fiber_hypotheses 1
  rw [map_one, map_one, sub_sub_cancel, (IsAlgClosed.splits χ).eval_eq_prod_roots_of_monic c1] at this
  refine this.symm.trans (Multiset.prod_eq_one fun x hx => ?_)
  obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hx
  refine sub_eq_self.2 (by_contra fun a0 => ?_)
  have u := valuation_norm_eq_one_of_fiber_units m (P := P) (f := m.φ (algebraMap k F a) - (1 - f)) fun Q h => by
    have := Q.2.2 _ ((_root_.map_ne_zero m.σ).2 a0)
    rw [m.comm, Q.1.map_sub_eq_of_lt_left (by rw [this, Q.1.map_sub_swap]; exact hf Q h), this]
  exact ((P.ev_eq_zero_iff_valuation_lt_one u.le).1 ((curve_point_vanishing_of_fiber_hypotheses a).symm.trans (isRoot_of_mem_roots ha))).ne u

theorem DifferentialLieComparison.monic_division_base_change (m : DifferentialLieComparison k F k' E) (f : E) : m.push (exists_monic_division_degree_bound k' f) = exists_monic_division_degree_bound k (m.sum_sq_norm_inner_matrix_mul_vec_eq f) := by
  classical
  ext P
  rw [local_order_eq_valuation_exponent, valuation_exponent_sum_over_extensions, DifferentialLieComparison.push, Finsupp.lmapDomain_apply, Finsupp.mapDomain, Finsupp.sum_apply,
    Finsupp.sum]
  simp only [Finsupp.single_apply, ← Finset.sum_filter, ← local_order_eq_valuation_exponent]
  exact Finset.sum_subset (fun Q h => by simpa using (Finset.mem_filter.1 h).2) fun Q h h' =>
    by_contra fun c => h' (Finset.mem_filter.2 ⟨Finsupp.mem_support_iff.2 c, by simpa using h⟩)

theorem DifferentialLieComparison.eval_norm_eq_fiber_product (m : DifferentialLieComparison k F k' E) (P : PadicComplexValuation k F) {f : E} (hf : ∀ Q, m.exists_residue_specialization Q = P → Q.1 f ≤ 1) :
    P.1 (m.sum_sq_norm_inner_matrix_mul_vec_eq f) ≤ 1 ∧ m.σ (P.ev (m.sum_sq_norm_inner_matrix_mul_vec_eq f)) = ∏ᶠ (Q) (_ : m.exists_residue_specialization Q = P), Q.ev f ^ m.e Q := by
  refine ⟨(valuation_lt_one_under_specialization m hf).1, Eq.trans ?_ (finprod_mem_eq_finite_toFinset_prod _ (m.exists_finite_field_parameters P)).symm⟩
  have hS : ∀ {Q}, Q ∈ (m.exists_finite_field_parameters P).toFinset ↔ m.exists_residue_specialization Q = P := (m.exists_finite_field_parameters P).mem_toFinset
  by_cases z : ∃ Q, m.exists_residue_specialization Q = P ∧ Q.ev f = 0
  · obtain ⟨Q, a, b⟩ := z
    rw [(P.ev_eq_zero_iff_valuation_lt_one (valuation_lt_one_under_specialization m hf).1).2 ((valuation_lt_one_under_specialization m hf).2 Q a ((Q.ev_eq_zero_iff_valuation_lt_one (hf Q a)).1 b)),
      map_zero, Finset.prod_eq_zero (hS.2 a) (by rw [b, zero_zpow _ (m.ramification_index_pos Q).ne'])]
  push Not at z
  obtain ⟨g, hg⟩ := approx (m.exists_finite_field_parameters P).toFinset (fun Q => algebraMap k' E (Q.ev f))
    fun Q => -m.e Q
  have g1 : ∀ Q, m.exists_residue_specialization Q = P → Q.1 (g - algebraMap k' E (Q.ev f)) < 1 := fun Q h => by
    rw [hg Q (hS.2 h), ← WithZero.exp_zero, WithZero.exp_lt_exp, neg_lt_zero]
    exact m.ramification_index_pos Q
  have g2 : ∀ Q, m.exists_residue_specialization Q = P → Q.1 g = 1 := fun Q h => by
    have := Q.2.2 _ (z Q h)
    rw [← sub_add_cancel g, Q.1.map_add_eq_of_lt_right ((g1 Q h).trans_eq this.symm), this]
  obtain ⟨Q, hQ⟩ := m.residue_specialization_surjective P
  have symmetric_shear_conjugation : g ≠ 0 := fun e => by simpa [e] using g2 Q hQ
  have lift_compatibility_of_intertwining : ∀ Q, m.exists_residue_specialization Q = P → Q.1 (f / g - 1) < 1 := fun Q h => by
    rw [div_sub_one symmetric_shear_conjugation, map_div₀, g2 Q h, div_one, ← sub_sub_sub_cancel_right]
    exact Q.1.map_sub_lt (Q.from_spec_eval_of_is_affine_open (hf Q h)) (g1 Q h)
  rw [← div_mul_cancel₀ f symmetric_shear_conjugation, field_norm_mul, P.ev_mul_congr (valuation_lt_one_under_specialization m fun Q h => by
      simpa [g2 Q h] using hf Q h).1 (valuation_norm_eq_one_of_fiber_units m g2).le, eval_norm_eq_one_of_residue_one m lift_compatibility_of_intertwining, one_mul,
    eval_norm_eq_prod_ramification m (fun Q h => (g2 Q h).le) fun Q h => by rw [Q.eval_eq_quadratic_remainder (g1 Q h), hg Q (hS.2 h)],
    div_mul_cancel₀ f symmetric_shear_conjugation]
  exact Finset.prod_congr rfl fun Q h => by rw [Q.eval_eq_quadratic_remainder (g1 Q (hS.1 h))]

end has_bounded_polynomial_representation.V

end
