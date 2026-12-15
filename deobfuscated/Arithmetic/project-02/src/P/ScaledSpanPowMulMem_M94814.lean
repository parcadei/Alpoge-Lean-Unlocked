import P.DetOneUpdateRow_M58105
import P.RelIndexNeZero_M71495

noncomputable section
namespace w_arith.ValuedFieldExtensions_5.SchemeSetting_1
namespace valuation_matrix_property
open NumberField IsDedekindDomain

set_option linter.unusedSectionVars false

variable {E K : Type} [Field E] [NumberField E] [Field K] [Algebra E K]

theorem scaled_span_pow_mul_mem (k : ℕ) : ∀ {n : ℕ} (s : Fin n → K) (M0 M : Submodule (𝓞 E) K), M0 ≤ M →
    M0.toAddSubgroup.relIndex M.toAddSubgroup = k → k ≠ 0 →
    ∀ h_ne_zero_720 : FinitePlace E → Matrix (Fin n) (Fin n) E, (∀ v, Num_100 v M0 s (h_ne_zero_720 v)) →
    {v : FinitePlace E | v (h_ne_zero_720 v).det ≠ 1}.Finite →
    ∃ β : FinitePlace E → Matrix (Fin n) (Fin n) E, (∀ v, Num_100 v M s (β v)) ∧
      {v : FinitePlace E | v (β v).det ≠ 1}.Finite ∧
      ∑ᶠ v : FinitePlace E, Real.log (v (β v).det) =
        ∑ᶠ v : FinitePlace E, Real.log (v (h_ne_zero_720 v).det) + Real.log k := by
  classical
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro n s M0 M hle hk matrix_comparison_of_local_data h_ne_zero_720 h_ne_zero_1056 h_loc_12523
  by_cases h_loc_10984 : M ≤ M0
  · have h_loc_5482 : M0 = M := le_antisymm hle h_loc_10984
    subst h_loc_5482
    refine ⟨h_ne_zero_720, h_ne_zero_1056, h_loc_12523, ?_⟩
    have h1 : k = 1 := by rw [← hk]; exact AddSubgroup.relIndex_self _
    rw [h1, Nat.cast_one, Real.log_one, add_zero]
  · obtain ⟨m, hmM, hm, P, hP⟩ := exists_prime_annihilated_class M0 M (by rw [hk]; exact matrix_comparison_of_local_data) h_loc_10984
    set FreeGradedGenerators := M0 ⊔ Submodule.span (𝓞 E) {m} with hM1
    have h_le_3549 : M0 ≤ FreeGradedGenerators := le_sup_left
    have h_loc_10168 : FreeGradedGenerators ≤ M := sup_le hle ((Submodule.span_singleton_le_iff_mem _ _).mpr hmM)
    have hidx1 := rel_index_span_eq_abs_norm P M0 m hm hP
    have hmul := AddSubgroup.relIndex_mul_relIndex M0.toAddSubgroup FreeGradedGenerators.toAddSubgroup M.toAddSubgroup
      h_le_3549 h_loc_10168
    set k' := FreeGradedGenerators.toAddSubgroup.relIndex M.toAddSubgroup with hk'
    rw [hidx1, hk] at hmul
    have hN1 : 1 < Ideal.absNorm P.asIdeal := NumberField.HeightOneSpectrum.one_lt_absNorm P
    have h_lt_1086 : k' ≠ 0 := by
      intro h; rw [h, mul_zero] at hmul; exact matrix_comparison_of_local_data hmul.symm
    have h_lt_338 : k' < k := by
      rw [← hmul]; exact lt_mul_left (Nat.pos_of_ne_zero h_lt_1086) hN1
    have loc : ∀ v : FinitePlace E, ∃ B, Num_100 v FreeGradedGenerators s B ∧ v B.det = v (h_ne_zero_720 v).det *
        (if v.maximalIdeal = P then (Ideal.absNorm P.asIdeal : ℝ) else 1) := by
      intro v
      by_cases wed_100 : v.maximalIdeal = P
      · have coordinate_pair_polynomial_1 : v = FinitePlace.mk P := by rw [← wed_100, FinitePlace.mk_maximalIdeal]
        subst coordinate_pair_polynomial_1
        obtain ⟨B, hB, h_loc_12674⟩ := prime_power_window_matrix_reduction P s M0 m hm hP (h_ne_zero_720 _) (h_ne_zero_1056 _)
        refine ⟨B, hB, ?_⟩
        rw [if_pos wed_100]; exact h_loc_12674
      · refine ⟨h_ne_zero_720 v, ⟨(h_ne_zero_1056 v).1, ?_⟩, by rw [if_neg wed_100, mul_one]⟩
        rw [(h_ne_zero_1056 v).2, local_span_sup_singleton v P wed_100 M0 m hP]
    choose h_le_6287 h_le_1699 h_arg_9513 using loc
    have h_loc_2247 : ∀ v : FinitePlace E, v (h_ne_zero_720 v).det ≠ 0 := fun v =>
      (FinitePlace.pos_iff.mpr (h_ne_zero_1056 v).1).ne'
    have h_mem_1051 : ∀ v : FinitePlace E, v.maximalIdeal = P → v = FinitePlace.mk P := fun v h => by
      rw [← h, FinitePlace.mk_maximalIdeal]
    have h_loc_4573 : {v : FinitePlace E | v (h_le_6287 v).det ≠ 1}.Finite := by
      apply (h_loc_12523.union (Set.finite_singleton (FinitePlace.mk P))).subset
      intro v wed_100
      by_contra hno
      simp only [Set.mem_union, Set.mem_setOf_eq, Set.mem_singleton_iff, not_or, not_not] at hno
      apply wed_100
      rw [h_arg_9513, hno.1, one_mul, if_neg]
      intro h; exact hno.2 (h_mem_1051 v h)
    obtain ⟨β, hβ, hfin, hsum⟩ := ih k' h_lt_338 s FreeGradedGenerators M h_loc_10168 rfl h_lt_1086 h_le_6287 h_le_1699 h_loc_4573
    refine ⟨β, hβ, hfin, ?_⟩
    rw [hsum]
    have h_le_1119 : (0 : ℝ) < Ideal.absNorm P.asIdeal := by exact_mod_cast (zero_lt_one.trans hN1)
    have hsplit : ∀ v : FinitePlace E, Real.log (v (h_le_6287 v).det) = Real.log (v (h_ne_zero_720 v).det) +
        (if v.maximalIdeal = P then Real.log (Ideal.absNorm P.asIdeal) else 0) := by
      intro v
      rw [h_arg_9513]
      split_ifs
      · rw [Real.log_mul (h_loc_2247 v) h_le_1119.ne']
      · rw [mul_one, add_zero]
    have h_loc_9791 : (Function.support fun v : FinitePlace E => Real.log (v (h_ne_zero_720 v).det)).Finite := by
      apply h_loc_12523.subset
      intro v wed_100
      simp only [Function.mem_support] at wed_100
      show v (h_ne_zero_720 v).det ≠ 1
      intro h1
      exact wed_100 (by rw [h1, Real.log_one])
    have h_loc_11413 : (Function.support fun v : FinitePlace E =>
        (if v.maximalIdeal = P then Real.log (Ideal.absNorm P.asIdeal) else 0)).Finite := by
      apply (Set.finite_singleton (FinitePlace.mk P)).subset
      intro v wed_100
      simp only [Function.mem_support] at wed_100
      rw [Set.mem_singleton_iff]
      by_contra hno
      exact wed_100 (if_neg (fun h => hno (h_mem_1051 v h)))
    rw [finsum_congr hsplit, finsum_add_distrib h_loc_9791 h_loc_11413,
      finsum_eq_single _ (FinitePlace.mk P) (fun v wed_100 => if_neg (fun h => wed_100 (h_mem_1051 v h))),
      if_pos (FinitePlace.maximalIdeal_mk P), ← hmul, Nat.cast_mul,
      Real.log_mul h_le_1119.ne' (by exact_mod_cast h_lt_1086), add_assoc]

end valuation_matrix_property

open NumberField in
theorem valuation_matrix_property : standard_monomial_index_condition := by
  intro _ E K _ _ _ _ M n s hfg hli h_mem_1607 hMs
  set N := Submodule.span (𝓞 E) (Set.range s) with hN
  have hle : N ≤ M := Submodule.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact h_mem_1607 j)
  have hfin := valuation_matrix_property.rel_index_ne_zero s M hfg hMs
  have hlo_168 : ∀ v : FinitePlace E, valuation_matrix_property.Num_100 v N s 1 := by
    intro v
    refine ⟨by simp, ?_⟩
    have hrows : valuation_matrix_property.exists_complementary_rank_minor (1 : Matrix (Fin n) (Fin n) E) s = s := by
      funext i; simp [valuation_matrix_property.exists_complementary_rank_minor, Matrix.one_apply]
    rw [hrows]
    apply le_antisymm
    · exact Submodule.span_mono (fun x hx => Submodule.subset_span hx)
    · rw [Submodule.span_le]
      intro x hx
      induction hx using Submodule.span_induction with
      | mem x hx => exact Submodule.subset_span hx
      | zero => exact Submodule.zero_mem _
      | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
      | smul r x _ hx =>
        rw [valuation_matrix_property.integers_smul_eq]; exact valuation_matrix_property.smul_mem_integral_differential_span (valuation_matrix_property.integer_mem_finite_place_ring v r) hx
  have h_loc_12523 : {v : FinitePlace E | v (1 : Matrix (Fin n) (Fin n) E).det ≠ 1}.Finite := by
    simp
  obtain ⟨β, hβ, h_mem_826, hsum⟩ := valuation_matrix_property.scaled_span_pow_mul_mem _ s N M hle rfl hfin (fun _ => 1) hlo_168 h_loc_12523
  refine ⟨hfin, β, fun v => hβ v, h_mem_826, ?_⟩
  rw [hsum]
  simp only [Matrix.det_one, map_one, Real.log_one, finsum_zero, zero_add]
  rfl

end w_arith.ValuedFieldExtensions_5.SchemeSetting_1
