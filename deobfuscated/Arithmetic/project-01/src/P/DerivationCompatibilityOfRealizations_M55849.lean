import P.FiniteCoordinateProjection_M12841
import P.ExistsIntermediateFieldWithIndepGenera_M40590
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ValuedPolynomial_5
open MvPolynomial hiding funext
open Matrix AlgebraicCoordinates_1 Filter
open Module (finrank)
noncomputable section
variable {K : Type} [Field K] [NumberField K] {N e k : ℕ} {f : DifferentialLieComparison K N e} {ε ε' : ℝ}

theorem le_of_pow_le_polynomial_mul_pow {a C : ℝ} (e2 : 2 ≤ e) (h : ∀ n, ∃ m, n ≤ m ∧ (e : ℝ) ^ m * a ≤ C) : a ≤ 0 := not_lt.1 fun a0 => by
  obtain ⟨n, hn⟩ := exists_nat_gt (C / a)
  obtain ⟨m, l, h⟩ := h n
  exact (((le_div_iff₀ a0).2 h).trans_lt hn).not_ge (by exact_mod_cast l.trans (Nat.lt_pow_self e2).le)
theorem height_discrepancy_bounded (f : DifferentialLieComparison K N e) : ∃ C, ∀ z, |ht (f.arithmeticAction_1 z) - e * ht z| ≤ C := by
  obtain ⟨C, h⟩ := E291425.exists_homogeneous_height_bound f.F e f.hom f.eq_zero_of_residue_pairings
  refine ⟨C / finrank ℚ K, fun z => ?_⟩
  rw [ht, ht, ← mul_div_assoc, ← sub_div, abs_div, Nat.abs_cast]
  exact div_le_div_of_nonneg_right (h z) (number_field_finrank_pos K).le
theorem germ_bound_of_dvd (h : ε ≤ ε') : coordinate_neighborhood f ε ⊆ coordinate_neighborhood f ε' := fun _ a => ⟨a.1, a.2.imp fun _ b n => (b n).trans (by gcongr)⟩
theorem action_mem_coordinate_neighborhood (n : ℕ) (h : (e ^ n : ℕ) * ε ≤ ε') : ∀ x ∈ coordinate_neighborhood f ε, (f.iterated_finite_family_bound n).arithmeticAction_1 x ∈ coordinate_neighborhood f ε' := fun x a =>
  germ_bound_of_dvd h ⟨DifferentialLieComparison.arithmetic_action_ne_zero _ a.1, a.2.imp fun _ b m => by
    rw [DifferentialLieComparison.arithmetic_action_iterate, ← Function.iterate_add_apply]
    exact (b _).trans_eq (by push_cast; ring)⟩
theorem coordinate_neighborhood_refinement (n : ℕ) (h : (e ^ n : ℕ) * ε ≤ ε') : (f.iterated_finite_family_bound n).PrimitiveElementPresentation (coordinate_neighborhood f ε) (coordinate_neighborhood f ε') := fun x a =>
  ⟨1, one_ne_zero, by rw [one_smul]; exact action_mem_coordinate_neighborhood n h x a⟩
theorem exists_small_principal_multiple (h : e * ε ≤ ε') : f.PrimitiveElementPresentation (coordinate_neighborhood f ε) (coordinate_neighborhood f ε') := fun x a => by
  simpa [DifferentialLieComparison.arithmetic_action_iterate] using coordinate_neighborhood_refinement 1 (by rwa [pow_one]) x a
theorem coordinate_neighborhood_smul_mem {c : K} (h : c ≠ 0) : ∀ x ∈ coordinate_neighborhood f ε, c • x ∈ coordinate_neighborhood f ε := fun x a => ⟨smul_ne_zero h a.1, a.2.imp fun _ b n => by
  rw [← DifferentialLieComparison.arithmetic_action_iterate, DifferentialLieComparison.matrix_action_smul, height_eq_of_complex_coordinates_eq, commutator_map_smul _ (pow_ne_zero _ h), DifferentialLieComparison.arithmetic_action_iterate]; exact b n⟩
theorem place_specialization_mul_1 (u : GL (Fin (N + 1)) K) : coordinate_neighborhood (f.conj u u) ε = (u.1 *ᵥ ·) '' coordinate_neighborhood f ε := by
  have i := mulVec_injective_iff_isUnit.2 u.isUnit
  ext y
  obtain ⟨x, rfl⟩ := mulVec_surjective_iff_isUnit.2 u.isUnit y
  have s := fun n => Function.Semiconj.iterate_right (f := u.1.mulVec) (fun x => (f.arithmetic_action_conjugation u u x).symm) n x
  refine Iff.trans ?_ i.mem_set_image.symm
  obtain ⟨C, h⟩ := height_discrepancy_bounded (DifferentialLieComparison.polynomial_expression_bound_map_of_monomials u)
  simp only [DifferentialLieComparison.linear_action_eq_mul_vec, Nat.cast_one, one_mul, abs_le] at h
  simp only [coordinate_neighborhood, Set.mem_ofPred_eq, ← s, i.ne_iff' (mulVec_zero _)]
  exact and_congr_right fun _ => ⟨fun ⟨c, a⟩ => ⟨c + C, fun n => by linarith [a n, (h (f.arithmeticAction_1^[n] x)).1]⟩,
    fun ⟨c, a⟩ => ⟨c + C, fun n => by linarith [a n, (h (f.arithmeticAction_1^[n] x)).2]⟩⟩
theorem neighborhood_polynomial_bound (e2 : 2 ≤ e) {C : ℝ} (C0 : 0 ≤ C) (h : ∀ z, z ≠ 0 → e * ht z ≤ ht (f.arithmeticAction_1 z) + C) : wit_100 (C + ε) (coordinate_neighborhood f ε) := by
  rintro x ⟨a, c, b⟩
  have e1 : (2 : ℝ) ≤ e := by exact_mod_cast e2
  have s : ∀ n, (e : ℝ) ^ n * (ht x - C) ≤ ht (f.arithmeticAction_1^[n] x) - C := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
      linarith [h _ (DifferentialLieComparison.arithmetic_action_iterate f n x ▸ DifferentialLieComparison.arithmetic_action_ne_zero _ a), mul_le_mul_of_nonneg_left ih e.cast_nonneg,
        mul_le_mul_of_nonneg_right e1 C0]
  exact ⟨a, sub_nonpos.1 (le_of_pow_le_polynomial_mul_pow (C := c) e2 fun n => ⟨n, le_rfl, by linarith [s n, b n]⟩)⟩
theorem exists_coordinate_neighborhood_subspace_bound (e2 : 2 ≤ e) : ∃ U : ℕ, wit_100 U (coordinate_neighborhood f ε) := by
  obtain ⟨C, h⟩ := height_discrepancy_bounded f
  obtain ⟨U, hU⟩ := exists_nat_ge (C + ε)
  exact ⟨U, fun x a => ⟨a.1, (neighborhood_polynomial_bound e2 ((abs_nonneg _).trans (h 0))
    (fun z _ => neg_le_sub_iff_le_add.1 (abs_le.1 (h z)).1) x a).2.trans hU⟩⟩
theorem polynomial_subspace_of_general_position (e2 : 2 ≤ e) {V : ℝ} (vanish_of_mul_vec_eq_zero : 0 ≤ V) (h : e * ε ≤ ε') (h' : ε ≤ ε') (o : uniform_polynomial_criterion k (coordinate_neighborhood f ε') fun x => ht x ≤ V)
    (g : GeneralPosition_1 (2 * (AlgebraicCoordinates_1.X.combine_algebra_blocks N e + e) + (k + e * k)) (coordinate_neighborhood f ε)) : wit_100 (algebraic_relation_of_cofinite_specializations N (AlgebraicCoordinates_1.X.combine_algebra_blocks N e + e) * (V + 1) + 1) (coordinate_neighborhood f 1) :=
  neighborhood_polynomial_bound e2 (by positivity) fun _ => height_le_of_homogeneous_decomposition (Y := {x ∈ coordinate_neighborhood f ε' | ht x ≤ V}) (fun i => by
      obtain ⟨A, -, w⟩ := AlgebraicCoordinates_1.X.exists_homogeneous_decomposition_2 f (by omega) (Nat.le_add_right _ _) (isHomogeneous_X_pow i _)
      exact Ideal.mem_span_range_iff_exists_fun.2 ⟨A, w.symm⟩) (fun _ a => a.2.2)
    (g.intertwining_of_right_inverse ((o.mono le_rfl (germ_bound_of_dvd h') fun _ _ => id).eve_100 ((exists_small_principal_multiple h).pull (by omega) o))) (fun _ a => ⟨a.1.1, a.2.1⟩)
    fun _ a => ⟨a.1.1, a.2⟩

def ProjectiveEndomorphismData.derivation_compatibility_of_realizations (f : ProjectiveEndomorphismData K N e) : DifferentialLieComparison K N e := ⟨f.F, f.hom, f.eq_zero_of_residue_pairings⟩
theorem realization_derivation_compatibility (e2 : 2 ≤ e) (f : ProjectiveEndomorphismData K N e) {x : finite_coordinate_space K N} (x0 : x ≠ 0) : x ∈ coordinate_neighborhood f.derivation_compatibility_of_realizations (f.iff_exists_bounded_block_data x) := by
  obtain ⟨C, h⟩ := E291425.exists_homogeneous_height_bound f.F e f.hom f.eq_zero_of_residue_pairings
  have C0 := (abs_nonneg _).trans (h 0)
  have e1 : (2 : ℝ) ≤ e := by exact_mod_cast e2
  have p : ∀ n, (0 : ℝ) < e ^ n := fun n => by positivity
  obtain ⟨H, hH⟩ : ∃ H : ℕ → ℝ, H = fun n => Height.logHeight (f.arithmeticAction_1^[n] x) := ⟨_, rfl⟩
  replace h : ∀ n, -C ≤ H (n + 1) - e * H n ∧ H (n + 1) - e * H n ≤ C := fun n => by
    simp only [hH, Function.iterate_succ_apply']; exact abs_le.1 (h _)
  have m : Monotone fun n => (H n - C) / e ^ n := monotone_nat_of_le_succ fun n => by
    rw [pow_succ', ← div_div]
    exact div_le_div_of_nonneg_right ((le_div_iff₀ (by linarith)).2
      (by linarith [(h n).1, mul_le_mul_of_nonneg_right e1 C0])) (p n).le
  have a : Antitone fun n => (H n + C) / e ^ n := antitone_nat_of_succ_le fun n => by
    rw [pow_succ', ← div_div]
    exact div_le_div_of_nonneg_right ((div_le_iff₀ (by linarith)).2
      (by linarith [(h n).2, mul_le_mul_of_nonneg_right e1 C0])) (p n).le
  have b : BddAbove (Set.range fun n => (H n - C) / e ^ n) := ⟨_, Set.forall_mem_range.2 fun n =>
    (div_le_div_of_nonneg_right (by linarith) (p n).le).trans (a n.zero_le)⟩
  have t := (tendsto_atTop_ciSup m b).add ((tendsto_pow_atTop_atTop_of_one_lt (one_lt_two.trans_le e1)).const_div_atTop C)
  simp only [← add_div, sub_add_cancel, add_zero] at t
  have := fun n => (div_le_iff₀ (p n)).1 ((le_ciSup b n).trans_eq t.limUnder_eq.symm)
  subst hH
  exact ⟨x0, C, fun n => (div_le_self (Height.logHeight_nonneg _) (Nat.one_le_cast.2 Module.finrank_pos)).trans
    (sub_le_iff_le_add.1 (this n))⟩
theorem projective_specialization_bound : number_field_polynomial_estimate_34 := fun top => by
  refine ⟨fun N δ n d => ?_, fun N δ n d => (top N δ n d).imp fun c h => h.imp fun κ h K _ _ f => ?_⟩
  · obtain ⟨c, κ, h⟩ := top N δ n d
    refine ⟨c + 1, κ, fun K _ _ f => ?_⟩
    have l := Nat.mul_le_mul_right (finrank ℚ K ^ κ) c.le_succ
    have p : (0 : ℝ) < ((c + 1) * finrank ℚ K ^ κ : ℕ) := Nat.cast_pos.2 (mul_pos c.succ_pos (pow_pos Module.finrank_pos _))
    obtain ⟨G, m, a, b, c, z⟩ := not_not.1 (h K f.derivation_compatibility_of_realizations _ ((mul_inv_le_iff₀ p).2 (by rw [one_mul]; exact Nat.cast_le.2 l)))
    exact ⟨G, m, a, b, c.trans l, fun x y w => by_contra (z x (germ_bound_of_dvd
      (((le_div_iff₀' p).2 w).trans_eq (one_div _)) (realization_derivation_compatibility d f y)))⟩
  · obtain ⟨G, m, a, b, c, z⟩ := not_not.1 (h K f.derivation_compatibility_of_realizations 0 (by simp))
    obtain ⟨U, hU⟩ := exists_polynomial_subspace_bound (f := f.derivation_compatibility_of_realizations) d
    exact ⟨G, m, a, b, c, fun x y w => by_contra (z x ⟨y, U, fun n => by
      rw [zero_mul, zero_add, ← DifferentialLieComparison.arithmetic_action_iterate]; exact (hU _ (action_mem_intertwining n x ⟨y, w⟩)).2⟩)⟩

end
end ValuedPolynomial_5
