import P.MemOfIterateSmulRelation_M93665
import P.DerivationFinsetProd_M31363
import P.IsIntegralOfPrimeLocalTests_M41795
import P.PolynomialExpressionBoundMapOfMonomial_M39928
import P.SiegelZilberPinkHeightBound_M91952

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.smooth_action_condition_1
open Matrix
structure BoundedAlgebraicInteger (B : ℝ) (d : ℂ) : Prop where
  int : IsIntegral ℤ d
  le : ∀ σ : ℂ ≃+* ℂ, ‖σ d‖ ≤ Real.exp B
  deg : d = 0 ∨ ideal_tuple_condition (Real.exp B - 1) d
def bounded_complex_family {κ : Type} (B : ℝ) (x : κ → ℂ) : Prop := x ≠ 0 ∧ ∃ s : ℂ, s ≠ 0 ∧ ∀ i, BoundedAlgebraicInteger B (s * x i)
def galois_label_integrality_condition : Prop := ∀ (ι κ : Type) [Fintype κ] (a : ι → κ → ℂ) (B : ℝ) (ρ : ℕ), 0 ≤ B → (∀ i j, BoundedAlgebraicInteger B (a i j)) →
  (Set.range a).finrank ℂ ≤ ρ → ∀ x : κ → ℂ, (∀ i, a i ⬝ᵥ x = 0) → x ∈ Submodule.span ℂ
    {v | (∀ i, a i ⬝ᵥ v = 0) ∧ ∀ j, BoundedAlgebraicInteger (ρ * (B + ρ)) (v j)}
theorem ext : intermediate_field_matrix_condition_4 := extension_of_matrix_hypotheses fun L c => (SiegelGeometry.F.siegel_zilber_pink_height_bound_1 L c).1
variable {B B' : ℝ} {x y : ℂ} {n : ℕ}
theorem BoundedAlgebraicInteger.padic_complex_valuation_partial_deriv (h : BoundedAlgebraicInteger B x) : W.BoundedAlgebraicInteger B x := ⟨h.1, h.2⟩
theorem exists_separating_vanishing_polynomial (B : ℝ) : B ≤ Real.exp B - 1 := by linarith [Real.add_one_le_exp B]
theorem definable_exists_bounded_degree (b : 0 ≤ B) (b' : 0 ≤ B') : Real.exp B - 1 + (Real.exp B' - 1) ≤ Real.exp (B + B') - 1 := by
  rw [Real.exp_add]
  nlinarith [mul_nonneg (b.trans (exists_separating_vanishing_polynomial B)) (b'.trans (exists_separating_vanishing_polynomial B'))]
theorem analytic_matrix_criterion (b : 0 ≤ B) (b' : 0 ≤ B') (l : n ≤ Real.exp B') : n * (Real.exp B - 1) ≤ Real.exp (B' + B) - 1 := by
  rw [Real.exp_add]
  nlinarith [mul_le_mul_of_nonneg_right l (b.trans (exists_separating_vanishing_polynomial B)), exists_separating_vanishing_polynomial B']
theorem BoundedAlgebraicInteger.o153732 (h : BoundedAlgebraicInteger B x) (x0 : x ≠ 0) : 0 ≤ B := (h.3.resolve_left x0).elim fun _ a => Real.one_le_exp_iff.1 (sub_nonneg.1 a.1.o153732)
theorem BoundedAlgebraicInteger.coefficient_bound_of_algebraic_independence (h : BoundedAlgebraicInteger B x) (b : 0 ≤ B) : ideal_tuple_condition (Real.exp B - 1) x :=
  h.3.elim (fun e => ⟨⊥, level_zero_bot.mono (b.trans (exists_separating_vanishing_polynomial B)), e ▸ zero_mem _⟩) id
theorem BoundedAlgebraicInteger.reindex_bounded_family {K} {t : ℝ} (h : W.BoundedAlgebraicInteger B x) (k : LevelFieldConditions t K) (m : x ∈ K) (l : t ≤ Real.exp B - 1) : BoundedAlgebraicInteger B x := ⟨h.1, h.2, .inr ⟨K, k.mono l, m⟩⟩
theorem exists_level_field_containing_values {ι : Type} (s : Finset ι) {f : ι → ℂ} (h : ∀ i ∈ s, BoundedAlgebraicInteger B (f i)) (b : 0 ≤ B) (b' : 0 ≤ B') (l : s.card ≤ Real.exp B') :
    ∃ K, LevelFieldConditions (Real.exp (B' + B) - 1) K ∧ ∀ i ∈ s, f i ∈ K :=
  (exists_common_level_field s fun i m => (h i m).coefficient_bound_of_algebraic_independence b).imp fun _ a => ⟨a.1.mono (analytic_matrix_criterion b b' l), a.2⟩
namespace P
theorem mono (h : BoundedAlgebraicInteger B x) (hB : B ≤ B') : BoundedAlgebraicInteger B' x :=
  ⟨h.1, (W.IntegralLinearIndependence.mono h.padic_complex_valuation_partial_deriv hB).2, h.3.imp_right (·.mono (sub_le_sub_right (Real.exp_le_exp.2 hB) 1))⟩
theorem exists_bounded_local_ideal_expansion : BoundedAlgebraicInteger B 0 := ⟨isIntegral_zero, W.IntegralLinearIndependence.exists_bounded_local_ideal_expansion.2, .inl rfl⟩
theorem tendsto_of_flat_valuation_transfer : BoundedAlgebraicInteger 0 1 := .reindex_bounded_family W.IntegralLinearIndependence.tendsto_of_flat_valuation_transfer level_zero_bot (one_mem _) (exists_separating_vanishing_polynomial 0)
theorem mul (h : BoundedAlgebraicInteger B x) (h' : BoundedAlgebraicInteger B' y) : BoundedAlgebraicInteger (B + B') (x * y) := ⟨h.1.mul h'.1, (W.IntegralLinearIndependence.mul h.padic_complex_valuation_partial_deriv h'.padic_complex_valuation_partial_deriv).2, or_iff_not_imp_left.2 fun z =>
  have a := h.o153732 (left_ne_zero_of_mul z)
  have b := h'.o153732 (right_ne_zero_of_mul z)
  ((h.coefficient_bound_of_algebraic_independence a).exists_rescaled_parameter_bounds (h'.coefficient_bound_of_algebraic_independence b) fun _ => mul_mem).mono (definable_exists_bounded_degree a b)⟩
theorem pow (h : BoundedAlgebraicInteger B x) (n : ℕ) : BoundedAlgebraicInteger (n * B) (x ^ n) := by
  induction n with
  | zero => simpa using tendsto_of_flat_valuation_transfer
  | succ n ih => rw [pow_succ, Nat.cast_succ, add_one_mul]; exact mul ih h
theorem int (n : ℤ) (h : |(n : ℝ)| ≤ Real.exp B) : BoundedAlgebraicInteger B n := by
  obtain rfl | z := eq_or_ne n 0
  · simpa using exists_bounded_local_ideal_expansion
  exact .reindex_bounded_family ⟨isIntegral_algebraMap (R := ℤ) (x := n), fun σ => by rwa [map_intCast, Complex.norm_intCast]⟩ level_zero_bot (intCast_mem _ n)
    (sub_nonneg.2 (le_trans (by exact_mod_cast Int.one_le_abs z) h))
theorem root_weight_of_positive_form (h : BoundedAlgebraicInteger B x) (q : ℕ) : BoundedAlgebraicInteger B ((-1) ^ q * x) := by
  simpa using mul (int (B := 0) ((-1) ^ q) (by simp)) h
theorem witt_filtration_finset_prod {ι : Type} (s : Finset ι) (f : ι → ℂ) (b : ι → ℝ) (h : ∀ i ∈ s, BoundedAlgebraicInteger (b i) (f i)) :
    BoundedAlgebraicInteger (∑ i ∈ s, b i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_of_flat_valuation_transfer
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    exact mul (h i (Finset.mem_insert_self _ _)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
theorem polynomial_expression_bound_map_of_monomials {ι : Type} (s : Finset ι) (c : ι → ℤ) (f : ι → ℂ) (h : ∀ i ∈ s, BoundedAlgebraicInteger B (f i))
    (hc : ∑ i ∈ s, |(c i : ℝ)| ≤ Real.exp B') : BoundedAlgebraicInteger (B' + B) (∑ i ∈ s, c i * f i) := by
  classical
  by_cases z : ∑ i ∈ s, c i * f i = 0
  · rw [z]; exact exists_bounded_local_ideal_expansion
  obtain ⟨i, m, a⟩ := Finset.exists_ne_zero_of_sum_ne_zero z
  have l : ((s.filter (c · ≠ 0)).card : ℝ) ≤ Real.exp B' := le_trans (by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    split_ifs with e
    exacts [by exact_mod_cast Int.one_le_abs e, by simp]) hc
  obtain ⟨K, shifted_commutator_sandwich_eq_zero, mul_106⟩ := exists_level_field_containing_values _ (fun j m => h j (Finset.mem_filter.1 m).1) ((h i m).o153732 (right_ne_zero_of_mul a))
    (Real.one_le_exp_iff.1 (le_trans (Nat.one_le_cast.2 (Finset.card_pos.2 ⟨i, Finset.mem_filter.2
      ⟨m, Int.cast_ne_zero.1 (left_ne_zero_of_mul a)⟩⟩)) l)) l
  refine .reindex_bounded_family (W.IntegralLinearIndependence.polynomial_expression_bound_map_of_monomials s c f (fun i m => (h i m).padic_complex_valuation_partial_deriv) hc) shifted_commutator_sandwich_eq_zero (sum_mem fun j m => ?_) le_rfl
  by_cases e : c j = 0
  · rw [e, Int.cast_zero, zero_mul]; exact zero_mem _
  · exact mul_mem (intCast_mem _ _) (mul_106 j (Finset.mem_filter.2 ⟨m, e⟩))
theorem det {r : ℕ} (M : Matrix (Fin r) (Fin r) ℂ) (h : ∀ i j, BoundedAlgebraicInteger B (M i j)) : BoundedAlgebraicInteger (r * (B + r)) M.det := by
  rw [det_apply']
  refine mono (polynomial_expression_bound_map_of_monomials (B' := r * r) Finset.univ (fun σ : Equiv.Perm (Fin r) => (Equiv.Perm.sign σ : ℤ)) _
    (fun σ _ => witt_filtration_finset_prod Finset.univ _ (fun _ => B) fun i _ => h _ _) ?_) (by simp; linarith)
  have e : ∀ σ : Equiv.Perm (Fin r), |(((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℝ)| = 1 := fun σ => by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  simp only [e, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, mul_one]
  rw [Real.exp_nat_mul]
  refine le_trans (by exact_mod_cast Nat.factorial_le_pow r) (pow_le_pow_left₀ (Nat.cast_nonneg r) ?_ r)
  linarith [Real.add_one_le_exp (r : ℝ)]
theorem integral_linear_independence : galois_label_integrality_condition := by
  intro ι κ _ a B ρ hB ha hρ x hx
  obtain ⟨r, I, hr, h⟩ := W.IntegralLinearIndependence.idempotent_lift_bound a
  refine Submodule.span_mono ?_ (h x hx)
  rintro v ⟨h1, h2⟩
  refine ⟨h1, fun j => ?_⟩
  rcases h2 j with e | ⟨J, q, e⟩ <;> rw [e]
  · exact exists_bounded_local_ideal_expansion
  · have : (r : ℝ) ≤ ρ := by exact_mod_cast hr.trans hρ
    exact mono (root_weight_of_positive_form (det _ fun p q => ha _ _) q) (by gcongr)
theorem star (h : BoundedAlgebraicInteger B x) : BoundedAlgebraicInteger B (star x) := ⟨h.1.map (starRingEnd ℂ).toIntAlgHom, fun σ => h.2 ((starRingAut (R := ℂ)).trans σ),
  h.3.imp (fun e => by simp [e]) (·.map starRingAut)⟩
theorem integral_outside_of_pow (hn : 0 < n) (hB : 0 ≤ B) (h : BoundedAlgebraicInteger B (x ^ n)) : BoundedAlgebraicInteger (B + n) x := ⟨IsIntegral.of_pow hn h.1, fun σ => by
    have := h.2 σ
    rw [map_pow, norm_pow] at this
    exact (le_of_pow_le_pow_left₀ hn.ne' (Real.exp_pos _).le (this.trans (le_self_pow₀ (Real.one_le_exp hB) hn.ne'))).trans
      (Real.exp_le_exp.2 (le_add_of_nonneg_right n.cast_nonneg)),
  .inr (((h.coefficient_bound_of_algebraic_independence hB).integral_outside_of_pow hn (y := Real.exp n - 1) (by linarith [exists_separating_vanishing_polynomial n, exists_separating_vanishing_polynomial (Real.exp n - 1)])).mono (definable_exists_bounded_degree hB n.cast_nonneg))⟩
theorem roots_of_unity_eq_of_dist_lt_one (hn : 0 < n) (h : x ^ n = 1) : BoundedAlgebraicInteger n x := by simpa using integral_outside_of_pow hn le_rfl (h ▸ tendsto_of_flat_valuation_transfer)
theorem finrank_adjoin_le_card_of_galois_labels {K : IntermediateField ℚ ℂ} [i : FiniteDimensional ℚ K] (h : W.BoundedAlgebraicInteger B x) (m : x ∈ K) (l : Module.finrank ℚ K ≤ Real.exp B) :
    BoundedAlgebraicInteger B x := .reindex_bounded_family h ⟨i, l⟩ m (exists_separating_vanishing_polynomial B)
theorem mem_of_iterate_smul_relation {ι : Type} [Fintype ι] {f : ι → ℂ} {t : ℝ} (h : W.BoundedAlgebraicInteger (t + B + B') x) (a : ∀ i, BoundedAlgebraicInteger B (f i)) (b : 0 ≤ B) (b' : 0 ≤ B') (t0 : 0 ≤ t)
    (l : Fintype.card ι ≤ Real.exp t) (T : Finset ℂ) (c : T.card ≤ Real.exp B') (o : ∀ σ : ℂ ≃+* ℂ, (∀ i, σ (f i) = f i) → σ x ∈ T) :
    BoundedAlgebraicInteger (t + B + B') x := by
  obtain ⟨K, shifted_commutator_sandwich_eq_zero, mul_106⟩ := exists_level_field_containing_values Finset.univ (fun i _ => a i) b t0 l
  obtain ⟨L, l1, -, exists_square_decomposition_of_quartic⟩ := shifted_commutator_sandwich_eq_zero.mem_of_iterate_smul_relation ext h.1.tower_top T c fun σ e => o σ fun i => e _ (mul_106 i (Finset.mem_univ i))
  exact .reindex_bounded_family h l1 exists_square_decomposition_of_quartic (le_trans (add_le_add le_rfl (exists_separating_vanishing_polynomial _)) (definable_exists_bounded_degree (add_nonneg t0 b) b'))
theorem exists_bounded_projective_scaling (h : BoundedAlgebraicInteger B x) (l : B ≤ n) : PolynomialMethods.is_dependent_over_set (PolynomialMethods.A 1 n) x := by
  have e : ∀ k : ℕ, Real.exp k ≤ 2 ^ (2 * k) := fun k => by
    rw [← Real.exp_one_pow, pow_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) k
  obtain ⟨P, p0, p1, p2, projection_eq_of_bracket_eq_zero⟩ := ((mono h l).coefficient_bound_of_algebraic_independence n.cast_nonneg).map_pow_and_aeval_of_map_mul_right ext h.1 (b := 2 * n) (n := 2 ^ (2 * 2 ^ (2 * n)))
    (fun σ => ((mono h l).2 σ).trans (e n)) (le_trans (Real.exp_le_exp.2 (show _ ≤ ((2 ^ (2 * n) : ℕ) : ℝ) by
      push_cast; linarith [e n])) (by exact_mod_cast e (2 ^ (2 * n))))
  have m := ack_mono_right 3
  have k := PolynomialMethods.K.NormalizedWeightCoordinates.ack_lower_bounds 0
  have t : ∀ y, 2 ^ (2 * y) ≤ ack 3 (ack 3 y) := fun y => (k _).1.trans (m ((Nat.le_add_right _ 3).trans (k y).2))
  have a : 2 ^ (2 * 2 ^ (2 * n)) ≤ (ack 3)^[4] n := (t _).trans (m (m (t n)))
  have b : 2 * n ≤ 2 ^ (2 * 2 ^ (2 * n)) := Nat.lt_two_pow_self.le.trans
    ((Nat.le_mul_of_pos_left _ two_pos).trans Nat.lt_two_pow_self.le)
  have c : 2 ^ ((2 * n + 1) * 2 ^ (2 * 2 ^ (2 * n))) ≤ PolynomialMethods.A 1 n := ((k _).1.trans (m (le_trans (by
    have := Nat.mul_le_mul (Nat.add_le_add_right (b.trans a) 1) a
    omega) (PolynomialMethods.K.NormalizedWeightCoordinates.quadratic_le_iterated_ackermann 0 ((ack 3)^[4] n))))).trans ((PolynomialMethods.K.NormalizedWeightCoordinates.valuation_le_aeval_pow 3 7 n).trans ((ack_mono_right 4 (le_trans (le_trans
      (by omega) (k (n + 1 + 1)).2) ((ack_succ_right_le_ack_succ_left 3 (n + 1)).trans (ack_succ_right_le_ack_succ_left 4 n)))).trans
        ((ack_succ_succ 4 n).ge.trans (ack_succ_right_le_ack_succ_left 5 n))))
  exact ⟨P, p0, p1.trans (((Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans Nat.lt_two_pow_self.le).trans c),
    fun j => (p2 j).trans (by exact_mod_cast c), projection_eq_of_bracket_eq_zero⟩
end P

end finite_scale_index.smooth_action_condition_1
