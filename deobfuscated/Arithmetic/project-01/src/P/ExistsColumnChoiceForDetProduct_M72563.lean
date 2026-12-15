import P.NormKroneckerEqMul_M86950
import P.NormSqMulPowLeSumOfSquares_M85332
set_option autoImplicit false

namespace ValuedPolynomialAlgebra.Val
open ValuedFieldExtensions_6 ArithmeticPolynomials_5 ValuedFieldExtensions_3 ValuedFieldExtensions_3.is_adapted_valuation_tuple
attribute [local irreducible] ArithmeticPolynomials_5.exists_ring_maps_with_nilpotent_images

theorem representation_row_bound (n g : ℕ) : norm_sq_mul_pow_le_sum_of_squares (T 8) n g ≤ T (31 * n) g := by
  induction n generalizing g with
  | zero => exact le_trans (by decide : 1 ≤ 65536) (contains_special_linear_growth _ _)
  | succ n ih =>
    have x : ∀ {j}, Le j (T 0 g) g := .measure_singleton_eq_zero (le_iterate _ _)
    have a1 : Le 4 (T 0 g) (pow_le_pow_of_exponent_bound g) := .add (.mul (.pow x x) x) .exists_exponential_counting_parameters
    have a2 : Le 18 (T 0 g) (power_growth_estimate_of_le_pow (T 8) g) := .add (Le.T 8 (j := 8) (.add (.mul x (.pow a1 x)) x)) .exists_exponential_counting_parameters
    have a3 : Le 21 (T 0 g) (polynomial_bound_by_sixth_power (T 8) g) := .add (.mul (.mul a1.mono a2) a2.mono) .exists_exponential_counting_parameters
    have a : exists_subst_hom_preserving_constant (T 8) g ≤ T 28 g := flat_local_transfer_1 28 0 (.add (Le.T 8 a2) (.add x (.add (.mul a1.mono a2.mono) (.mul a3.mono a3.mono))))
    have b : Le 0 (T (31 * n + 28 + 1) g) _ := .measure_singleton_eq_zero ((ih _).trans (growth_comp_le a))
    have a' : Le 0 (T (31 * n + 28 + 1) g) _ := .measure_singleton_eq_zero (a.trans (transform_mono (by omega) le_rfl))
    exact flat_local_transfer_1 2 _ (.add (.mul a' b) (.add a' b)) (by omega)

theorem absolute_value_bound_iff_analytic_domain {k L τ : Type} [Field k] [Field L] [Algebra k L] {g : ℕ} {y : τ → L} {a : L} : period_map_absolute_value_bound k g y a ↔ AnalyticDomainData k g y a := .rfl
theorem dependent_over_set_eight (alg : alg_of_size_of_invariant_siegel_quot) (k L : Type) [Field k] [CharZero k] [Field L] [Algebra k L] : is_dependent_over_set k L (T 8) := by
  refine ⟨le_iterate 8, fun τ κ _ _ g y u P i l o a d => absolute_value_bound_iff_analytic_domain.2 ?_⟩
  refine (alg k L τ κ g y u ⟨i, l, fun l => absolute_value_bound_iff_analytic_domain.1 (a l)⟩).1 (Polynomial.X - Polynomial.C P) (MvPolynomial.aeval u P)
    ((Polynomial.natDegree_X_sub_C_le P).trans o) (fun i => ?_) ((Polynomial.monic_X_sub_C P).map _).ne_zero ?_
  · rw [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C]
    refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_) <;> split_ifs
    exacts [MvPolynomial.totalDegree_one.trans_le g.zero_le, MvPolynomial.totalDegree_zero.trans_le g.zero_le, d,
      MvPolynomial.totalDegree_zero.trans_le g.zero_le]
  rw [Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C]
  exact sub_self _
theorem exists_exponential_counting_parameters {n g B z : ℕ} (b : B ≤ T (31 * n) g) (h : n ≤ g) (o : 0 < n) (l : z ≤ B) : z * B ^ n ≤ T (50 * g) g ∧ B ≤ T (50 * g) g :=
  ⟨flat_local_transfer_1 3 (31 * n) (.mul (.measure_singleton_eq_zero (l.trans b)) (.pow (.measure_singleton_eq_zero b) (.measure_singleton_eq_zero (h.trans (le_iterate _ g))))) (by omega), b.trans (transform_mono (by omega) le_rfl)⟩
attribute [local irreducible] T norm_sq_mul_pow_le_sum_of_squares
theorem exists_column_choice_for_det_product (alg : alg_of_size_of_invariant_siegel_quot) (valuation_bound_of_expansion : valuation_cover_condition_1) : ValuedPolynomialAlgebra.signed_level_compact_cover_criterion := fun k L _ _ _ _ _ n D y c g A f => by
  classical
  have polynomial_family_relation_of_det_bound : n + 1 + A.card ≤ g := by simpa using f.2.1
  obtain ⟨Z, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype, unit_equation_ratio_height_le⟩ := exists_bounded_specializations (dependent_over_set_eight alg k L) (n + 1) y g A c.tb.1 polynomial_family_relation_of_det_bound fun a m => f.2.2 ⟨a, m⟩
  choose U u1 mem_subfield_of_algebraic_sequence triple_sub_one_mul_eq_zero using fun z : Z => valuation_bound_of_expansion k L n D y c _ z.1 (determinant_product_equations_of_fintype z.1 z.2)
  obtain ⟨evr_100, blm_100⟩ := exists_exponential_counting_parameters (representation_row_bound (n + 1) g) (by omega) n.succ_pos ((Fintype.card_coe Z).trans_le map_zeta_ratio_inv_action)
  refine ⟨Finset.univ.biUnion U, (Finset.card_biUnion_le_card_mul _ _ _ fun z _ => u1 z).trans evr_100, fun u m => ?_,
    fun O o ⟨a, a1, a2, a3⟩ => ?_⟩
  · obtain ⟨z, -, m⟩ := Finset.mem_biUnion.1 m
    exact ⟨(mem_subfield_of_algebraic_sequence z u m).1, fun i => ((mem_subfield_of_algebraic_sequence z u m).2 i).trans blm_100⟩
  obtain ⟨z, m, Ω, _, W, e, φ, rfl, tez_100, twm_100, analytic_tensor_entry⟩ := unit_equation_ratio_height_le O
  obtain ⟨u, m', q⟩ := triple_sub_one_mul_eq_zero ⟨z, m⟩ _ o
  refine ⟨u, Finset.mem_biUnion.2 ⟨_, Finset.mem_univ _, m'⟩, fun γ mγ r l s tendsto_inv_pow_at_top_zero ms reg => ?_⟩
  obtain ⟨z', t1, t2⟩ := valuation_small_coordinate_estimate k L n D y c γ r l s tendsto_inv_pow_at_top_zero reg (W.comap φ) (fun c => (congrArg (· ∈ W) (tez_100 c)).mpr (o c)) fun t => by
    have : ∀ p q : L, q ≠ 0 → W.valuation (φ p) ≤ W.valuation (φ q) := fun p q z =>
      (smooth_mollifier_commutator_deriv_bound W φ p q).1 ((valuation_le_iff_inv_mul_mem_comap _ p q).2 ⟨(absurd · z), t ▸ ValuationSubring.mem_top _⟩)
    have p := this a 1 one_ne_zero
    have q := this 1 a a2
    rw [twm_100 a a1, map_one φ, ← map_one e, ← smooth_mollifier_commutator_deriv_bound, map_one] at p q
    exact a3 (le_antisymm p q)
  obtain ⟨i, -, t2⟩ := Finset.lt_sup_iff.1 t2
  rw [← map_pow, ← not_le, smooth_mollifier_commutator_deriv_bound, twm_100 _ (ms i), not_le] at t2
  replace t2 : (W.comap e).valuation ((γ * ∏ j, z j) ^ r) < (W.comap e).valuation (s i) := not_le.1 fun t => t2.not_ge (((smooth_mollifier_commutator_deriv_bound W e _ _).1 t).trans (by
    simp only [map_pow, map_mul, map_prod, twm_100 γ mγ]
    exact pow_le_pow_left' (mul_le_mul_right (Finset.prod_le_prod' fun j _ => by simpa only [sub_sub_cancel] using analytic_tensor_entry j _ (t1 j).2) _) _))
  refine lt_of_le_of_lt ?_ (mul_lt_mul_of_pos_left (t2.trans_le (Finset.le_sup (f := fun i => (W.comap e).valuation (s i))
    (Finset.mem_univ i))) (pow_pos ((Valuation.pos_iff _).2 (mem_subfield_of_algebraic_sequence _ u m').1) r))
  rw [map_pow, ← mul_pow, map_mul, mul_comm, mul_assoc]
  exact pow_le_pow_left' (le_mul_of_one_le_right' q) r

end ValuedPolynomialAlgebra.Val
