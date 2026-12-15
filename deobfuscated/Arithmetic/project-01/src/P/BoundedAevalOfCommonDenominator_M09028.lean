import P.NormKroneckerEqMul_M86950
import P.AlgebraicIndependentOfAdjoinEqTop_M49851
import P.EventuallyReduceMulSpanPow_M89954
import P.ScalarTowerPolynomialComparison_M07005
import P.BoundedMono_M15703
set_option autoImplicit false

namespace ValuedPolynomialAlgebra.ArithmeticExtensions
open MvPolynomial ArithmeticPolynomials_5 ArithmeticPolynomials_5.B ArithmeticPolynomials_5.B.Z w_arith.V.EffectiveForm_1 w_arith.IntegralPolynomialCoordinates NumberField
open Fintype (card)
open Module (finrank)
attribute [local irreducible] ArithmeticPolynomials_5.exists_ring_maps_with_nilpotent_images
variable {L τ κ Λ E : Type} [Field L] [CharZero L] [Fintype τ] [Fintype κ] [Fintype Λ] {g : ℕ}
theorem exists_bounded_eliminant_of_invariant_family {w : κ → L} {S : τ → κ} (F : Inv_100 g (w ∘ S) w) (c : card Λ ≤ g) {P} (b : Bounded_1 g P) :
    ∃ W : MvPolynomial (Option (τ ⊕ Λ)) ℤ, Bounded_1 (T 16 g) W ∧
      (∀ (Ω : Type) [Field Ω] (φ : L →+* Ω) (u : Λ → Ω), aeval (Sum.elim (φ ∘ w) u) (exists_subst_hom_preserving_constant S P W) = 0) ∧
      ∀ (Ω : Type) [Field Ω] [CharZero Ω] (a : Ω) (t : τ → Ω) (lam : Λ → ℚ), AlgebraicIndependent ℤ t →
        aeval (fun o : Option _ => o.elim a (Sum.elim t fun l => (lam l : Ω))) W = 0 → (a = 0 ↔ aeval (Sum.elim w fun l => (lam l : L)) P = 0) := by
  obtain ⟨K, _, _, -, φ, i⟩ := vanishing_of_monomial_relations (MvPolynomial Λ L)
  have I := ArithmeticExtensions.gen (algebraic_independent_iff_eval_matrix.1 F.1) i
  have n := F.2.1
  have a : ∀ l, Alg_102 g (φ.comp C ∘ w ∘ S) (φ (C (w l))) := fun l => (F.2.2 l).imp fun H h => ⟨h.1, h.2.1, by
    have := polynomial_intertwine_of_linear (φ.comp C) (fun o : Option τ => o.elim (w l) (w ∘ S)) H
    rw [h.2.2, map_zero, comp_option_elim] at this
    exact this.symm⟩
  obtain ⟨H, o, s, e⟩ := B.hypersurface_bound_of_jacobian K _ _ (3 * g + 2) _ (Sum.elim (φ ∘ C ∘ w) (φ ∘ X)) _ ⟨algebraic_independent_iff_eval_matrix.2 I, by simp only [Fintype.card_sum]; omega, by
    rintro (l | l)
    · refine eventually_common_zero_condition (f := Option.map .inl) (g := g) (Option.map_injective Sum.inl_injective) ?_ (by omega)
      exact (a l).imp fun H h => ⟨h.1, h.2.1, (congrArg (aeval · H) (_root_.funext (by rintro (_ | _) <;> rfl))).trans h.2.2⟩
    · exact ⟨X none - X (some (.inr l)), sub_ne_zero.2 (X_injective.ne (by simp)), bounded_mv_polynomial_mono (bounded_sub_of_same_bound (variable_degree_and_coeff_sum_le _) (variable_degree_and_coeff_sum_le _)), by simp⟩⟩
    ⟨P, 1, bounded_mv_polynomial_mono b, evr_100, by simp, by rw [map_one, one_mul]⟩
  obtain ⟨W, p, d, z⟩ := linear_dependence_of_minpoly_degree_bound o e
  have x : ∀ {j}, Le j (T 0 g) g := .measure_singleton_eq_zero (le_iterate 0 g)
  have l : 3 * g + 2 ≤ T 2 g := flat_local_transfer_1 2 0 (.add (.mul .exists_exponential_counting_parameters x) .exists_exponential_counting_parameters)
  replace s : Bounded_1 (T 11 g) H := bounded_mv_polynomial_mono s (growth_comp_le l)
  refine ⟨W, bounded_mv_polynomial_mono (g := 3 * (T 11 g + 1) ^ Nat.card (Option (τ ⊕ Λ)) + T 11 g) ⟨((totalDegree_le_of_dvd_of_isDomain d o).trans s.1).trans
    (Nat.le_add_left _ _), (exists_pos_of_local_eval_bounds o d s.1).trans (by rw [pow_add 2]; exact Nat.mul_le_mul_left _ s.2)⟩ (flat_local_transfer_1 5 11 (.add (.mul .exists_exponential_counting_parameters (.pow
      (.add (.measure_singleton_eq_zero le_rfl) .exists_exponential_counting_parameters) (.measure_singleton_eq_zero (box_integer_coordinates (le_trans ?_ l))))) (.measure_singleton_eq_zero le_rfl))), fun Ω _ ψ u => ?_, fun Ω _ _ b t lam j h => ?_⟩
  · rw [Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_sum]; omega
  · have : aeval (Sum.elim (C ∘ w) (X : Λ → MvPolynomial Λ L)) (exists_subst_hom_preserving_constant S P W) = 0 :=
      i ((hom φ _ (fun _ => rfl) fun _ => rfl).trans (((aeval_option_substitution_1 (φ ∘ C ∘ w) (φ ∘ X) S P W).trans z).trans (map_zero φ).symm))
    exact (hom (eval₂Hom ψ u) _ (by simp) (by simp)).symm.trans ((congrArg _ this).trans (map_zero _))
  refine (coordinate_derivative_of_simple_root (y := φ.comp C ∘ w ∘ S) (w := φ ∘ C ∘ w) (lm := φ ∘ X) (fun l => let ⟨_, o, _, e⟩ := a l; dependent_of_aeval_eq_zero e (lead (algebraic_independent_comp_ring_hom _ F.1) o))
    P lam j fun Q q => ?_).trans ?_
  · obtain ⟨R, rfl⟩ := exists_monic_division_degree_bound I p z q
    rw [map_mul, h, zero_mul]
  · rw [← hom (φ.comp C) (c := w) (d := fun l => lam l) (c' := φ ∘ C ∘ w) P (fun _ => rfl) fun _ => map_ratCast _ _, map_eq_zero]
omit [Fintype τ] in
theorem bounded_aeval_of_common_denominator {k : ℕ} (h : 4 ≤ k) : integrality_degree_bound_2 (g + 1) (T k g) ≤ T (k + 4) g := by
  have x : ∀ {j}, Le j (T 0 g) g := .measure_singleton_eq_zero (le_iterate 0 g)
  have a : 4 * (g + 3) ^ 3 ≤ T 4 g := flat_local_transfer_1 4 0 (.mul .exists_exponential_counting_parameters (.pow (.add x .exists_exponential_counting_parameters) .exists_exponential_counting_parameters))
  have b : g + 1 ≤ T 1 g := flat_local_transfer_1 1 0 (.add x .exists_exponential_counting_parameters)
  exact flat_local_transfer_1 4 k (.pow (.add (.add (.measure_singleton_eq_zero le_rfl) (.measure_singleton_eq_zero (box_integer_coordinates b))) .exists_exponential_counting_parameters) (.measure_singleton_eq_zero (box_integer_coordinates a)))
theorem exists_bounded_span_witness (lam : Λ → ℚ) (c : card Λ ≤ g) : ∃ (E : Type) (_ : Field E) (_ : NumberField E) (mu : Λ → E), RelativelyClosedPullbackField (T 31 g) mu ∧
    ∀ Q, Bounded_1 g Q → (aeval lam Q = 0 ↔ aeval mu Q = 0) := by
  classical
  have n := PolynomialElimination_1.scalar_tower_polynomial_comparison Λ g
  have f := Set.finite_of_encard_le_coe n
  rw [f.encard_eq_coe_toFinset_card, Nat.cast_le] at n
  have x : ∀ {j k}, Le j (T k g) g := .measure_singleton_eq_zero (le_iterate _ g)
  replace n := n.trans (growth_comp_le (flat_local_transfer_1 1 0 (n := 1) (.add x (x.hei_100 c))))
  have m := fun Q => f.mem_toFinset (a := Q)
  generalize f.toFinset = U at n m
  obtain ⟨μ, b, o, c'⟩ : ∃ μ, Bounded_1 (T 11 g) μ ∧ aeval lam μ ≠ 0 ∧ ∀ Q ∈ U.filter (aeval lam · ≠ 0), Q ∣ μ :=
    ⟨_, bounded_mv_polynomial_mono ((block_diagonal_adjoint Λ _ g 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 (U.filter (aeval lam · ≠ 0)) id fun Q h => (m Q).1 (Finset.mem_filter.1 h).1).2
      (flat_local_transfer_1 1 10 (.mul (.measure_singleton_eq_zero ((U.card_filter_le _).trans n)) x)),
      by rw [map_prod]; exact Finset.prod_ne_zero_iff.2 fun Q h => (Finset.mem_filter.1 h).2, fun Q => Finset.dvd_prod_of_mem id⟩
  obtain ⟨E, _, _, A, y, d, h, v⟩ := small Empty (Option Λ) (Option (U.filter (aeval lam · = 0))) ℚ (g + 1) (T 13 g) (fun o => o.elim
    (X (.inr none) * rename (.inr ∘ some) μ - 1) fun Q => rename (.inr ∘ some) Q.1) Empty.elim
    (by rwa [Fintype.card_option, Nat.add_le_add_iff_right]) (by
      rintro (_ | Q)
      · exact bounded_mv_polynomial_mono (bounded_sub_of_same_bound (matrix_bound_mul_1 (variable_degree_and_coeff_sum_le _) (bounded_mv_polynomial_rename b _)) evr_100) (flat_local_transfer_1 2 11 (.add (.add .exists_exponential_counting_parameters (.measure_singleton_eq_zero le_rfl)) .exists_exponential_counting_parameters))
      · exact bounded_mv_polynomial_mono (bounded_mv_polynomial_rename ((m _).1 (Finset.mem_filter.1 Q.2).1) _) (le_iterate _ _))
    ⟨algebraMap ℚ _ ∘ fun o => o.elim (aeval lam μ)⁻¹ lam, fun i => by
      rw [← Sum.comp_elim, ← polynomial_intertwine_of_linear, map_eq_zero]
      obtain _ | Q := i
      · simp only [Option.elim_none, map_sub, map_mul, aeval_X, aeval_rename, map_one, sub_eq_zero]
        exact (inv_mul_cancel₀ o :)
      · exact (aeval_rename _ _ _).trans (Finset.mem_filter.1 Q.2).2⟩
  obtain rfl : A = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
  have e : _ ≤ T 17 g := bounded_aeval_of_common_denominator (k := 13) (by omega)
  generalize integrality_degree_bound_2 (g + 1) (T 13 g) = r at d h e
  replace d : finrank ℚ E ≤ T 19 g := d.trans (flat_local_transfer_1 2 17 (.pow (.measure_singleton_eq_zero e) (.measure_singleton_eq_zero (flat_local_transfer_1 1 0 (.add x .exists_exponential_counting_parameters)))))
  obtain ⟨K, _, _, mu, j, hj, k, D, s⟩ := analytic_bound_of_arithmetic_data (y ∘ some) (B := T 22 g) fun l => (mul_height_le_exp_of_log_height (r := (r ^ 3 : ℕ)) ((h (some l)).trans_eq (by simp))).trans
    (le_succ_iterate_of_abs_le 3 19 (.exp (.mul (.derivation_valuation_bound_mono (.measure_singleton_eq_zero (flat_local_transfer_1 2 17 (.pow (.measure_singleton_eq_zero e) .exists_exponential_counting_parameters)))) (.derivation_valuation_bound_mono (.measure_singleton_eq_zero d)))))
  have N : (T 22 g).factorial ≤ T 24 g := flat_local_transfer_1 2 22 (.norm_group_error_le (.measure_singleton_eq_zero le_rfl))
  replace k : ∀ j, Le j (T 24 g) (finrank ℚ K) := fun _ => .measure_singleton_eq_zero (box_integer_coordinates (k.trans d))
  have t : ∀ Q : MvPolynomial Λ ℤ, aeval (y ∘ some) Q = 0 ↔ aeval mu Q = 0 := fun Q => by rw [← hj, ← polynomial_intertwine_of_linear j mu, map_eq_zero]
  refine ⟨K, inferInstance, inferInstance, mu, ⟨flat_local_transfer_1 0 24 (k 0), (Real.log_le_self (abs_nonneg _)).trans (D.trans (Nat.cast_le.2 ?_)), _,
    Nat.factorial_pos _, box_integer_coordinates N, fun l => ⟨(s l).1, fun v => (v.norm_embedding_eq _).ge.trans ((s l).2 _)⟩⟩, fun Q q => Iff.trans
      ⟨fun z => ?_, fun z => by_contra fun o => ?_⟩ (t Q)⟩
  · have := (k 3).norm_group_error_le.mul (((Le.mul (j := 0) (.measure_singleton_eq_zero N) (.measure_singleton_eq_zero N)).pow (k 1)).pow (k 3))
    rw [sq]
    exact flat_local_transfer_1 7 24 (this.mul this)
  · exact ((aeval_rename _ _ _).symm.trans (v (some ⟨Q, Finset.mem_filter.2 ⟨(m Q).2 q, z⟩⟩)) :)
  · obtain ⟨R, rfl⟩ := c' Q (Finset.mem_filter.2 ⟨(m Q).2 q, o⟩)
    have := v none
    simp only [Option.elim_none, map_sub, map_mul, aeval_rename, map_one, sub_eq_zero] at this
    exact left_ne_zero_of_mul (right_ne_zero_of_mul_eq_one this) z
theorem fin [Field E] [NumberField E] {mu : Λ → E} (s : RelativelyClosedPullbackField g mu) (c : card Λ ≤ g) {ρ} (b : Bounded_1 g ρ) {a}
    (o : aeval mu ((sumAlgEquiv ℤ τ Λ ρ).coeff a) ≠ 0) (j : E →+* L) {t : τ → L} (z : aeval (Sum.elim t (j ∘ mu)) ρ = 0) : Exceptional_1 (T 9 g) t := by
  obtain ⟨d, -, N, is_compatible_lie_extension, n, s⟩ := s
  choose m m0 mul_idempotent_both dyadic_quadratic_valuation_bound com_124 using fun l => cont_diff_and_polynomial_of_linear_generators (B := N * N) (s l).1 fun φ => by
    rw [map_mul, map_natCast, norm_mul, Complex.norm_natCast, Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left ((s l).2 (.mk φ)) N.cast_nonneg
  have x : ∀ {a j}, a ≤ g → Le j (T 0 g) a := fun h => .measure_singleton_eq_zero (h.trans (le_iterate 0 g))
  let Y : Option (Option Λ) → MvPolynomial (τ ⊕ Option Λ) ℤ := fun o => o.elim (rename (Sum.map id some) ρ) fun o => o.elim
    (X (.inr none) * rename (.inr ∘ some) ((sumAlgEquiv ℤ τ Λ ρ).coeff a) - 1) fun l => Polynomial.aeval (C (N : ℤ) * X (.inr (some l))) (m l)
  have k : ∀ (Ω : Type) [Field Ω] (t : τ → Ω) (u : Option Λ → Ω), (∀ i, aeval (Sum.elim t u) (Y i) = 0) ↔ aeval (Sum.elim t (u ∘ some)) ρ = 0 ∧
      u none * aeval (u ∘ some) ((sumAlgEquiv ℤ τ Λ ρ).coeff a) = 1 ∧ ∀ l, Polynomial.aeval (N * u (some l)) (m l) = 0 := fun Ω _ t u => by
    simp only [Option.forall, Y, Option.elim, aeval_rename, Sum.elim_comp_map, map_sub, map_mul, aeval_X, map_one, sub_eq_zero,
      ← Polynomial.aeval_algHom_apply, map_natCast]
    rfl
  obtain ⟨μ, p, q, r⟩ := B.rel τ _ _ (g + 1) (T 5 g) Y (by rwa [Fintype.card_option, Nat.add_le_add_iff_right]) (by
    rintro (_ | _ | l)
    · exact bounded_mv_polynomial_mono (bounded_mv_polynomial_rename b _) (le_iterate _ _)
    · exact bounded_mv_polynomial_mono (bounded_sub_of_same_bound (matrix_bound_mul_1 (variable_degree_and_coeff_sum_le _) (bounded_mv_polynomial_rename (C.PolynomialCoefficients_5.bounded_sum_equiv_coeff b a) _)) evr_100) (flat_local_transfer_1 2 0 (.add (.add .exists_exponential_counting_parameters (x le_rfl)) .exists_exponential_counting_parameters))
    show Bounded_1 _ (Polynomial.aeval _ _)
    rw [Polynomial.aeval_eq_sum_range]
    refine bounded_mv_polynomial_mono ((block_diagonal_adjoint _ _ ((N * N + 1) * finrank ℚ E + g * (N + 1)) 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 _ _ fun i h => ?_).1 (flat_local_transfer_1 5 0 (.add (.add (.mul (.add
      (.mul (x n) (x n)) .exists_exponential_counting_parameters) (x d)) (.mul (x le_rfl) (.add (x n) .exists_exponential_counting_parameters))) (Finset.card_range _ ▸ .add (x ((dyadic_quadratic_valuation_bound l).trans d)) .exists_exponential_counting_parameters)))
    rw [smul_eq_C_mul]
    exact matrix_bound_mul_1 (bounded_constant (com_124 l i)) (bounded_mv_polynomial_mono (C.PolynomialCoefficients_5.bounded_pow_of_bounded (matrix_bound_mul_1 (bounded_constant (g := N) Nat.lt_two_pow_self.le) (variable_degree_and_coeff_sum_le _)) i)
      (Nat.mul_le_mul_right _ ((Finset.mem_range_succ_iff.1 h).trans ((dyadic_quadratic_valuation_bound l).trans d))))) fun Ω _ _ t ⟨u, h⟩ i => by
    obtain ⟨h, h', e⟩ := (k Ω t u).1 h
    exact right_ne_zero_of_mul_eq_one h' (exists_nonzero_coeff_expansion (algebraic_independent_of_adjoin_eq_top (algebraic_independent_iff_eval_matrix.1 i) fun l => ArithmeticExtensions.hypersurface_bound_of_jacobian is_compatible_lie_extension ⟨_, m0 l, e l⟩) h a)
  refine ⟨μ, p, bounded_mv_polynomial_mono q (bounded_aeval_of_common_denominator (by omega)), r L t
    ⟨fun o => o.elim (j (aeval mu ((sumAlgEquiv ℤ τ Λ ρ).coeff a)))⁻¹ (j ∘ mu), (k L _ _).2 ⟨z, ?_, fun l => ?_⟩⟩⟩
  · exact (congrArg _ (polynomial_intertwine_of_linear j mu _).symm).trans (inv_mul_cancel₀ ((map_ne_zero j).2 o))
  · have := Polynomial.aeval_algHom_apply j.toIntAlgHom (N * mu l) (m l)
    rwa [mul_idempotent_both, map_zero, map_mul, map_natCast] at this

theorem exists_nonzero_specialization_factor : valuative_field_condition_2 := by
  intro L τ κ Λ ι _ _ _ _ _ _ g w S lam F f c b h
  choose W auxiliary_coefficient_bound z r using fun a => exists_bounded_eliminant_of_invariant_family f c (b a)
  obtain ⟨E, _, _, mu, s, p⟩ := exists_bounded_span_witness lam (c.trans (le_iterate 16 g))
  obtain ⟨K, _, _, _, ψ, -⟩ := vanishing_of_monomial_relations L
  have I := algebraic_independent_iff_eval_matrix.1 (algebraic_independent_comp_ring_hom ψ f.1)
  have l : T 31 (T 16 g) ≤ T 48 g := growth_comp_le le_rfl
  replace p : ∀ a i m, aeval (fun l => (lam l : K)) ((sumAlgEquiv ℤ τ Λ ((optionEquivLeft ℤ _ (W a)).coeff i)).coeff m) = 0 ↔ aeval mu _ = 0 :=
    fun a i m => (polynomial_intertwine_of_linear (Rat.castHom K) lam _ ▸ map_eq_zero _ :).trans (p _ (C.PolynomialCoefficients_5.bounded_sum_equiv_coeff (bounded_option_coeff (auxiliary_coefficient_bound a) i) m))
  refine ⟨E, inferInstance, inferInstance, mu, ⟨box_integer_coordinates (s.1.trans l), s.2.1.trans (Nat.cast_le.2 (box_integer_coordinates l)), s.2.2.imp fun N n =>
    ⟨n.1, box_integer_coordinates (n.2.1.trans l), n.2.2⟩⟩, fun Ω _ j x e => ⟨fun a => aeval_zero_of_universal_vanishing (fun Ω _ φ j => ?_) j e, fun o => ?_⟩⟩
  all_goals have := charZero_of_injective_ringHom j.injective
  · obtain ⟨k, q⟩ := compare_compatible_matrix_images fun c e => (r (some a) K c _ lam I ((aeval_rename_option_1 _ _ _).symm.trans ((Polynomial.eval_map _ _).symm.trans e))).2
      ((h _).2 (Option.some_ne_none a))
    refine base_change_difference_bound (fun i => Iff.trans ?_ (q i)) ((Polynomial.eval_map _ _).trans ((aeval_rename_option_1 _ _ _).trans ((aeval_option_substitution_1 _ _ _ _ _).symm.trans (z _ Ω φ _))))
    rw [Polynomial.coeff_map, Polynomial.coeff_map]
    obtain ⟨N, is_compatible_lie_extension, -, n⟩ := s.2.2
    exact ⟨fun u => co fun m => (p _ i m).2 ((map_eq_zero j).1 ((polynomial_intertwine_of_linear j _ _).trans (exists_nonzero_coeff_expansion (algebraic_independent_of_adjoin_eq_top (algebraic_independent_iff_eval_matrix.1 (algebraic_independent_comp_ring_hom φ f.1)) fun l =>
      (ArithmeticExtensions.hypersurface_bound_of_jacobian is_compatible_lie_extension (n l).1.isAlgebraic).algHom j.toIntAlgHom) u m))), fun u => co fun m => (polynomial_intertwine_of_linear j _ _).symm.trans ((map_eq_zero j).2 ((p _ i m).1
        (exists_nonzero_coeff_expansion (algebraic_independent_of_adjoin_eq_top I fun l => is_algebraic_map_of_int _) u m)))⟩
  · obtain ⟨m, q⟩ := not_forall.1 fun u => (h none).1 ((r none K 0 _ lam I ((aeval_rename_option_1 _ _ _).symm.trans ((Polynomial.eval₂_at_zero _).trans
      (co fun m => (p none 0 m).2 (u m))))).1 rfl) rfl
    have v := aeval_zero_of_universal_vanishing (fun Ω _ φ j => z none Ω φ (j ∘ mu)) j e
    rw [aeval_option_substitution_1, o, ← aeval_rename_option_1, Polynomial.eval₂_at_zero] at v
    exact exceptional_mono_genus (fin s (c.trans ((le_iterate 16 g).trans (le_iterate _ _))) (bounded_mv_polynomial_mono (bounded_option_coeff (auxiliary_coefficient_bound none) 0) (le_iterate _ _)) q j v) (box_integer_coordinates (growth_comp_le l))
end ValuedPolynomialAlgebra.ArithmeticExtensions
