import P.Core_M92971
import P.ContDiffAtSmulFderivApply_M99259
import P.LieWordBoundOfInjectiveSumElim_M80827
set_option autoImplicit false
open MvPolynomial IntermediateField ValuedFieldExtensions_6 E291425 FieldCoordinates_2
open Fintype (card)
open scoped Classical
noncomputable section

namespace IntegralPolynomialRelations_3.K.PolynomialFieldExtensions_1
variable {K σ κ : Type} [Field K] [Algebra base_field K] {g : ℕ}
theorem exists_common_denominator (p q : κ → MvPolynomial σ base_field) (P : MvPolynomial κ base_field) : ∃ D Q : MvPolynomial σ base_field, ∀ (L : Type) [Field L] [Algebra base_field L]
    (z : σ → L) (w : κ → L), (∀ l, aeval z (q l) ≠ 0 ∧ aeval z (q l) * w l = aeval z (p l)) → aeval z D ≠ 0 ∧ aeval z D * aeval w P = aeval z Q := by
  induction P using MvPolynomial.induction_on with
  | C c => exact ⟨1, MvPolynomial.C c, fun L _ _ z w _ => by simp⟩
  | add P P' a b =>
    obtain ⟨⟨D, Q, a⟩, D', Q', b⟩ := And.intro a b
    refine ⟨D * D', D' * Q + D * Q', fun L _ _ z w h => ?_⟩
    simp only [map_mul, map_add]
    exact ⟨mul_ne_zero (a L z w h).1 (b L z w h).1, by rw [← (a L z w h).2, ← (b L z w h).2]; ring⟩
  | mul_X P l a =>
    obtain ⟨D, Q, a⟩ := a
    refine ⟨D * q l, Q * p l, fun L _ _ z w h => ?_⟩
    simp only [map_mul, aeval_X]
    exact ⟨mul_ne_zero (a L z w h).1 (h l).1, by rw [← (a L z w h).2, ← (h l).2]; ring⟩
variable [Fintype σ]
theorem exists_rescaled_parameter_bounds (cont_diff_and_polynomial_of_linear_generators : field_valuation_hypothesis) (c : card σ + 2 ≤ g) {P Q : MvPolynomial σ base_field} (p : ZeroFreePolydisc g P) (q : ZeroFreePolydisc g Q) :
    ZeroFreePolydisc (U 1 g) (P + Q) ∧ ZeroFreePolydisc (U 1 g) (P * Q) := by
  have := (cont_diff_and_polynomial_of_linear_generators base_field σ (Fin 2) g (by rwa [Fintype.card_fin])).2.1 ![P, Q] (Fin.forall_fin_two.2 ⟨p, q⟩)
  rw [Fin.sum_univ_two, Fin.prod_univ_two] at this
  exact this
theorem exists_local_analytic_factorization (cmp : general_type_finite_sup_condition) (c : card σ ≤ g) (adjoin_image_eq_top_of_base_change : ∀ p : Ideal (MvPolynomial σ base_field), p.IsPrime → ∃ z : σ → K, eval_eq_zero_of_mapped_theta_vanishing base_field z = p)
    {S : Set (σ → K)} (d : HasBoundedRelationComplexity g S) {z : σ → K} (m : z ∈ S) (h : ∀ z' ∈ S, eval_eq_zero_of_mapped_theta_vanishing base_field z' ≤ eval_eq_zero_of_mapped_theta_vanishing base_field z → eval_eq_zero_of_mapped_theta_vanishing base_field z ≤ eval_eq_zero_of_mapped_theta_vanishing base_field z') :
    ideal_degree_condition (U 20 g) (eval_eq_zero_of_mapped_theta_vanishing base_field z) := by
  obtain ⟨p, a, b, l, e⟩ := cmp K σ Empty g (by simpa using c) S z d m
  obtain ⟨z', rfl⟩ := adjoin_image_eq_top_of_base_change p a
  rw [← le_antisymm l (h z' (e z' (BoundedCentralizerWitness.self z')) l)]
  exact b
theorem all (cont_diff_and_polynomial_of_linear_generators : field_valuation_hypothesis) (c : card σ ≤ g) (N : Submonoid (MvPolynomial σ base_field)) : ∃ P ∈ N, ZeroFreePolydisc (U 2 g) P ∧ ∀ Q ∈ N, Q ≠ 0 → ZeroFreePolydisc g Q → Q ∣ P := by
  obtain ⟨F, a, b, d, e⟩ := lie_102 (g := g) (cont_diff_and_polynomial_of_linear_generators base_field σ Empty g (by simpa using c)).2.2.2.1
    (fun i l => zero_free_polydisc_const (Nat.zero_lt_of_lt l) (Int.cast_natCast (R := base_field) i ▸ rational_weight_normalization (q := i) l)) N
  exact ⟨_, d, ((cont_diff_and_polynomial_of_linear_generators base_field σ F (U 1 g) (by rw [Fintype.card_coe]; omega)).2.1 Subtype.val fun l =>
    ZeroFreePolydisc.mono (b l.1 l.2) (le_upper_bound 1 g)).2.mono (period_block_projection (b := 1) le_rfl), e⟩
variable [Fintype κ]
theorem proj (finite_closure_of_mul_sub_mul : automorphic_norm_condition) [i : IsAlgClosed K] (c : card κ + card σ ≤ g) (R : (κ → K) → (σ → K) → Prop)
    (h : ∀ w z w' z', WeightedIrreducibilityBounds g (Sum.elim w z) (Sum.elim w' z') → R w z → R w' z') : HasBoundedRelationComplexity (U 9 g) {w | ∃ z, R w z} :=
  fun w w' s ⟨z, r⟩ => ((finite_closure_of_mul_sub_mul K κ σ g c i).1 K w w' z s).imp fun z' e => h w z w' z' e r
theorem prime_degree_bounds_map_cast_int_matrix (cmp : general_type_finite_sup_condition) (finite_closure_of_mul_sub_mul : automorphic_norm_condition) (exi_138 : eventual_linear_change_height_criterion) (cont_diff_and_polynomial_of_linear_generators : field_valuation_hypothesis) (c : card σ + card κ ≤ g) (a : σ → K) (b : κ → K) (h : RelativelyClosedPullbackField g a)
    (q : ∀ l, quadratic_form_smul_sub g a (b l)) : RelativelyClosedPullbackField (U 35 g) b := by
  obtain ⟨L, _, _, _, _, _, -, adjoin_image_eq_top_of_base_change⟩ := exi_138 base_field K
  choose p q p1 bracket_quadratic_form_le n e using q
  let j := IsScalarTower.toAlgHom base_field K L
  have ev : ∀ {τ : Type} (z : τ → K) (P : MvPolynomial τ base_field), aeval (j ∘ z) P = j (aeval z P) := fun z P => (comp_aeval_apply z j P).symm
  have weighted_polynomial_degree : ∀ {τ : Type} (z : τ → K), eval_eq_zero_of_mapped_theta_vanishing base_field (j ∘ z) = eval_eq_zero_of_mapped_theta_vanishing base_field z := fun z => Ideal.ext fun P =>
    show aeval (j ∘ z) P = 0 ↔ aeval z P = 0 by rw [ev, map_eq_zero]
  have g1 : g + 65536 ≤ U 1 g := add_le_succ_growth 0 g
  have lift_compatibility_of_intertwining := le_upper_bound 3 g
  have transfer_definable_iff_from_distinguished_model := proj (K := L) (κ := κ) (σ := σ) (g := U 3 g) finite_closure_of_mul_sub_mul (by omega) (fun w z => eval_eq_zero_of_mapped_theta_vanishing base_field a ≤ eval_eq_zero_of_mapped_theta_vanishing base_field z ∧
      ∀ l, aeval z (q l) ≠ 0 ∧ aeval z (q l) * w l = aeval z (p l)) fun w z w' z' s r => by
    have t : ∀ P : MvPolynomial σ base_field, ZeroFreePolydisc g P → ZeroFreePolydisc (U 1 g) (rename Sum.inr P : MvPolynomial (κ ⊕ σ) base_field) := fun P u =>
      (u.mono (le_upper_bound 1 g)).exists_polynomial_lift_with_support (by omega) Sum.inr_injective
    have u : ∀ P : MvPolynomial σ base_field, ZeroFreePolydisc g P → (aeval z P = 0 ↔ aeval z' P = 0) := fun P v => by
      simpa only [aeval_rename, Sum.elim_comp_inr] using s _ ((t P v).mono (root_submonoid_le (by omega) le_rfl))
    refine ⟨h.2.le fun P m v => (u P v).1 (r.1 m), fun l => ⟨mt (u _ (bracket_quadratic_form_le l)).2 (r.2 l).1, ?_⟩⟩
    have cc : card (κ ⊕ σ) + 2 ≤ U 1 g := by rw [Fintype.card_sum]; omega
    have := s _ ((exists_rescaled_parameter_bounds cont_diff_and_polynomial_of_linear_generators (cc.trans (le_upper_bound 1 _)) (exists_rescaled_parameter_bounds cont_diff_and_polynomial_of_linear_generators cc (t _ (bracket_quadratic_form_le l)) (zero_free_polydisc_variable (by omega) (.inl l))).2
      (exists_rescaled_parameter_bounds cont_diff_and_polynomial_of_linear_generators cc (zero_free_polydisc_const (by omega) (rational_weight_normalization (q := -1) (by omega))) (t _ (p1 l))).2).1.mono (period_block_projection (b := 2) (period_block_projection (b := 1) le_rfl)))
    simp only [map_add, map_mul, aeval_rename, Sum.elim_comp_inr, aeval_X, Sum.elim_inl, Int.cast_neg, Int.cast_one, map_neg, map_one,
      neg_one_mul, add_neg_eq_zero] at this
    exact this.1 (r.2 l).2
  have hR : ∀ l, aeval (j ∘ a) (q l) ≠ 0 ∧ aeval (j ∘ a) (q l) * (j ∘ b) l = aeval (j ∘ a) (p l) := fun l => by
    rw [ev, ev]
    exact ⟨(map_ne_zero j).2 (n l), (map_mul j _ _).symm.trans (congrArg j (e l))⟩
  refine ⟨(le_add_self.trans c).trans (le_upper_bound _ _), ?_⟩
  rw [← weighted_polynomial_degree b]
  refine (exists_local_analytic_factorization cmp (((le_add_self.trans c).trans lift_compatibility_of_intertwining).trans (le_upper_bound 9 _)) (adjoin_image_eq_top_of_base_change κ).1 transfer_definable_iff_from_distinguished_model (z := j ∘ b) ⟨j ∘ a, (weighted_polynomial_degree a).ge, hR⟩
    fun w r _ P m => ?_).mono (period_block_projection (b := 12) (period_block_projection (b := 3) le_rfl))
  obtain ⟨z, r1, r2⟩ := r
  obtain ⟨D, Q, y⟩ := exists_common_denominator p q P
  have m' : aeval b P = 0 := (weighted_polynomial_degree b).le m
  have v : Q ∈ eval_eq_zero_of_mapped_theta_vanishing base_field a := (y K a b fun l => ⟨n l, e l⟩).2.symm.trans (by rw [m', mul_zero])
  exact (mul_eq_zero.1 ((y L z w r2).2.trans (r1 v))).resolve_left (y L z w r2).1
theorem proj_comp_smul_add (h_arg_4023 : valuation_tuple_number_field_condition_1) (finite_closure_of_mul_sub_mul : automorphic_norm_condition) (exi_138 : eventual_linear_change_height_criterion) (cont_diff_and_polynomial_of_linear_generators : field_valuation_hypothesis) (c : card σ + card κ ≤ g) (a : σ → K) (f : κ → σ) (h : bounded_ideal_complexity g (eval_eq_zero_of_mapped_theta_vanishing base_field a)) :
    bounded_ideal_complexity (U 20 g) (eval_eq_zero_of_mapped_theta_vanishing base_field (a ∘ f)) := by
  obtain ⟨L, _, _, cl, _, _, un, -⟩ := exi_138 base_field K
  obtain ⟨e, he⟩ := exists_bounded_power_expansion (K := L) (T := {P ∈ eval_eq_zero_of_mapped_theta_vanishing base_field a | P.totalDegree ≤ g}) fun _ u => u.2
  have h' : eval_eq_zero_of_mapped_theta_vanishing base_field a = Ideal.span {P ∈ eval_eq_zero_of_mapped_theta_vanishing base_field a | P.totalDegree ≤ g} := h
  rw [← h'] at he
  have cs : card σ ≤ g := le_self_add.trans c
  obtain ⟨N, n, b⟩ : ∃ N, card (σ → Fin (g + 1)) ≤ N ∧ N * N + N + ((g + 1) * (g + 1) + (g + 1)) ≤ U 1 g := by
    have a0 : ∀ j, ArithmeticPolynomials_5.Le j (ArithmeticPolynomials_5.T 0 (U 0 g)) g := fun _ => ArithmeticPolynomials_5.Le.measure_singleton_eq_zero ((le_upper_bound 0 g).trans (ArithmeticPolynomials_5.le_iterate 0 _))
    have a1 : ArithmeticPolynomials_5.Le 1 (ArithmeticPolynomials_5.T 0 (U 0 g)) (g + 1) := (a0 0).add (ArithmeticPolynomials_5.Le.bounded_projection_nat_cast (by omega))
    have a3 : ArithmeticPolynomials_5.Le 3 (ArithmeticPolynomials_5.T 0 (U 0 g)) ((g + 1) ^ g) := a1.pow (a0 1)
    exact ⟨(g + 1) ^ g, by rw [Fintype.card_fun, Fintype.card_fin]; exact Nat.pow_le_pow_right g.succ_pos cs,
      mul_le_succ_bound 0 6 (((a3.mul a3).add (a3.mono (by omega))).add (((a1.mul a1).add (a1.mono (by omega))).mono (by omega)))⟩
  have nn := Nat.mul_le_mul n n
  have sq : card σ * g + 1 ≤ (g + 1) * (g + 1) := by nlinarith [Nat.mul_le_mul_right g cs]
  have g2 : U 1 g ≤ U 2 g := root_submonoid_le (by omega) le_rfl
  have local_valuation_bound_holds_2 := le_upper_bound 9 (U 2 g)
  have cc : card (((σ → Fin (g + 1)) × (σ → Fin (g + 1)) ⊕ κ) ⊕ σ) + card (σ → Fin (g + 1)) + 2 ≤ U 1 g := by
    rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_prod]; omega
  have transfer_definable_iff_from_distinguished_model := proj (K := L) (κ := (σ → Fin (g + 1)) × (σ → Fin (g + 1)) ⊕ κ) (σ := σ) (g := U 2 g) finite_closure_of_mul_sub_mul (by rw [Fintype.card_sum] at cc; omega)
    (fun v z => (∀ i, ∑ m, v (.inl (i, m)) * ∏ s, z s ^ (m s : ℕ) = 0) ∧ ∀ l, v (.inr l) = z (f l)) fun v z v' z' s r => by
    refine ⟨fun i => ?_, fun l => (abs_val_form_le (k := base_field) (Sum.elim v' z') (.inl (.inr l)) (.inr (f l))).1 ((s _ ((exists_rescaled_parameter_bounds cont_diff_and_polynomial_of_linear_generators (g := U 1 g) (by omega) (zero_free_polydisc_variable (by omega) _)
      (zero_free_polydisc_monomial_1 (by omega) (rational_weight_normalization (q := -1) (by omega)) (by rw [Finsupp.degree_single]; omega))).1.mono (period_block_projection (b := 1) le_rfl))).1
        ((abs_val_form_le (k := base_field) (Sum.elim v z) (.inl (.inr l)) (.inr (f l))).2 (r.2 l)))⟩
    have t : ∀ m : σ → Fin (g + 1), ZeroFreePolydisc (U 1 g) (X (.inl (.inl (i, m))) * ∏ s, X (.inr s) ^ (m s : ℕ) :
        MvPolynomial (((σ → Fin (g + 1)) × (σ → Fin (g + 1)) ⊕ κ) ⊕ σ) base_field) := fun m => by
      obtain ⟨u, y, d⟩ := term (k := base_field) (Sum.inl (Sum.inl (i, m)) : ((σ → Fin (g + 1)) × (σ → Fin (g + 1)) ⊕ κ) ⊕ σ) Sum.inr m
      rw [y]
      exact zero_free_polydisc_monomial_1 (by omega) (normalized_weight_one (by omega)) (by omega)
    have := s _ (((cont_diff_and_polynomial_of_linear_generators base_field _ (σ → Fin (g + 1)) (U 1 g) (le_self_add.trans cc)).2.1 _ t).1.mono (period_block_projection (b := 1) le_rfl))
    simp only [map_sum, map_mul, map_prod, map_pow, aeval_X, Sum.elim_inl, Sum.elim_inr] at this
    exact this.1 (r.1 i)
  have w := (((h_arg_4023 L κ ((σ → Fin (g + 1)) × (σ → Fin (g + 1))) (U 9 (U 2 g)) (by rw [Fintype.card_prod]; omega) cl).1 _
    (fun im => algebraMap base_field L (e im.1 im.2)) un transfer_definable_iff_from_distinguished_model).2 _ (Set.mem_insert _ _)).1
  have : (eval_eq_zero_of_mapped_theta_vanishing base_field a).IsPrime := RingHom.ker_isPrime _
  obtain ⟨T, t1, t2⟩ := exists_prime_le_of_derivative_det_not_mem (eval_eq_zero_of_mapped_theta_vanishing base_field a) f (by exact fun x => exists_congr fun z => and_congr_left' (he z)) w fun _ u => u.2
  exact (bounded_ideal_complexity.reindex_bounded_family ((Ideal.ext fun P => show aeval (a ∘ f) P = 0 ↔ aeval a (rename f P) = 0 by rw [aeval_rename]).trans t1) t2).mono
    (period_block_projection (b := 11) (period_block_projection (b := 2) le_rfl))
end PolynomialFieldExtensions_1
open PolynomialFieldExtensions_1
theorem polynomial_bound_of_field_valuation (cmp : general_type_finite_sup_condition) (h_arg_4023 : valuation_tuple_number_field_condition_1) (finite_closure_of_mul_sub_mul : automorphic_norm_condition) (exi_138 : eventual_linear_change_height_criterion) (cont_diff_and_polynomial_of_linear_generators : field_valuation_hypothesis) : number_field_place_condition_2 := fun K σ κ _ _ _ _ g c => by
  have cs : card σ ≤ g := le_self_add.trans c
  refine ⟨prime_degree_bounds_map_cast_int_matrix cmp finite_closure_of_mul_sub_mul exi_138 cont_diff_and_polynomial_of_linear_generators c, fun I h p m => ?_, fun p hp => ⟨?_, ?_⟩, proj_comp_smul_add h_arg_4023 finite_closure_of_mul_sub_mul exi_138 cont_diff_and_polynomial_of_linear_generators c, fun a t h u =>
    ⟨by rw [Fintype.card_option]; omega, ideal_degree_condition.reindex_bounded_family (s := rename some '' {P ∈ eval_eq_zero_of_mapped_theta_vanishing base_field a | ZeroFreePolydisc g P})
      ((opt u).trans ((congrArg (Ideal.map (rename some)) h.2).trans (Ideal.map_span _ _)))
      (Set.forall_mem_image.2 fun P v => (v.2.mono g.le_succ).exists_polynomial_lift_with_support g.succ_pos (Option.some_injective σ))⟩⟩
  · obtain ⟨L, _, _, _, _, _, -, adjoin_image_eq_top_of_base_change⟩ := exi_138 base_field K
    obtain ⟨z, rfl⟩ := (adjoin_image_eq_top_of_base_change σ).1 p m.1.1
    exact (exists_local_analytic_factorization cmp cs (adjoin_image_eq_top_of_base_change σ).1 h.transfer_definable_iff_from_distinguished_model m.1.2 fun z' u l => m.2 ⟨RingHom.ker_isPrime _, u⟩ l).mono (root_submonoid_le (by omega) le_rfl)
  · obtain ⟨P, a, b, d⟩ := all cont_diff_and_polynomial_of_linear_generators cs p.primeCompl
    exact ⟨P, a, b, fun Q n => d Q n fun e => n (e ▸ p.zero_mem)⟩
  · obtain ⟨P, a, b, d⟩ := all cont_diff_and_polynomial_of_linear_generators cs
      { carrier := {P | P ∉ p ∧ ∃ e, P.IsHomogeneous e}
        mul_mem' := fun ⟨a, _, b⟩ ⟨c, _, d⟩ => ⟨hp.mul_notMem a c, _, b.mul d⟩
        one_mem' := ⟨(Ideal.ne_top_iff_one p).1 hp.ne_top, 0, isHomogeneous_one _ _⟩ }
    exact ⟨P, a.1, b, a.2, fun Q n u v => d Q ⟨n, v⟩ (fun e => n (e ▸ p.zero_mem)) u⟩
end IntegralPolynomialRelations_3.K
