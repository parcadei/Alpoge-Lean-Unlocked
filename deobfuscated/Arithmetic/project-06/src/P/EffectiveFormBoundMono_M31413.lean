module
public import P.Sized_M66245
public import P.EvalNestedClearDenominators_M37211
public import P.CoefficientHeightMonomialLe_M81379
public import P.TotalDegreePderivLeOfLeSucc_M26718

@[expose] public section

noncomputable section
namespace w_arith.V.EffectiveForm_1.Field
open MvPolynomial Module w_arith.V.ParametricPolynomialPresentation
open w_arith.exists_symplectic_action_with_shift.Core (ProjectiveImageCriterion)
open w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1 (coefficient_height coefficient_height_mul_le coefficient_height_prod_le coefficient_height_sum_le_2 coefficient_height_monomial_le coefficient_height_one)
open Fintype (card)

namespace local_bound_transfer

theorem le_prime_power_window_of_le_four_mul_add_four {G : ℕ → ℕ} (hG : Num_100 G) {a b : ℕ} (h : a ≤ 4 * b + 4) : a ≤ G b := by
  have h2 : (b + 2) ^ 2 ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have := hG.2 b
  nlinarith

theorem mul_le_prime_power_window_1 {G : ℕ → ℕ} (hG : Num_100 G) {a c b : ℕ} (ha : a ≤ b) (hc : c ≤ b) : a * c ≤ G b := by
  have h2 : (b + 2) ^ 2 ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have := hG.2 b
  nlinarith [Nat.mul_le_mul ha hc]

theorem maj_100 {G : ℕ → ℕ} (hG : Num_100 G) {i j : ℕ} (h : i ≤ j) (b : ℕ) : G^[i] b ≤ G^[j] b := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  rw [add_comm, Function.iterate_add_apply]
  induction d with
  | zero => exact le_rfl
  | succ d ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (le_prime_power_window_of_le_four_mul_add_four hG (by omega))

theorem le_iterate_succ_of_pow_bound {G : ℕ → ℕ} (hG : Num_100 G) {a k b : ℕ} (h : a ≤ 4 * G^[k] b + 4) : a ≤ G^[k + 1] b := by
  rw [Function.iterate_succ_apply']
  exact le_prime_power_window_of_le_four_mul_add_four hG h

theorem mul_le_next_iterate_1 {G : ℕ → ℕ} (hG : Num_100 G) {a c k b : ℕ} (ha : a ≤ G^[k] b) (hc : c ≤ G^[k] b) :
    a * c ≤ G^[k + 1] b := by
  rw [Function.iterate_succ_apply']
  exact mul_le_prime_power_window_1 hG ha hc

theorem effective_form_bound_mono {σ : Type} {a b : ℕ} {P : MvPolynomial σ ℤ} (h : a ≤ b) (hP : Bounded_1 a P) : Bounded_1 b P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

theorem alg_111 {τ K : Type} [CommRing K] {y : τ → K} {a b : ℕ} {x : K} (h : a ≤ b)
    (hx : Alg_102 a y x) : Alg_102 b y x := by
  obtain ⟨H, h0, hb, he⟩ := hx
  exact ⟨H, h0, effective_form_bound_mono h hb, he⟩

theorem bounded_of_variable_or_constant {σ : Type} (k : ℕ) : Bounded_1 k (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  show coefficient_height (1 : MvPolynomial σ ℤ) ≤ 2 ^ k
  rw [coefficient_height_one]
  exact Nat.one_le_two_pow

theorem bounded_zero_1 {σ : Type} (k : ℕ) : Bounded_1 k (0 : MvPolynomial σ ℤ) := ⟨by simp, by simp⟩

theorem mv_polynomial_mul_bounded_add {σ : Type} {a b : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded_1 a P) (hQ : Bounded_1 b Q) :
    Bounded_1 (a + b) (P * Q) :=
  ⟨(totalDegree_mul P Q).trans (add_le_add hP.1 hQ.1),
    (coefficient_height_mul_le P Q).trans (by rw [pow_add]; exact Nat.mul_le_mul hP.2 hQ.2)⟩

theorem bounded_finset_prod {σ ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) {k : ℕ} (hf : ∀ i ∈ s, Bounded_1 k (f i)) :
    Bounded_1 (s.card * k) (∏ i ∈ s, f i) := by
  refine ⟨(totalDegree_finsetProd s f).trans ?_, (coefficient_height_prod_le s f).trans ?_⟩
  · simpa using Finset.sum_le_card_nsmul s _ k fun i hi => (hf i hi).1
  · refine (Finset.prod_le_pow_card s _ (2 ^ k) fun i hi => (hf i hi).2).trans (le_of_eq ?_)
    rw [← pow_mul, mul_comm]

theorem coefficient_height_pderiv_le {σ : Type} (i : σ) (P : MvPolynomial σ ℤ) : coefficient_height (pderiv i P) ≤ P.totalDegree * coefficient_height P := by
  classical
  conv_lhs => rw [P.as_sum, map_sum]
  refine (coefficient_height_sum_le_2 _ _).trans ?_
  rw [show coefficient_height P = ∑ m ∈ P.support, (P.coeff m).natAbs from rfl, Finset.mul_sum]
  refine Finset.sum_le_sum fun m hm => ?_
  rw [pderiv_monomial, coefficient_height_monomial_le, Int.natAbs_mul, Int.natAbs_natCast, mul_comm]
  exact Nat.mul_le_mul_right _ ((w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1.exponent_le_sum_1 m i).trans (le_totalDegree hm))

theorem bounded_pderiv_3 {σ : Type} {k : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded_1 k P) (i : σ) :
    Bounded_1 (2 * k) (pderiv i P) := by
  refine ⟨(w_arith.exists_symplectic_action_with_shift.WittAuxiliaryPolynomial.polynomial_degree_condition_3.total_degree_pderiv_le_of_le_succ i P).trans (hP.1.trans (by omega)), ?_⟩
  refine (coefficient_height_pderiv_le i P).trans ?_
  rw [two_mul, pow_add]
  exact Nat.mul_le_mul (hP.1.trans (Nat.lt_two_pow_self).le) hP.2

theorem coefficient_height_rename_le {σ τ : Type} (f : σ → τ) (P : MvPolynomial σ ℤ) : coefficient_height (rename f P) ≤ coefficient_height P := by
  classical
  conv_lhs => rw [P.as_sum, map_sum]
  refine (coefficient_height_sum_le_2 _ _).trans (le_of_eq (Finset.sum_congr rfl fun m _ => ?_))
  rw [rename_monomial, coefficient_height_monomial_le]


theorem height_polynomial_bound_mono {σ : Type} {a b : ℕ} {p : Polynomial (MvPolynomial σ ℤ)} (h : a ≤ b) (hp : height_polynomial_bound a p) :
    height_polynomial_bound b p :=
  ⟨hp.1.trans h, fun k => effective_form_bound_mono h (hp.2 k)⟩

theorem eval_rename_option {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S) (Θ : S)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) {n : ℕ} (hn : a.natDegree < n) :
    eval_polynomial_mv_polynomial c x Θ a = aeval (fun o : Option (γ ⊕ ι) => o.elim Θ (Sum.elim c x))
      (∑ k ∈ Finset.range n, rename some (a.coeff k) * X none ^ k) := by
  rw [eval_polynomial_mv_polynomial, Polynomial.eval₂_eq_sum_range' _ hn, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, map_pow, aeval_X, aeval_rename, eval_nested_clear_denominators]
  rfl

theorem polynomial_as_option_sum {σ : Type} (a : Polynomial (MvPolynomial σ ℤ)) (n b : ℕ) (ha : ∀ k, Bounded_1 b (a.coeff k)) :
    Bounded_1 (b + 2 * n) (∑ k ∈ Finset.range n, rename some (a.coeff k) * X none ^ k : MvPolynomial (Option σ) ℤ) := by
  refine ⟨(totalDegree_finsetSum _ _).trans (Finset.sup_le fun k hk => ?_), (coefficient_height_sum_le_2 _ _).trans ?_⟩
  · refine (totalDegree_mul _ _).trans (add_le_add ((totalDegree_rename_le _ _).trans (ha k).1) ?_)
    rw [totalDegree_X_pow]
    have := Finset.mem_range.1 hk
    omega
  · calc ∑ k ∈ Finset.range n, coefficient_height (rename some (a.coeff k) * X none ^ k : MvPolynomial (Option σ) ℤ)
        ≤ ∑ _k ∈ Finset.range n, 2 ^ b := Finset.sum_le_sum fun k _ => (coefficient_height_mul_le _ _).trans (by
          rw [X_pow_eq_monomial, coefficient_height_monomial_le, Int.natAbs_one, mul_one]
          exact (coefficient_height_rename_le _ _).trans (ha k).2)
      _ = n * 2 ^ b := by simp
      _ ≤ 2 ^ (b + 2 * n) := by
        rw [pow_add, mul_comm]
        exact Nat.mul_le_mul_left _ ((Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_right two_pos (by omega)))

theorem bounded_derivative_coeff {σ : Type} {b : ℕ} {W : Polynomial (MvPolynomial σ ℤ)} (hW : height_polynomial_bound b W)
    (k : ℕ) : Bounded_1 (2 * b) ((Polynomial.derivative W).coeff k) := by
  rw [Polynomial.coeff_derivative]
  by_cases h : W.coeff (k + 1) = 0
  · rw [h, zero_mul]
    exact bounded_zero_1 _
  have hk : k + 1 ≤ b := (Polynomial.le_natDegree_of_ne_zero h).trans hW.1
  have hC : ((k : MvPolynomial σ ℤ) + 1) = C ((k + 1 : ℕ) : ℤ) := by simp
  have hQ : Bounded_1 b ((k : MvPolynomial σ ℤ) + 1) := by
    rw [hC]
    refine ⟨by rw [totalDegree_C]; exact Nat.zero_le _, ?_⟩
    show coefficient_height (C ((k + 1 : ℕ) : ℤ) : MvPolynomial σ ℤ) ≤ 2 ^ b
    rw [C_apply, coefficient_height_monomial_le, Int.natAbs_natCast]
    exact hk.trans Nat.lt_two_pow_self.le
  rw [two_mul]
  exact mv_polynomial_mul_bounded_add (hW.2 (k + 1)) hQ

theorem sized_mono {g g' : ℕ} {X : FieldWithFinitelyGeneratedSubfield} {τ γ ι : Type} [Fintype τ] [Fintype γ] [Fintype ι] {y : τ → X.K}
    {c : γ → X.K} {w : ι → X.K} (h : g ≤ g') (hS : Sized_1 g X y c w) : Sized_1 g' X y c w :=
  ⟨hS.indep, hS.base, hS.top, hS.card_le.trans h, fun j => alg_111 h (hS.size.1 j),
    fun l => alg_111 h (hS.size.2.1 l), fun i => alg_111 h (hS.size.2.2 i)⟩

variable {G : ℕ → ℕ}

theorem alg_of_size_aeval (exists_bihomogeneous_coordinates : Pol_100.EquivariantRadialContraction G) (E : FinitelyIndexedField) {ι : Type} (w : ι → E.K) {k : ℕ}
    (hw : ∀ l, Alg_102 k E.y (w l)) {P : MvPolynomial ι ℤ} (hP : Bounded_1 k P) : Alg_102 (G k) E.y (aeval w P) :=
  (exists_bihomogeneous_coordinates.2.1 E k ι).1 w _ hw ⟨P, 1, hP, bounded_of_variable_or_constant k, by simp, by simp⟩

theorem independent_coordinate_family_bound (hG : Num_100 G) (exists_bihomogeneous_coordinates : Pol_100.EquivariantRadialContraction G) (deriv : number_field_bound_condition_5 G) {g : ℕ} {X : FieldWithFinitelyGeneratedSubfield} {τ γ ι : Type}
    [Fintype τ] [Fintype γ] [Fintype ι] {y : τ → X.K} {c : γ → X.K} {w : ι → X.K} (hS : Sized_1 g X y c w)
    (hs : 0 < X.s) (u : Fin X.s → X.K) (hu : ∀ i, Alg_102 g y (u i)) :
    Alg_102 (G^[4] g) y (der_108 X.D u) := by
  let E : FinitelyIndexedField := { K := X.K, τ := τ, y := y, indep := hS.indep }
  have hg : g ≤ G g := le_prime_power_window_of_le_four_mul_add_four hG (by omega)
  have adj_101 : Alg_102 g y (X.T ⟨0, hs⟩) := hS.size.2.2 _
  have hconst : ∀ m : ℤ, m.natAbs ≤ 2 ^ g → Alg_102 (G g) y (m : X.K) := fun m hm =>
    (exists_bihomogeneous_coordinates.1 E g _ _ adj_101 adj_101).2.2.2.2.2 m hm
  have h0 : Alg_102 (G g) y (0 : X.K) := by simpa using hconst 0 (by simp)
  have h1 : Alg_102 (G g) y (1 : X.K) := by simpa using hconst 1 (by simpa using Nat.one_le_two_pow)
  have hD : ∀ a x, Alg_102 (G g) y x → Alg_102 (G (G g)) y (X.D a x) := fun a x hx =>
    deriv (G g) X τ γ ι y c w (X.D a) (sized_mono hg hS)
      (fun j => by
        rw [X.vertical a (c j) (by rw [hS.base]; exact IntermediateField.subset_adjoin ℚ _ ⟨j, rfl⟩)]
        exact h0)
      (fun i => by
        rw [X.dual a i]
        split_ifs
        · exact h1
        · exact h0) x hx
  have hgg : G g ≤ G (G g) := le_prime_power_window_of_le_four_mul_add_four hG (by omega)
  have hentry : ∀ a i, Alg_102 (G (G (G g))) y (X.D a (u i) / u i) := fun a i => by
    rw [div_eq_mul_inv]
    exact (exists_bihomogeneous_coordinates.1 E _ _ _ (hD a _ (alg_111 hg (hu i)))
      (alg_111 hgg (exists_bihomogeneous_coordinates.1 E _ _ _ (hu i) (hu i)).2.2.2.1)).2.1
  have hcard : Fintype.card (Fin X.s) ≤ G (G (G g)) := by
    have := hS.card_le
    have h3 : G (G g) ≤ G (G (G g)) := le_prime_power_window_of_le_four_mul_add_four hG (by omega)
    simp only [Fintype.card_fin]
    omega
  exact (exists_bihomogeneous_coordinates.2.1 E _ (Fin X.s)).2 _ hcard fun a i => hentry a i

end local_bound_transfer

open local_bound_transfer in
theorem transfer_local_bound : local_bound_transfer := by
  intro free cover identities tree G G' hL exists_bihomogeneous_coordinates deriv generator exchange g X τ γ ι _ _ _ y c w hS hs B _ ξ hB h_loc_24765 hξ
  classical
  have hG := hL.1
  let E : FinitelyIndexedField := { K := X.K, τ := τ, y := y, indep := hS.indep }
  have lv : ∀ i j, i ≤ j → G^[i] g ≤ G^[j] g := fun i j h => maj_100 hG h g
  have up : ∀ {i j : ℕ} {x : X.K}, i ≤ j → Alg_102 (G^[i] g) y x → Alg_102 (G^[j] g) y x :=
    fun h hx => alg_111 (lv _ _ h) hx
  have exists_alg_hom_of_relations : ∀ {j : ℕ} {x : X.K}, Alg_102 g y x → Alg_102 (G^[j] g) y x :=
    fun hx => alg_111 (lv 0 _ (Nat.zero_le _)) hx
  have hsg : X.s ≤ g := by have := hS.card_le; omega
  have h_le_1456 : card γ ≤ g := by have := hS.card_le; omega
  obtain ⟨B', _, η, root, par, rk, pos, hcard, h_loc_576, scaled_root_bound, hT, hη, hrk, exists_square_parameter_configuration, h_loc_13877⟩ := tree X hs B ξ hξ
  have h_loc_22427 : ∀ β i, Alg_102 g y (η β i) := fun β i => by
    rcases h_loc_576 β i with h | ⟨β', i', h⟩
    · rw [h]
      exact hS.size.2.2 i
    · rw [h]
      exact h_loc_24765 β' i'
  have adj_101 : Alg_102 g y (X.T ⟨0, hs⟩) := hS.size.2.2 _
  have bounded_field_representation_one : Alg_102 (G^[1] g) y (1 : X.K) := by
    simpa using (exists_bihomogeneous_coordinates.1 E g _ _ adj_101 adj_101).2.2.2.2.2 1 (by simpa using Nat.one_le_two_pow)
  obtain ⟨ϑ, W, h_loc_3558, h_le_6269, h_loc_23711, hW, hW', stable_subspace_of_commuting_span, hgen⟩ := generator g X τ γ ι y c w hS
  have hex : ∀ β, ∃ (P : MvPolynomial (γ ⊕ Option (Fin X.s)) ℤ) (n m : X.K), Bounded_1 (G g) P ∧ n ≠ 0 ∧ m ≠ 0 ∧
      Alg_102 (G^[3] g) y n ∧ Alg_102 (G^[3] g) y m ∧ (β ≠ root →
      eval_nested_mv_polynomial c (fun o : Option (Fin X.s) => o.elim (η (par β) (pos β)) (η β)) P = 0 ∧
      eval_nested_mv_polynomial c (fun o : Option (Fin X.s) => o.elim (η (par β) (pos β)) (η β)) (pderiv (.inr none) P) = n ∧
      eval_nested_mv_polynomial c (fun o : Option (Fin X.s) => o.elim (η (par β) (pos β)) (η β)) (pderiv (.inr (some (pos β))) P) = m ∧
      der_108 X.D (η (par β)) * η (par β) (pos β) * n = -(der_108 X.D (η β) * η β (pos β) * m)) := by
    intro β
    by_cases h : β = root
    · exact ⟨0, 1, 1, bounded_zero_1 _, one_ne_zero, one_ne_zero, up (by norm_num) bounded_field_representation_one, up (by norm_num) bounded_field_representation_one,
        fun h' => absurd h h'⟩
    · obtain ⟨P, hPb, h0, h1, h2, h3⟩ := exchange g X τ γ ι y c w hS (η β) (η (par β)) (pos β)
        (fun i => ⟨h_loc_22427 β i, h_loc_22427 (par β) i⟩) (hη β).1 (hη (par β)).1 (exists_square_parameter_configuration β h).2
      have com_102 : ∀ Q : MvPolynomial (γ ⊕ Option (Fin X.s)) ℤ, Bounded_1 (G^[2] g) Q → Alg_102 (G^[3] g) y
          (eval_nested_mv_polynomial c (fun o : Option (Fin X.s) => o.elim (η (par β) (pos β)) (η β)) Q) := fun Q hQ => by
        rw [eval_nested_clear_denominators]
        refine alg_of_size_aeval exists_bihomogeneous_coordinates E _ (fun l => ?_) hQ
        rcases l with j | (_ | i)
        · exact exists_alg_hom_of_relations (j := 2) (hS.size.1 j)
        · exact exists_alg_hom_of_relations (j := 2) (h_loc_22427 _ _)
        · exact exists_alg_hom_of_relations (j := 2) (h_loc_22427 _ _)
      have hd : ∀ i, Bounded_1 (G^[2] g) (pderiv i P) := fun i =>
        effective_form_bound_mono (le_iterate_succ_of_pow_bound hG (k := 1) (b := g) (by simp only [Function.iterate_one]; omega))
          (bounded_pderiv_3 hPb i)
      exact ⟨P, _, _, hPb, h1, h2, com_102 _ (hd _), com_102 _ (hd _), fun _ => ⟨h0, rfl, rfl, h3⟩⟩
  choose P du h_loc_1751 hPb h_ne_zero_629 h_arg_8359 h_arg_11258 h_arg_12503 hP using hex
  have hlj : ∀ β, Alg_102 (G^[4] g) y (der_108 X.D (η β)) := fun β =>
    independent_coordinate_family_bound hG exists_bihomogeneous_coordinates deriv hS hs (η β) (h_loc_22427 β)
  have h_loc_18122 : Alg_102 (G^[2] g) y ϑ := up (i := 1) (by norm_num) h_loc_3558
  obtain ⟨a₀, h_loc_13222, ha₀, ha₀', hsub, h_arg_8273, h_arg_7789⟩ : ∃ a₀ h_loc_13222 : X.K, a₀ ≠ 0 ∧ h_loc_13222 ≠ 0 ∧ a₀ - h_loc_13222 = ϑ ∧
      Alg_102 (G^[3] g) y a₀ ∧ Alg_102 (G^[3] g) y h_loc_13222 := by
    by_cases h : ϑ = 0
    · exact ⟨1, 1, one_ne_zero, one_ne_zero, by rw [h, sub_self], up (by norm_num) bounded_field_representation_one, up (by norm_num) bounded_field_representation_one⟩
    · refine ⟨ϑ + ϑ, ϑ, by rw [← two_mul]; exact mul_ne_zero two_ne_zero h, h, by ring,
        (exists_bihomogeneous_coordinates.1 E _ _ _ h_loc_18122 h_loc_18122).1, up (by norm_num) h_loc_18122⟩
  have h_subset_16 : Alg_102 (G^[3] g) y (eval_polynomial_mv_polynomial c X.T ϑ (Polynomial.derivative W)) := by
    have hn : (Polynomial.derivative W).natDegree < W.natDegree + 1 :=
      (Polynomial.natDegree_derivative_le W).trans_lt (by omega)
    rw [eval_rename_option c X.T ϑ _ hn]
    refine alg_of_size_aeval exists_bihomogeneous_coordinates E _ (fun o => ?_)
      (effective_form_bound_mono ?_ (polynomial_as_option_sum _ _ _ (bounded_derivative_coeff h_le_6269)))
    · rcases o with _ | j | i
      · exact h_loc_18122
      · exact exists_alg_hom_of_relations (j := 2) (hS.size.1 j)
      · exact exists_alg_hom_of_relations (j := 2) (hS.size.2.2 i)
    · have := h_le_6269.1
      exact le_iterate_succ_of_pow_bound hG (k := 1) (b := g) (by simp only [Function.iterate_one]; omega)
  let adjoin_complex_parameters : Finset X.K := (Finset.univ.image fun p : B' × Fin X.s => η p.1 p.2) ∪
    Finset.univ.image (fun β => der_108 X.D (η β)) ∪ Finset.univ.image du ∪ Finset.univ.image h_loc_1751 ∪
      {eval_polynomial_mv_polynomial c X.T ϑ (Polynomial.derivative W), a₀, h_loc_13222}
  have h_mem_2178 : ∀ x ∈ adjoin_complex_parameters, x ≠ 0 ∧ Alg_102 (G^[4] g) y x := by
    intro x hx
    simp only [adjoin_complex_parameters, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton] at hx
    rcases hx with (((⟨p, rfl⟩ | ⟨β, rfl⟩) | ⟨β, rfl⟩) | ⟨β, rfl⟩) | rfl | rfl | rfl
    · exact ⟨(hη p.1).2.1 p.2, exists_alg_hom_of_relations (h_loc_22427 _ _)⟩
    · exact ⟨(hη β).1, hlj β⟩
    · exact ⟨h_ne_zero_629 β, up (by norm_num) (h_arg_11258 β)⟩
    · exact ⟨h_arg_8359 β, up (by norm_num) (h_arg_12503 β)⟩
    · exact ⟨hW', up (by norm_num) h_subset_16⟩
    · exact ⟨ha₀, up (by norm_num) h_arg_8273⟩
    · exact ⟨ha₀', up (by norm_num) h_arg_7789⟩
  let F₀ : Finset X.K := adjoin_complex_parameters ∪ adjoin_complex_parameters.image (·⁻¹)
  have hF₀ : ∀ x ∈ F₀, x ≠ 0 ∧ x⁻¹ ∈ F₀ ∧ Alg_102 (G^[5] g) y x := by
    intro x hx
    rcases Finset.mem_union.1 hx with h | h
    · exact ⟨(h_mem_2178 x h).1, Finset.mem_union_right _ (Finset.mem_image_of_mem _ h), up (by norm_num) (h_mem_2178 x h).2⟩
    · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 h
      refine ⟨inv_ne_zero (h_mem_2178 z hz).1, by rw [inv_inv]; exact Finset.mem_union_left _ hz, ?_⟩
      exact (exists_bihomogeneous_coordinates.1 E _ _ _ (h_mem_2178 z hz).2 (h_mem_2178 z hz).2).2.2.2.1
  have h_mem_133 : ∀ x ∈ adjoin_complex_parameters, x ∈ F₀ := fun x h => Finset.mem_union_left _ h
  have h_mem_1360 : ∀ β i, η β i ∈ F₀ := fun β i => h_mem_133 _ (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ (β, i)))))))
  have h_mem_2064 : ∀ β, (der_108 X.D (η β))⁻¹ ∈ F₀ := fun β => (hF₀ _ (h_mem_133 _ (Finset.mem_union_left _
    (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem _ (Finset.mem_univ β)))))))).2.1
  have h_mem_594 : ∀ β, (du β)⁻¹ ∈ F₀ := fun β => (hF₀ _ (h_mem_133 _ (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ β))))))).2.1
  have h_mem_1002 : ∀ β, (h_loc_1751 β)⁻¹ ∈ F₀ := fun β => (hF₀ _ (h_mem_133 _ (Finset.mem_union_left _
    (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ β)))))).2.1
  have h_mem_127 : (eval_polynomial_mv_polynomial c X.T ϑ (Polynomial.derivative W))⁻¹ ∈ F₀ :=
    (hF₀ _ (h_mem_133 _ (Finset.mem_union_right _ (Finset.mem_insert_self _ _)))).2.1
  have h_mem_1826 : a₀ ∈ F₀ :=
    h_mem_133 _ (Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
  have h_mem_658 : h_loc_13222 ∈ F₀ := h_mem_133 _ (Finset.mem_union_right _
    (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))
  have h_le_3040 : card B' ≤ G^[3] g := by
    have h1 : X.s + 1 ≤ G^[1] g := le_iterate_succ_of_pow_bound hG (k := 0) (b := g) (by simp only [Function.iterate_zero_apply]; omega)
    have h2 : card B ≤ G^[1] g := le_iterate_succ_of_pow_bound hG (k := 0) (b := g) (by simp only [Function.iterate_zero_apply]; omega)
    have h3 : (X.s + 1) * card B ≤ G^[2] g := mul_le_next_iterate_1 hG h1 h2
    exact hcard.trans (le_iterate_succ_of_pow_bound hG (k := 2) (b := g) (by omega))
  have h_le_1629 : adjoin_complex_parameters.card ≤ G^[5] g := by
    have h_le_7763 : X.s ≤ G^[3] g := hsg.trans (lv 0 3 (by norm_num))
    have h4 : card B' * X.s ≤ G^[4] g := mul_le_next_iterate_1 hG h_le_3040 h_le_7763
    have neg_three_quarters_lt_im := lv 3 4 (by norm_num)
    have hc : adjoin_complex_parameters.card ≤ card B' * X.s + card B' + card B' + card B' + 3 := by
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ (Finset.card_le_three))
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ (Finset.card_image_le.trans (by simp)))
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ (Finset.card_image_le.trans (by simp)))
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ (Finset.card_image_le.trans (by simp)))
      exact Finset.card_image_le.trans (by simp)
    exact hc.trans (le_iterate_succ_of_pow_bound hG (k := 4) (b := g) (by omega))
  have h_le_2560 : F₀.card ≤ G^[6] g := by
    have : F₀.card ≤ adjoin_complex_parameters.card + adjoin_complex_parameters.card := (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _)
    exact this.trans (le_iterate_succ_of_pow_bound hG (k := 5) (b := g) (by omega))
  have hrep : ∀ f : {x // x ∈ F₀}, ∃ (q : MvPolynomial (γ ⊕ Fin X.s) ℤ)
      (a : Polynomial (MvPolynomial (γ ⊕ Fin X.s) ℤ)), Bounded_1 (G^[6] g) q ∧ height_polynomial_bound (G^[6] g) a ∧
        eval_nested_mv_polynomial c X.T q ≠ 0 ∧ eval_nested_mv_polynomial c X.T q * f.1 = eval_polynomial_mv_polynomial c X.T ϑ a :=
    fun f => hgen (G^[5] g) (lv 0 5 (by norm_num)) f.1 (hF₀ f.1 f.2).2.2
  choose q num hqb h_arg_1766 hq hnum using hrep
  have h_loc_18431 : ∀ p r, eval_polynomial_mv_polynomial c X.T ϑ (p * Polynomial.C r) = eval_polynomial_mv_polynomial c X.T ϑ p * eval_nested_mv_polynomial c X.T r := fun p r => by
    simp only [eval_polynomial_mv_polynomial, Polynomial.eval₂_mul, Polynomial.eval₂_C]
  have h_loc_18399 : F₀.card * G^[6] g ≤ G^[7] g := mul_le_next_iterate_1 hG h_le_2560 le_rfl
  obtain ⟨dl, h_loc_13138, h_loc_12342, h_loc_1630⟩ : ∃ dl : MvPolynomial (γ ⊕ Fin X.s) ℤ, Bounded_1 (G^[7] g) dl ∧
      eval_nested_mv_polynomial c X.T dl ≠ 0 ∧ ∀ f : {x // x ∈ F₀}, ∃ p, height_polynomial_bound (G^[8] g) p ∧
        eval_nested_mv_polynomial c X.T dl * f.1 = eval_polynomial_mv_polynomial c X.T ϑ p := by
    refine ⟨∏ f' : {x // x ∈ F₀}, q f', ?_, ?_,
      fun f => ⟨num f * Polynomial.C (∏ f' ∈ Finset.univ.erase f, q f'), ?_, ?_⟩⟩
    · refine effective_form_bound_mono ?_ (bounded_finset_prod Finset.univ q fun i _ => hqb i)
      simpa using h_loc_18399
    · rw [map_prod]
      exact Finset.prod_ne_zero_iff.2 fun f' _ => hq f'
    · have he : (Finset.univ.erase f).card * G^[6] g ≤ G^[7] g :=
        (Nat.mul_le_mul_right _ (Finset.card_erase_le.trans (by simp))).trans h_loc_18399
      have h_le_6345 := lv 6 7 (by norm_num)
      have h_loc_9582 : G^[6] g + (Finset.univ.erase f).card * G^[6] g ≤ G^[8] g :=
        le_iterate_succ_of_pow_bound hG (k := 7) (b := g) (by omega)
      refine ⟨(Polynomial.natDegree_mul_C_le _ _).trans ((h_arg_1766 f).1.trans (h_le_6345.trans (lv 7 8 (by norm_num)))),
        fun k => ?_⟩
      rw [Polynomial.coeff_mul_C]
      exact effective_form_bound_mono h_loc_9582 (mv_polynomial_mul_bounded_add ((h_arg_1766 f).2 k) (bounded_finset_prod _ _ fun i _ => hqb i))
    · rw [map_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ f), h_loc_18431, ← hnum, map_prod]
      ring
  have hcases : ∀ x ∈ F₀ ∪ {eval_nested_mv_polynomial c X.T dl, (eval_nested_mv_polynomial c X.T dl)⁻¹},
      x ∈ F₀ ∨ x = eval_nested_mv_polynomial c X.T dl ∨ x = (eval_nested_mv_polynomial c X.T dl)⁻¹ := fun x hx =>
    (Finset.mem_union.1 hx).imp_right fun h => (Finset.mem_insert.1 h).imp_right Finset.mem_singleton.1
  obtain ⟨F, h_mem_1492, h_arg_3715, h_mem_278, hF0, h_cont_68, hFc⟩ : ∃ F : Finset X.K, (∀ x ∈ F₀, x ∈ F) ∧
      (eval_nested_mv_polynomial c X.T dl)⁻¹ ∈ F ∧ (∀ x ∈ F, x ∈ F₀ ∨ x = eval_nested_mv_polynomial c X.T dl ∨ x = (eval_nested_mv_polynomial c X.T dl)⁻¹) ∧
      (∀ x ∈ F, x ≠ 0) ∧ (∀ x ∈ F, x⁻¹ ∈ F) ∧ F.card ≤ F₀.card + 2 := by
    refine ⟨F₀ ∪ {eval_nested_mv_polynomial c X.T dl, (eval_nested_mv_polynomial c X.T dl)⁻¹}, fun x hx => Finset.mem_union_left _ hx,
      Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)), hcases, ?_, ?_,
      (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_le_two _)⟩
    · intro x hx
      rcases hcases x hx with h | rfl | rfl
      · exact (hF₀ x h).1
      · exact h_loc_12342
      · exact inv_ne_zero h_loc_12342
    · intro x hx
      rcases hcases x hx with h | rfl | rfl
      · exact Finset.mem_union_left _ (hF₀ x h).2.1
      · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      · rw [inv_inv]
        exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)
  have h_loc_20323 := lv 7 8 (by norm_num)
  have h_le_2620 : ∀ f : {x // x ∈ F}, ∃ p, height_polynomial_bound (G^[8] g) p ∧ eval_nested_mv_polynomial c X.T dl * f.1 = eval_polynomial_mv_polynomial c X.T ϑ p := by
    intro f
    rcases h_mem_278 f.1 f.2 with h | h | h
    · exact h_loc_1630 ⟨f.1, h⟩
    · refine ⟨Polynomial.C (dl * dl), ⟨by rw [Polynomial.natDegree_C]; exact Nat.zero_le _, fun k => ?_⟩, ?_⟩
      · rw [Polynomial.coeff_C]
        split_ifs
        · exact effective_form_bound_mono (le_iterate_succ_of_pow_bound hG (k := 7) (b := g) (by omega)) (mv_polynomial_mul_bounded_add h_loc_13138 h_loc_13138)
        · exact bounded_zero_1 _
      · rw [h]
        show _ = Polynomial.eval₂ (eval_nested_mv_polynomial c X.T) ϑ (Polynomial.C (dl * dl))
        rw [Polynomial.eval₂_C, map_mul]
    · refine ⟨1, ⟨by simp, fun k => ?_⟩, ?_⟩
      · rw [Polynomial.coeff_one]
        split_ifs
        · exact bounded_of_variable_or_constant _
        · exact bounded_zero_1 _
      · rw [h, mul_inv_cancel₀ h_loc_12342]
        simp only [eval_polynomial_mv_polynomial, Polynomial.eval₂_one]
  choose el h_arg_7125 h_le_2620 using h_le_2620
  have h_loc_10329 : Alg_102 (G^[8] g) y (eval_nested_mv_polynomial c X.T dl) := by
    rw [eval_nested_clear_denominators]
    refine alg_of_size_aeval exists_bihomogeneous_coordinates E _ (fun l => ?_) h_loc_13138
    rcases l with j | i
    · exact exists_alg_hom_of_relations (j := 7) (hS.size.1 j)
    · exact exists_alg_hom_of_relations (j := 7) (hS.size.2.2 i)
  have h_loc_16426 : Alg_102 (G^[9] g) y (eval_nested_mv_polynomial c X.T dl)⁻¹ := (exists_bihomogeneous_coordinates.1 E _ _ _ h_loc_10329 h_loc_10329).2.2.2.1
  have h_loc_15676 : G^[9] g ≤ G' g := (lv 9 99 (by norm_num)).trans (hL.2 g)
  have hFs : ∀ x ∈ F, Alg_102 (G' g) y x := by
    intro x hx
    refine alg_111 h_loc_15676 ?_
    rcases h_mem_278 x hx with h | rfl | rfl
    · exact up (by norm_num) (hF₀ x h).2.2
    · exact up (by norm_num) h_loc_10329
    · exact h_loc_16426
  let 𝓜 : ProjectiveImageCriterion γ X.s {x // x ∈ F} B' :=
    { dl := dl
      W := W
      el := el
      mp := fun _ => Polynomial.X
      inv := fun f => ⟨f.1⁻¹, h_cont_68 f.1 f.2⟩
      fr := fun β i => ⟨η β i, h_mem_1492 _ (h_mem_1360 β i)⟩
      root := root
      par := par
      rk := rk
      pos := pos
      P := P
      u := fun β => ⟨(du β)⁻¹, h_mem_1492 _ (h_mem_594 β)⟩
      u' := fun β => ⟨(h_loc_1751 β)⁻¹, h_mem_1492 _ (h_mem_1002 β)⟩
      normalized_coordinate_ratio := fun β => ⟨(der_108 X.D (η β))⁻¹, h_mem_1492 _ (h_mem_2064 β)⟩
      monic := ⟨h_loc_23711, fun _ => Polynomial.monic_X⟩
      algebraic_of_affine_coordinates := fun β => (hη β).2.2
      adjoin_bound_of_root := hrk
      step := fun β h => ⟨(exists_square_parameter_configuration β h).1, fun i hi => Subtype.ext ((exists_square_parameter_configuration β h).2 i hi)⟩ }
  have hmb : projective_coset_condition (G' g) 𝓜 := by
    have h_le_5742 := lv 1 8 (by norm_num)
    have h_loc_69 := lv 8 9 (by norm_num)
    refine ⟨?_, effective_form_bound_mono (h_loc_20323.trans (h_loc_69.trans h_loc_15676)) h_loc_13138,
      height_polynomial_bound_mono ((show G g ≤ G^[8] g from h_le_5742).trans (h_loc_69.trans h_loc_15676)) h_le_6269,
      fun f => height_polynomial_bound_mono (h_loc_69.trans h_loc_15676) (h_arg_7125 f),
      fun β => effective_form_bound_mono ((show G g ≤ G^[8] g from h_le_5742).trans (h_loc_69.trans h_loc_15676)) (hPb β)⟩
    have hΦ : Fintype.card {x // x ∈ F} = F.card := Fintype.card_coe F
    have h_loc_18121 := lv 0 6 (by norm_num)
    have h_loc_21707 := lv 3 6 (by norm_num)
    have h7 : X.s + card γ + F.card + card B' ≤ G^[7] g := le_iterate_succ_of_pow_bound hG (k := 6) (b := g) (by
      simp only [Function.iterate_zero_apply] at h_loc_18121
      omega)
    show X.s + card γ + Fintype.card {x // x ∈ F} + card B' ≤ G' g
    rw [hΦ]
    exact h7.trans ((lv 7 9 (by norm_num)).trans h_loc_15676)
  let e : {x // x ∈ F} := ⟨_, h_mem_1492 _ h_mem_127⟩
  have local_valuation_transfer_of_variable_family : SectionDivisibilityRelations 𝓜 e c X.T ϑ Subtype.val := by
    refine ⟨inv_mul_cancel₀ hW', fun f => mul_inv_cancel₀ (hF0 f.1 f.2), fun i => congrFun scaled_root_bound i, ?_, ?_⟩
    · show (der_108 X.D (η root))⁻¹ = ∏ i, X.T i
      rw [scaled_root_bound]
      exact inv_eq_of_mul_eq_one_right hT
    · intro β hβ
      obtain ⟨h0, h1, h2, h3⟩ := hP β hβ
      refine ⟨h0, ?_, ?_, inv_mul_eq_neg_inv_mul (hη β).1 (hη (par β)).1 (h_ne_zero_629 β) (h_arg_8359 β) h3⟩
      · show (du β)⁻¹ * eval_nested_mv_polynomial c (fun o : Option (Fin X.s) => o.elim (η (par β) (pos β)) (η β))
          (pderiv (.inr none) (P β)) = 1
        rw [h1]
        exact inv_mul_cancel₀ (h_ne_zero_629 β)
      · show (h_loc_1751 β)⁻¹ * eval_nested_mv_polynomial c (fun o : Option (Fin X.s) => o.elim (η (par β) (pos β)) (η β))
          (pderiv (.inr (some (pos β))) (P β)) = 1
        rw [h2]
        exact inv_mul_cancel₀ (h_arg_8359 β)
  have h_mem_738 : ∀ j, c j ∈ X.κ := fun j => by
    rw [hS.base]
    exact IntermediateField.subset_adjoin ℚ _ ⟨j, rfl⟩
  have hspec : ∀ (S : Type) [CommRing S] (c' : γ → S) (T' : Fin X.s → S) (Θ : S) (v' : {x // x ∈ F} → S),
      graded_configuration_bound (witt_constraint_polynomials c) c' → IsUnit (eval_nested_mv_polynomial c' T' 𝓜.dl) → eval_polynomial_mv_polynomial c' T' Θ 𝓜.W = 0 →
      (∀ f, eval_nested_mv_polynomial c' T' 𝓜.dl * v' f = eval_polynomial_mv_polynomial c' T' Θ (𝓜.el f)) →
      graded_configuration_bound (witt_constraint_polynomials (combined_variable_assignment c X.T ϑ Subtype.val)) (combined_variable_assignment c' T' Θ v') :=
    fun S _ c' T' Θ v' hc' hunit hΘ hv' => cover X.K S γ (Fin X.s) {x // x ∈ F} 𝓜.dl W 𝓜.el c X.T ϑ Subtype.val c'
      T' Θ v' h_loc_23711 stable_subspace_of_commuting_span hW h_le_2620 (free X.K X.κ γ (Fin X.s) c X.T h_mem_738 X.basis.1 S c' T' hc') hunit hΘ hv'
  let uniform_bound_self_adjoint_integral_matrix : {x // x ∈ F} := ⟨a₀, h_mem_1492 _ h_mem_1826⟩
  let sa' : {x // x ∈ F} := ⟨h_loc_13222, h_mem_1492 _ h_mem_658⟩
  let exists_subst_hom_preserving_constant : {x // x ∈ F} := ⟨(eval_nested_mv_polynomial c X.T dl)⁻¹, h_arg_3715⟩
  refine ⟨{x // x ∈ F}, B', inferInstance, inferInstance, 𝓜, ϑ, Subtype.val, hmb,
    alg_111 ((lv 1 9 (by norm_num)).trans h_loc_15676) h_loc_3558, fun f => hFs f.1 f.2, ?_, ?_, h_loc_12342, hW, h_le_2620, ?_, ?_⟩
  · intro S _ c' T' Θ v' hc' hunit hΘ hv'
    have hS' := identities X.K S γ {x // x ∈ F} B' X.s 𝓜 e c X.T ϑ Subtype.val c' T' Θ v'
      (hspec S c' T' Θ v' hc' hunit hΘ hv') local_valuation_transfer_of_variable_family
    exact ⟨⟨⟨_, _, (mul_comm _ _).trans hS'.1, hS'.1⟩, rfl⟩, hS'.2⟩
  · refine ⟨uniform_bound_self_adjoint_integral_matrix, sa', exists_subst_hom_preserving_constant, e, ?_⟩
    intro S _ c' T' Θ v' hc' hunit hΘ hv'
    have h_exists_135 := hspec S c' T' Θ v' hc' hunit hΘ hv'
    have h1 := h_exists_135 (MvPolynomial.X (Sum.inr (some uniform_bound_self_adjoint_integral_matrix)) - MvPolynomial.X (Sum.inr (some sa')) -
      MvPolynomial.X (Sum.inr none)) (by
        simp only [witt_constraint_polynomials, RingHom.mem_ker, map_sub, aeval_X, combined_variable_assignment, Sum.elim_inr, Option.elim_some,
          Option.elim_none]
        exact sub_eq_zero.2 hsub)
    have h2 := h_exists_135 (MvPolynomial.X (Sum.inr (some exists_subst_hom_preserving_constant)) *
        rename (Sum.inl : γ ⊕ Fin X.s → (γ ⊕ Fin X.s) ⊕ Option {x // x ∈ F}) 𝓜.dl - 1) (by
      simp only [witt_constraint_polynomials, RingHom.mem_ker, map_sub, map_mul, map_one, aeval_X, aeval_rename, combined_variable_assignment,
        Sum.elim_inr, Sum.elim_comp_inl, Option.elim_some, ← eval_nested_clear_denominators]
      exact sub_eq_zero.2 (inv_mul_cancel₀ h_loc_12342))
    simp only [map_sub, map_mul, map_one, aeval_X, aeval_rename, combined_variable_assignment, Sum.elim_inr, Sum.elim_comp_inl,
      Option.elim_some, Option.elim_none, ← eval_nested_clear_denominators] at h1 h2
    exact ⟨sub_eq_zero.1 h1, sub_eq_zero.1 h2,
      (identities X.K S γ {x // x ∈ F} B' X.s 𝓜 e c X.T ϑ Subtype.val c' T' Θ v' h_exists_135 local_valuation_transfer_of_variable_family).1⟩
  · intro β'
    exact inv_mul_cancel₀ (hη β').1
  · intro β
    obtain ⟨β', π, h⟩ := h_loc_13877 β
    exact ⟨β', π, h⟩

end w_arith.V.EffectiveForm_1.Field
