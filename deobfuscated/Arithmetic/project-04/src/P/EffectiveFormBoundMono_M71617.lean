module
public import P.Sized_M66245
public import P.EvalNestedClearDenominators_M37211
public import P.CoefficientHeightMonomialLe_M81379

public section

noncomputable section
namespace w_arith.V.EffectiveForm_1.Field
open MvPolynomial w_arith.V.ParametricPolynomialPresentation
open w_arith.exists_symplectic_action_with_shift.Core (ProjectiveImageCriterion)
open w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1 (projective_point_field_condition coefficient_height polynomial_growth_principle_1 coefficient_height_sum_le_2 coefficient_height_prod_le coefficient_height_mul_le
  coefficient_height_monomial_le total_degree_monomial_le)
open Fintype (card)

private theorem add_two_sq_le_window {G : ℕ → ℕ} (hG : Num_100 G) (b : ℕ) : (b + 2) ^ 2 ≤ G b :=
  (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 b)

private theorem six_mul_le_add_two_sq (b : ℕ) : 6 * b ≤ (b + 2) ^ 2 := by
  rcases Nat.lt_or_ge b 2 with h | h <;> nlinarith

private theorem quadratic_bound_of_le_1 {a b s : ℕ} (ha : a ≤ b) (hs : s ≤ b) :
    a * s + 3 * a + 3 ≤ (b + 2) ^ 2 := by
  nlinarith

private theorem index_count_le_square {s n g : ℕ} (hs : s ≤ g) (hn : n ≤ g) :
    1 + (s + 1) * n ≤ (g + 2) ^ 2 := by
  nlinarith

private theorem add_mul_le_add_two_sq {a b : ℕ} (h : a ≤ b) : b + a * b ≤ (b + 2) ^ 2 := by
  nlinarith

private theorem exists_additive_lp_isometry {G G' : ℕ → ℕ} (h : Lift G G') (g : ℕ) :
    ∃ L : ℕ → ℕ, L 0 = g ∧ (∀ k, L (k + 1) = G (L k)) ∧ Monotone L ∧ L 10 ≤ G' g := by
  have local_valuation_transfer_of_variable_family : id ≤ G := fun b => by
    have := add_two_sq_le_window h.1 b
    simp only [id]
    nlinarith
  refine ⟨fun k => G^[k] g, rfl, fun k => Function.iterate_succ_apply' G k g,
    fun i j hij => Function.monotone_iterate_of_id_le local_valuation_transfer_of_variable_family hij g, ?_⟩
  exact (Function.monotone_iterate_of_id_le local_valuation_transfer_of_variable_family (by norm_num : 10 ≤ 99) g).trans (h.2 g)

private theorem effective_form_bound_mono {σ : Type} {a b : ℕ} {P : MvPolynomial σ ℤ} (h : Bounded_1 a P)
    (hab : a ≤ b) : Bounded_1 b P :=
  ⟨h.1.trans hab, h.2.trans (Nat.pow_le_pow_right two_pos hab)⟩

private theorem height_polynomial_bound_mono {σ : Type} {a b : ℕ} {q : Polynomial (MvPolynomial σ ℤ)}
    (h : height_polynomial_bound a q) (hab : a ≤ b) : height_polynomial_bound b q :=
  ⟨h.1.trans hab, fun k => effective_form_bound_mono (h.2 k) hab⟩

private theorem alg_111 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {a b : ℕ}
    (h : Alg_102 a y x) (hab : a ≤ b) : Alg_102 b y x :=
  let ⟨H, h0, hH, hx⟩ := h
  ⟨H, h0, effective_form_bound_mono hH hab, hx⟩

private theorem Sized_1.mono {g g' : ℕ} {X : FieldWithFinitelyGeneratedSubfield} {τ γ ι : Type} [Fintype τ] [Fintype γ]
    [Fintype ι] {y : τ → X.K} {c : γ → X.K} {w : ι → X.K} (h : Sized_1 g X y c w)
    (hg : g ≤ g') : Sized_1 g' X y c w :=
  ⟨h.indep, h.base, h.top, h.card_le.trans hg, fun j => alg_111 (h.size.1 j) hg,
    fun l => alg_111 (h.size.2.1 l) hg, fun i => alg_111 (h.size.2.2 i) hg⟩

private theorem bounded_zero_1 {σ : Type} (b : ℕ) : Bounded_1 b (0 : MvPolynomial σ ℤ) :=
  ⟨by simp, by simp⟩

private theorem bounded_int_const {σ : Type} {b : ℕ} {m : ℤ} (h : m.natAbs ≤ 2 ^ b) :
    Bounded_1 b (C m : MvPolynomial σ ℤ) := by
  change projective_point_field_condition 2 b _
  refine ⟨by rw [totalDegree_C]; exact Nat.zero_le _, ?_⟩
  rw [C_apply, coefficient_height_monomial_le]
  exact h

private theorem bounded_of_variable_or_constant {σ : Type} (b : ℕ) : Bounded_1 b (1 : MvPolynomial σ ℤ) := by
  have h := bounded_int_const (σ := σ) (b := b) (m := 1) (by simpa using Nat.one_le_two_pow)
  rwa [map_one] at h

private theorem bounded_finset_prod {σ ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) {b : ℕ}
    (h : ∀ i ∈ s, Bounded_1 b (f i)) : Bounded_1 (s.card * b) (∏ i ∈ s, f i) := by
  change projective_point_field_condition 2 _ _
  refine ⟨(totalDegree_finsetProd _ _).trans ?_, (coefficient_height_prod_le _ _).trans ?_⟩
  · exact (Finset.sum_le_card_nsmul _ _ _ fun i hi => (h i hi).1).trans_eq (smul_eq_mul _ _)
  · calc ∏ i ∈ s, coefficient_height (f i) ≤ ∏ _i ∈ s, 2 ^ b := Finset.prod_le_prod fun i hi => (h i hi).2
      _ = 2 ^ (s.card * b) := by rw [Finset.prod_const, ← pow_mul, mul_comm]

private theorem height_bound_mul_constant {σ : Type} {a b : ℕ} {p : Polynomial (MvPolynomial σ ℤ)}
    {r : MvPolynomial σ ℤ} (hp : height_polynomial_bound a p) (hr : Bounded_1 b r) :
    height_polynomial_bound (a + b) (p * Polynomial.C r) :=
  ⟨(Polynomial.natDegree_mul_C_le _ _).trans (hp.1.trans (Nat.le_add_right _ _)), fun k => by
    rw [Polynomial.coeff_mul_C]
    exact (polynomial_growth_principle_1 σ 2 a b _ _ le_rfl).2.2.2.1 (hp.2 k) hr⟩

private theorem height_bound_const_of_bounded {σ : Type} {b : ℕ} {r : MvPolynomial σ ℤ} (hr : Bounded_1 b r) :
    height_polynomial_bound b (Polynomial.C r) :=
  ⟨by simp, fun k => by
    rw [Polynomial.coeff_C]
    split_ifs
    exacts [hr, bounded_zero_1 b]⟩

private theorem height_polynomial_bound_derivative {σ : Type} {b : ℕ} {q : Polynomial (MvPolynomial σ ℤ)}
    (h : height_polynomial_bound b q) : height_polynomial_bound (2 * b) (Polynomial.derivative q) := by
  refine ⟨(Polynomial.natDegree_derivative_le q).trans (by have := h.1; omega), fun n => ?_⟩
  rw [Polynomial.coeff_derivative]
  by_cases h0 : q.coeff (n + 1) = 0
  · rw [h0, zero_mul]
    exact bounded_zero_1 _
  · have hn : n + 1 ≤ b := (Polynomial.le_natDegree_of_ne_zero h0).trans h.1
    have hc : ((n : MvPolynomial σ ℤ) + 1) = C ((n + 1 : ℕ) : ℤ) := by simp
    rw [hc, two_mul]
    exact (polynomial_growth_principle_1 σ 2 b b _ _ le_rfl).2.2.2.1 (h.2 (n + 1))
      (bounded_int_const ((Int.natAbs_natCast _).trans_le (hn.trans Nat.lt_two_pow_self.le)))

private theorem eval_rename_option {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S) (Θ : S)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    eval_polynomial_mv_polynomial c x Θ a = aeval (fun o : Option (γ ⊕ ι) => o.elim Θ (Sum.elim c x))
      (a.eval₂ (rename some).toRingHom (X none)) := by
  set v := fun o : Option (γ ⊕ ι) => o.elim Θ (Sum.elim c x)
  have h := Polynomial.hom_eval₂ a (rename some).toRingHom (aeval v).toRingHom (X none)
  have hc : (aeval v).toRingHom.comp (rename some).toRingHom = eval_nested_mv_polynomial c x := by
    ext i <;> simp [eval_nested_mv_polynomial, v]
  rw [hc] at h
  simpa [eval_polynomial_mv_polynomial, v] using h.symm

private theorem bounded_eval_option {σ : Type} {b : ℕ} {a : Polynomial (MvPolynomial σ ℤ)}
    (h : height_polynomial_bound b a) :
    Bounded_1 (3 * b) (a.eval₂ (rename some).toRingHom (X none : MvPolynomial (Option σ) ℤ)) := by
  have hX : ∀ i : σ, projective_point_field_condition 2 1 (X (some i) : MvPolynomial (Option σ) ℤ) := fun i =>
    ⟨by simp [totalDegree_X], by rw [X, coefficient_height_monomial_le]; norm_num⟩
  have h_loc_5629 : ∀ k ∈ a.support,
      ((rename some).toRingHom (a.coeff k) * X none ^ k).totalDegree ≤ 3 * b ∧
        coefficient_height ((rename some).toRingHom (a.coeff k) * X none ^ k) ≤ 2 ^ (2 * b) := by
    intro k hk
    have hk : k ≤ b := (Polynomial.le_natDegree_of_mem_supp k hk).trans h.1
    have hr : projective_point_field_condition 2 (b + b * 1) (rename some (a.coeff k)) := by
      rw [← aeval_X_left_apply (rename some (a.coeff k)), aeval_rename]
      exact (polynomial_growth_principle_1 σ 2 b 1 (a.coeff k) (a.coeff k) le_rfl).2.2.2.2.2 _ _ (h.2 k) hX
    rw [X_pow_eq_monomial]
    refine ⟨(totalDegree_mul _ _).trans ?_, (coefficient_height_mul_le _ _).trans ?_⟩
    · have hm := total_degree_monomial_le (Finsupp.single (none : Option σ) k) (1 : ℤ)
      rw [Finsupp.sum_single_index rfl] at hm
      exact (Nat.add_le_add hr.1 hm).trans (by omega)
    · rw [coefficient_height_monomial_le]
      simpa [two_mul] using hr.2
  rw [Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  change projective_point_field_condition 2 _ _
  refine ⟨(totalDegree_finsetSum _ _).trans (Finset.sup_le fun k hk => (h_loc_5629 k hk).1),
    (coefficient_height_sum_le_2 _ _).trans ?_⟩
  have hcard : a.support.card ≤ 2 ^ b := by
    refine (Finset.card_le_card Polynomial.supp_subset_range_natDegree_succ).trans ?_
    rw [Finset.card_range]
    have := h.1
    have := Nat.lt_two_pow_self (n := b)
    omega
  calc ∑ k ∈ a.support, coefficient_height ((rename some).toRingHom (a.coeff k) * X none ^ k)
      ≤ ∑ _k ∈ a.support, 2 ^ (2 * b) := Finset.sum_le_sum fun k hk => (h_loc_5629 k hk).2
    _ = a.support.card * 2 ^ (2 * b) := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ 2 ^ b * 2 ^ (2 * b) := Nat.mul_le_mul_right _ hcard
    _ = 2 ^ (3 * b) := by rw [← pow_add]; ring_nf

private theorem alg_of_size_normalized_eval {G : ℕ → ℕ} (hR : Pol_100.is_adapted_family G) (E : FinitelyIndexedField) {ι : Type}
    {b : ℕ} {w : ι → E.K} (hw : ∀ l, Alg_102 b E.y (w l)) {P : MvPolynomial ι ℤ}
    (hP : Bounded_1 b P) : Alg_102 (G b) E.y (aeval w P) :=
  (hR E b ι).1 w _ hw ⟨P, 1, hP, bounded_of_variable_or_constant b, by simp, by simp⟩

theorem transfer_local_bound : local_bound_transfer := by
  intro free cover identities tree G G' hlift exists_bihomogeneous_coordinates deriv generator exchange g X τ γ ι _ _ _ y c w
    hX hs B _ ξ hB h_loc_25209 hξ
  classical
  obtain ⟨h_arg_5863, h_loc_22492, -⟩ := exists_bihomogeneous_coordinates
  obtain ⟨L, h_lt_325, h_le_610, h_le_7996, normalizer_reduction_1⟩ := exists_additive_lp_isometry hlift g
  have hsq : ∀ k, (L k + 2) ^ 2 ≤ L (k + 1) := fun k => by
    rw [h_le_610]
    exact add_two_sq_le_window hlift.1 (L k)
  have hsg : X.s ≤ g := by have := hX.card_le; omega
  have h_mem_2490 : ∀ k, g ≤ L k := fun k => h_lt_325 ▸ h_le_7996 (Nat.zero_le k)
  let E : FinitelyIndexedField := { K := X.K, τ := τ, y := y, indep := hX.indep }
  have up : ∀ {k x}, Alg_102 (G (L k)) y x → Alg_102 (L (k + 1)) y x := fun h => by
    rwa [h_le_610]
  have mono : ∀ {i j x}, Alg_102 (L i) y x → i ≤ j → Alg_102 (L j) y x := fun h hij =>
    alg_111 h (h_le_7996 hij)
  have base : ∀ {k x}, Alg_102 g y x → Alg_102 (L k) y x := fun h => alg_111 h (h_mem_2490 _)
  have log_height_add_le_of_finrank_le : ∀ {k a b}, Alg_102 (L k) y a → Alg_102 (L k) y b →
      Alg_102 (L (k + 1)) y (a + b) := fun ha hb => up (h_arg_5863 E _ _ _ ha hb).1
  have hmul : ∀ {k a b}, Alg_102 (L k) y a → Alg_102 (L k) y b →
      Alg_102 (L (k + 1)) y (a * b) := fun ha hb => up (h_arg_5863 E _ _ _ ha hb).2.1
  have hinv : ∀ {k a}, Alg_102 (L k) y a → Alg_102 (L (k + 1)) y a⁻¹ :=
    fun ha => up (h_arg_5863 E _ _ _ ha ha).2.2.2.1
  have hint : ∀ m : ℤ, m.natAbs ≤ 2 ^ g → Alg_102 (L 1) y (m : X.K) := fun m hm => by
    have hT := hX.size.2.2 ⟨0, hs⟩
    have h := (h_arg_5863 E g _ _ hT hT).2.2.2.2.2 m hm
    rwa [h_le_610, h_lt_325]
  have house_zero_2 : ∀ {k}, 1 ≤ k → Alg_102 (L k) y (0 : X.K) := fun hk =>
    mono (by exact_mod_cast hint 0 (by simp)) hk
  have bounded_field_representation_one : ∀ {k}, 1 ≤ k → Alg_102 (L k) y (1 : X.K) := fun hk =>
    mono (by exact_mod_cast hint 1 (by simp [Nat.one_le_two_pow])) hk
  have heval : ∀ {k} {μ : Type} {v : μ → X.K} {P : MvPolynomial μ ℤ},
      (∀ l, Alg_102 (L k) y (v l)) → Bounded_1 (L k) P → Alg_102 (L (k + 1)) y (aeval v P) :=
    fun wed_100 hP => up (alg_of_size_normalized_eval h_loc_22492 E wed_100 hP)
  have height_linear_forms_le : ∀ k, G (L k) = L (k + 1) := fun k => (h_le_610 k).symm
  obtain ⟨B', _, η, root, par, rk, pos, hcard, hentry, scaled_root_bound, hT, hη, hrk, exists_square_parameter_configuration, h_loc_13877⟩ :=
    tree X hs B ξ hξ
  have h_le_3525 : ∀ β i, Alg_102 g y (η β i) := fun β i => by
    rcases hentry β i with h | ⟨β', i', h⟩ <;> rw [h]
    exacts [hX.size.2.2 i, h_loc_25209 β' i']
  obtain ⟨ϑ, W, theta_pos_1, h_le_6269, h_loc_23711, hW, hW', stable_subspace_of_commuting_span, hgen⟩ := generator g X τ γ ι y c w hX
  rw [← h_lt_325, height_linear_forms_le, zero_add] at theta_pos_1 h_le_6269
  have hD : ∀ a β i, Alg_102 (L 2) y (X.D a (η β i)) := by
    intro a β i
    have hc0 : ∀ j, Alg_102 (L 1) y (X.D a (c j)) := fun j => by
      rw [X.vertical a _ (by rw [hX.base]; exact IntermediateField.subset_adjoin ℚ _ ⟨j, rfl⟩)]
      exact house_zero_2 le_rfl
    have pol_110 : ∀ i, Alg_102 (L 1) y (X.D a (X.T i)) := fun i => by
      rw [X.dual]
      split_ifs
      exacts [bounded_field_representation_one le_rfl, house_zero_2 le_rfl]
    exact up (deriv (L 1) X τ γ ι y c w (X.D a) (hX.mono (h_mem_2490 1)) hc0 pol_110 _ (base (h_le_3525 β i)))
  have exh_100 : ∀ β, Alg_102 (L 5) y (der_108 X.D (η β)) := fun β =>
    up ((h_loc_22492 E (L 4) (Fin X.s)).2 (Matrix.of fun a i => X.D a (η β i) / η β i)
      (by rw [Fintype.card_fin]; exact hsg.trans (h_mem_2490 4)) fun a i => by
        rw [Matrix.of_apply, div_eq_mul_inv]
        exact hmul (mono (hD a β i) (by norm_num)) (hinv (base (h_le_3525 β i))))
  have hex : ∀ β, ∃ (P : MvPolynomial (γ ⊕ Option (Fin X.s)) ℤ) (n m : X.K), Bounded_1 (L 1) P ∧
      n ≠ 0 ∧ m ≠ 0 ∧ Alg_102 (L 3) y n ∧ Alg_102 (L 3) y m ∧ (β ≠ root →
        eval_nested_mv_polynomial c (fun o : Option (Fin X.s) => o.elim (η (par β) (pos β)) (η β)) P = 0 ∧
        eval_nested_mv_polynomial c (fun o : Option (Fin X.s) => o.elim (η (par β) (pos β)) (η β))
          (pderiv (.inr none) P) = n ∧
        eval_nested_mv_polynomial c (fun o : Option (Fin X.s) => o.elim (η (par β) (pos β)) (η β))
          (pderiv (.inr (some (pos β))) P) = m ∧
        der_108 X.D (η (par β)) * η (par β) (pos β) * n =
          -(der_108 X.D (η β) * η β (pos β) * m)) := by
    intro β
    by_cases h : β = root
    · exact ⟨0, 1, 1, bounded_zero_1 _, one_ne_zero, one_ne_zero, bounded_field_representation_one (by norm_num),
        bounded_field_representation_one (by norm_num), fun h' => absurd h h'⟩
    · obtain ⟨P, hPb, h0, h1, h2, h3⟩ := exchange g X τ γ ι y c w hX (η β) (η (par β)) (pos β)
        (fun i => ⟨h_le_3525 β i, h_le_3525 (par β) i⟩) (hη β).1 (hη (par β)).1 (exists_square_parameter_configuration β h).2
      rw [← h_lt_325, height_linear_forms_le, zero_add] at hPb
      have h_loc_9650 : ∀ l, Alg_102 (L 2) y
          (Sum.elim c (fun o : Option (Fin X.s) => o.elim (η (par β) (pos β)) (η β)) l) := by
        rintro (j | _ | i)
        exacts [base (hX.size.1 j), base (h_le_3525 _ _), base (h_le_3525 _ _)]
      have hd : ∀ i, Bounded_1 (L 2) (pderiv i P) := fun i => by
        refine effective_form_bound_mono ((polynomial_growth_principle_1 _ 2 (L 1) (L 1) P P le_rfl).2.2.2.2.1 i hPb) ?_
        have : 6 * L 1 ≤ L 2 := (six_mul_le_add_two_sq _).trans (hsq 1)
        omega
      refine ⟨P, _, _, hPb, h1, h2, ?_, ?_, fun _ => ⟨h0, rfl, rfl, h3⟩⟩ <;>
        rw [eval_nested_clear_denominators] <;> exact heval h_loc_9650 (hd _)
  choose P du h_loc_1751 hPb h_ne_zero_629 h_arg_8359 h_arg_11258 h_arg_12503 hP using hex
  have h_subset_16 : Alg_102 (L 3) y (eval_polynomial_mv_polynomial c X.T ϑ (Polynomial.derivative W)) := by
    rw [eval_rename_option]
    refine heval (fun o => ?_) (effective_form_bound_mono (bounded_eval_option (height_polynomial_bound_derivative h_le_6269))
      (by rw [← mul_assoc]; exact (six_mul_le_add_two_sq _).trans (hsq 1)))
    rcases o with _ | j | i
    exacts [mono theta_pos_1 (by norm_num), base (hX.size.1 j), base (hX.size.2.2 i)]
  obtain ⟨a₀, h_loc_13222, ha₀, ha₀', hsub, h_arg_8273, h_arg_7789⟩ : ∃ a₀ h_loc_13222 : X.K, a₀ ≠ 0 ∧ h_loc_13222 ≠ 0 ∧
      a₀ - h_loc_13222 = ϑ ∧ Alg_102 (L 2) y a₀ ∧ Alg_102 (L 2) y h_loc_13222 := by
    by_cases h : ϑ = 0
    · exact ⟨1, 1, one_ne_zero, one_ne_zero, by rw [h, sub_self], bounded_field_representation_one (by norm_num),
        bounded_field_representation_one (by norm_num)⟩
    · refine ⟨ϑ + ϑ, ϑ, ?_, h, by ring, log_height_add_le_of_finrank_le theta_pos_1 theta_pos_1, mono theta_pos_1 (by norm_num)⟩
      rw [← two_mul]
      exact mul_ne_zero two_ne_zero h
  let E₀ : Finset X.K := (Finset.univ.image fun p : B' × Fin X.s => η p.1 p.2) ∪
    Finset.univ.image (fun β => der_108 X.D (η β)) ∪ Finset.univ.image du ∪
    Finset.univ.image h_loc_1751 ∪ {eval_polynomial_mv_polynomial c X.T ϑ (Polynomial.derivative W), a₀, h_loc_13222}
  have h_loc_16118 : ∀ x ∈ E₀, x ≠ 0 ∧ Alg_102 (L 5) y x := by
    intro x hx
    simp only [E₀, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with (((⟨p, rfl⟩ | ⟨β, rfl⟩) | ⟨β, rfl⟩) | ⟨β, rfl⟩) | rfl | rfl | rfl
    exacts [⟨(hη p.1).2.1 p.2, base (h_le_3525 _ _)⟩, ⟨(hη β).1, exh_100 β⟩,
      ⟨h_ne_zero_629 β, mono (h_arg_11258 β) (by norm_num)⟩, ⟨h_arg_8359 β, mono (h_arg_12503 β) (by norm_num)⟩,
      ⟨hW', mono h_subset_16 (by norm_num)⟩, ⟨ha₀, mono h_arg_8273 (by norm_num)⟩,
      ⟨ha₀', mono h_arg_7789 (by norm_num)⟩]
  have h_le_8291 : card B' ≤ L 1 := by
    have h0 := hsq 0
    rw [h_lt_325] at h0
    exact hcard.trans ((index_count_le_square hsg hB).trans h0)
  have h_le_3389 : E₀.card ≤ L 2 := by
    have h : E₀.card ≤ card B' * X.s + card B' + card B' + card B' + 3 := by
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ Finset.card_le_three)
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
      · refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
        · refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ ?_) <;>
            exact Finset.card_image_le.trans (by simp)
        · exact Finset.card_image_le.trans (by simp)
      · exact Finset.card_image_le.trans (by simp)
    have hsL : X.s ≤ L 1 := hsg.trans (h_mem_2490 1)
    have : card B' * X.s + 3 * card B' + 3 ≤ L 2 := (quadratic_bound_of_le_1 h_le_8291 hsL).trans (hsq 1)
    omega
  let F₀ : Finset X.K := E₀ ∪ E₀.image (·⁻¹)
  have hF₀ : ∀ x ∈ F₀, x ≠ 0 ∧ Alg_102 (L 6) y x ∧ x⁻¹ ∈ F₀ := by
    intro x hx
    rcases Finset.mem_union.1 hx with h | h
    · exact ⟨(h_loc_16118 x h).1, mono (h_loc_16118 x h).2 (by norm_num),
        Finset.mem_union_right _ (Finset.mem_image_of_mem _ h)⟩
    · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 h
      refine ⟨inv_ne_zero (h_loc_16118 z hz).1, hinv (h_loc_16118 z hz).2, ?_⟩
      rw [inv_inv]
      exact Finset.mem_union_left _ hz
  have h_le_3507 : F₀.card ≤ L 3 :=
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _)).trans (by
      have : 6 * L 2 ≤ L 3 := (six_mul_le_add_two_sq (L 2)).trans (hsq 2)
      omega)
  have h_mem_1061 : ∀ x, x ∈ E₀ → x ∈ F₀ := fun x hx => Finset.mem_union_left _ hx
  have hrep : ∀ f : F₀, ∃ q a, Bounded_1 (L 7) q ∧ height_polynomial_bound (L 7) a ∧ eval_nested_mv_polynomial c X.T q ≠ 0 ∧
      eval_nested_mv_polynomial c X.T q * f.1 = eval_polynomial_mv_polynomial c X.T ϑ a := fun f => by
    rw [← height_linear_forms_le]
    exact hgen (L 6) (h_mem_2490 6) f.1 (hF₀ f.1 f.2).2.1
  choose q num hqb h_arg_1766 hq hnum using hrep
  have h_le_5093 : F₀.card ≤ L 7 := h_le_3507.trans (h_le_7996 (by norm_num))
  let dl : MvPolynomial (γ ⊕ Fin X.s) ℤ := ∏ f : F₀, q f
  have h_loc_13138 : Bounded_1 (L 8) dl := by
    refine effective_form_bound_mono (bounded_finset_prod _ _ fun f _ => hqb f) ?_
    rw [Finset.card_univ, Fintype.card_coe]
    have : L 7 + F₀.card * L 7 ≤ L 8 := (add_mul_le_add_two_sq h_le_5093).trans (hsq 7)
    omega
  have h_loc_12342 : eval_nested_mv_polynomial c X.T dl ≠ 0 := by
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.2 fun f _ => hq f
  have h_loc_18431 : ∀ p r, eval_polynomial_mv_polynomial c X.T ϑ (p * Polynomial.C r) =
      eval_polynomial_mv_polynomial c X.T ϑ p * eval_nested_mv_polynomial c X.T r := fun p r => by
    simp only [eval_polynomial_mv_polynomial, Polynomial.eval₂_mul, Polynomial.eval₂_C]
  have h_loc_1630 : ∀ f : F₀, ∃ p, height_polynomial_bound (L 8) p ∧
      eval_nested_mv_polynomial c X.T dl * f.1 = eval_polynomial_mv_polynomial c X.T ϑ p := by
    intro f
    refine ⟨num f * Polynomial.C (∏ g ∈ Finset.univ.erase f, q g), height_polynomial_bound_mono
      (height_bound_mul_constant (h_arg_1766 f) (bounded_finset_prod _ _ fun g _ => hqb g)) ?_, ?_⟩
    · have : (Finset.univ.erase f).card ≤ L 7 := Finset.card_erase_le.trans
        (by rw [Finset.card_univ, Fintype.card_coe]; exact h_le_5093)
      exact (add_mul_le_add_two_sq this).trans (hsq 7)
    · rw [map_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ f), h_loc_18431, ← hnum,
        map_prod]
      ring
  have hcases : ∀ x ∈ F₀ ∪ {eval_nested_mv_polynomial c X.T dl, (eval_nested_mv_polynomial c X.T dl)⁻¹},
      x ∈ F₀ ∨ x = eval_nested_mv_polynomial c X.T dl ∨ x = (eval_nested_mv_polynomial c X.T dl)⁻¹ := fun x hx =>
    (Finset.mem_union.1 hx).imp_right fun h =>
      (Finset.mem_insert.1 h).imp_right Finset.mem_singleton.1
  have h_loc_10329 : Alg_102 (L 9) y (eval_nested_mv_polynomial c X.T dl) := by
    rw [eval_nested_clear_denominators]
    refine heval (fun l => ?_) h_loc_13138
    rcases l with j | i
    exacts [base (hX.size.1 j), base (hX.size.2.2 i)]
  obtain ⟨F, h_mem_1492, h_arg_3715, h_mem_278, hF0, h_cont_68, h_loc_4166⟩ : ∃ F : Finset X.K, (∀ x ∈ F₀, x ∈ F) ∧
      (eval_nested_mv_polynomial c X.T dl)⁻¹ ∈ F ∧
      (∀ x ∈ F, x ∈ F₀ ∨ x = eval_nested_mv_polynomial c X.T dl ∨ x = (eval_nested_mv_polynomial c X.T dl)⁻¹) ∧
      (∀ x ∈ F, x ≠ 0) ∧ (∀ x ∈ F, x⁻¹ ∈ F) ∧ F.card ≤ F₀.card + 2 := by
    refine ⟨F₀ ∪ {eval_nested_mv_polynomial c X.T dl, (eval_nested_mv_polynomial c X.T dl)⁻¹}, fun x hx => Finset.mem_union_left _ hx,
      Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)), hcases,
      ?_, ?_, (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_le_two _)⟩
    · intro x hx
      rcases hcases x hx with h | rfl | rfl
      exacts [(hF₀ x h).1, h_loc_12342, inv_ne_zero h_loc_12342]
    · intro x hx
      rcases hcases x hx with h | rfl | rfl
      · exact Finset.mem_union_left _ (hF₀ x h).2.2
      · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      · rw [inv_inv]
        exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)
  have hFs : ∀ x ∈ F, Alg_102 (L 10) y x := fun x hx => by
    rcases h_mem_278 x hx with h | rfl | rfl
    exacts [mono (hF₀ x h).2.1 (by norm_num), mono h_loc_10329 (by norm_num), hinv h_loc_10329]
  have h_le_2620 : ∀ f : F, ∃ p, height_polynomial_bound (L 9) p ∧ eval_nested_mv_polynomial c X.T dl * f.1 = eval_polynomial_mv_polynomial c X.T ϑ p := by
    intro f
    rcases h_mem_278 f.1 f.2 with h | h | h
    · obtain ⟨p, hpb, hp⟩ := h_loc_1630 ⟨f.1, h⟩
      exact ⟨p, height_polynomial_bound_mono hpb (h_le_7996 (by norm_num)), hp⟩
    · refine ⟨Polynomial.C (dl * dl), height_bound_const_of_bounded (effective_form_bound_mono
        ((polynomial_growth_principle_1 _ 2 (L 8) (L 8) dl dl le_rfl).2.2.2.1 h_loc_13138 h_loc_13138) ?_), ?_⟩
      · have : 6 * L 8 ≤ L 9 := (six_mul_le_add_two_sq (L 8)).trans (hsq 8)
        omega
      · rw [h, eval_polynomial_mv_polynomial, Polynomial.eval₂_C, map_mul]
    · refine ⟨Polynomial.C 1, height_bound_const_of_bounded (bounded_of_variable_or_constant _), ?_⟩
      rw [h, mul_inv_cancel₀ h_loc_12342, eval_polynomial_mv_polynomial, Polynomial.eval₂_C, map_one]
  choose el h_arg_7125 h_le_2620 using h_le_2620
  have h_exists_6 : ∀ x, ((((∃ p : B' × Fin X.s, η p.1 p.2 = x) ∨ ∃ β, der_108 X.D (η β) = x) ∨
      ∃ β, du β = x) ∨ ∃ β, h_loc_1751 β = x) → x ∈ F₀ := by
    intro x hx
    refine h_mem_1061 _ ?_
    simp only [E₀, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    exact Or.inl hx
  have h_mem_1360 : ∀ β i, η β i ∈ F₀ := fun β i => h_exists_6 _ (Or.inl (Or.inl (Or.inl ⟨(β, i), rfl⟩)))
  have h_mem_2064 : ∀ β, (der_108 X.D (η β))⁻¹ ∈ F₀ := fun β =>
    (hF₀ _ (h_exists_6 _ (Or.inl (Or.inl (Or.inr ⟨β, rfl⟩))))).2.2
  have h_mem_594 : ∀ β, (du β)⁻¹ ∈ F₀ := fun β => (hF₀ _ (h_exists_6 _ (Or.inl (Or.inr ⟨β, rfl⟩)))).2.2
  have h_mem_1002 : ∀ β, (h_loc_1751 β)⁻¹ ∈ F₀ := fun β => (hF₀ _ (h_exists_6 _ (Or.inr ⟨β, rfl⟩))).2.2
  have h_mem_127 : (eval_polynomial_mv_polynomial c X.T ϑ (Polynomial.derivative W))⁻¹ ∈ F₀ :=
    (hF₀ _ (h_mem_1061 _ (by simp [E₀]))).2.2
  have h_mem_1826 : a₀ ∈ F₀ := h_mem_1061 _ (by simp [E₀])
  have h_mem_658 : h_loc_13222 ∈ F₀ := h_mem_1061 _ (by simp [E₀])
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
  let e : {x // x ∈ F} := ⟨_, h_mem_1492 _ h_mem_127⟩
  have local_valuation_transfer_of_variable_family : SectionDivisibilityRelations 𝓜 e c X.T ϑ Subtype.val := by
    refine ⟨inv_mul_cancel₀ hW', fun f => mul_inv_cancel₀ (hF0 f.1 f.2),
      fun i => congrFun scaled_root_bound i, ?_, ?_⟩
    · change (der_108 X.D (η root))⁻¹ = ∏ i, X.T i
      rw [scaled_root_bound]
      exact inv_eq_of_mul_eq_one_right hT
    · intro β hβ
      obtain ⟨h0, h1, h2, h3⟩ := hP β hβ
      refine ⟨h0, ?_, ?_, inv_mul_eq_neg_inv_mul (hη β).1 (hη (par β)).1 (h_ne_zero_629 β) (h_arg_8359 β) h3⟩
      · change (du β)⁻¹ * eval_nested_mv_polynomial c (fun o : Option (Fin X.s) => o.elim (η (par β) (pos β)) (η β))
          (pderiv (.inr none) (P β)) = 1
        rw [h1]
        exact inv_mul_cancel₀ (h_ne_zero_629 β)
      · change (h_loc_1751 β)⁻¹ * eval_nested_mv_polynomial c (fun o : Option (Fin X.s) => o.elim (η (par β) (pos β)) (η β))
          (pderiv (.inr (some (pos β))) (P β)) = 1
        rw [h2]
        exact inv_mul_cancel₀ (h_arg_8359 β)
  have h_mem_738 : ∀ j, c j ∈ X.κ := fun j => by
    rw [hX.base]
    exact IntermediateField.subset_adjoin ℚ _ ⟨j, rfl⟩
  have hspec : ∀ (S : Type) [CommRing S] (c' : γ → S) (T' : Fin X.s → S) (Θ : S)
      (v' : {x // x ∈ F} → S), graded_configuration_bound (witt_constraint_polynomials c) c' → IsUnit (eval_nested_mv_polynomial c' T' 𝓜.dl) →
      eval_polynomial_mv_polynomial c' T' Θ 𝓜.W = 0 → (∀ f, eval_nested_mv_polynomial c' T' 𝓜.dl * v' f = eval_polynomial_mv_polynomial c' T' Θ (𝓜.el f)) →
      graded_configuration_bound (witt_constraint_polynomials (combined_variable_assignment c X.T ϑ Subtype.val)) (combined_variable_assignment c' T' Θ v') :=
    fun S _ c' T' Θ v' hc' hunit hΘ hv' => cover X.K S γ (Fin X.s) {x // x ∈ F} 𝓜.dl W 𝓜.el c
      X.T ϑ Subtype.val c' T' Θ v' h_loc_23711 stable_subspace_of_commuting_span hW h_le_2620
      (free X.K X.κ γ (Fin X.s) c X.T h_mem_738 X.basis.1 S c' T' hc') hunit hΘ hv'
  let uniform_bound_self_adjoint_integral_matrix : {x // x ∈ F} := ⟨a₀, h_mem_1492 _ h_mem_1826⟩
  let sa' : {x // x ∈ F} := ⟨h_loc_13222, h_mem_1492 _ h_mem_658⟩
  let exists_subst_hom_preserving_constant : {x // x ∈ F} := ⟨(eval_nested_mv_polynomial c X.T dl)⁻¹, h_arg_3715⟩
  have hG' : ∀ {k}, k ≤ 10 → L k ≤ G' g := fun hk => (h_le_7996 hk).trans normalizer_reduction_1
  refine ⟨{x // x ∈ F}, B', inferInstance, inferInstance, 𝓜, ϑ, Subtype.val,
    ⟨?_, effective_form_bound_mono h_loc_13138 (hG' (by norm_num)), height_polynomial_bound_mono h_le_6269 (hG' (by norm_num)),
      fun f => height_polynomial_bound_mono (h_arg_7125 f) (hG' (by norm_num)),
      fun β => effective_form_bound_mono (hPb β) (hG' (by norm_num))⟩,
    alg_111 theta_pos_1 (hG' (by norm_num)), fun f => alg_111 (hFs f.1 f.2) normalizer_reduction_1,
    ?_, ?_, h_loc_12342, hW, h_le_2620, ?_, ?_⟩
  · rw [Fintype.card_coe]
    have := hX.card_le
    have h3 : L 3 ≤ L 9 := h_le_7996 (by norm_num)
    have h1 : L 1 ≤ L 9 := h_le_7996 (by norm_num)
    have hg : g ≤ L 9 := h_mem_2490 9
    have : 6 * L 9 ≤ L 10 := (six_mul_le_add_two_sq (L 9)).trans (hsq 9)
    have := hG' (le_refl 10)
    omega
  · intro S _ c' T' Θ v' hc' hunit hΘ hv'
    have hS := identities X.K S γ {x // x ∈ F} B' X.s 𝓜 e c X.T ϑ Subtype.val c' T' Θ v'
      (hspec S c' T' Θ v' hc' hunit hΘ hv') local_valuation_transfer_of_variable_family
    exact ⟨⟨⟨_, _, (mul_comm _ _).trans hS.1, hS.1⟩, rfl⟩, hS.2⟩
  · refine ⟨uniform_bound_self_adjoint_integral_matrix, sa', exists_subst_hom_preserving_constant, e, ?_⟩
    intro S _ c' T' Θ v' hc' hunit hΘ hv'
    have h_exists_135 := hspec S c' T' Θ v' hc' hunit hΘ hv'
    have h1 := h_exists_135 (MvPolynomial.X (Sum.inr (some uniform_bound_self_adjoint_integral_matrix)) - MvPolynomial.X (Sum.inr (some sa')) -
      MvPolynomial.X (Sum.inr none)) (by
        simp only [witt_constraint_polynomials, RingHom.mem_ker, map_sub, aeval_X, combined_variable_assignment, Sum.elim_inr,
          Option.elim_some, Option.elim_none]
        exact sub_eq_zero.2 hsub)
    have h2 := h_exists_135 (MvPolynomial.X (Sum.inr (some exists_subst_hom_preserving_constant)) *
        rename (Sum.inl : γ ⊕ Fin X.s → (γ ⊕ Fin X.s) ⊕ Option {x // x ∈ F}) 𝓜.dl - 1) (by
      simp only [witt_constraint_polynomials, RingHom.mem_ker, map_sub, map_mul, map_one, aeval_X, aeval_rename,
        combined_variable_assignment, Sum.elim_inr, Sum.elim_comp_inl, Option.elim_some, ← eval_nested_clear_denominators]
      exact sub_eq_zero.2 (inv_mul_cancel₀ h_loc_12342))
    simp only [map_sub, map_mul, map_one, aeval_X, aeval_rename, combined_variable_assignment, Sum.elim_inr,
      Sum.elim_comp_inl, Option.elim_some, Option.elim_none, ← eval_nested_clear_denominators] at h1 h2
    exact ⟨sub_eq_zero.1 h1, sub_eq_zero.1 h2,
      (identities X.K S γ {x // x ∈ F} B' X.s 𝓜 e c X.T ϑ Subtype.val c' T' Θ v' h_exists_135 local_valuation_transfer_of_variable_family).1⟩
  · intro β'
    exact inv_mul_cancel₀ (hη β').1
  · intro β
    obtain ⟨β', π, h⟩ := h_loc_13877 β
    exact ⟨β', π, h⟩

end w_arith.V.EffectiveForm_1.Field
