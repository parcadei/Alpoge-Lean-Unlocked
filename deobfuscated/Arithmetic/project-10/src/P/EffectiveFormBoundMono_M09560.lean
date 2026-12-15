module
public import P.Sized_M66245
public import P.ExistsPolynomialCommonDenominator_M08792
public import P.IntermediateFieldIntegerProperty_M01304
public import P.CoefficientHeightMonomialLe_M81379

@[expose] public section

noncomputable section
namespace w_arith.V.EffectiveForm_1.Field
open MvPolynomial
open w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1 (coefficient_height coefficient_height_mul_le coefficient_height_neg coefficient_height_one coefficient_height_monomial_le)
open w_arith.V.ParametricPolynomialPresentation (nested_eval_eq_eval_map nested_eval_mem_adjoin intermediate_field_integer_property_1)

private theorem le_iterate_of_prime_power_window_3 {G : ℕ → ℕ} (hG : Num_100 G) (n b : ℕ) : b ≤ G^[n] b := by
  have hle : ∀ c, c ≤ G c := fun c =>
    (Nat.le_add_right c 2).trans ((Nat.le_self_pow (by omega) _).trans (hG.2 c))
  induction n generalizing b with
  | zero => rfl
  | succ n ih => exact (hle b).trans (by rw [Function.iterate_succ_apply]; exact ih _)

private theorem maj_100 {G : ℕ → ℕ} (hG : Num_100 G) {i j b b' : ℕ} (hij : i ≤ j)
    (hb : b ≤ b') : G^[i] b ≤ G^[j] b' := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  calc G^[i] b ≤ G^[i] b' := hG.1.iterate i hb
    _ ≤ G^[k] (G^[i] b') := le_iterate_of_prime_power_window_3 hG k _
    _ = G^[i + k] b' := by rw [add_comm, Function.iterate_add_apply]

private theorem succ_mul_le_prime_power_window {G : ℕ → ℕ} (hG : Num_100 G) {n t : ℕ} (hn : n ≤ t) : (n + 1) * t ≤ G t :=
  calc (n + 1) * t ≤ (t + 2) ^ 2 := by nlinarith
    _ ≤ (t + 2) ^ (t + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G t := hG.2 t

private theorem effective_form_bound_mono {σ : Type} {h h' : ℕ} {P : MvPolynomial σ ℤ} (hh : h ≤ h')
    (hP : Bounded_1 h P) : Bounded_1 h' P :=
  ⟨hP.1.trans hh, hP.2.trans (Nat.pow_le_pow_right (by norm_num) hh)⟩

private theorem alg_111 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {h h' : ℕ}
    (hh : h ≤ h') (hx : Alg_102 h y x) : Alg_102 h' y x := by
  obtain ⟨H, hH, hb, he⟩ := hx
  exact ⟨H, hH, effective_form_bound_mono hh hb, he⟩

private theorem bounded_zero_1 {σ : Type} (h : ℕ) : Bounded_1 h (0 : MvPolynomial σ ℤ) :=
  ⟨by simp, by simp⟩

private theorem bounded_of_variable_or_constant {σ : Type} (h : ℕ) : Bounded_1 h (1 : MvPolynomial σ ℤ) :=
  ⟨by simp, by
    change coefficient_height (1 : MvPolynomial σ ℤ) ≤ 2 ^ h
    rw [coefficient_height_one]
    exact Nat.one_le_two_pow⟩

private theorem bounded_neg {σ : Type} {h : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded_1 h P) :
    Bounded_1 h (-P) :=
  ⟨by rw [totalDegree_neg]; exact hP.1, by change coefficient_height (-P) ≤ 2 ^ h; rw [coefficient_height_neg]; exact hP.2⟩

private theorem mv_polynomial_mul_bounded_add {σ : Type} {h h' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded_1 h P)
    (hQ : Bounded_1 h' Q) : Bounded_1 (h + h') (P * Q) :=
  ⟨(totalDegree_mul P Q).trans (add_le_add hP.1 hQ.1),
    (coefficient_height_mul_le P Q).trans (by rw [pow_add]; exact Nat.mul_le_mul hP.2 hQ.2)⟩

private theorem bounded_finset_prod {σ κ : Type} {h : ℕ} (s : Finset κ) (b : κ → MvPolynomial σ ℤ)
    (hb : ∀ i ∈ s, Bounded_1 h (b i)) : Bounded_1 (s.card * h) (∏ i ∈ s, b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.card_empty, zero_mul]; exact bounded_of_variable_or_constant 0
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.card_insert_of_notMem hj, Nat.succ_mul, add_comm]
    exact mv_polynomial_mul_bounded_add (hb j (Finset.mem_insert_self j s))
      (ih fun i hi => hb i (Finset.mem_insert_of_mem hi))

private theorem bounded_pow_1 {σ : Type} {h : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded_1 h P) (k : ℕ) :
    Bounded_1 (k * h) (P ^ k) := by
  induction k with
  | zero => rw [pow_zero, zero_mul]; exact bounded_of_variable_or_constant 0
  | succ k ih => rw [pow_succ, Nat.succ_mul]; exact mv_polynomial_mul_bounded_add ih hP

private theorem bounded_var_pow {σ : Type} (i : σ) {j h : ℕ} (hj : j ≤ h) :
    Bounded_1 h (X i ^ j : MvPolynomial σ ℤ) :=
  ⟨by rw [totalDegree_X_pow]; exact hj, by
    change coefficient_height (X i ^ j : MvPolynomial σ ℤ) ≤ 2 ^ h
    rw [X_pow_eq_monomial, coefficient_height_monomial_le]; exact Nat.one_le_two_pow⟩

private theorem height_polynomial_bound_mono {σ : Type} {h h' : ℕ} {a : Polynomial (MvPolynomial σ ℤ)}
    (hh : h ≤ h') (ha : height_polynomial_bound h a) : height_polynomial_bound h' a :=
  ⟨ha.1.trans hh, fun k => effective_form_bound_mono hh (ha.2 k)⟩

private theorem coeff_sum_monomials_2 {R : Type} [Semiring R] {d : ℕ} (f : Fin d → R) (n : ℕ) :
    (∑ i : Fin d, Polynomial.C (f i) * Polynomial.X ^ (i : ℕ)).coeff n =
      if h : n < d then f ⟨n, h⟩ else 0 := by
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨n, h⟩]
    · simp
    · intro i _ hi
      simp only [ite_eq_right_iff]
      intro e
      exact absurd (Fin.ext e.symm) hi
    · simp
  · refine Finset.sum_eq_zero fun i _ => ?_
    simp only [ite_eq_right_iff]
    intro e
    have := i.2
    omega

private theorem height_bound_of_coeff_bounds {σ : Type} {d h : ℕ} (f : Fin d → MvPolynomial σ ℤ) (hd : d ≤ h)
    (hf : ∀ i, Bounded_1 h (f i)) :
    height_polynomial_bound h (∑ i : Fin d, Polynomial.C (f i) * Polynomial.X ^ (i : ℕ)) := by
  refine ⟨Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ =>
    (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (i.2.le.trans hd), fun k => ?_⟩
  rw [coeff_sum_monomials_2]
  split_ifs
  exacts [hf _, bounded_zero_1 h]

private theorem monic_relation_height_bound {σ : Type} {d h : ℕ} (f : Fin d → MvPolynomial σ ℤ)
    (hd : d ≤ h) (hf : ∀ i, Bounded_1 h (f i)) :
    height_polynomial_bound h
      (Polynomial.X ^ d - ∑ i : Fin d, Polynomial.C (f i) * Polynomial.X ^ (i : ℕ)) := by
  refine ⟨(Polynomial.natDegree_sub_le _ _).trans (max_le ?_ (height_bound_of_coeff_bounds f hd hf).1),
    fun k => ?_⟩
  · rw [Polynomial.natDegree_X_pow]; exact hd
  rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, coeff_sum_monomials_2]
  rcases lt_trichotomy k d with hlt | rfl | hgt
  · simpa [hlt.ne, hlt] using bounded_neg (hf ⟨k, hlt⟩)
  · simpa using bounded_of_variable_or_constant (σ := σ) h
  · simpa [hgt.ne', not_lt.2 hgt.le] using bounded_zero_1 (σ := σ) h

private theorem exists_common_denominator_of_log_height {K σ : Type} [Field K] (v : σ → K) {d h : ℕ}
    (e : Fin d → K) (he : ∀ j, Quo_100 h v (e j)) :
    ∃ (q : MvPolynomial σ ℤ) (N : Fin d → MvPolynomial σ ℤ),
      Bounded_1 ((d + 1) * h) q ∧ (∀ j, Bounded_1 ((d + 1) * h) (N j)) ∧ aeval v q ≠ 0 ∧
      ∀ j, aeval v q * e j = aeval v (N j) := by
  classical
  choose α β hα hβ h_ne_zero_1056 hαβ using he
  refine ⟨∏ i, β i, fun j => α j * ∏ i ∈ Finset.univ.erase j, β i, ?_, fun j => ?_, ?_, fun j => ?_⟩
  · have height_bound_prod := bounded_finset_prod Finset.univ β fun i _ => hβ i
    rw [Finset.card_univ, Fintype.card_fin] at height_bound_prod
    exact effective_form_bound_mono (Nat.mul_le_mul_right _ (Nat.le_succ d)) height_bound_prod
  · refine effective_form_bound_mono ?_
      (mv_polynomial_mul_bounded_add (hα j) (bounded_finset_prod (Finset.univ.erase j) β fun i _ => hβ i))
    rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
    calc h + (d - 1) * h ≤ h + d * h := by gcongr; exact Nat.sub_le d 1
      _ = (d + 1) * h := by ring
  · rw [map_prod]; exact Finset.prod_ne_zero_iff.2 fun i _ => h_ne_zero_1056 i
  · simp only [map_mul, map_prod]
    rw [← Finset.mul_prod_erase Finset.univ (fun i => aeval v (β i)) (Finset.mem_univ j), ← hαβ j]
    ring

private theorem integral_relation_of_scaled_root {L K : Type} [Field L] [Field K] [Algebra L K] {θ : K}
    (hint : IsIntegral L θ) (htop : IntermediateField.adjoin L {θ} = ⊤) {n : ℕ}
    (hn : (minpoly L θ).natDegree ≤ n) (x : K) :
    x ∈ Submodule.span L (Set.range fun j : Fin n => θ ^ (j : ℕ)) := by
  have hx : x ∈ IntermediateField.adjoin L {θ} := by rw [htop]; exact IntermediateField.mem_top
  have hx' : x ∈ Algebra.adjoin L {θ} := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic]
    exact hx
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hx'
  obtain ⟨p, rfl⟩ := (AlgHom.mem_range _).1 hx'
  have h_monic_17 := minpoly.monic hint
  have eva_108 : minpoly L θ ≠ 1 := fun h1 => by
    have := minpoly.natDegree_pos hint
    rw [h1, Polynomial.natDegree_one] at this
    exact lt_irrefl 0 this
  have hlt : (p %ₘ minpoly L θ).natDegree < n :=
    (Polynomial.natDegree_modByMonic_lt p h_monic_17 eva_108).trans_le hn
  rw [← Polynomial.aeval_modByMonic_eq_self_of_root (minpoly.aeval L θ),
    Polynomial.aeval_eq_sum_range' hlt, Finset.sum_range]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

private theorem algebraic_size_pow {G : ℕ → ℕ} (hR : Pol_100.is_adapted_family G) (E : FinitelyIndexedField) {h j : ℕ} {θ : E.K}
    (hθ : Alg_102 h E.y θ) (hj : j ≤ h) : Alg_102 (G h) E.y (θ ^ j) :=
  (hR E h Unit).1 (fun _ => θ) _ (fun _ => hθ)
    ⟨X () ^ j, 1, bounded_var_pow () hj, bounded_of_variable_or_constant h, by simp, by simp⟩

private theorem alg_of_size_normalized_eval {G : ℕ → ℕ} (hR : Pol_100.is_adapted_family G) (E : FinitelyIndexedField) {σ : Type}
    (v : σ → E.K) {h : ℕ} (wed_100 : ∀ i, Alg_102 h E.y (v i)) {q : MvPolynomial σ ℤ}
    (hq : Bounded_1 h q) :
    Alg_102 (G h) E.y (aeval v q) :=
  (hR E h σ).1 v _ wed_100 ⟨q, 1, hq, bounded_of_variable_or_constant h, by simp, by simp⟩

theorem archimedean_bound_holds : absolute_value_condition_of_radial_contraction := by
  intro G G' hGG' exists_bihomogeneous_coordinates g X τ γ ι _ _ _ y c w hS
  obtain ⟨h_mem_1466, h_loc_22492, -, -, har_101, h_arg_14177, -, -, -, -, -, h_loc_20957⟩ := exists_bihomogeneous_coordinates
  have hG := hGG'.1
  have hle : ∀ k ≤ 99, ∀ b, G^[k] b ≤ G' b := fun k hk b =>
    (maj_100 hG hk le_rfl).trans (hGG'.2 b)
  have hgk : ∀ k, g ≤ G^[k] g := fun k => le_iterate_of_prime_power_window_3 hG k g
  have exists_square_parameter_configuration : ∀ {i j : ℕ} (b : ℕ), i ≤ j → G^[i] b ≤ G^[j] b := fun b hij =>
    maj_100 hG hij le_rfl
  let E : FinitelyIndexedField := ⟨X.K, τ, y, hS.indep⟩
  let v : γ ⊕ Fin X.s → X.K := Sum.elim c X.T
  have hcard := hS.card_le
  have h_loc_3659 : ∀ i, Alg_102 g y (v i) := by
    rintro (j | i)
    exacts [hS.size.1 j, hS.size.2.2 i]
  have h_le_2634 : ∀ h, g ≤ h → E.Inv_100 h v := fun h hgh =>
    ⟨by change Fintype.card τ ≤ h; omega, by rw [Fintype.card_sum, Fintype.card_fin]; omega,
      fun i => alg_111 hgh (h_loc_3659 i)⟩
  have hfin : FiniteDimensional (gen v) X.K := intermediate_field_integer_property_1 X γ c hS.base
  obtain ⟨h_loc_18741, -, h_le_7333, h_arg_3047, h_le_521, h_arg_12296⟩ := h_loc_20957 E g (γ ⊕ Fin X.s) ι v w (h_le_2634 g le_rfl)
    ⟨by change Fintype.card τ ≤ g; omega, by omega, hS.size.2.1⟩
    fun l => IsAlgebraic.of_finite (gen v) (w l)
  obtain ⟨d, hd⟩ : ∃ d, (minpoly (gen v) h_loc_18741).natDegree = d := ⟨_, rfl⟩
  rw [hd] at h_le_521
  have h_loc_12779 : IsIntegral (gen v) h_loc_18741 := h_arg_3047.isIntegral
  have h_loc_12584 : IntermediateField.adjoin (gen v) {h_loc_18741} = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hsub : gen (Sum.elim c w) ≤ (IntermediateField.adjoin (gen v) {h_loc_18741}).restrictScalars ℚ := by
      refine IntermediateField.adjoin_le_iff.2 ?_
      rintro _ ⟨j | l, rfl⟩
      · exact IntermediateField.algebraMap_mem (IntermediateField.adjoin (gen v) {h_loc_18741})
          (⟨c j, IntermediateField.subset_adjoin ℚ _ ⟨Sum.inl j, rfl⟩⟩ : gen v)
      · exact h_arg_12296 l
    exact hsub (by rw [hS.top]; exact IntermediateField.mem_top)
  have hd₂ : d ≤ G^[2] g := h_le_521.trans (exists_square_parameter_configuration (i := 1) g (by norm_num))
  have h_le_2078 : ∀ j ≤ d, Alg_102 (G^[2] g) y (h_loc_18741 ^ j) := fun j hj =>
    algebraic_size_pow h_loc_22492 E h_le_7333 (hj.trans h_le_521)
  obtain ⟨a, ha, h_mem_1416⟩ := h_arg_14177 E (G^[2] g) (γ ⊕ Fin X.s) (Fin d) v (fun j : Fin d => h_loc_18741 ^ (j : ℕ))
    (h_loc_18741 ^ d) (h_le_2634 _ (hgk 2))
    ⟨by change Fintype.card τ ≤ _; have := hgk 2; omega, by rw [Fintype.card_fin]; exact hd₂,
      fun j => h_le_2078 j j.2.le⟩
    (h_le_2078 d le_rfl) (integral_relation_of_scaled_root h_loc_12779 h_loc_12584 hd.le _)
  have h_loc_21815 : ∀ j, Quo_100 (G^[4] g) v (a j) := fun j =>
    har_101 E (G^[3] g) _ v (a j) (h_le_2634 _ (hgk 3)) (ha j).2 (ha j).1
  obtain ⟨q₀, N, hq₀, hN, h_loc_17309, h_arg_6792⟩ := exists_common_denominator_of_log_height v a h_loc_21815
  have h_le_2633 : d ≤ G^[4] g := hd₂.trans (exists_square_parameter_configuration g (by norm_num))
  have h₅ : (d + 1) * G^[4] g ≤ G^[5] g :=
    (succ_mul_le_prime_power_window hG h_le_2633).trans_eq (Function.iterate_succ_apply' G 4 g).symm
  have h₆ : (d + 1) * G^[5] g ≤ G^[6] g :=
    (succ_mul_le_prime_power_window hG (h_le_2633.trans (exists_square_parameter_configuration g (by norm_num)))).trans_eq
      (Function.iterate_succ_apply' G 5 g).symm
  obtain ⟨ϑ, theta_pos_1⟩ : ∃ ϑ, ϑ = aeval v q₀ * h_loc_18741 := ⟨_, rfl⟩
  obtain ⟨f, h_arg_5757⟩ : ∃ f : Fin d → MvPolynomial (γ ⊕ Fin X.s) ℤ,
      f = fun k => N k * q₀ ^ (d - 1 - k) := ⟨_, rfl⟩
  have hf : ∀ k, Bounded_1 (G^[6] g) (f k) := fun k => by
    rw [h_arg_5757]
    refine effective_form_bound_mono ?_ (mv_polynomial_mul_bounded_add (hN k) (bounded_pow_1 hq₀ (d - 1 - k)))
    calc (d + 1) * G^[4] g + (d - 1 - k) * ((d + 1) * G^[4] g) ≤ G^[5] g + d * G^[5] g :=
          add_le_add h₅ (Nat.mul_le_mul (by omega) h₅)
      _ = (d + 1) * G^[5] g := by ring
      _ ≤ G^[6] g := h₆
  obtain ⟨W, hW⟩ : ∃ W : Polynomial (MvPolynomial (γ ⊕ Fin X.s) ℤ),
      W = Polynomial.X ^ d - ∑ k : Fin d, Polynomial.C (f k) * Polynomial.X ^ (k : ℕ) := ⟨_, rfl⟩
  have h_monic_35 : W.Monic := hW ▸ Polynomial.monic_X_pow_sub (Polynomial.degree_sum_fin_lt f)
  have h_le_1 : W.degree = d := by
    rw [hW, Polynomial.degree_sub_eq_left_of_degree_lt
      (by rw [Polynomial.degree_X_pow]; exact Polynomial.degree_sum_fin_lt f),
      Polynomial.degree_X_pow]
  have h_le_6269 : height_polynomial_bound (G^[6] g) W :=
    hW ▸ monic_relation_height_bound f (h_le_2633.trans ((exists_square_parameter_configuration g (by norm_num)))) hf
  have scaled_root_bound : eval_polynomial_mv_polynomial c X.T ϑ W = 0 := by
    simp only [eval_polynomial_mv_polynomial, hW, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow,
      Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul, Polynomial.eval₂_C]
    rw [sub_eq_zero, theta_pos_1, mul_pow, h_mem_1416, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk : aeval v q₀ ^ d = aeval v q₀ ^ (d - 1 - k) * aeval v q₀ * aeval v q₀ ^ (k : ℕ) := by
      rw [← pow_succ, ← pow_add]
      congr 1
      omega
    change _ = aeval v (f k) * _
    rw [h_arg_5757, map_mul, map_pow, ← h_arg_6792 k, mul_pow, hk]
    ring
  have hbL : (aeval v q₀)⁻¹ ∈ gen v := inv_mem (nested_eval_mem_adjoin c X.T q₀)
  have htop : IntermediateField.adjoin (gen v) {ϑ} = ⊤ := by
    rw [eq_top_iff, ← h_loc_12584, IntermediateField.adjoin_simple_le_iff]
    have h_loc_9775 : h_loc_18741 = algebraMap (gen v) X.K ⟨_, hbL⟩ * ϑ := by
      change h_loc_18741 = (aeval v q₀)⁻¹ * ϑ
      rw [theta_pos_1, ← mul_assoc, inv_mul_cancel₀ h_loc_17309, one_mul]
    rw [h_loc_9775]
    exact mul_mem (IntermediateField.algebraMap_mem _ _)
      (IntermediateField.mem_adjoin_simple_self _ ϑ)
  have hint : IsIntegral (gen v) ϑ := IsIntegral.of_finite (gen v) ϑ
  have exists_weighted_homogeneous_monic_relation : (minpoly (gen v) ϑ).natDegree = d := by
    rw [← hd, ← IntermediateField.adjoin.finrank hint, ← IntermediateField.adjoin.finrank h_loc_12779,
      htop, h_loc_12584]
  have h_loc_14067 : W.degree = (minpoly (gen v) ϑ).degree := by
    rw [h_le_1, Polynomial.degree_eq_natDegree (minpoly.ne_zero hint), exists_weighted_homogeneous_monic_relation]
  have stable_subspace_of_commuting_span : ParametricPolynomialPresentation.nested_polynomial_relation c X.T ϑ W := by
    intro p hp h_arg_3656 k
    have mat_106 : p.map (eval_nested_mv_polynomial c X.T) ∈ Polynomial.lifts (algebraMap (gen v) X.K) := by
      rw [Polynomial.lifts_iff_coeff_lifts]
      intro n
      rw [Polynomial.coeff_map]
      exact ⟨⟨_, nested_eval_mem_adjoin c X.T _⟩, rfl⟩
    obtain ⟨local_property_of_uniform_presentations, hpL⟩ := (Polynomial.mem_lifts _).1 mat_106
    rw [← Polynomial.coeff_map, ← hpL]
    by_cases h0 : local_property_of_uniform_presentations = 0
    · rw [h0, Polynomial.map_zero, Polynomial.coeff_zero]
    · exfalso
      have h_loc_2962 : Polynomial.aeval ϑ local_property_of_uniform_presentations = 0 := by
        rw [Polynomial.aeval_def, ← Polynomial.eval_map, hpL, ← nested_eval_eq_eval_map, h_arg_3656]
      have hle' := minpoly.degree_le_of_ne_zero (gen v) ϑ h0 h_loc_2962
      have h1 : local_property_of_uniform_presentations.degree ≤ p.degree := by
        rw [← Polynomial.degree_map local_property_of_uniform_presentations (algebraMap (gen v) X.K), hpL]
        exact Polynomial.degree_map_le
      exact lt_irrefl _ (hle'.trans_lt (h1.trans_lt (hp.trans_eq h_loc_14067)))
  have has_deriv_at_radial_eval : eval_polynomial_mv_polynomial c X.T ϑ (Polynomial.derivative W) ≠ 0 := by
    intro has_deriv_at_radial_eval
    have hpos : 0 < W.natDegree := by
      rcases Nat.eq_zero_or_pos W.natDegree with h | h
      · exfalso
        rw [Polynomial.eq_one_of_monic_natDegree_zero h_monic_35 h, nested_eval_eq_eval_map,
          Polynomial.map_one, Polynomial.eval_one] at scaled_root_bound
        exact one_ne_zero scaled_root_bound
      · exact h
    have h := stable_subspace_of_commuting_span _ (Polynomial.degree_derivative_lt h_monic_35.ne_zero) has_deriv_at_radial_eval (W.natDegree - 1)
    rw [Polynomial.coeff_derivative, Nat.sub_add_cancel hpos, h_monic_35.coeff_natDegree, map_mul,
      map_one, one_mul, map_add, map_natCast, map_one] at h
    exact (Nat.cast_add_one_ne_zero (W.natDegree - 1)) h
  have h_loc_2620 : Alg_102 (G^[7] g) y ϑ := by
    have hb : Alg_102 (G^[6] g) y (aeval v q₀) :=
      alg_of_size_normalized_eval h_loc_22492 E v (fun i => alg_111 (hgk 5) (h_loc_3659 i)) (effective_form_bound_mono h₅ hq₀)
    rw [theta_pos_1]
    exact (h_mem_1466 E (G^[6] g) _ _ hb (alg_111 (exists_square_parameter_configuration (i := 1) g (by norm_num)) h_le_7333)).2.1
  have h_le_8798 : d ≤ G^[7] g := h_le_2633.trans (exists_square_parameter_configuration g (by norm_num))
  have ten_101 : ∀ j < d, Alg_102 (G^[8] g) y (ϑ ^ j) := fun j hj =>
    algebraic_size_pow h_loc_22492 E h_loc_2620 (hj.le.trans h_le_8798)
  refine ⟨ϑ, W, alg_111 (hle 7 (by norm_num) g) h_loc_2620,
    height_polynomial_bound_mono (hle 6 (by norm_num) g) h_le_6269, h_monic_35, scaled_root_bound, has_deriv_at_radial_eval, stable_subspace_of_commuting_span, ?_⟩
  intro g' hg' x hx
  have hgg : ∀ k, G^[k] g ≤ G^[k] g' := fun k => maj_100 hG le_rfl hg'
  have h_le_2614 : ∀ k, g' ≤ G^[k] g' := fun k => le_iterate_of_prime_power_window_3 hG k g'
  have h_le_2927 : d ≤ G^[8] g' := h_le_8798.trans ((exists_square_parameter_configuration g (by norm_num)).trans (hgg 8))
  obtain ⟨e, he, h_loc_238⟩ := h_arg_14177 E (G^[8] g') (γ ⊕ Fin X.s) (Fin d) v
    (fun j : Fin d => ϑ ^ (j : ℕ)) x
    (h_le_2634 _ (hg'.trans (h_le_2614 8)))
    ⟨by change Fintype.card τ ≤ _; have := h_le_2614 8; omega, by rw [Fintype.card_fin]; exact h_le_2927,
      fun j => alg_111 (hgg 8) (ten_101 j j.2)⟩
    (alg_111 (h_le_2614 8) hx) (integral_relation_of_scaled_root hint htop exists_weighted_homogeneous_monic_relation.le x)
  have hquot : ∀ j, Quo_100 (G^[10] g') v (e j) := fun j =>
    har_101 E (G^[9] g') _ v (e j) (h_le_2634 _ (hg'.trans (h_le_2614 9))) (he j).2 (he j).1
  obtain ⟨q, N', hq, hN', h_ne_zero_80, h_loc_8029⟩ := exists_common_denominator_of_log_height v e hquot
  have h_le_2176 : d ≤ G^[10] g' := h_le_2927.trans (exists_square_parameter_configuration g' (by norm_num))
  have h₁₁ : (d + 1) * G^[10] g' ≤ G^[11] g' :=
    (succ_mul_le_prime_power_window hG h_le_2176).trans_eq (Function.iterate_succ_apply' G 10 g').symm
  refine ⟨q, ∑ k : Fin d, Polynomial.C (N' k) * Polynomial.X ^ (k : ℕ),
    effective_form_bound_mono (h₁₁.trans (hle 11 (by norm_num) g')) hq,
    height_polynomial_bound_mono (hle 11 (by norm_num) g')
      (height_bound_of_coeff_bounds N' (h_le_2176.trans (exists_square_parameter_configuration g' (by norm_num))) fun k => effective_form_bound_mono h₁₁ (hN' k)),
    h_ne_zero_80, ?_⟩
  rw [h_loc_238, Finset.mul_sum]
  simp only [eval_polynomial_mv_polynomial, Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul, Polynomial.eval₂_C,
    Polynomial.eval₂_X_pow]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← mul_assoc]
  exact congrArg (· * ϑ ^ (k : ℕ)) (h_loc_8029 k)

end w_arith.V.EffectiveForm_1.Field
